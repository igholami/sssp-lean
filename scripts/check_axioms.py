#!/usr/bin/env python3
"""Build first, then check imported project theorem axioms and import coverage."""
from pathlib import Path
import re
import json
import subprocess
import tempfile

root = Path(__file__).resolve().parent.parent
manifest = json.loads((root / 'scripts/external_axioms.json').read_text())
required = {'name', 'module', 'source', 'theorem', 'scope'}
if not isinstance(manifest, list):
    raise SystemExit('External axiom manifest must be a list.')
for entry in manifest:
    if (not isinstance(entry, dict) or not required.issubset(entry)
            or any(not isinstance(entry[key], str) or not entry[key].strip()
                   for key in required)):
        raise SystemExit('External axioms need a name, module, source, theorem, and scope.')
    if not re.fullmatch(r'SSSP\.External\.[A-Za-z0-9_.]+', entry['name']):
        raise SystemExit(f"External axiom outside explicit namespace: {entry['name']}")
    if not re.fullmatch(r'SSSP\.External\.[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*', entry['module']):
        raise SystemExit(f"External axiom outside explicit module: {entry['module']}")
    if not entry['source'].startswith(('https://', 'http://')):
        raise SystemExit(f"External axiom needs a primary-source URL: {entry['name']}")
if len({entry['name'] for entry in manifest}) != len(manifest):
    raise SystemExit('Duplicate external axiom manifest entries.')
external_modules = {entry['module'] for entry in manifest}
sources = [root / 'SSSP.lean' , *sorted((root / 'SSSP').rglob('*.lean'))]
modules = {'.'.join(p.relative_to(root).with_suffix('').parts): p for p in sources}
for p in sources:
    if re.search(r'\b(sorry|admit|sorryAx)\b|^\s*unsafe\b', p.read_text(), re.M):
        raise SystemExit(f'Unfinished or unchecked declaration: {p.relative_to(root)}')
    module = '.'.join(p.relative_to(root).with_suffix('').parts)
    if re.search(r'^\s*axiom\b', p.read_text(), re.M) and module not in external_modules:
        raise SystemExit(f'Unlisted axiom source module: {module}')
seen = set()
def visit(module):
    if module in seen or module not in modules:
        return
    seen.add(module)
    for dependency in re.findall(r'^import\s+(\S+)', modules[module].read_text(), re.M):
        visit(dependency)
visit('SSSP.All')
if set(modules) != seen:
    raise SystemExit(f'Modules outside library imports: {sorted(set(modules) - seen)}')
with tempfile.TemporaryDirectory(prefix='sssp-audit-') as directory:
    audit = Path(directory) / 'Audit.lean'
    allowed = ', '.join('``' + entry['name'] for entry in manifest)
    inventory = '\n'.join(
        f'  unless (env.find? ``{entry["name"]}).any (fun info => info.isAxiom) do\n'
        f'    throwError "Manifest entry is not an imported axiom: {entry["name"]}"\n'
        f'  unless (env.getModuleIdxFor? ``{entry["name"]}).any '
        f'(fun idx => env.header.moduleNames[idx.toNat]! == `{entry["module"]}) do\n'
        f'    throwError "Manifest axiom module mismatch: {entry["name"]}"'
        for entry in manifest)
    code = '''import SSSP.All
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[ALLOWED_EXTERNAL_AXIOMS]
EXTERNAL_AXIOM_INVENTORY
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    let s := name.toString
    let projectModule := (env.getModuleIdxFor? name).any fun idx =>
      let moduleName := env.header.moduleNames[idx.toNat]!.toString
      moduleName == "SSSP" || moduleName.startsWith "SSSP."
    if projectModule || s == "SSSP" || s.startsWith "SSSP." || s.startsWith "_private.SSSP." then
      if info.isAxiom && !allowed.contains name then
        throwError "Unlisted project axiom {name}"
      if info.isTheorem then
        let axioms ← Lean.collectAxioms name
        for ax in axioms do
          unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound || allowed.contains ax do
            throwError "Unexpected axiom {ax} in {name}"
        count := count + 1
  logInfo m!"Checked {count} project theorems: standard axioms and individually listed external results only."
#print axioms SSSP.main
#print axioms SSSP.theorem_main
#print axioms SSSP.paper_main
'''
    audit.write_text(code.replace('ALLOWED_EXTERNAL_AXIOMS', allowed)
                     .replace('EXTERNAL_AXIOM_INVENTORY', inventory))
    subprocess.run(['lake', 'env', 'lean', '-j4', str(audit)], cwd=root, check=True)
print(f'{len(sources)} final modules import-reachable from SSSP.All.')

for entry in manifest:
    print(f"External assumption: {entry['name']} — {entry['theorem']} — {entry['source']}")
