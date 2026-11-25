#!/usr/bin/env python3
"""Check elaborated proof dependencies for every implementation module.

Imported facades owning no declarations are reported separately: import-only
modules cannot occur in a declaration dependency closure. Unimported sources
remain mandatory, and all declaration-owning modules must be reached.
"""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent.parent
roots = sys.argv[1:] or ['SSSP.paper_main']
if any(not re.fullmatch(r'SSSP(?:\.[A-Za-z_][A-Za-z_0-9]*)+', name) for name in roots):
    raise SystemExit('Use qualified SSSP declaration names.')
expected = {'.'.join(p.relative_to(root).with_suffix('').parts)
            for p in (root / 'SSSP').rglob('*.lean')}
lean = '''import SSSP
import Lean.Util.FoldConsts
import Lean.Elab.Command
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut owners : NameSet := {}
  for (name, _) in env.constants.toList do
    let s := name.toString
    if s.startsWith "SSSP." || s.startsWith "_private.SSSP." then
      if let some idx := env.getModuleIdxFor? name then
        owners := owners.insert env.header.moduleNames[idx]!
  for moduleName in env.header.moduleNames do
    if moduleName.toString.startsWith "SSSP." && !owners.contains moduleName then
      logInfo m!"IMPORT_ONLY_MODULE {moduleName}"
  let mut pending : Array Name := ROOTS
  let mut seen : NameSet := {}
  let mut modules : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throwError "Unknown declaration {name}"
    if let some idx := env.getModuleIdxFor? name then
      modules := modules.insert env.header.moduleNames[idx]!
    for dependency in info.getUsedConstantsAsSet.toList do
      let s := dependency.toString
      if s.startsWith "SSSP." || s.startsWith "_private.SSSP." then
        pending := pending.push dependency
  for moduleName in modules.toList do
    logInfo m!"DEPENDENCY_MODULE {moduleName}"
'''.replace('ROOTS', '#[' + ', '.join('``' + name for name in roots) + ']')
with tempfile.TemporaryDirectory(prefix='sssp-dependencies-') as directory:
    audit = Path(directory) / 'Dependencies.lean'
    audit.write_text(lean)
    result = subprocess.run(['lake', 'env', 'lean', '-j4', str(audit)], cwd=root,
                            text=True, capture_output=True)
    if result.returncode:
        print(result.stdout + result.stderr, end='')
        raise SystemExit(result.returncode)
used = set(re.findall(r'DEPENDENCY_MODULE\s+(SSSP(?:\.\w+)+)', result.stdout))
facades = set(re.findall(r'IMPORT_ONLY_MODULE\s+(SSSP(?:\.\w+)+)', result.stdout))
expected -= facades
missing = sorted(expected - used)
for module in sorted(facades):
    print('IMPORT-ONLY ' + module)
print('Declaration roots: ' + ', '.join(roots))
print(f'Elaborated type/value closure uses {len(expected & used)}/{len(expected)} project modules.')
for module in sorted(expected & used):
    print('USED    ' + module)
for module in missing:
    print('MISSING ' + module)
if missing:
    print('FAIL: final project modules are missing from the selected proof closure.')
    raise SystemExit(1)
print('PASS: all final project modules occur in the selected declaration closure.')
