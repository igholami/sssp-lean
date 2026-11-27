#!/usr/bin/env python3
"""Check public proof dependencies against the reviewed main-pipeline manifest.

This checks elaborated declaration types and proof/definition bodies. It does
not establish runtime dataflow, use of returned arrays, or operation accounting;
those require separate manual audits. All other library modules are reported
as inventory outside the selected closure, not silently treated as integrated.
Use --all-modules for the stronger, opt-in whole-library inventory requirement.
Custom qualified declaration roots remain supported; they report their closure
without applying the main manifest unless --manifest is explicitly supplied.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent.parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('roots', nargs='*', help='Qualified SSSP declaration roots.')
parser.add_argument('--all-modules', action='store_true',
                    help='Also require every declaration-owning library module in the closure.')
parser.add_argument('--manifest', type=Path,
                    help='Stage manifest; when supplied, also checked for custom roots.')
args = parser.parse_args()
name_pattern = re.compile(r'SSSP(?:\.[A-Za-z_][A-Za-z_0-9]*)+')
manifest_path = args.manifest or root / 'scripts' / 'main_pipeline.json'
try:
    manifest = json.loads(manifest_path.read_text())
    default_roots = manifest['roots']
    stages = manifest['stages']
    if not isinstance(default_roots, list) or not default_roots or not isinstance(stages, list):
        raise ValueError('roots must be a nonempty list and stages a list')
    requirements = []
    for stage in stages:
        title = stage['stage']
        implementation = stage['implementation']
        certificates = stage['certificates']
        contracts = stage.get('contracts', [])
        if not isinstance(title, str) or not isinstance(certificates, list) or not isinstance(contracts, list):
            raise ValueError('each stage needs a title and certificate/contract lists')
        requirements.append((title, 'implementation', implementation))
        requirements.extend((title, 'certificate', name) for name in certificates)
        requirements.extend((title, 'result contract', name) for name in contracts)
    names = default_roots + [entry[2] for entry in requirements]
    if any(not isinstance(name, str) or not name_pattern.fullmatch(name) for name in names):
        raise ValueError('manifest declarations must be qualified SSSP names')
except (OSError, ValueError, KeyError, TypeError) as error:
    raise SystemExit(f'Invalid pipeline manifest {manifest_path}: {error}')
roots = args.roots or default_roots
if any(not name_pattern.fullmatch(name) for name in roots):
    raise SystemExit('Use qualified SSSP declaration names.')
check_manifest = not args.roots or args.manifest is not None
if not check_manifest:
    requirements = []
required = sorted({entry[2] for entry in requirements})
expected = {'.'.join(p.relative_to(root).with_suffix('').parts)
            for p in (root / 'SSSP').rglob('*.lean')}
lean = '''import SSSP.Main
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
  let required : Array Name := REQUIRED
  for name in required do
    if env.contains name then
      logInfo m!"AVAILABLE_DECLARATION {name}"
    else
      logInfo m!"UNKNOWN_DECLARATION {name}"
  let mut pending : Array Name := ROOTS
  let mut seen : NameSet := {}
  let mut modules : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throwError "Unknown declaration {name}"
    logInfo m!"DEPENDENCY_DECLARATION {name}"
    if let some idx := env.getModuleIdxFor? name then
      modules := modules.insert env.header.moduleNames[idx]!
    for dependency in info.getUsedConstantsAsSet.toList do
      let s := dependency.toString
      if s.startsWith "SSSP." || s.startsWith "_private.SSSP." then
        pending := pending.push dependency
  for moduleName in modules.toList do
    logInfo m!"DEPENDENCY_MODULE {moduleName}"
'''.replace('ROOTS', '#[' + ', '.join('``' + name for name in roots) + ']')
lean = lean.replace('REQUIRED', '#[' + ', '.join('``' + name for name in required) + ']')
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
declarations = set(re.findall(r'DEPENDENCY_DECLARATION\s+(SSSP(?:\.\w+)+)', result.stdout))
unknown = set(re.findall(r'UNKNOWN_DECLARATION\s+(SSSP(?:\.\w+)+)', result.stdout))
expected -= facades
outside = sorted(expected - used)
missing = sorted(set(required) - declarations)
for module in sorted(facades):
    print('IMPORT_ONLY ' + module)
print('Declaration roots: ' + ', '.join(roots))
print(f'Proof type/value closure reaches {len(expected & used)}/{len(expected)} declaration-owning library modules.')
if check_manifest:
    print(f'Active-stage manifest: {manifest_path}')
    for title, role, name in requirements:
        status = 'UNKNOWN_DECLARATION' if name in unknown else 'MISSING_DECLARATION' if name in missing else 'REACHED'
        print(f'{status} {title} [{role}] {name}')
else:
    print('Custom roots: main-pipeline manifest not applied; supply --manifest to select one.')
for module in sorted(expected & used):
    print('IN_CLOSURE ' + module)
for module in outside:
    print('OUTSIDE_CLOSURE ' + module)
print('Proof dependency coverage does not replace manual runtime dataflow and operation audits.')
if missing:
    print(f'FAIL: {len(missing)} reviewed pipeline declarations are absent from the selected proof closure.')
    raise SystemExit(1)
if args.all_modules and outside:
    print(f'FAIL (--all-modules): {len(outside)} declaration-owning library modules are outside the selected proof closure.')
    raise SystemExit(1)
if check_manifest:
    print(f'PASS: all {len(required)} reviewed pipeline declarations occur in the public proof closure.')
else:
    print('PASS: selected declaration closure and remaining library inventory reported.')
