"""Run from the pinned upstream checkout, using Lean 4.36.0 and its Mathlib package set."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

REV = '8038551b81de37f2c6ced7ef1631b5f7ec20281d'
HERE = Path(__file__).resolve().parent
UP = Path.cwd()
BASE = 'FqChar3ExpChowla'
ORDER = ['Basic', 'Interfaces', 'OperatorNormBessel', 'Community/HarvestStatements',
         'WronskianFrobenius', 'LocalTorusAndPellet', 'LiouvilleSieve', 'PolyhedralBudgets',
         'MainAssembly', 'Community/GlueAssembly', 'VerifyAxioms']
LOCAL = ['Boxes', 'Cells', 'Transfer', 'Sparse', 'Budget', 'RetainedBridge', 'CheckBridge',
         'Projection', 'SquareFilter', 'Decay', 'CountSquares', 'Twisted', 'SieveBridge', 'CheckSieve',
         'Decompose', 'Residues', 'LiftRow', 'LiftBudget', 'ReverseBridge', 'CheckReverse',
         'Center', 'Primitive', 'Fixed', 'Static', 'ProgressionBridge', 'CheckProgression',
         'DivisorMass', 'Pointwise', 'Partition', 'LayerEstimate', 'Untrimmed', 'CheckUntrimmed',
         'OrbitBase', 'OrbitMoment', 'OrbitReduction', 'IntegralOrbit', 'LiftCertificate',
         'OrbitGram', 'OrbitEnergy', 'SharpEnergy', 'BridgeAll', 'CheckOrbit']
AUDIT = {'CheckBridge': 7, 'CheckSieve': 11, 'CheckReverse': 17, 'CheckProgression': 19,
         'CheckUntrimmed': 19, 'CheckOrbit': 24}
FLAGS = ['-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '-DwarningAsError=true']
p = argparse.ArgumentParser()
p.add_argument('--fresh', action='store_true', help='Replay the full dependency closure')
p.add_argument('--deps-from', type=Path, default=UP,
               help='Reuse the .lake/packages tree of another checkout with matching revisions')
a = p.parse_args()


def run(*args):
    r = subprocess.run(args, encoding='utf-8', stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if r.returncode:
        print(r.stdout, flush=True)
        r.check_returncode()
    return r.stdout.strip()


def require(cond, reason):
    if not cond:
        raise SystemExit(reason)


def git(path, *args):
    return run('git', '-C', path, *args)


require(git(UP, 'rev-parse', 'HEAD') == REV, 'Wrong upstream HEAD')
require(not git(UP, 'status', '--porcelain', '--untracked-files=no'), 'Modified upstream files')
version = run('lean', '--version')
require('version 4.36.0,' in version, version)
print(REV, version, flush=True)
deps = []
for package in json.loads((UP / 'lake-manifest.json').read_text(encoding='utf-8'))['packages']:
    path = a.deps_from.resolve() / '.lake' / 'packages' / package['name']
    require(git(path, 'rev-parse', 'HEAD') == package['rev'], f'Wrong dependency: {path.name}')
    deps.append(path / '.lake' / 'build' / 'lib' / 'lean')
print('Dependency HEADs checked:', len(deps), flush=True)
out = Path(tempfile.mkdtemp(prefix='build-', dir=HERE))
os.environ['LEAN_PATH'] = os.pathsep.join(map(str, [out, *deps]))
print('New object directory:', out, flush=True)


def build(root, mod):
    obj = out / (mod + '.olean')
    obj.parent.mkdir(parents=True, exist_ok=True)
    log = run('lean', *FLAGS, '-R', root, '-o', obj, root / (mod + '.lean'))
    print('PASS', mod, flush=True)
    if log:
        print(log)
    return log


for name in ORDER:
    build(UP / 'lean', BASE + '/' + name)
build(UP / 'lean', BASE)
for mod in LOCAL:
    log = build(HERE, mod)
    if mod in AUDIT:
        audit = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", log)
        require(len(audit) == AUDIT[mod], 'Incomplete axiom audit')
        for decl, items in audit:
            require(set(re.split(r',\s*', items)) <= {'propext', 'Classical.choice', 'Quot.sound'}, decl)
finite = run(sys.executable, '-B', '-X', 'utf8', 'verify.py')
require(finite == (UP / 'verify.log').read_text(encoding='utf-8').strip(), 'Example log mismatch')
print('PASS all upstream finite checks (text match)', flush=True)
if a.fresh:
    print(run('leanchecker', '--verbose', '--fresh', 'BridgeAll'))
    print('PASS fresh replay')
