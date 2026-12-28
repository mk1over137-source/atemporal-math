"""Test of the final decision (not part of the proof): copies the logs of a passed run, damages the copy in one place and
expects FAILED each time.     python3 tests/test_checker.py LOGDIR"""
import glob, os, re, shutil, subprocess, sys, tempfile
here = os.path.dirname(os.path.abspath(__file__)); src = sys.argv[1]
def verdict(d): return subprocess.run([sys.executable, os.path.join(here, '..', 'check_logs.py'), d], capture_output=True, text=True).stdout.split('\n')[-2]
def sub(path, pat, new, count=1):
    s = open(path).read(); t = re.sub(pat, new, s, count=count); assert s != t, (path, pat); open(path, 'w').write(t)
def drop(d, prog, reg):
    for f in glob.glob(f'{d}/{prog}_{reg}_*.log'): os.remove(f)
    s = open(d+'/plan.txt').read().split('\n'); t = [l for l in s if l.split()[:2] != [prog, reg]]; assert len(t) < len(s); open(d+'/plan.txt', 'w').write('\n'.join(t))
def one(d, name): r = sorted(glob.glob(f'{d}/{name}')); assert r, name; return r[0]
def ulp(m): return (float.fromhex(m[1])*(1+2**-52)).hex()
def trunc(d):
    p = one(d, 'arb_int_2_*.log'); L = open(p).read().split('\n'); open(p, 'w').write('\n'.join(L[:3])+'\n')
def undecided(d):
    p = one(d, 'arb_y1c_3_*.log'); sub(p, r'accepted=(\d+) splits=(\d+) undecided=0 OK', r'accepted=\1 splits=\2 undecided=1 FAILED')
def shrink(d):              # move one lower end point by one unit in the last place
    p = one(d, 'arb_int2_1_*.log'); sub(p, r'(?<= val )(\S+)', ulp)
def reach(d): sub(one(d, 'interval_g1_0_1.log'), r'0x1\.0000000000000p\+0|0x1p\+0', '0x1.fffffffffffffp-1', 0)      # does not reach g=1
CASES = {
 'nothing changed (must pass)': lambda d: None,
 'a slice is missing': lambda d: os.remove(one(d, 'arb_int_7_*.log')),
 'a slice stopped early': trunc,
 'exit code 1': lambda d: sub(one(d, 'interval_mid1_0_1.log'), r'EXIT 0', 'EXIT 1'),
 'killed by the time limit': lambda d: sub(one(d, 'arb_g0_0_1.log'), r'END .*\nEXIT 0', 'EXIT 124'),
 'a box is undecided': undecided,
 'incomplete tree': lambda d: sub(one(d, 'interval_topmid_0_1.log'), r'splits=(\d+)', lambda m: f'splits={int(m[1])+1}'),
 'a box line is deleted': lambda d: sub(one(d, 'interval_mid2_0_1.log'), r'BOX .*\n', ''),
 'an end point moved by one ulp': shrink,
 'edge g=1 not reached': reach,
 'region int removed from plan and logs': lambda d: drop(d, 'arb', 'int'),
 'region small1 removed': lambda d: drop(d, 'interval', 'small1'),
 'region slack removed': lambda d: drop(d, 'arb', 'slack'),
 'region final removed': lambda d: drop(d, 'interval', 'B_final'),
 'R_5 removed': lambda d: drop(d, 'interval', 'B_R5'),
 'region B_closed removed': lambda d: drop(d, 'arb', 'B_closed'),
 'one slice removed from plan and logs': lambda d: (os.remove(one(d, 'arb_int_7_*.log')), sub(d+'/plan.txt', r'arb int 7 .*\n', '')),
 'yref missing': lambda d: sub(one(d, 'arb_y1a_0_1.log'), r'(topv\+ \S+ \S+ \S+ \S+) \S+', r'\1 none'),
 'yref above the region': lambda d: sub(one(d, 'interval_top0_0_1.log'), r'(topv\+ \S+ \S+ \S+ \S+) \S+', r'\1 0x1.fae147ae147aep-1'),
 'a wrong kind': lambda d: sub(one(d, 'arb_g0_0_1.log'), r' dg\+ ', ' dg- ', 0),
 'one program missing': lambda d: [drop(d, 'interval', r) for r in sorted({l.split()[1] for l in open(d+'/plan.txt') if l.startswith('interval')})],
 'empty log': lambda d: open(one(d, 'arb_slack_0_1.log'), 'w').close(),
 'a warning in a log': lambda d: sub(one(d, 'arb_slack_0_1.log'), r'^', 'Traceback\n'),
}
bad = 0
for name, f in CASES.items():
    with tempfile.TemporaryDirectory() as t:
        d = t+'/x'; shutil.copytree(src, d); f(d); v = verdict(d); ok = v == ('PASSED' if 'must pass' in name else 'FAILED'); bad += not ok
        print(f'{name:45s} {v:7s} {"as expected" if ok else "WRONG"}')
print('checker test:', 'OK' if not bad else 'NOT OK'); sys.exit(1 if bad else 0)
