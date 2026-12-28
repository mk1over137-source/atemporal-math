"""python3 tests/test_interval.py BINDIR SEED N : checks the elementary operations of interval.h against exact values
(+,-,*,/ with fractions; sqrt, exp, log with Arb at 200 bits, so the comparison itself is rigorous)."""
import subprocess, sys
from fractions import Fraction as Fr
from flint import arb, ctx
ctx.prec = 200
bad = n = flagged = 0; width = {}
for l in subprocess.run([sys.argv[1]+'/test_interval', sys.argv[2], sys.argv[3]], capture_output=True, text=True).stdout.splitlines():
    o, a, b, lo, hi, e = l.split(); n += 1
    if e == '1': flagged += 1; continue
    a, b, lo, hi = (float.fromhex(x) for x in (a, b, lo, hi))
    if o in '+-*/':
        a, b = Fr(a), Fr(b)
        if o == '/' and abs(b) < 1e-250: continue
        x = a+b if o == '+' else a-b if o == '-' else a*b if o == '*' else a/b if b else None; ok = Fr(lo) <= x <= Fr(hi)
        if l.startswith('/ ') and x is None: ok = False
    else:
        A = arb(abs(a)); x = A.sqrt() if o == 's' else A.log() if o == 'l' else arb(a).exp() if o == 'e' else arb(2).log(); ok = bool(arb(lo) <= x) and bool(x <= arb(hi))
        if abs(x) > 1e-3: width[o] = max(width.get(o, 0), float((arb(hi)-arb(lo))/abs(x)))
    if not ok: bad += 1; print('NOT CONTAINED', l)
print('operations', n, 'flagged (overflow or division by zero)', flagged, 'bad', bad, 'largest relative width', width); sys.exit(1 if bad or n < 100 else 0)
