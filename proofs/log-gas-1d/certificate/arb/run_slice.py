"""First program (Arb).   python3 run_slice.py REGION i n   certifies the starting boxes i, i+n, i+2n, ... of a region.
                          python3 run_slice.py --list      prints all slices of a complete run.

For every starting box a binary tree is built: a box is accepted if its certifier returns True, otherwise it is bisected.
One line per starting box is written, with the exact (hexadecimal) end points, only after the whole tree is finished:
   BOX program region kind g0 g1 y0 y1 yref accepted=a splits=s undecided=u OK|FAILED
A finished tree has a+u=s+1.  The last line is   END program region i n boxes=.. nodes=.. undecided=.. seconds=.. OK|FAILED
"""
import sys, time
from jet import NoBound
MINW = 1e-5            # a box smaller than this in both directions is not split any more: it is reported as undecided


def tree(f, box):
    st = [box]; acc = spl = und = 0
    while st:
        b = st.pop(); g0, g1, y0, y1 = b
        try: r = f(g0, g1, y0, y1)
        except NoBound: r = None
        if r is True: acc += 1; continue
        if und or (g1-g0 < MINW and y1-y0 < MINW):          # after the first undecided box the tree is only emptied
            und += 1
            if und == 1: print('UNDECIDED', *b, r, flush=True)
            continue
        spl += 1
        if (r == 'g' or (r is None and g1-g0 > y1-y0) or y1-y0 < MINW) and g1-g0 >= MINW:
            m = (g0+g1)/2; st += [(g0, m, y0, y1), (m, g1, y0, y1)]
        else:
            m = (y0+y1)/2; st += [(g0, g1, y0, m), (g0, g1, m, y1)]
    return acc, spl, und


def main(name, i, n):
    from regions import REG
    kind, yref, f, boxes, _ = REG[name]; t = time.time(); nb = nodes = bad = 0
    if not 0 <= i < n: raise SystemExit('bad slice')
    for b in boxes[i::n]:
        a, s, u = tree(f, b); nb += 1; nodes += a+s+u; bad += u
        print('BOX arb', name, kind, *(float(v).hex() for v in b), 'none' if yref is None else float(yref).hex(),
              f'accepted={a} splits={s} undecided={u}', 'OK' if u == 0 else 'FAILED', flush=True)
    print(f'END arb {name} {i} {n} boxes={nb} nodes={nodes} undecided={bad} seconds={time.time()-t:.1f}', 'OK' if bad == 0 and nb else 'FAILED', flush=True)
    return 0 if bad == 0 and nb else 1


if __name__ == '__main__':
    if sys.argv[1:] == ['--list']:
        from regions import REG
        for name, r in REG.items():
            for i in range(r[4]): print('arb', name, i, r[4], len(r[3][i::r[4]]))
    else: sys.exit(main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3])))
