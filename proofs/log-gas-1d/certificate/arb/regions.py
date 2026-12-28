"""The regions.  Each region is a rectangle in (g,y), given by a grid of closed starting boxes, with one certifier.
All end points are Python floats, i.e. exact dyadic rationals.  Whether the rectangles really cover the unit square is not
decided here: check_logs.py decides it in rational arithmetic from the boxes that were certified and written to the logs."""
from flint import arb
import partA as A, partB as B


def lin(a, b, n): return [a if k == 0 else b if k == n else a+(b-a)*k/n for k in range(n+1)]
def grid(gs, ys): return [(gs[a], gs[a+1], ys[b], ys[b+1]) for b in range(len(ys)-1) for a in range(len(gs)-1)]

Y0 = .0625; YA = .98; TENTH = arb(1)/10; G18 = lin(.05, .95, 18)

# name: (kind written to the log, yref, certifier, starting boxes, number of slices)
REG = {
 # ---- part (A): G>0
 'small0':   ('dgyy+', None, A.gyy(1, 1), grid([0., .05], [0., Y0]), 1),
 'smallmid': ('yy',    None, A.gyy(0, 1), grid(G18, [0., Y0]), 1),
 'small1':   ('dgyy-', None, A.gyy(1, -1), grid([.95, .975, 1.], [0., Y0]), 1),
 'int':      ('val',   None, A.val, grid(G18, [Y0, .1, .15, .2, .3, .4, .5, .6, .7, .8, .85, .9, .93]), 35),
 'int2':     ('val',   None, A.val, grid(G18, [.93, .95, .97, .98]), 4),
 'int3':     ('val',   None, A.val, grid(lin(.65, .95, 6), [.98, .99, .995]), 1),
 'g0':       ('dg+',   None, A.dg(1), grid([0., .025, .05], [Y0, .1, .2, .3, .4, .5, .6, .7, .8, .9, .95, .98]), 1),
 'g1':       ('dg-',   None, A.dg(-1), grid([.95, .975, 1.], [Y0, .1, .15, .2, .3, .4, .5, .6, .7, .8, .85, .9]), 7),
 'g1b':      ('dg-',   None, A.dg(-1), grid([.95, .975, 1.], [.9, .93, .95, .97, .98, .99, .995]), 2),
 'y1a':      ('topv+', YA,   A.top_dg(YA), grid([0., .05], [YA, 1.]), 1),
 'y1b':      ('topv',  None, A.top_val, grid(lin(.05, .65, 12), [.98, 1.]), 1),
 'y1c':      ('topt',  None, A.top_true(0), grid(lin(.65, .95, 6), [.995, .9975, 1.]), 12),
 'y1d':      ('topt-', None, A.top_true(1), grid([.95, .975, 1.], [.995, .9975, 1.]), 4),
 # ---- part (A): G >= (8/100) g(1-g) y^2 where part (B) has the bound 1/10
 'slack':    ('slack', None, A.slack, grid(lin(.1, .55, 9), lin(0., .3, 6)), 1),
 # ---- part (B)
 'B_small0': ('B0small',  None, B.certB('small', arb(0)), grid([0., .05, .1], [0., .3]), 1),
 'B_small1': ('B1small',  None, B.certB('small', TENTH), grid(lin(.1, .5, 8), [0., .3]), 1),
 'B_gbig1':  ('B1gbig',   None, B.certB('gbig', TENTH), grid([.5, .55], [0., .3]), 1),
 'B_gbig0':  ('B0gbig',   None, B.certB('gbig', arb(0)), grid(lin(.55, 1., 9), [0., .3]), 1),
 'B_gbig':   ('B0gbig',   None, B.certB('gbig', arb(0)), grid(lin(.5, 1., 10), lin(.3, 1., 7)), 1),
 'B_closed': ('B0closed', None, B.certB('closed', arb(0)), grid(lin(0., .5, 10), lin(.3, .8, 5)), 1),
 'B_closed1':('B0closed', None, B.certB('closed', arb(0), 'mono'), grid(lin(0., .5, 10), lin(.8, 1., 4)), 1),
 'B_R5':     ('R5',       None, B.R5, grid(lin(.5, 1., 200), [0., 1.]), 1),
 'B_final':  ('final',    None, B.final, grid(lin(.1, .55, 9), lin(0., .3, 6)), 1),
}
