# Computer verification for the three-particle inequality

This folder contains the part of the proof for `N = 3` that was done by computer. Two programs each verify the same
two statements with interval arithmetic. One of them is enough for the proof.

## 1. What is proved

`F(a,b;c;y)` is the Gauss hypergeometric series, `(a)_n = a(a+1)...(a+n-1)`. For `0<g<1` (`g` is gamma), `0<=y<1`, `0<=p<=y` let

    J(y)    = F(-2g,-2g; 1; y)
    ehat    = 1/2 [ (sqrt(1-p)-sqrt(y-p))^(2g) + (sqrt(1-p)+sqrt(y-p))^(2g) ]
    M       = sum_{n>=0} (-g)_n^2 (3g+1)_n / ((1/2)_n (g+1)_n n!) p^n F(-2g, n-g; n+g+1; y)
    E(y,p)  = ehat + M
    p_t     = y / (2(1+gy))
    G(g,y)  = 2 log( ((1-y)^(2g) + 3J)/4 ) - 3 log( E(y,p_t)/2 ) - g log( (1+gy)^2 / ((1-p_t)(1+2gy)) )
    L(p)    = 3 - (1-4g)y - [ (1-4g) + 4g(1-g)y ] p,      f(p) = L(p)^(1-g) E(y,p)

(In the paper `p` is called `s`, `ehat` is `E_1`, `M` is `E_2`.)

**(A)** `G(g,y) > 0` for all `0<g<1`, `0<y<1`.
Moreover `G >= (8/100) g(1-g) y^2` for `0.1<=g<=0.55`, `0<=y<=0.3`.

**(B)** `f''(p) <= 0` for all `0<g<1`, `0<y<1`, `0<=p<=y`, except for `0.1<=g<=0.55`, `y<=0.3`, where
`f''(p) <= (1/10) g(1-g) L(p)^(1-g)`.

(The numbers 0.1, 0.55, 0.3 stand for the nearest double precision numbers. The same numbers are used in (A) and in (B).)

The inequality for three particles follows from (A) and (B) by hand. That part is in the paper, not here. These
programs prove nothing for `N >= 4`.

## 2. How to run

    ./run_all.sh                 # new directory logs/run_<date>, 4 processes
    JOBS=2 ./run_all.sh DIR      # other directory, other number of processes
    RESUME=1 ./run_all.sh DIR    # continue an interrupted run

Needed: Linux with bash and coreutils, a C++17 compiler (g++ or clang++), Python 3.9 or later with `python-flint`
(`pip install python-flint`). The second program needs only the compiler.

The last line of the output is `PASSED` or `FAILED`, and the exit code is 0 or 1. Before it there is a table of the
regions. The expected output is in `logs/run1/summary.txt`. It ends with

    == program arb
    ...
    total: 876 starting boxes, 52878 boxes examined, ... seconds of computing time
    (A) G>0: the regions cover the unit square and reach the edges
    (B) X<=0 or X<=1/10: the regions cover the unit square
    (B) R_5<=1/2 on [1/2,1]
        the boxes with bound 1/10 lie in the region slack
        the boxes with bound 1/10 lie in the region final

    == program interval
    ...
    total: 382 starting boxes, 61300 boxes examined, ... seconds of computing time
    (the same five lines)

    0 errors
    PASSED

"Boxes examined" counts also the boxes that were cut in half later. The numbers of boxes should be the same on every
computer with the same version of FLINT; another version may give slightly different numbers. Only the last line matters.

To check the logs that are in this folder without running anything again (one second, standard Python only):

    python3 check_logs.py logs/run1

To check that the files are unchanged: `sha256sum -c SHA256SUMS`. The file `logs/run1/sources.sha256` holds the
check sums of the sources that were used for that run.

The tests are not part of the proof. They need `mpmath` in addition and take about six minutes:

    ./tests/run_tests.sh logs/run1

They compare the elementary operations of the second program with exact values, the enclosures of both programs with
values computed in 50 digits (and with each other), check that false statements are not certified and that damaged
logs give FAILED, and repeat the second program without optimisation, with a second compiler, and with a rounding
margin that is 400 times larger. The output of the tests is in `logs/tests/run_tests.txt`.

## 3. How the square is covered

The unit square `0<=g<=1`, `0<=y<=1` is a union of closed rectangles ("regions"). Each region has a grid of starting
boxes. On a box a program computes an enclosure and tries to conclude. If it cannot, it cuts the box in half and
tries again. A region is finished when every piece has been accepted.

`G` is exactly 0 on the sides `g=0`, `g=1` and `y=0`, so near these sides one cannot show `G>0` directly.
There the programs prove the sign of a derivative, and one integrates from the side:

| kind in the logs | what is shown on every box | why `G>0` follows |
|---|---|---|
| `val` | `G>0` | |
| `dg+` | `dG/dg>0` | `G(0,y)=0`, the region begins at `g=0` |
| `dg-` | `dG/dg<0` | `G(1,y)=0`, the region ends at `g=1` |
| `yy` | `d^2G/dy^2>0` | `G=dG/dy=0` at `y=0`, the region begins at `y=0` |
| `dgyy+`, `dgyy-` | `d^3G/dg dy^2 >0`, `<0` | the same twice, in the corners at `y=0` |
| `topv` | `G>0` with `v=(1-y)^(2g)` replaced by an upper bound | `G` is non-increasing in `v` (also checked on the box) |
| `topv+` | `dG/dg>0` with `v=(1-yref)^(2g)`, one fixed `yref=0.98` | at `g=0` this function is 0; then as in `topv` |
| `topt`, `topt-` | `G>0`, `dG/dg<0`, with `v` enclosed directly | as `val`, `dg-` |
| `slack` | `1/2 d^2G/dy^2 > (8/100) g(1-g)` | second statement in (A) |
| `B0...` | `f''/(g(1-g)L^(1-g)) < 0`, all `p` in `[0,y]` | (B) |
| `B1...` | the same quantity `< 1/10` | (B), exceptional region |
| `R5` | `R_5(g) <= 1/2` for `1/2<=g<=1` | needed to drop the terms `n>=5` in (B) |
| `final` | the constants of the last step (`0.07 < 0.08`) | |

The regions of the two programs are different; the cuts are at `g=.05, .95, y=1/16` in the first and at
`g=.06, .94, y=.07` in the second. The regions are listed in `arb/regions.py` and `interval/regions.txt`.

`check_logs.py` does not believe these lists. It reads from the logs the exact end points of the boxes that were
really certified, and decides with fractions (no rounding): every region is filled by its boxes without a hole; the
regions cover the whole closed unit square; a region of a derivative kind reaches the side from which one integrates;
`yref` is the same in all boxes of its region and not above its lower end; the boxes with the bound 1/10 lie in the
region `slack`. It also proves the zeros of `G` on the three sides as polynomial identities. The result is FAILED if
a slice is missing, was stopped, returned an error, left a box undecided, or if a log contains an unexpected line.

## 4. The two programs

**First program, `arb/`** (Python, ball arithmetic of the library Arb/FLINT with 80 bits).

| file | content |
|---|---|
| `jet.py` | Taylor polynomials in `(g,y)` with ball coefficients; weighted l1 norm |
| `series.py` | enclosures of `J`, `M`, `ehat`, `G`; the tail bounds with their proofs in the comments |
| `partA.py` | one function for each kind of region of (A) |
| `partB.py` | the same for (B) |
| `regions.py`, `run_slice.py` | list of regions; driver |

**Second program, `interval/`** (C++, intervals of double precision numbers, no library).

| file | content |
|---|---|
| `interval.h` | interval operations, `exp`, `log` |
| `partA.cpp`, `partB.cpp` | (A) and (B) |
| `regions.txt` | list of regions |

The second program was first written separately, from the formulas and not from the first program. (For this package
both were read and edited by the same hand, see section 7.) It has its own regions, bounds the
remainders on a complex polydisc with Cauchy's estimate instead of the l1 norm, and uses another formula for `ehat`.
What both have in common are the formulas of the paper, the comparison lemma for the tail of a hypergeometric series,
and the mean value form.

**Rounding.** In the first program Arb rounds outwards. In the second program only `+ - * /` and `sqrt` are used, which
the IEEE 754 standard requires to be correctly rounded. After each operation the interval is enlarged by
`2.3e-16 |x| + 1e-300`, which is more than the possible error, also for denormal results. `exp` and `log` are computed
from these operations with proved remainders; the mathematical library of the compiler is not used for them, because
it gives no guarantee. Overflow and division by an interval that contains 0 set a flag, and a box with this flag is
never accepted. Do not compile with `-ffast-math` (the program refuses).

**Removable singularities.** Near `y=0`, `g=0` and `g=1` nothing is divided by `y`, `g` or `1-g`: the sign of a
derivative is shown instead of the sign of a quotient. At `y=0` all functions are computed from series that are regular there. At `y=1` only `(1-y)^(2g)` is not smooth. It is treated as a separate variable, and
the other series converge up to `y=1` (tail bound from Gauss' theorem).

## 5. What is used without being checked by the programs

These facts are proved by hand (in the paper, and in short form in the comments):

1. the formula for `f''` in terms of the numbers `d_n` (head of `arb/partB.py`), and `|z|<=1` there;
2. `d_n>=0` for `n>=5` if `g<=1/2, y>=0.3` or if `g>=1/2`, and `d_n>=-2g/n` if `g<=1/2, y<=0.3`;
3. the closed forms of `Fe_0, Fe_1, Fe_2` (in the paper `A_0, A_1, A_2`), and the two formulas for `ehat`;
4. the tail bounds (proofs in `series.py` and `partA.cpp`).

One also has to trust the compiler or the Python interpreter, the processor, and, for the first program, FLINT/Arb and
python-flint. Nothing here has been checked by a proof assistant.

## 6. Versions and time of the enclosed run

| | |
|---|---|
| system | Linux x86_64, Intel Xeon 2.1 GHz |
| compiler | g++ 13.3.0, `-std=c++17 -O2 -ffp-contract=off` (also run with clang++) |
| Python | 3.13.18, python-flint 0.9.0, FLINT 3.6.0 (tests: mpmath 1.3.0) |
| computing time, first program | 2142 seconds (about 36 minutes) |
| computing time, second program | 26 seconds |
| elapsed time | 1096 seconds (about 18 minutes) with 2 processes |

The complete run is cut into 103 slices. Most of them take less than a minute, the longest about 100 seconds.

| boxes examined | first program | second program |
|---|---|---|
| (A), `G>0` | 45340 | 52855 |
| (A), `slack` | 596 | 611 |
| (B) | 6688 | 7680 |
| `R5` and `final` | 254 | 154 |

## 7. Changes against the first versions of the programs

No statement and no region was weakened. In the first program all box counts of (A) are the same as in the earlier
run (36722 for `int`, 3280 for `g1`, and so on). In (B) some counts differ by a few boxes, because the grid
points are rounded in another way.

First program:

1. Region `y1a` (`topv+`): the reference value `yref` in `v=(1-yref)^(2g)` was the lower end of the current box. The
   argument integrates from `g=0` and needs one value along the whole path. Now it is one number for the region. The
   program refuses a box below it, and `check_logs.py` checks it again.
2. The proof of the bound of `|F(-2g,n-g;n+g+1;y)|` in the tail of `M` did not cover the factor `|1-2g|` for `g>1/2`.
   The bound was correct. The proof is now complete (comment in `series.py`), and its conditions are checked by the program.
3. The hypotheses of the tail bounds were checked with `assert`, which `python -O` removes. Now they are always checked.
4. In (B) a result "not a number" in the second of two cases would have been ignored. Now each case must pass by itself.
5. `R_5<=1/2` was only printed. Now it is a test. The constants of the last step are tested too.

Second program:

6. `exp`, `log` and `pow` were taken from the C library with a safety margin. The library does not guarantee its accuracy, and in
   one place (`(1-sqrt y)^(2g)` in (B)) the margin was not clearly larger than the rounding error that is possible when
   `y` is extremely close to 1. (For the boxes that occurred it was large enough.)
   Now these functions are computed with proved bounds.
7. An error flag was cleared at one place in (B) after the first series had been computed. Now it is never cleared inside a box.
8. A constant in the tail bound of `M` was too small by `H1=0.05` in a term of size `n+2` for `g<0.05`. It was compensated
   by another factor that had been estimated generously. Now the constant is right.
9. Overflow, "not a number" and underflow are now caught or covered everywhere.
10. The test `R_5<=1/2` was missing.

None of these points changed a result: the corrected programs certify everything that the first versions had certified.
