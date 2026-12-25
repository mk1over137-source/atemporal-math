"""Proposition 3: the linking number of two random polygons and the mean of v_2.

E lk(K_n, K'_n')^2 = n n' L with L = E Lambda^2, and E v_2(K_n) / n^2 -> L / 8.
For n = n' = 3 the linking number is 0 or +-1, so 9 L is the probability that
two random triangles are linked.
"""
import multiprocessing

import numpy as np

from knots import casson, polygon_diagram


def cube(rng, shape):
    return rng.random(shape + (3,))


def gauss(rng, shape):
    return rng.standard_normal(shape + (3,))


def sphere(rng, shape):
    x = gauss(rng, shape)
    return x / np.linalg.norm(x, axis=-1, keepdims=True)


def linking(P, Q):
    """Linking numbers of many pairs of polygons, arrays (sample, vertex, 3)."""
    total = np.zeros(len(P), int)
    for i in range(P.shape[1]):
        a, d = P[:, i], P[:, (i + 1) % P.shape[1]] - P[:, i]
        for j in range(Q.shape[1]):
            r, e = Q[:, j] - a, Q[:, (j + 1) % Q.shape[1]] - Q[:, j]
            den = d[:, 0] * e[:, 1] - d[:, 1] * e[:, 0]
            s = (r[:, 0] * e[:, 1] - r[:, 1] * e[:, 0]) / den
            t = (r[:, 0] * d[:, 1] - r[:, 1] * d[:, 0]) / den
            hit = (0 < s) & (s < 1) & (0 < t) & (t < 1)
            total += hit * np.where((den > 0) == (s * d[:, 2] > r[:, 2] + t * e[:, 2]), 1, -1)
    assert not (total % 2).any()
    return total // 2


def link_job(job):
    law, n, m, count, seed = job
    rng = np.random.default_rng([3, n, m, seed])
    x = linking(law(rng, (count, n)), law(rng, (count, m))).astype(float)
    return np.array([count, (x ** 2).sum(), (x ** 4).sum(), abs(x).sum()])


def casson_job(job):
    n, count, seed = job
    rng = np.random.default_rng([7, n, seed])
    x = np.array([casson(*polygon_diagram(cube(rng, (n,)))) for _ in range(count)], float)
    return np.array([count, x.sum(), (x ** 2).sum()])


def main():
    with multiprocessing.Pool() as pool:
        for law in (cube, sphere, gauss):
            for n, m, count in ((3, 3, 100000), (4, 7, 20000)):
                c, second, fourth, _ = sum(pool.imap_unordered(link_job, [(law, n, m, count, i) for i in range(200)]))
                value, error = second / c / (n * m), ((fourth / c - (second / c) ** 2) / c) ** .5 / (n * m)
                print(f"{law.__name__}: E lk^2 / (n n') for n = {n}, n' = {m}: {value:.6f} +- {error:.6f}"
                      + (f", linked with probability {9 * value:.5f}, L/8 = {value / 8:.6f}" if n == m == 3 else ""))
                if law is cube and n == m == 3:
                    limit = value / 8
        for n in (25, 50, 100):
            c, second, fourth, first = sum(pool.imap_unordered(link_job, [(cube, n, n, 500, i) for i in range(40)]))
            print(f"cube: E |lk| / n for n = n' = {n}: {first / c / n:.4f}, E lk^2 / n^2: {second / c / n ** 2:.5f}")
        sizes, means, errors = (8, 16, 32), [], []
        for n, count in zip(sizes, (12000, 9000, 5000)):
            c, first, second = sum(pool.imap_unordered(casson_job, [(n, count, i) for i in range(100)]))
            means.append(first / c)
            errors.append((second / c - (first / c) ** 2) ** .5 / c ** .5)
            print(f"cube: mean of v_2 for n = {n}: {means[-1]:.5f} +- {errors[-1]:.5f}")
    fit = np.linalg.inv([[n * n, n, 1] for n in sizes])[0]
    print(f"cube: leading coefficient of the quadratic through the three means {fit @ means:.6f} "
          f"+- {np.linalg.norm(fit * errors):.6f}, predicted L/8 = {limit:.6f}")


if __name__ == "__main__":
    with np.errstate(divide="ignore", invalid="ignore"):
        main()
