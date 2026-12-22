"""Independent integer-arithmetic verification of the multi-scale Vandermonde
lift, one-step conditional expectation, simultaneous potential bound, and
carry-corrected cyclic coverage (Table 1 of the paper).

Run with: python3 verify_loglog.py
Requires: Python 3 and NumPy.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import factorial, prod
from random import Random

import numpy as np

rng = Random(1192)


def counts(q, sets):
    """Enumerate tuples in blocks. Pack the low coordinate first."""
    r = len(sets[0][0])
    rows = np.zeros((1, r), dtype=np.int64)
    for a in sets[:-1]:
        rows = (rows[:, None, :] + np.asarray(a)).reshape(-1, r)
    weights = q ** np.arange(r, dtype=np.int64)
    out = np.zeros(q**r, dtype=np.int64)
    for start in range(0, len(rows), 4096):
        block = rows[start:start + 4096, None, :] + np.asarray(sets[-1])
        idx = (block.reshape(-1, r) % q) @ weights
        np.add.at(out, idx, 1)
    assert out.sum() == prod(map(len, sets))
    return out


def energy(q, a, j):
    f = counts(q, [a] * j)
    assert len(a) ** (2 * j) < 2**63
    return int(f @ f)


def expectation(q, p, a, labels, j, old):
    """Group parent multisets by sum. Independently count by label occupancy."""
    r = len(a[0])
    totals, diag = Counter(), Counter()
    for row in combinations_with_replacement(range(q), j):
        w = factorial(j) // prod(factorial(h) for h in Counter(row).values())
        key = tuple(sum(a[i][k] for i in row) % q for k in range(r))
        totals[key] += w
        diag[len({labels[i] for i in row})] += w * w
    assert sum(v * v for v in totals.values()) == old
    hist = list(Counter(labels).values())

    def local(h, k):
        return sum(
            (factorial(k) // prod(factorial(n) for n in Counter(t).values())) ** 2
            for t in combinations_with_replacement(range(h), k)
        )

    alt = Counter()
    for occ in product(range(j + 1), repeat=len(hist)):
        if sum(occ) == j:
            ways = factorial(j) // prod(map(factorial, occ))
            alt[len(occ) - occ.count(0)] += ways**2 * prod(
                local(h, k) for h, k in zip(hist, occ)
            )
    assert alt == diag
    if j == r == 3:
        assert diag[1] == sum(6 * h**3 - 9 * h * h + 4 * h for h in hist)
        assert diag[2] == sum(3 * (6 * h * h - 3 * h) * (q - h) for h in hist)
    num = (old - sum(diag.values())) * p ** (2 * j)
    num += sum(v * p ** (r + 2 * j - d) for d, v in diag.items())
    M = max(hist)
    excess = num - old * p ** (2 * j)
    assert excess <= factorial(j) * sum(
        j**j * q**d * M ** (j - d) * p ** (r + 2 * j - d) for d in range(1, j + 1)
    )
    if j == r == 3:
        assert excess <= 6 * p**6 * (3 * q * q * M * p + q * M * M * p * p)
    return num


def verify(q, colors):
    r = len(colors)
    assert all(len(set(a)) == q for a in colors)
    assert np.all(counts(q, colors) == 1)
    weights = q ** np.arange(r, dtype=np.int64)
    for m in (q**r, q**r * 2 // 3 + 1):
        pieces = [
            {(int(np.dot(x, weights)) - c * q ** (i + 1)) % m for x in a for c in range(r)}
            for i, a in enumerate(colors)
        ]
        for start in range(0, q**r, 65536):
            k = np.arange(start, min(start + 65536, q**r))
            raw = [np.asarray(a)[(k // weights[i]) % q] for i, a in enumerate(colors)]
            carry = sum(raw) // q
            fixed = [
                (x @ weights - carry[:, i] * q ** (i + 1)) % m
                for i, x in enumerate(raw)
            ]
            assert all(set(np.unique(f)) <= b for f, b in zip(fixed, pieces))
            assert np.all(sum(fixed) % m == ((sum(raw) % q) @ weights) % m)


def run(r, q, primes):
    colors = [
        [tuple(t if i == k else 0 for k in range(r)) for t in range(q)]
        for i in range(r)
    ]
    verify(q, colors)
    for p in primes:
        assert r < p <= 2 * q and p == 5
        new = []
        for i, a in enumerate(colors):
            pool = list(range(i, p, r))
            labels = [pool[k % len(pool)] for k in range(q)]
            old = [energy(q, a, j) for j in range(1, r + 1)]
            nums = [expectation(q, p, a, labels, j, e) for j, e in enumerate(old, 1)]
            for trial in range(1, 101):
                child = []
                for x, s in zip(a, labels):
                    b = [rng.randrange(p) for _ in x]
                    for t in range(p):
                        y = tuple(
                            z + q * ((w + t * s**k) % p)
                            for k, (z, w) in enumerate(zip(x, b))
                        )
                        assert y == tuple(
                            (z + q * (w + t * s**k)) % (q * p)
                            for k, (z, w) in enumerate(zip(x, b))
                        )
                        child.append(y)
                obs = [energy(q * p, child, j) for j in range(1, r + 1)]
                assert obs[-1] >= old[-1] * p**r

                def score(es):
                    return sum(e * (q * p) ** (r - j) for j, e in enumerate(es, 1))

                base = old[-1] * p ** (2 * r)
                if score(obs) * p**r - base <= 2 * (score(nums) - base):
                    break
            else:
                raise AssertionError("trial limit")
            print(r, q, q * p, i, "mean top", nums[-1] // p**r, "actual", obs, "trial", trial)
            new.append(child)
        q *= p
        colors = new
        verify(q, colors)


if __name__ == "__main__":
    run(3, 5, [5, 5])
    run(4, 5, [5])
    run(4, 3, [5, 5])
    print("PASS")
