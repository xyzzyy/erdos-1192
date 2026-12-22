# Independent Numerical Verification

- `verify_loglog.py` independently verifies the multi-scale Vandermonde lift (Table 1 of the v2.0 paper) using exact integer arithmetic: it enumerates all ordered vector sums, computes the exact one-step conditional mean, checks the simultaneous potential inequality with slack factor 2 ($Z(b) \le 2\,\mathbb{E}[Z(b)]$), and checks full mixed coverage of $B_m$ after carry correction at both $m = N^r$ and $m = \lfloor 2N^r/3\rfloor + 1$.
- `verify.py` is the v1.0 fixed-radix digit-graph checker: it generates random digit tables, checks the exact mixed tiling of $(\mathbb{Z}/p^k\mathbb{Z})^r$ in exact integer arithmetic, constructs $B_m \subseteq \mathbb{Z}/m\mathbb{Z}$, checks positive coverage, and computes $E_r^{\mathbb{Z}/m\mathbb{Z}}(B_m)$ via FFT (with exact integer convolution cross-checks for smaller cases).

Requires Python 3 and NumPy.

## Reproducing the v2.0 checks (Table 1)

```sh
python3 verify_loglog.py
```

Table 1 reports colour `0` at the final modulus for each chain (`5 → 25 → 125` at $r = 3$, `5 → 25` at $r = 4$, and `3 → 15 → 75` at $r = 4$).

## Reproducing the v1.0 fixed-radix checks

```sh
python3 verify.py 3 1 2 3 4 --trials 3
python3 verify.py 4 1 2 3 --trials 3
python3 verify.py 3 3 --modulus 32768
python3 verify.py 4 2 --modulus 4096
```
