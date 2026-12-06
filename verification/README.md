# Independent Numerical Verification

`verify.py` independently generates random digit tables, checks the exact mixed tiling of $(\mathbb{Z}/p^k\mathbb{Z})^r$ using exact integer arithmetic, constructs the cyclic basis $B_m \subseteq \mathbb{Z}/m\mathbb{Z}$, checks that every residue class has a positive representation count, and computes the exact $r$-fold cyclic energy $E_r^{\mathbb{Z}/m\mathbb{Z}}(B_m)$ via FFT with rounding-error verification (and exact integer convolution cross-checking for smaller cases).

Requires Python 3 and NumPy.

## Reproducing the paper's checks

```sh
python3 verify.py 3 1 2 3 4 --trials 3
python3 verify.py 4 1 2 3 --trials 3
python3 verify.py 3 3 --modulus 32768
python3 verify.py 4 2 --modulus 4096
```

A quick smoke test covering depths 1–2 for $r=3$ and $r=4$:

```sh
python3 verify.py 3 1 2 --trials 3
python3 verify.py 4 1 2 --trials 3
```
