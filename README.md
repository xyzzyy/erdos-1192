# Additive Bases of Order $r$ Whose Representation Function Has Second Moment $O(x \log \log x)$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24896112.svg)](https://doi.org/10.5281/zenodo.24896112)

Code, Lean 4 formalization, and paper for

> Andrew MacKenzie, *Additive bases of order $r$ whose representation function has second moment $O(x \log \log x)$*, Zenodo preprint (2026), [doi:10.5281/zenodo.24896112](https://doi.org/10.5281/zenodo.24896112).

For a set $A \subseteq \mathbb{N}$ of positive integers, let $f_r(n)$ count the ordered $r$-tuples of elements of $A$ summing to $n$ (with repetitions permitted). Erdős asked whether, for every $r \ge 2$, there is a basis $A$ of order $r$ with $\sum_{n \le x} f_r(n)^2 \ll x$ (Erdős Problem #1192). Ruzsa resolved the case $r = 2$; for $r \ge 3$ the problem remains open, with the Erdős–Tetali and Táfula theorems giving $x (\log x)^2$ and an earlier fixed-radix digit-graph construction (v1.0) giving $O_r(x \log x)$.

This paper constructs, for every integer $r \ge 2$, a set $A \subseteq \mathbb{N}$ such that every sufficiently large integer is a sum of $r$ distinct elements of $A$, with
$$\sum_{1 \le n \le x} f_r(n)^2 = O_r(x \log \log (10x)) \qquad \text{and} \qquad |A \cap [1, x]| = O_r(x^{1/r}).$$
The construction builds exact $r$-colour tilings of $(\mathbb{Z}/N\mathbb{Z})^r$ along a doubly-exponential chain of primes by lifting each parent to a random affine line in a colour-disjoint Vandermonde direction, transfers them to $\mathbb{Z}/m\mathbb{Z}$ with bounded carry translates (with simultaneous lower-energy bounds $E_j(B) = O_r(m^{j/r})$ for $1 \le j < r$), and assembles dyadic scales in $\mathbb{N}$. We also prove matching $\Omega_{r, q_0}(\log \log N)$ lower bounds for iterated Vandermonde lifts starting from modulus $q_0$ ($\Omega_r(\log \log N)$ for $Q_0 = 2r+2$), $\Omega(k p^{r-1})$ lower bounds for strict digit graphs, and the cyclic prime-power tiling obstruction.

Theorems 1–2, every numbered lemma, proposition, and corollary (including general multiplicity $M \le (2r+2)Q/p$ in Proposition 8, `IteratedVandermondeLift` provenance in Corollary 9 from a size-$Q_0$ base set, general mod-$m$ reduction in Lemma 12, the leading $1 +$ in Theorem 14(i), the direct sharpness bridge on iterated Vandermonde lifts in Theorem 14(iii), and the strict digit-graph bound in Proposition 15), and the core inequalities and derived bounds of Remark 19 (`raikov_stohr_energy_lower_bound` for the set including $0$, `raikov_stohr_exponent_pos`, `cauchy_schwarz_thinness`, and `thinness_from_loglog_moment`) are formally verified in Lean 4 with Mathlib across 11 modules (8,912 lines; 8,923 lines including `Erdos1192.lean`), using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The positive-summand $\gg_r X^{1+c_r}$ sentence in Remark 19, the exact-order-$r$ definition itself, informal discussion in Remark 18, and the numerical/literature commentary in Section 6.4 are not separate formalized theorems.

## Layout

- `paper/`: Typst source (`main.typ`), BibTeX bibliography (`refs.bib`), compiled PDF (`main.pdf`), arXiv-ready LaTeX source (`main.tex`), and submission tarball (`arxiv.tar.gz`).
- `lean/`: Lean 4.14.0 + Mathlib formalization across 11 modules (`Energy`, `PrimeChain`, `VandermondeLift`, `CyclicTransfer`, `GeneralModTransfer`, `LogLogTheorem`, `TreeSharpness`, `SharpnessBridge`, `DigitTiling`, `MainTheorem`, `Obstruction`). See [lean/README.md](lean/README.md) for the exact theorem statements and build commands.
- `verification/`: independent Python/NumPy checks (`verify_loglog.py` for the multi-scale Vandermonde lift and Table 1; `verify.py` for the v1.0 fixed-radix digit-graph check).

## Building

### Lean 4 formalization

Uses Lean `v4.14.0` and Mathlib revision `4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84`.

```sh
cd lean
lake exe cache get
lake build
```

See [lean/README.md](lean/README.md) for details and the axiom audit command.

### Independent Python verification

Requires Python 3 and NumPy:

```sh
cd verification
python3 verify_loglog.py
```

### Paper

Compiled with Typst 0.15 or later:

```sh
cd paper
typst compile main.typ main.pdf
```

A self-contained LaTeX version (`paper/main.tex`, `amsart` class) and arXiv tarball (`paper/arxiv.tar.gz`) are also included.

## License

The code is released under the [MIT License](LICENSE). The paper is released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
