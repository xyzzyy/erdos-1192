# Additive Bases of Order $r$ Whose Representation Function Has Second Moment $O(x \log x)$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24896112.svg)](https://doi.org/10.5281/zenodo.24896112)

Code, Lean 4 formalization, and paper for

> Andrew MacKenzie, *Additive bases of order $r$ whose representation function has second moment $O(x \log x)$*, Zenodo preprint (2026), [doi:10.5281/zenodo.24896112](https://doi.org/10.5281/zenodo.24896112).

For a set $A \subseteq \mathbb{N}$ of positive integers, let $f_r(n)$ count the ordered $r$-tuples of elements of $A$ summing to $n$ (with repetitions permitted). Erdős asked whether, for every $r \ge 2$, there is a basis $A$ of order $r$ with $\sum_{n \le x} f_r(n)^2 \ll x$ (Erdős Problem #1192). Ruzsa resolved the case $r = 2$; for $r \ge 3$ the problem remains open, with the Erdős–Tetali theorem giving a second moment of order $x (\log x)^2$.

This paper constructs, for every integer $r \ge 2$, a set $A \subseteq \mathbb{N}$ such that every sufficiently large integer is a sum of $r$ distinct elements of $A$, with
$$\sum_{1 \le n \le x} f_r(n)^2 = O_r(x \log x) \qquad \text{and} \qquad |A \cap [1, x]| = O_r(x^{1/r}).$$
The construction builds an exact tiling of $(\mathbb{Z}/p^k\mathbb{Z})^r$ by $r$ rotated random digit graphs, transfers it to $\mathbb{Z}/m\mathbb{Z}$ with bounded carry translates, and lifts to $\mathbb{N}$ via dyadic scales.

Theorems 1–2 (including real cutoffs in Theorem 1 via `Erdos1192.main_theorem_real` and $r$-color mixed coverage in Theorem 2 via `Erdos1192.cyclic_theorem`), every numbered lemma, proposition, and corollary (Lemma 10 in the form $M = N^r < p^r m$ used in Proposition 11), and the core inequalities of Remarks 12 and 16 are formally verified in Lean 4 with Mathlib, using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Layout

- `paper/`: Typst source (`main.typ`), BibTeX bibliography (`refs.bib`), compiled PDF (`main.pdf`), arXiv-ready LaTeX source (`main.tex`), and submission tarball (`arxiv.tar.gz`).
- `lean/`: Lean 4.14.0 + Mathlib formalization across five modules (`Energy`, `DigitTiling`, `CyclicTransfer`, `MainTheorem`, `Obstruction`). See [lean/README.md](lean/README.md) for the exact theorem statements and build commands.
- `verification/`: independent Python/NumPy check (`verify.py`) verifying the exact digit-graph tiling, cyclic coverage, and ordered $r$-fold cyclic energy.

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
python3 verify.py 3 1 2 3 4 --trials 3
python3 verify.py 4 1 2 3 --trials 3
python3 verify.py 3 3 --modulus 32768
python3 verify.py 4 2 --modulus 4096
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
