# Erdős Problem #1192 ($O_r(x \log x)$ Additive Basis) in Lean 4 + Mathlib

This project formally verifies Theorems 1–2, every numbered lemma, proposition, and corollary (Lemma 10 in the form $M = N^r < p^r m$ used in Proposition 11), and the core inequalities of Remarks 12 and 16 of

> Andrew MacKenzie, *Additive bases of order $r$ whose representation function has second moment $O(x \log x)$*, Zenodo preprint (2026), [doi:10.5281/zenodo.24896112](https://doi.org/10.5281/zenodo.24896112).

## Build

Uses Lean `v4.14.0` and Mathlib revision `4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84`. From this directory, fetch the compiled Mathlib cache and build the library:

```sh
lake exe cache get
lake build
```

To print the axiom dependencies of the main theorem:

```sh
lake env lean --stdin <<'EOF'
import Erdos1192
#print axioms Erdos1192.main_theorem
EOF
```

Expected output:

```text
'Erdos1192.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There are no `sorry`, no `admit`, no custom axioms, and no `native_decide`.

## Final theorem

In namespace `Erdos1192` (`Erdos1192/MainTheorem.lean`):

```lean
noncomputable def repCountSet (r : ℕ) (A : Set ℕ) (n : ℕ) : ℕ :=
  letI := Classical.decPred (· ∈ A)
  ((Fintype.piFinset (fun _ : Fin r => (Finset.Icc 1 n).filter (· ∈ A))).filter
    (fun f : Fin r → ℕ => (∑ i : Fin r, f i) = n)).card

theorem main_theorem (r : ℕ) (hr : 2 ≤ r) :
    ∃ (A : Set ℕ) (N₀ : ℕ) (C : ℝ),
      0 < C ∧
      (∀ a ∈ A, 0 < a) ∧
      (∀ n : ℕ, N₀ ≤ n →
        ∃ f : Fin r → ℕ, (∀ i, f i ∈ A) ∧ Function.Injective f ∧ (∑ i : Fin r, f i) = n) ∧
      (∀ x : ℕ, 2 ≤ x →
        (∑ n ∈ Finset.Icc 1 x, ((repCountSet r A n : ℝ) ^ 2)) ≤ C * (x : ℝ) * Real.log (x : ℝ)) ∧
      (∀ x : ℕ, 1 ≤ x →
        letI := Classical.decPred (· ∈ A)
        (((Finset.Icc 1 x).filter (· ∈ A)).card : ℝ) ≤ C * (x : ℝ) ^ ((1 : ℝ) / (r : ℝ)))
```

## Proof coverage

All declarations are in namespace `Erdos1192`.

- **Energy inequalities** (`Erdos1192/Energy.lean`):
  - `repCount`, `energy`, `energy_mono`, `energy_one`, `energy_translate`, `energy_map_addEquiv`.
  - Shift bound (`sum_repCount_mul_shift_le`, `card_pairs_shift_le`) — Lemma 3.
  - $L^{2j}$ union inequality on $\mathbb{Z}/m\mathbb{Z}$ and $\mathbb{Z}$ (`energy_biUnion_rpow_le_zmod`, `energy_biUnion_rpow_le_int`) via discrete Fourier analysis — Lemma 4.
- **Digit-graph tiling and first-moment energy bound** (`Erdos1192/DigitTiling.lean`):
  - `digitGraph`, `digitGraphRot`, `energy_digitGraphRot`.
  - Exact mixed tiling of $(\mathbb{Z}/p^k\mathbb{Z})^r$ (`exact_tiling`) — Lemma 6.
  - First-moment energy bound (`first_moment_bound`) — Proposition 7.
  - Existence of a good digit table by Markov's inequality (`exists_good_digit_table`) — Corollary 8.
- **Cyclic transfer with carry translates** (`Erdos1192/CyclicTransfer.lean`):
  - Base-$N$ encoding (`encode`, `decode`, `encode_injective`) and encoding energy bound (`energy_encode_le`) — Lemma 9.
  - Reduction modulo $m$ (`energy_mod_le`, for $M = N^r < p^r m$ with factor $1 + 2jp^r$) — Lemma 10 (special case used in Proposition 11).
  - Cyclic basis construction, canonical representatives $C_m \subseteq [0, m-1]$ (`exists_cyclic_basis_reps`, Proposition 11), and standalone cyclic basis theorem with $r$-color mixed coverage in $\mathbb{Z}/m\mathbb{Z}$ (`cyclic_theorem`) — Theorem 2.
- **Integer basis** (`Erdos1192/MainTheorem.lean`):
  - Dyadic scale union, distinct-summand coverage for all $n \ge 2L$, $O_r(x \log x)$ second-moment bound, and $O_r(x^{1/r})$ thinness at integer cutoffs (`main_theorem`) and real cutoffs $x \ge 2, x \ge 1$ (`main_theorem_real`) — Theorem 1.
- **Sharpness, tiling obstruction, and thin bases** (`Erdos1192/Obstruction.lean`):
  - Random-model sharpness at $j = r$, $k \ge 3$ (`first_moment_lower_bound`, via a per-table Fourier-box lower bound) — Remark 12.
  - Projection inequality on $\mathbb{Z}/p^L\mathbb{Z}$ (`projection_inequality`) — Lemma 13.
  - Constant-multiplicity tiling obstruction on $\mathbb{Z}/p^L\mathbb{Z}$ (`tiling_obstruction`, `tiling_obstruction_superset`) — Proposition 14.
  - Raikov–Stöhr thin-basis energy lower bound (`raikov_stohr_energy_lower_bound`) and Cauchy–Schwarz thinness converse (`cauchy_schwarz_thinness`) — Remark 16.
