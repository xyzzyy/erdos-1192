# Erdős Problem #1192 ($O_r(x \log \log x)$ Additive Basis) in Lean 4 + Mathlib

This project formally verifies Theorems 1–2, every numbered lemma, proposition, and corollary (including general multiplicity $M \le (2r+2)Q/p$ in Proposition 8, `IteratedVandermondeLift` provenance in Corollary 9 from a size-$Q_0$ base set, the general mod-$m$ reduction bound Lemma 12, the leading $1 +$ in Theorem 14(i), the direct $\Omega_{r,q_0}(\log \log N)$ sharpness bridge Theorem 14(iii), and the strict digit-graph bound Proposition 15), and the core inequalities and derived bounds of Remark 19 (`raikov_stohr_energy_lower_bound` for the set including $0$, `raikov_stohr_exponent_pos`, `cauchy_schwarz_thinness`, and `thinness_from_loglog_moment`) of

> Andrew MacKenzie, *Additive bases of order $r$ whose representation function has second moment $O(x \log \log x)$*, Zenodo preprint (2026), [doi:10.5281/zenodo.24896112](https://doi.org/10.5281/zenodo.24896112) (concept DOI for all versions).

The library contains 8,912 lines across 11 modules (8,923 lines including `Erdos1192.lean`) and retains the v1.0 fixed-radix $O_r(x \log x)$ formalization alongside the v2.0 multi-scale $O_r(x \log \log x)$ proof. The positive-summand $\gg_r X^{1+c_r}$ sentence in Remark 19, the exact-order-$r$ definition itself, informal discussion in Remark 18, and the numerical/literature commentary in Section 6.4 are not separate formalized theorems.

## Build

Uses Lean `v4.14.0` and Mathlib revision `4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84`. From this directory, fetch the compiled Mathlib cache and build the library:

```sh
lake exe cache get
lake build
```

To print the axiom dependencies of the main theorems:

```sh
lake env lean --stdin <<'EOF'
import Erdos1192
#print axioms Erdos1192.main_theorem_loglog_real
#print axioms Erdos1192.cyclic_theorem_loglog
#print axioms Erdos1192.vandermonde_lift_loglog_lower_bound
#print axioms Erdos1192.digitGraph_strict_energy_lower_bound
EOF
```

Expected output:

```text
'Erdos1192.main_theorem_loglog_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1192.cyclic_theorem_loglog' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1192.vandermonde_lift_loglog_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1192.digitGraph_strict_energy_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There are no `sorry`, no `admit`, no custom axioms, and no `native_decide`.

## Final theorems

In namespace `Erdos1192` (`Erdos1192/LogLogTheorem.lean`):

```lean
theorem main_theorem_loglog_real {r : ℕ} (hr : 2 ≤ r) :
    ∃ (A : Set ℕ) (C : ℝ) (N₀ : ℕ),
      0 < C ∧
      (∀ a ∈ A, 0 < a) ∧
      (∀ n ≥ N₀, ∃ f : Fin r → ℕ, (∀ i, f i ∈ A) ∧ Function.Injective f ∧ (∑ i : Fin r, f i) = n) ∧
      (∀ x : ℝ, 2 ≤ x →
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountSet r A n : ℝ) ^ 2) ≤ C * x * logLog10 x) ∧
      (∀ x : ℝ, 1 ≤ x →
        letI := Classical.decPred (· ∈ A)
        (((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ) ≤ C * x ^ ((1 : ℝ) / (r : ℝ)))

theorem cyclic_theorem_loglog {r : ℕ} (hr : 2 ≤ r) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ m : ℕ, 2 ≤ m →
        ∃ (B_col : Fin r → Finset (ZMod m)) (B : Finset (ZMod m)),
          B = Finset.univ.biUnion B_col ∧
          (∀ t : ZMod m, ∃ b : Fin r → ZMod m, (∀ i, b i ∈ B_col i) ∧ (∑ i : Fin r, b i) = t) ∧
          (B.card : ℝ) ≤ C' * (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ∧
          (∀ j : ℕ, 1 ≤ j → j < r →
            (energy j B : ℝ) ≤ C' * (m : ℝ) ^ ((j : ℝ) / (r : ℝ))) ∧
          (energy r B : ℝ) ≤ C' * (m : ℝ) * logLog10 (m : ℝ)
```

## Proof coverage

All declarations are in namespace `Erdos1192`.

- **Energy inequalities** (`Erdos1192/Energy.lean`):
  - `repCount`, `energy`, `energy_mono`, `energy_one`, `energy_translate`, `energy_map_addEquiv`.
  - Shift bound (`sum_repCount_mul_shift_le`, `card_pairs_shift_le`) — Lemma 3.
  - $L^{2j}$ union inequality on $\mathbb{Z}/m\mathbb{Z}$ and $\mathbb{Z}$ (`energy_biUnion_rpow_le_zmod`, `energy_biUnion_rpow_le_int`) — Lemma 4.
- **Doubly-exponential prime chain** (`Erdos1192/PrimeChain.lean`):
  - `logLog10`, `logLog10_pos`, `logLog10_mono`, and Bertrand-based prime chain (`exists_prime_chain`) — Lemma 10.
- **Variable-direction Vandermonde lifts** (`Erdos1192/VandermondeLift.lean`):
  - Coordinate axes (`axis_exact_tiling`, `energy_axisSet`) — Lemma 6.
  - Exact Vandermonde lift tiling (`vandermonde_independent`, `lift_card`, `lift_exact_tiling`) — Lemma 7.
  - One-step energy recurrence and monotonicity (`energy_top_monotone`, `lift_first_moment`, `lift_first_moment_general`) — Proposition 8.
  - Simultaneous potential selection and multi-scale induction (`exists_good_lift_step`, `exists_multiscale_tiling`, `exists_multiscale_tiling_iterated_sharp`) — Corollary 9.
- **Cyclic and integer transfer** (`Erdos1192/CyclicTransfer.lean`, `Erdos1192/GeneralModTransfer.lean`):
  - Base-$N$ encoding (`encode`, `decode`, `encode_injective`, `energy_encode_le`) — Lemma 11.
  - General reduction modulo $m$ with factor $2\lfloor j(M-1)/m\rfloor + 1$ (`energy_mod_le_general`) — Lemma 12.
  - Abstract carry-corrected cyclic transfer (`cyclic_transfer_from_tiling`) and dyadic integer transfer (`integer_basis_from_cyclic_family`).
  - Section 1 corollaries (`repCountDistinctSet_le`, `repCountUnorderedSet_le`, `basis_second_moment_lower_bound`, `all_nat_basis_variant`, `thin_basis_suborder_card`).
- **Main $O_r(x \log \log x)$ theorems** (`Erdos1192/LogLogTheorem.lean`):
  - Cyclic basis theorem (`cyclic_theorem_loglog`, `exists_cyclic_basis_reps_loglog`) — Proposition 13 and Theorem 2.
  - Integer basis theorems (`main_theorem_loglog_real`, `main_theorem_loglog`, `main_theorem_loglog_all_nat`, `main_theorem_loglog_variants`, `thin_basis_suborder_little_o`, `thinness_from_loglog_moment`) — Theorem 1 and Section 1 / Remark 19 corollaries.
- **Multi-scale sharpness and strict digit-graph bounds** (`Erdos1192/TreeSharpness.lean`, `Erdos1192/SharpnessBridge.lean`):
  - All-$r$ Fourier shell projection lower bound (`tree_shell_energy_lower_bound`, `tree_shell_step_bound_one_add`, `tree_shell_step_bound`) and internal fibre-line bound (`line_step_energy_lower_bound`) — Theorem 14(i)–(ii).
  - Direct $\Omega_r(\log \log N)$ sharpness on iterated Vandermonde lifts (`vandermonde_lift_loglog_lower_bound`, `exists_multiscale_tiling_iterated_sharp`) — Theorem 14(iii).
  - Direct strict digit-graph lower bound (`strict_graph_energy_lower_bound`, `digitGraph_strict_energy_lower_bound`, `digitGraphRot_strict_energy_lower_bound`) — Proposition 15.
- **Cyclic prime-power obstruction, thin bases, and v1.0 modules** (`Erdos1192/DigitTiling.lean`, `Erdos1192/MainTheorem.lean`, `Erdos1192/Obstruction.lean`):
  - Projection inequality (`projection_inequality`) — Lemma 16.
  - Constant-multiplicity tiling obstruction (`tiling_obstruction`, `tiling_obstruction_superset`) — Proposition 17.
  - Raikov–Stöhr energy lower bound and exponent positivity (`raikov_stohr_energy_lower_bound`, `raikov_stohr_exponent_pos`) and Cauchy–Schwarz thinness converse (`cauchy_schwarz_thinness`) — Remark 19.
  - Fixed-radix $O_r(x \log x)$ proof retained intact (`exact_tiling`, `first_moment_bound`, `main_theorem_real`, `cyclic_theorem`).
