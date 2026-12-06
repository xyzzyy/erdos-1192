import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.GeomSum
import Erdos1192.Energy
import Erdos1192.DigitTiling
import Erdos1192.CyclicTransfer

/-!
# Main Theorem: Additive Bases of Order `r` with Logarithmic Second Moment

This file formalizes Section 6 and Theorem 1.1 of the paper (`paper/xlogx.tex`):
For every integer `r ≥ 2`, there exists a set `A ⊆ ℕ` of positive integers such that:
1. Every sufficiently large integer `n` is a sum of `r` distinct elements of `A`;
2. `∑_{1 ≤ n ≤ x} f_{r,A}(n)^2 ≤ C_r * x * log x` for all `x ≥ 2`, where `f_{r,A}(n)` counts
   ordered `r`-tuples from `A` summing to `n` (with repetitions permitted);
3. `|A ∩ [1, x]| ≤ C_r * x^(1/r)` for all `x ≥ 1`.
-/

open scoped BigOperators
open Finset

namespace Erdos1192

/-- The ordered representation count `f_{r, A}(n)` (with repetitions permitted) for a set
`A ⊆ ℕ` of positive integers. Since every `a ∈ A` is positive, all summands lie in `[1, n]`. -/
noncomputable def repCountSet (r : ℕ) (A : Set ℕ) (n : ℕ) : ℕ :=
  letI := Classical.decPred (· ∈ A)
  ((Fintype.piFinset (fun _ : Fin r => (Finset.Icc 1 n).filter (· ∈ A))).filter
    (fun f : Fin r → ℕ => (∑ i : Fin r, f i) = n)).card

/-- Geometric sum upper bound: for `q > 1` and `J : ℕ`,
`∑ a ∈ Icc 1 J, q ^ a ≤ (1 / (1 - q⁻¹)) * q ^ J`. -/
lemma sum_Icc_pow_le {q : ℝ} (hq : 1 < q) (J : ℕ) :
    ∑ a ∈ Finset.Icc 1 J, q ^ a ≤ (1 / (1 - q⁻¹)) * q ^ J := by
  have hq_pos : 0 < q := by linarith
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hq1_pos : 0 < q - 1 := by linarith
  have hinv_pos : 0 < 1 - q⁻¹ := by
    rw [sub_pos, inv_lt_one_iff₀]
    exact Or.inr hq
  have hshift : ∑ a ∈ Finset.Icc 1 J, q ^ a = q * ∑ b ∈ Finset.range J, q ^ b := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_Icc] at ha
      rw [Finset.mem_range]; dsimp only; omega
    · intro a₁ ha₁ a₂ ha₂ h
      rw [Finset.mem_Icc] at ha₁ ha₂
      dsimp only at h
      omega
    · intro b hb
      rw [Finset.mem_range] at hb
      exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro a ha
      rw [Finset.mem_Icc] at ha
      rw [← pow_succ', Nat.sub_add_cancel ha.1]
  rw [hshift, geom_sum_eq (ne_of_gt hq) J]
  have h1 : q * ((q ^ J - 1) / (q - 1)) ≤ q * (q ^ J / (q - 1)) := by
    apply mul_le_mul_of_nonneg_left _ hq_pos.le
    exact div_le_div_of_nonneg_right (by linarith) hq1_pos.le
  refine h1.trans_eq ?_
  field_simp [hq_ne, hq1_pos.ne', hinv_pos.ne']

/-- Sum of `1, 2, …, r`: `∑ i : Fin r, (i.val + 1) = r * (r + 1) / 2`. -/
lemma sum_fin_succ (r : ℕ) : ∑ i : Fin r, (i.val + 1) = r * (r + 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih]
    have hmul : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega)]

/-- Dyadic energy aggregation via the `L^{2j}` union inequality on `ℤ` and geometric sum. -/
private lemma dyadic_energy_bound {r j T J : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j)
    (C_scale : ℕ → Finset ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hC : ∀ a ∈ Finset.Icc 1 J,
      (energy j ((C_scale a).image (fun c : ℕ => (c : ℤ))) : ℝ) ≤
        M * ((2 ^ a : ℕ) : ℝ) ^ ((j : ℝ) / (r : ℝ)))
    (S : Finset ℤ)
    (hS : S ⊆ ((Finset.Icc 1 J) ×ˢ (Finset.Icc 1 T)).biUnion
      (fun aℓ => ((C_scale aℓ.1).image (fun c : ℕ => (c : ℤ))).image
        (fun z => z + ((aℓ.2 * 2 ^ aℓ.1 : ℕ) : ℤ)))) :
    (energy j S : ℝ) ≤
      M * ((T : ℝ) / (1 - ((2 : ℝ) ^ ((1 : ℝ) / (2 * (r : ℝ))))⁻¹)) ^ (2 * j) *
        ((2 ^ J : ℕ) : ℝ) ^ ((j : ℝ) / (r : ℝ)) := by
  let q : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (2 * (r : ℝ)))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have h2j_pos : (0 : ℝ) < 2 * (j : ℝ) := by exact_mod_cast (show 0 < 2 * j by omega)
  have hq_gt : 1 < q := Real.one_lt_rpow (by norm_num) (by positivity)
  have h1q_pos : 0 < 1 - q⁻¹ := by
    rw [sub_pos, inv_lt_one_iff₀]; exact Or.inr hq_gt
  have hmono : (energy j S : ℝ) ^ ((1 : ℝ) / (2 * (j : ℝ))) ≤
      (energy j (((Finset.Icc 1 J) ×ˢ (Finset.Icc 1 T)).biUnion
        (fun aℓ => ((C_scale aℓ.1).image (fun c : ℕ => (c : ℤ))).image
          (fun z => z + ((aℓ.2 * 2 ^ aℓ.1 : ℕ) : ℤ)))) : ℝ) ^ ((1 : ℝ) / (2 * (j : ℝ))) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast energy_mono hS) (by positivity)
  have hunion : (energy j S : ℝ) ^ ((1 : ℝ) / (2 * (j : ℝ))) ≤
      ∑ a ∈ Finset.Icc 1 J, ∑ ℓ ∈ Finset.Icc 1 T,
        (energy j (((C_scale a).image (fun c : ℕ => (c : ℤ))).image
          (fun z => z + ((ℓ * 2 ^ a : ℕ) : ℤ))) : ℝ) ^ ((1 : ℝ) / (2 * (j : ℝ))) := by
    refine hmono.trans ((energy_biUnion_rpow_le_int hj _ _).trans ?_)
    rw [Finset.sum_product]
  have hterm : ∀ a ∈ Finset.Icc 1 J,
      (∑ ℓ ∈ Finset.Icc 1 T,
        (energy j (((C_scale a).image (fun c : ℕ => (c : ℤ))).image
          (fun z => z + ((ℓ * 2 ^ a : ℕ) : ℤ))) : ℝ) ^ ((1 : ℝ) / (2 * (j : ℝ)))) ≤
      (T : ℝ) * M ^ ((1 : ℝ) / (2 * (j : ℝ))) * q ^ a := by
    intro a ha
    have hea := hC a ha
    have htrans : ∀ ℓ ∈ Finset.Icc 1 T,
        (energy j (((C_scale a).image (fun c : ℕ => (c : ℤ))).image
          (fun z => z + ((ℓ * 2 ^ a : ℕ) : ℤ))) : ℝ) ^ ((1 : ℝ) / (2 * (j : ℝ))) ≤
        M ^ ((1 : ℝ) / (2 * (j : ℝ))) * q ^ a := by
      intro ℓ _
      rw [energy_translate]
      have hpow := Real.rpow_le_rpow (by positivity) hea (by positivity : (0 : ℝ) ≤ 1 / (2 * (j : ℝ)))
      rw [Real.mul_rpow hM (by positivity)] at hpow
      refine hpow.trans_eq ?_
      congr 1
      change (((2 ^ a : ℕ) : ℝ) ^ ((j : ℝ) / (r : ℝ))) ^ ((1 : ℝ) / (2 * (j : ℝ))) =
        ((2 : ℝ) ^ ((1 : ℝ) / (2 * (r : ℝ)))) ^ a
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) a, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ _) a,
          ← Real.rpow_mul (by norm_num)]
      congr 1
      have hj_ne : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
      field_simp [hj_ne, hr_pos.ne']
      ring
    calc ∑ ℓ ∈ Finset.Icc 1 T,
          (energy j (((C_scale a).image (fun c : ℕ => (c : ℤ))).image
            (fun z => z + ((ℓ * 2 ^ a : ℕ) : ℤ))) : ℝ) ^ ((1 : ℝ) / (2 * (j : ℝ)))
        ≤ ∑ _ℓ ∈ Finset.Icc 1 T, M ^ ((1 : ℝ) / (2 * (j : ℝ))) * q ^ a :=
          Finset.sum_le_sum htrans
      _ = (T : ℝ) * M ^ ((1 : ℝ) / (2 * (j : ℝ))) * q ^ a := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : T + 1 - 1 = T := by omega
          rw [this]; ring
  have hpow_bound :
      (energy j S : ℝ) ^ ((1 : ℝ) / (2 * (j : ℝ))) ≤
      ((T : ℝ) / (1 - q⁻¹)) * M ^ ((1 : ℝ) / (2 * (j : ℝ))) * q ^ J := by
    have hsum_le := hunion.trans (Finset.sum_le_sum hterm)
    rw [← Finset.mul_sum] at hsum_le
    have hgeom := sum_Icc_pow_le hq_gt J
    calc (energy j S : ℝ) ^ ((1 : ℝ) / (2 * (j : ℝ)))
        ≤ (T : ℝ) * M ^ ((1 : ℝ) / (2 * (j : ℝ))) * (∑ a ∈ Finset.Icc 1 J, q ^ a) := hsum_le
      _ ≤ (T : ℝ) * M ^ ((1 : ℝ) / (2 * (j : ℝ))) * ((1 / (1 - q⁻¹)) * q ^ J) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = ((T : ℝ) / (1 - q⁻¹)) * M ^ ((1 : ℝ) / (2 * (j : ℝ))) * q ^ J := by ring
  -- Raise both sides to the (2 * j)-th power.
  have hLHS_nn : 0 ≤ (energy j S : ℝ) ^ ((1 : ℝ) / (2 * (j : ℝ))) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hT_nn : 0 ≤ (T : ℝ) / (1 - q⁻¹) := div_nonneg (Nat.cast_nonneg _) h1q_pos.le
  have hMpow_nn : 0 ≤ M ^ ((1 : ℝ) / (2 * (j : ℝ))) := Real.rpow_nonneg hM _
  have hqJ_nn : 0 ≤ q ^ J := pow_nonneg (by linarith) J
  have hrhs_pow := Real.rpow_le_rpow hLHS_nn hpow_bound h2j_pos.le
  rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel h2j_pos.ne', Real.rpow_one] at hrhs_pow
  rw [Real.mul_rpow (mul_nonneg hT_nn hMpow_nn) hqJ_nn,
      Real.mul_rpow hT_nn hMpow_nn,
      ← Real.rpow_mul hM, one_div_mul_cancel h2j_pos.ne', Real.rpow_one] at hrhs_pow
  have hTpow : ((T : ℝ) / (1 - q⁻¹)) ^ (2 * (j : ℝ)) = ((T : ℝ) / (1 - q⁻¹)) ^ (2 * j) := by
    rw [show 2 * (j : ℝ) = ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hqJpow : (q ^ J) ^ (2 * (j : ℝ)) = ((2 ^ J : ℕ) : ℝ) ^ ((j : ℝ) / (r : ℝ)) := by
    have hq_def : q = (2 : ℝ) ^ ((1 : ℝ) / (2 * (r : ℝ))) := rfl
    rw [hq_def, ← Real.rpow_natCast ((2 : ℝ) ^ _) J,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Nat.cast_pow, Nat.cast_ofNat,
        ← Real.rpow_natCast (2 : ℝ) J,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    field_simp [hr_pos.ne']
    ring
  rw [hTpow, hqJpow] at hrhs_pow
  refine hrhs_pow.trans_eq ?_
  ring

/-- **Theorem 1.1 (Erdős Problem #1192, logarithmic second moment).**
For every integer `r ≥ 2`, there exists a set `A ⊆ ℕ` of positive integers and constants
`N₀ : ℕ` and `C > 0` such that:
1. Every `a ∈ A` is positive;
2. Every `n ≥ N₀` is a sum of `r` distinct elements of `A`;
3. For every `x ≥ 2`, `∑_{n=1}^x f_{r,A}(n)^2 ≤ C * x * log x`;
4. For every `x ≥ 1`, `|A ∩ [1, x]| ≤ C * x^(1/r)`. -/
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
        (((Finset.Icc 1 x).filter (· ∈ A)).card : ℝ) ≤ C * (x : ℝ) ^ ((1 : ℝ) / (r : ℝ))) := by
  classical
  -- Step 1: Pick a prime p > r.
  obtain ⟨p, hpr_ge, hp⟩ := Nat.exists_infinite_primes (r + 1)
  have hpr : r < p := by omega
  -- Step 2: For each dyadic scale a ≥ 1 (m = 2^a ≥ 2), pick a cyclic basis C_scale a ⊆ [0, 2^a - 1].
  have hcyc : ∀ a : ℕ, 1 ≤ a →
      ∃ C : Finset ℕ,
        (∀ c ∈ C, c < 2 ^ a) ∧
        (∀ b : ℕ, b < 2 ^ a → ∃ c : Fin r → ℕ, (∀ i, c i ∈ C) ∧
          ∃ q : ℕ, q < r ∧ (∑ i : Fin r, c i) = b + q * 2 ^ a) ∧
        (∀ j : ℕ, 1 ≤ j → j < r →
          (energy j (C.image (fun c : ℕ => (c : ℤ))) : ℝ) ≤
            VConst p r j * ((2 ^ a : ℕ) : ℝ) ^ ((j : ℝ) / (r : ℝ))) ∧
        ((energy r (C.image (fun c : ℕ => (c : ℤ))) : ℝ) ≤
          VConst p r r * ((2 ^ a : ℕ) : ℝ) * Real.log ((2 ^ a : ℕ) : ℝ)) := by
    intro a ha
    have hm : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    exact exists_cyclic_basis_reps hp hpr hr hm
  let C_scale : ℕ → Finset ℕ := fun a =>
    if ha : 1 ≤ a then (hcyc a ha).choose else ∅
  have hC_lt : ∀ a, 1 ≤ a → ∀ c ∈ C_scale a, c < 2 ^ a := fun a ha => by
    simp only [C_scale, ha, dite_true]; exact (hcyc a ha).choose_spec.1
  have hC_cov : ∀ a, 1 ≤ a → ∀ b < 2 ^ a, ∃ c : Fin r → ℕ, (∀ i, c i ∈ C_scale a) ∧
      ∃ q : ℕ, q < r ∧ (∑ i : Fin r, c i) = b + q * 2 ^ a := fun a ha => by
    simp only [C_scale, ha, dite_true]; exact (hcyc a ha).choose_spec.2.1
  have hC_ej : ∀ a, 1 ≤ a → ∀ j, 1 ≤ j → j < r →
      (energy j ((C_scale a).image (fun c : ℕ => (c : ℤ))) : ℝ) ≤
        VConst p r j * ((2 ^ a : ℕ) : ℝ) ^ ((j : ℝ) / (r : ℝ)) := fun a ha => by
    simp only [C_scale, ha, dite_true]; exact (hcyc a ha).choose_spec.2.2.1
  have hC_er : ∀ a, 1 ≤ a →
      (energy r ((C_scale a).image (fun c : ℕ => (c : ℤ))) : ℝ) ≤
        VConst p r r * ((2 ^ a : ℕ) : ℝ) * Real.log ((2 ^ a : ℕ) : ℝ) := fun a ha => by
    simp only [C_scale, ha, dite_true]; exact (hcyc a ha).choose_spec.2.2.2
  -- Step 3: Define S₀, L, T and the dyadic union A.
  let S₀ : ℕ := r * (r + 1) / 2
  let L : ℕ := S₀ + r - 1
  let T : ℕ := r + 2 * L - 1 - S₀
  have hS₀_ge : r ≤ S₀ := by
    have : 2 * r ≤ r * (r + 1) := by nlinarith
    omega
  have hL_pos : 1 ≤ L := by omega
  have hT_ge : r ≤ T := by omega
  let A_scale : ℕ → Finset ℕ := fun a =>
    (Finset.Icc 1 T).biUnion (fun ℓ => (C_scale a).image (fun c => c + ℓ * 2 ^ a))
  let A : Set ℕ := {n : ℕ | ∃ a : ℕ, 1 ≤ a ∧ n ∈ A_scale a}
  have hA_scale_ge : ∀ a, ∀ n ∈ A_scale a, 2 ^ a ≤ n := by
    intro a n hn
    rcases Finset.mem_biUnion.mp hn with ⟨ℓ, hℓ, hn'⟩
    rcases Finset.mem_image.mp hn' with ⟨c, _, rfl⟩
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    calc 2 ^ a = 1 * 2 ^ a := (one_mul _).symm
      _ ≤ ℓ * 2 ^ a := Nat.mul_le_mul_right _ hℓ1
      _ ≤ c + ℓ * 2 ^ a := Nat.le_add_left _ _
  -- Step 4: Choose the constant C.
  let q : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (2 * (r : ℝ)))
  let C_er : ℝ := VConst p r r * ((T : ℝ) / (1 - q⁻¹)) ^ (2 * r)
  let C_e1 : ℝ := VConst p r 1 * ((T : ℝ) / (1 - q⁻¹)) ^ 2
  let C : ℝ := max 1 (max C_er C_e1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_ge_1 : 1 ≤ C := le_max_left _ _
  have hC_ge_er : C_er ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_ge_e1 : C_e1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A, 2 * L, C, hC_pos, ?_, ?_, ?_, ?_⟩
  · -- (1) Positivity: every element of A is positive.
    intro n hn
    rcases hn with ⟨a, _, hn'⟩
    have h1 := hA_scale_ge a n hn'
    have h2 : 0 < 2 ^ a := pow_pos (by omega) a
    omega
  · -- (2) Asymptotic basis of order r with distinct summands for all n ≥ 2 * L.
    intro n hn
    let a := Nat.log 2 (n / L)
    have hdiv_ge2 : 2 ≤ n / L := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      linarith
    have ha1 : 1 ≤ a := by
      have h1 : 2 ^ 1 ≤ n / L := by simpa using hdiv_ge2
      exact Nat.le_log_of_pow_le (by omega) h1
    have hpow_le : 2 ^ a ≤ n / L := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : n / L < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by omega) (n / L)
    let m := 2 ^ a
    have hm_pos : 0 < m := pow_pos (by omega) a
    have hn_lo : L * m ≤ n := by
      calc L * m = m * L := mul_comm L m
        _ ≤ (n / L) * L := Nat.mul_le_mul_right L hpow_le
        _ ≤ n := Nat.div_mul_le_self n L
    have hn_hi : n < 2 * L * m := by
      have h1 : n / L + 1 ≤ 2 * m := by
        have : 2 ^ (a + 1) = 2 * m := by rw [pow_succ]; ring
        omega
      have h2 : n < (n / L + 1) * L := by
        have := Nat.lt_mul_div_succ n (show 0 < L by omega)
        linarith [mul_comm L (n / L + 1)]
      calc n < (n / L + 1) * L := h2
        _ ≤ (2 * m) * L := Nat.mul_le_mul_right L h1
        _ = 2 * L * m := by ring
    let t := n / m
    let b := n % m
    have ht_lo : L ≤ t := (Nat.le_div_iff_mul_le hm_pos).mpr hn_lo
    have ht_hi : t ≤ 2 * L - 1 := by
      have : t < 2 * L := (Nat.div_lt_iff_lt_mul hm_pos).mpr hn_hi
      omega
    have hb_lt : b < m := Nat.mod_lt n hm_pos
    obtain ⟨c, hc_mem, q_carry, hq_lt, hq_eq⟩ := hC_cov a ha1 b hb_lt
    -- Define the r distinct shifts ℓ : Fin r → ℕ in [1, T].
    let ℓ : Fin r → ℕ := fun i =>
      if i.val < r - 1 then i.val + 1
      else r + (t - q_carry - S₀)
    have hℓ_mem : ∀ i : Fin r, ℓ i ∈ Finset.Icc 1 T := by
      intro i
      rw [Finset.mem_Icc]
      simp only [ℓ]
      split_ifs with hi
      · constructor <;> omega
      · constructor <;> omega
    have hℓ_inj : Function.Injective ℓ := by
      intro i j hij
      simp only [ℓ] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by omega)
      · omega
      · omega
      · exact Fin.ext (by omega)
    have hℓ_sum : ∑ i : Fin r, ℓ i = t - q_carry := by
      let lastIdx : Fin r := ⟨r - 1, by omega⟩
      have hlast_mem : lastIdx ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
      rw [← Finset.sum_erase_add _ _ hlast_mem]
      have hlast_val : ℓ lastIdx = r + (t - q_carry - S₀) := by
        simp [ℓ, lastIdx]
      have h1 : ∑ i ∈ Finset.univ.erase lastIdx, ℓ i =
          ∑ i ∈ Finset.univ.erase lastIdx, (i.val + 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ lastIdx := Finset.ne_of_mem_erase hi
        have hlt : i.val < r - 1 := by
          have : i.val ≠ r - 1 := fun h => hne (Fin.ext h)
          omega
        simp [ℓ, hlt]
      have htot := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin r)))
        (f := fun i : Fin r => i.val + 1) hlast_mem
      dsimp only at htot
      have hlast_r : lastIdx.val + 1 = r := by
        change (r - 1) + 1 = r; omega
      rw [hlast_r, sum_fin_succ] at htot
      rw [h1, hlast_val]
      change (∑ i ∈ Finset.univ.erase lastIdx, (i.val + 1)) + (r + (t - q_carry - S₀)) = t - q_carry
      change (∑ i ∈ Finset.univ.erase lastIdx, (i.val + 1)) + r = S₀ at htot
      omega
    let f : Fin r → ℕ := fun i => c i + ℓ i * m
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i
      refine ⟨a, ha1, ?_⟩
      exact Finset.mem_biUnion.mpr ⟨ℓ i, hℓ_mem i, Finset.mem_image_of_mem _ (hc_mem i)⟩
    · intro i j hij
      have hci : c i < m := hC_lt a ha1 (c i) (hc_mem i)
      have hcj : c j < m := hC_lt a ha1 (c j) (hc_mem j)
      have hdiv_i : f i / m = ℓ i := by
        simp only [f]
        rw [Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hci, zero_add]
      have hdiv_j : f j / m = ℓ j := by
        simp only [f]
        rw [Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hcj, zero_add]
      exact hℓ_inj (by rw [← hdiv_i, ← hdiv_j, hij])
    · simp only [f, Finset.sum_add_distrib, ← Finset.sum_mul, hq_eq, hℓ_sum]
      have hq_le_t : q_carry ≤ t := by omega
      calc b + q_carry * m + (t - q_carry) * m
          = b + (q_carry + (t - q_carry)) * m := by ring
        _ = b + t * m := by rw [Nat.add_sub_of_le hq_le_t]
        _ = n := by rw [mul_comm t m]; exact Nat.mod_add_div n m
  · -- (3) Logarithmic second moment: ∑_{1 ≤ n ≤ x} f_r(n)^2 ≤ C * x * log x for x ≥ 2.
    intro x hx
    let Ax : Finset ℕ := (Finset.Icc 1 x).filter (· ∈ A)
    let AxZ : Finset ℤ := Ax.image (fun a : ℕ => (a : ℤ))
    have hsum_le_energy :
        (∑ n ∈ Finset.Icc 1 x, (repCountSet r A n) ^ 2) ≤ energy r AxZ := by
      have hrep_le : ∀ n ∈ Finset.Icc 1 x, repCountSet r A n ≤ repCount r AxZ (n : ℤ) := by
        intro n hn
        have hnx : n ≤ x := (Finset.mem_Icc.mp hn).2
        unfold repCountSet repCount
        refine Finset.card_le_card_of_injOn (fun f : Fin r → ℕ => fun i => (f i : ℤ)) ?_ ?_
        · intro f hf
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hf ⊢
          refine ⟨fun i => ?_, ?_⟩
          · refine Finset.mem_image.mpr ⟨f i, ?_, rfl⟩
            simp only [Ax, Finset.mem_filter, Finset.mem_Icc]
            have hfi := hf.1 i
            exact ⟨⟨hfi.1.1, hfi.1.2.trans hnx⟩, hfi.2⟩
          · exact_mod_cast hf.2
        · intro f₁ _ f₂ _ hEq
          funext i
          have h := congr_fun hEq i
          dsimp only at h
          exact_mod_cast h
      calc ∑ n ∈ Finset.Icc 1 x, (repCountSet r A n) ^ 2
          ≤ ∑ n ∈ Finset.Icc 1 x, (repCount r AxZ (n : ℤ)) ^ 2 :=
            Finset.sum_le_sum (fun n hn => Nat.pow_le_pow_left (hrep_le n hn) 2)
        _ = ∑ t ∈ (Finset.Icc 1 x).image (fun n : ℕ => (n : ℤ)), (repCount r AxZ t) ^ 2 := by
            rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
        _ ≤ energy r AxZ := by
            unfold energy
            calc ∑ t ∈ (Finset.Icc 1 x).image (fun n : ℕ => (n : ℤ)), (repCount r AxZ t) ^ 2
                = ∑ t ∈ ((Finset.Icc 1 x).image (fun n : ℕ => (n : ℤ))).filter
                    (fun t => repCount r AxZ t ≠ 0), (repCount r AxZ t) ^ 2 := by
                  rw [Finset.sum_filter]
                  apply Finset.sum_congr rfl
                  intro t _
                  split_ifs with h
                  · rfl
                  · push_neg at h; simp [h]
              _ ≤ ∑ t ∈ (Fintype.piFinset (fun _ : Fin r => AxZ)).image (fun f => ∑ i, f i),
                    (repCount r AxZ t) ^ 2 := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro t ht
                    have hne : repCount r AxZ t ≠ 0 := (Finset.mem_filter.mp ht).2
                    obtain ⟨f, hf⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
                    simp only [Finset.mem_filter] at hf
                    exact Finset.mem_image.mpr ⟨f, hf.1, hf.2⟩
                  · intro _ _ _; exact Nat.zero_le _
    let J := Nat.log 2 x
    have hAxZ_sub : AxZ ⊆ ((Finset.Icc 1 J) ×ˢ (Finset.Icc 1 T)).biUnion
        (fun aℓ => ((C_scale aℓ.1).image (fun c : ℕ => (c : ℤ))).image
          (fun z => z + ((aℓ.2 * 2 ^ aℓ.1 : ℕ) : ℤ))) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
      simp only [Ax, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn.2 with ⟨a, ha1, hn_scale⟩
      have h2a_le : 2 ^ a ≤ x := (hA_scale_ge a n hn_scale).trans hn.1.2
      have ha_le_J : a ≤ J := Nat.le_log_of_pow_le (by omega) h2a_le
      rcases Finset.mem_biUnion.mp hn_scale with ⟨ℓ, hℓ, hn_img⟩
      rcases Finset.mem_image.mp hn_img with ⟨c, hc, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨(a, ℓ), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha_le_J⟩, hℓ⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨(c : ℤ), Finset.mem_image_of_mem _ hc, ?_⟩
      push_cast; ring
    have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have hV_pos : 0 < VConst p r r := VConst_pos hp hpr hr (by omega) le_rfl
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hdyad := dyadic_energy_bound hr (by omega : 1 ≤ r) C_scale
      (VConst p r r * Real.log (x : ℝ)) (by positivity)
      (fun a ha => by
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have haJ : a ≤ J := (Finset.mem_Icc.mp ha).2
        have h2a_le : ((2 ^ a : ℕ) : ℝ) ≤ (x : ℝ) := by
          exact_mod_cast (Nat.pow_le_pow_right (by omega) haJ).trans
            (Nat.pow_log_le_self 2 (by omega))
        have hlog_le : Real.log ((2 ^ a : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
          Real.log_le_log (by positivity) h2a_le
        rw [div_self hr_ne, Real.rpow_one]
        have h1 := hC_er a ha1
        have h2 : VConst p r r * ((2 ^ a : ℕ) : ℝ) * Real.log ((2 ^ a : ℕ) : ℝ) ≤
            VConst p r r * ((2 ^ a : ℕ) : ℝ) * Real.log (x : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
        linarith)
      AxZ hAxZ_sub
    rw [div_self hr_ne, Real.rpow_one] at hdyad
    have h2J_le : ((2 ^ J : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hsum_r : (∑ n ∈ Finset.Icc 1 x, ((repCountSet r A n : ℝ) ^ 2)) ≤ (energy r AxZ : ℝ) := by
      exact_mod_cast hsum_le_energy
    have hCer_nn : 0 ≤ C_er := mul_nonneg hV_pos.le (Even.pow_nonneg ⟨r, by ring⟩ _)
    calc (∑ n ∈ Finset.Icc 1 x, ((repCountSet r A n : ℝ) ^ 2))
        ≤ (energy r AxZ : ℝ) := hsum_r
      _ ≤ VConst p r r * Real.log (x : ℝ) * ((T : ℝ) / (1 - q⁻¹)) ^ (2 * r) * ((2 ^ J : ℕ) : ℝ) := hdyad
      _ = C_er * Real.log (x : ℝ) * ((2 ^ J : ℕ) : ℝ) := by unfold C_er q; ring
      _ ≤ C_er * Real.log (x : ℝ) * (x : ℝ) := mul_le_mul_of_nonneg_left h2J_le (by positivity)
      _ ≤ C * (x : ℝ) * Real.log (x : ℝ) := by
          have hxlog_nn : 0 ≤ (x : ℝ) * Real.log (x : ℝ) := by positivity
          calc C_er * Real.log (x : ℝ) * (x : ℝ)
              = C_er * ((x : ℝ) * Real.log (x : ℝ)) := by ring
            _ ≤ C * ((x : ℝ) * Real.log (x : ℝ)) := mul_le_mul_of_nonneg_right hC_ge_er hxlog_nn
            _ = C * (x : ℝ) * Real.log (x : ℝ) := by ring
  · -- (4) Thinness: |A ∩ [1, x]| ≤ C * x^(1/r) for all x ≥ 1.
    intro x hx
    by_cases hx1 : x = 1
    · subst hx1
      have hcard : ((Finset.Icc 1 1).filter (· ∈ A)).card ≤ 1 :=
        (Finset.card_filter_le _ _).trans (by simp)
      have hcard_r : (((Finset.Icc 1 1).filter (· ∈ A)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
      simpa using hcard_r.trans hC_ge_1
    · have hx2 : 2 ≤ x := by omega
      let Ax : Finset ℕ := (Finset.Icc 1 x).filter (· ∈ A)
      let AxZ : Finset ℤ := Ax.image (fun a : ℕ => (a : ℤ))
      have hcard_eq_energy : Ax.card = energy 1 AxZ := by
        rw [energy_one]
        exact (Finset.card_image_of_injective Ax (fun _ _ h => by exact_mod_cast h)).symm
      let J := Nat.log 2 x
      have hAxZ_sub : AxZ ⊆ ((Finset.Icc 1 J) ×ˢ (Finset.Icc 1 T)).biUnion
          (fun aℓ => ((C_scale aℓ.1).image (fun c : ℕ => (c : ℤ))).image
            (fun z => z + ((aℓ.2 * 2 ^ aℓ.1 : ℕ) : ℤ))) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
        simp only [Ax, Finset.mem_filter, Finset.mem_Icc] at hn
        rcases hn.2 with ⟨a, ha1, hn_scale⟩
        have h2a_le : 2 ^ a ≤ x := (hA_scale_ge a n hn_scale).trans hn.1.2
        have ha_le_J : a ≤ J := Nat.le_log_of_pow_le (by omega) h2a_le
        rcases Finset.mem_biUnion.mp hn_scale with ⟨ℓ, hℓ, hn_img⟩
        rcases Finset.mem_image.mp hn_img with ⟨c, hc, rfl⟩
        refine Finset.mem_biUnion.mpr ⟨(a, ℓ), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha_le_J⟩, hℓ⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨(c : ℤ), Finset.mem_image_of_mem _ hc, ?_⟩
        push_cast; ring
      have hV1_pos : 0 < VConst p r 1 := VConst_pos hp hpr hr le_rfl (by omega)
      have hdyad := dyadic_energy_bound hr le_rfl C_scale (VConst p r 1) hV1_pos.le
        (fun a ha => by
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          simpa using hC_ej a ha1 1 le_rfl (by omega))
        AxZ hAxZ_sub
      have h2J_le : ((2 ^ J : ℕ) : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ (x : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
          (by positivity)
      have hcard_r : (Ax.card : ℝ) = (energy 1 AxZ : ℝ) := by exact_mod_cast hcard_eq_energy
      have hCe1_nn : 0 ≤ C_e1 := mul_nonneg hV1_pos.le (sq_nonneg _)
      calc (Ax.card : ℝ)
          = (energy 1 AxZ : ℝ) := hcard_r
        _ ≤ C_e1 * ((2 ^ J : ℕ) : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
            simpa [C_e1, q] using hdyad
        _ ≤ C_e1 * (x : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
            mul_le_mul_of_nonneg_left h2J_le hCe1_nn
        _ ≤ C * (x : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
            mul_le_mul_of_nonneg_right hC_ge_e1 (by positivity)

/-- **Theorem 1 (Real-cutoff formulation).**
The same basis `A ⊆ ℕ_{>0}` satisfies the second-moment bound for all real `x ≥ 2` and the
density bound for all real `x ≥ 1`. -/
theorem main_theorem_real {r : ℕ} (hr : 2 ≤ r) :
    ∃ (A : Set ℕ) (C : ℝ) (N₀ : ℕ),
      0 < C ∧
      (∀ a ∈ A, 0 < a) ∧
      (∀ n ≥ N₀, ∃ f : Fin r → ℕ, (∀ i, f i ∈ A) ∧ Function.Injective f ∧ (∑ i, f i) = n) ∧
      (∀ x : ℝ, 2 ≤ x →
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountSet r A n : ℝ) ^ 2) ≤ C * x * Real.log x) ∧
      (∀ x : ℝ, 1 ≤ x →
        letI := Classical.decPred (· ∈ A)
        (((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ) ≤ C * x ^ ((1 : ℝ) / (r : ℝ))) := by
  classical
  obtain ⟨A, N₀, C, hC, hpos, hcov, hmom, hdens⟩ := main_theorem r hr
  refine ⟨A, C, N₀, hC, hpos, hcov, ?_, ?_⟩
  · intro x hx
    have hfl_ge : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)
    have hlog_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log hfl_pos hfl_le
    have hlog_nn : 0 ≤ Real.log (⌊x⌋₊ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ ⌊x⌋₊ by omega))
    calc (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountSet r A n : ℝ) ^ 2)
        ≤ C * (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) := hmom ⌊x⌋₊ hfl_ge
      _ ≤ C * x * Real.log x := by
          have h1 : C * (⌊x⌋₊ : ℝ) ≤ C * x := mul_le_mul_of_nonneg_left hfl_le hC.le
          exact mul_le_mul h1 hlog_le hlog_nn (by positivity)
  · intro x hx
    have hfl_ge : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hrpow_le : (⌊x⌋₊ : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ x ^ ((1 : ℝ) / (r : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hfl_le (by positivity)
    exact (hdens ⌊x⌋₊ hfl_ge).trans (mul_le_mul_of_nonneg_left hrpow_le hC.le)

end Erdos1192
