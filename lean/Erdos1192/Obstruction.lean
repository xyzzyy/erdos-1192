import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic
import Erdos1192.Energy
import Erdos1192.DigitTiling

/-!
# Section 7: Sharpness of the Random Model, Tiling Obstruction, and Thin Bases

This file formalizes the core inequalities of Section 7 of the paper:
- **Remark 12** (`first_moment_lower_bound`): sharpness of the first-moment bound for the
  random digit model at `j = r`, `k ≥ 3`.
- **Lemma 13** (`projection_inequality`): projection lower bound for `E_r(A) / p^L` in terms
  of the collision supports `P_j(A)` on `ℤ / p^L ℤ`.
- **Proposition 14** (`tiling_obstruction`, `tiling_obstruction_superset`): every constant-multiplicity
  `r`-fold tiling `1_{A_1} * ⋯ * 1_{A_r} ≡ λ` of `ℤ / p^L ℤ` forces average energy
  `≥ (1 - p^{-(r-1)/r})^r * λ * (L + 1) * p^L`.
- **Remark 16** (`raikov_stohr_energy_lower_bound`, `cauchy_schwarz_thinness`): the
  `binom(2r, r)^k` energy lower bound for a Raikov–Stöhr colour and the Cauchy–Schwarz
  converse `|A(x)|^{2r} ≤ r * x * ∑_{n ≤ rx} f_r(n)^2`.
-/

open scoped BigOperators
open Finset

namespace Erdos1192

/-! ### Part 1: Projection inequality (Lemma 13) and tiling obstruction (Proposition 14) -/

section TilingObstruction

/-- Fiber collision sum `∑_{y ∈ ZMod (p^j)} |A ∩ π_j⁻¹(y)|²` for `A ⊆ ZMod (p^L)`. -/
def collSum (p L j : ℕ) [NeZero p] (A : Finset (ZMod (p ^ L))) : ℕ :=
  ∑ y : ZMod (p ^ j), (A.filter (fun a => (a.val : ZMod (p ^ j)) = y)).card ^ 2

/-- Collision support `P_j(A) = |A|² / collSum(p, L, j, A)`. -/
noncomputable def collSupport (p L j : ℕ) [NeZero p] (A : Finset (ZMod (p ^ L))) : ℝ :=
  (A.card : ℝ) ^ 2 / (collSum p L j A : ℝ)

lemma collSum_pos {p L j : ℕ} [NeZero p] (hp : 0 < p) {A : Finset (ZMod (p ^ L))} (hA : A.Nonempty) :
    0 < collSum p L j A := by
  haveI : NeZero (p ^ j) := ⟨(pow_pos hp j).ne'⟩
  obtain ⟨a₀, ha₀⟩ := hA
  let y₀ : ZMod (p ^ j) := (a₀.val : ZMod (p ^ j))
  have hmem : a₀ ∈ A.filter (fun a => (a.val : ZMod (p ^ j)) = y₀) :=
    Finset.mem_filter.mpr ⟨ha₀, rfl⟩
  have hcard : 1 ≤ (A.filter (fun a => (a.val : ZMod (p ^ j)) = y₀)).card :=
    Finset.card_pos.mpr ⟨a₀, hmem⟩
  have hle : (A.filter (fun a => (a.val : ZMod (p ^ j)) = y₀)).card ^ 2 ≤ collSum p L j A :=
    Finset.single_le_sum (f := fun y : ZMod (p ^ j) =>
      (A.filter (fun a => (a.val : ZMod (p ^ j)) = y)).card ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ y₀)
  nlinarith

lemma collSupport_pos {p L j : ℕ} [NeZero p] (hp : 0 < p) {A : Finset (ZMod (p ^ L))} (hA : A.Nonempty) :
    0 < collSupport p L j A := by
  unfold collSupport
  have h1 : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have h2 : (0 : ℝ) < (collSum p L j A : ℝ) := by exact_mod_cast collSum_pos hp hA
  positivity

lemma collSum_zero {p L : ℕ} [NeZero p] (A : Finset (ZMod (p ^ L))) :
    collSum p L 0 A = A.card ^ 2 := by
  unfold collSum
  haveI : Unique (ZMod (p ^ 0)) := by
    rw [pow_zero]; infer_instance
  rw [Finset.univ_unique, Finset.sum_singleton]
  congr 2
  ext a
  simp only [mem_filter, and_iff_left_iff_imp]
  intro _
  exact Subsingleton.elim _ _

lemma collSupport_zero {p L : ℕ} [NeZero p] {A : Finset (ZMod (p ^ L))} (hA : A.Nonempty) :
    collSupport p L 0 A = 1 := by
  unfold collSupport
  rw [collSum_zero]
  have hcard : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hA).ne'
  push_cast
  exact div_self (pow_ne_zero 2 hcard)

lemma collSum_top {p L : ℕ} [NeZero p] (hp : 0 < p) (A : Finset (ZMod (p ^ L))) :
    collSum p L L A = A.card := by
  haveI : NeZero (p ^ L) := ⟨(pow_pos hp L).ne'⟩
  unfold collSum
  have hterm : ∀ y : ZMod (p ^ L),
      (A.filter (fun a => (a.val : ZMod (p ^ L)) = y)).card ^ 2 = if y ∈ A then 1 else 0 := by
    intro y
    have hfilt : A.filter (fun a => (a.val : ZMod (p ^ L)) = y) = if y ∈ A then {y} else ∅ := by
      ext a
      simp only [Finset.mem_filter, ZMod.natCast_zmod_val]
      split_ifs with hy
      · simp only [Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩
      · simp only [Finset.not_mem_empty, iff_false, not_and]
        intro ha hEq; exact hy (hEq ▸ ha)
    rw [hfilt]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

lemma collSupport_top {p L : ℕ} [NeZero p] (hp : 0 < p) {A : Finset (ZMod (p ^ L))} (hA : A.Nonempty) :
    collSupport p L L A = (A.card : ℝ) := by
  unfold collSupport
  rw [collSum_top hp A]
  have hcard : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hA).ne'
  rw [sq, mul_div_cancel_right₀ _ hcard]

/-- Refining a partition can only decrease `collSum`, so `collSum p L (j+1) A ≤ collSum p L j A`. -/
lemma collSum_antitone {p L j : ℕ} [NeZero p] (hp : 0 < p) (A : Finset (ZMod (p ^ L))) :
    collSum p L (j + 1) A ≤ collSum p L j A := by
  haveI : NeZero (p ^ j) := ⟨(pow_pos hp j).ne'⟩
  haveI : NeZero (p ^ (j + 1)) := ⟨(pow_pos hp (j + 1)).ne'⟩
  have hdvd : p ^ j ∣ p ^ (j + 1) := Nat.pow_dvd_pow p (Nat.le_succ j)
  let proj : ZMod (p ^ (j + 1)) → ZMod (p ^ j) := ZMod.castHom hdvd (ZMod (p ^ j))
  unfold collSum
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := proj)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun y _ => ?_
  have hsum_card :
      ∑ z ∈ Finset.univ.filter (fun z => proj z = y),
        (A.filter (fun a => (a.val : ZMod (p ^ (j + 1))) = z)).card =
      (A.filter (fun a => (a.val : ZMod (p ^ j)) = y)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z, hz, ha, haz⟩
        refine ⟨ha, ?_⟩
        rw [← hz, ← haz]
        exact (map_natCast (ZMod.castHom hdvd (ZMod (p ^ j))) _).symm
      · rintro ⟨ha, hay⟩
        refine ⟨(a.val : ZMod (p ^ (j + 1))), ?_, ha, rfl⟩
        exact (map_natCast (ZMod.castHom hdvd (ZMod (p ^ j))) _).trans hay
    · intro z₁ _ z₂ _ hne
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      simp only [Finset.mem_filter] at ha₁ ha₂
      exact hne (ha₁.2.symm.trans ha₂.2)
  rw [← hsum_card]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.zero_le _)

lemma collSupport_mono {p L j : ℕ} [NeZero p] (hp : 0 < p) {A : Finset (ZMod (p ^ L))} (hA : A.Nonempty) :
    collSupport p L j A ≤ collSupport p L (j + 1) A := by
  unfold collSupport
  have hpos : (0 : ℝ) < (collSum p L (j + 1) A : ℝ) := by exact_mod_cast collSum_pos hp hA
  have hle : (collSum p L (j + 1) A : ℝ) ≤ (collSum p L j A : ℝ) := by
    exact_mod_cast collSum_antitone hp A
  exact div_le_div_of_nonneg_left (sq_nonneg _) hpos hle

/-- Subgroup `Λ_j = {ξ ∈ ZMod (p^L) | p^j * ξ = 0}` of frequencies of order dividing `p^j`. -/
def freqSubgroup (p L j : ℕ) [NeZero p] : Finset (ZMod (p ^ L)) :=
  Finset.univ.filter (fun ξ : ZMod (p ^ L) => ((p ^ j : ℕ) : ZMod (p ^ L)) * ξ = 0)

lemma freqSubgroup_mono {p L j₁ j₂ : ℕ} [NeZero p] (h : j₁ ≤ j₂) :
    freqSubgroup p L j₁ ⊆ freqSubgroup p L j₂ := by
  intro ξ hξ
  simp only [freqSubgroup, Finset.mem_filter, Finset.mem_univ, true_and] at hξ ⊢
  obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p h
  rw [hc, Nat.cast_mul, mul_comm ((p ^ j₁ : ℕ) : ZMod (p ^ L)), mul_assoc, hξ, mul_zero]

lemma mem_freqSubgroup_iff {p L j : ℕ} [NeZero p] (hp : 0 < p) (hj : j ≤ L) (ξ : ZMod (p ^ L)) :
    ξ ∈ freqSubgroup p L j ↔ ∃ u : ZMod (p ^ j), ξ = ((p ^ (L - j) * u.val : ℕ) : ZMod (p ^ L)) := by
  haveI : NeZero (p ^ L) := ⟨(pow_pos hp L).ne'⟩
  haveI : NeZero (p ^ j) := ⟨(pow_pos hp j).ne'⟩
  simp only [freqSubgroup, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hξ
    have hdvd : p ^ L ∣ p ^ j * ξ.val := by
      have h1 : ((p ^ j * ξ.val : ℕ) : ZMod (p ^ L)) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact hξ
      exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h1
    have hpow : p ^ L = p ^ j * p ^ (L - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    have hdvd' : p ^ (L - j) ∣ ξ.val :=
      (mul_dvd_mul_iff_left (pow_pos hp j).ne').mp
        ((congrArg (fun M => M ∣ p ^ j * ξ.val) hpow).mp hdvd)
    obtain ⟨q, hq⟩ := hdvd'
    have hq_lt : q < p ^ j := by
      have hlt : ξ.val < p ^ L := ZMod.val_lt ξ
      have hlt := (congrArg (fun M => ξ.val < M) hpow).mp hlt
      rw [hq, mul_comm (p ^ j)] at hlt
      exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
    refine ⟨(q : ZMod (p ^ j)), ?_⟩
    rw [ZMod.val_natCast_of_lt hq_lt, ← hq, ZMod.natCast_zmod_val]
  · rintro ⟨u, rfl⟩
    rw [← Nat.cast_mul, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hj, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]

lemma card_freqSubgroup {p L j : ℕ} [NeZero p] (hp : 0 < p) (hj : j ≤ L) :
    (freqSubgroup p L j).card = p ^ j := by
  haveI : NeZero (p ^ L) := ⟨(pow_pos hp L).ne'⟩
  haveI : NeZero (p ^ j) := ⟨(pow_pos hp j).ne'⟩
  let f : ZMod (p ^ j) → ZMod (p ^ L) := fun u => ((p ^ (L - j) * u.val : ℕ) : ZMod (p ^ L))
  have himg : Finset.univ.image f = freqSubgroup p L j := by
    ext ξ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_freqSubgroup_iff hp hj]
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨u, rfl⟩
  rw [← himg, Finset.card_image_of_injective]
  · simp [ZMod.card]
  · intro u₁ u₂ h
    have hlt₁ : p ^ (L - j) * u₁.val < p ^ L := by
      have hpow : p ^ L = p ^ (L - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
      apply (congrArg (fun M => _ < M) hpow).mpr
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt u₁) (pow_pos hp _)
    have hlt₂ : p ^ (L - j) * u₂.val < p ^ L := by
      have hpow : p ^ L = p ^ (L - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
      apply (congrArg (fun M => _ < M) hpow).mpr
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt u₂) (pow_pos hp _)
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact ZMod.val_injective (p ^ j) (mul_left_cancel₀ (pow_pos hp _).ne' hval)

/-- Parseval on `Λ_j`: `∑_{ξ ∈ Λ_j} |P_A(ξ)|² = p^j * collSum(p, L, j, A)`. -/
lemma parseval_freqSubgroup {p L j : ℕ} [NeZero p] (hp : 0 < p) (hj : j ≤ L)
    (A : Finset (ZMod (p ^ L))) :
    ∑ ξ ∈ freqSubgroup p L j, ‖trigPoly A ξ‖ ^ 2 = (p ^ j : ℝ) * (collSum p L j A : ℝ) := by
  haveI : NeZero (p ^ L) := ⟨(pow_pos hp L).ne'⟩
  haveI : NeZero (p ^ j) := ⟨(pow_pos hp j).ne'⟩
  let f : ZMod (p ^ j) → ZMod (p ^ L) := fun u => ((p ^ (L - j) * u.val : ℕ) : ZMod (p ^ L))
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ h
    have hpow : p ^ L = p ^ (L - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
    have hlt₁ : p ^ (L - j) * u₁.val < p ^ L := by
      apply (congrArg (fun M => _ < M) hpow).mpr
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt u₁) (pow_pos hp _)
    have hlt₂ : p ^ (L - j) * u₂.val < p ^ L := by
      apply (congrArg (fun M => _ < M) hpow).mpr
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt u₂) (pow_pos hp _)
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact ZMod.val_injective (p ^ j) (mul_left_cancel₀ (pow_pos hp _).ne' hval)
  have himg : Finset.univ.image f = freqSubgroup p L j := by
    ext ξ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_freqSubgroup_iff hp hj]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩
  -- For u : ZMod (p^j), zmodChar (p^L) a (f u) = zmodChar (p^j) (a.val : ZMod (p^j)) u.
  have hchar : ∀ (a : ZMod (p ^ L)) (u : ZMod (p ^ j)),
      zmodChar (p ^ L) a (f u) = zmodChar (p ^ j) (a.val : ZMod (p ^ j)) u := by
    intro a u
    have hpow : p ^ L = p ^ (L - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
    have hlt : p ^ (L - j) * u.val < p ^ L := by
      apply (congrArg (fun M => _ < M) hpow).mpr
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt u) (pow_pos hp _)
    have hfval : (f u).val = p ^ (L - j) * u.val := ZMod.val_natCast_of_lt hlt
    unfold zmodChar
    rw [hfval, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨((a.val / p ^ j) * u.val : ℕ), ?_⟩
    have hdiv : a.val = (a.val % p ^ j) + p ^ j * (a.val / p ^ j) := by
      rw [add_comm]; exact (Nat.div_add_mod a.val (p ^ j)).symm
    have hval_mod : ((a.val : ZMod (p ^ j))).val = a.val % p ^ j := ZMod.val_natCast a.val
    have hpL_ne : ((p ^ L : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp L).ne'
    have hpj_ne : ((p ^ j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp j).ne'
    have hpow_c : ((p ^ L : ℕ) : ℂ) = ((p ^ (L - j) : ℕ) : ℂ) * ((p ^ j : ℕ) : ℂ) := by
      exact_mod_cast hpow
    have hdiv_c : (a.val : ℂ) = ((a.val % p ^ j : ℕ) : ℂ) + ((p ^ j : ℕ) : ℂ) * ((a.val / p ^ j : ℕ) : ℂ) := by
      exact_mod_cast hdiv
    rw [hval_mod]
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [hpow_c, hdiv_c]
    generalize h1 : ((p ^ j : ℕ) : ℂ) = q at hpj_ne ⊢
    generalize h2 : ((p ^ (L - j) : ℕ) : ℂ) = t
    have ht : t ≠ 0 := h2 ▸ Nat.cast_ne_zero.mpr (pow_pos hp (L - j)).ne'
    field_simp [hpj_ne, ht]
    ring
  -- Work in ℂ and cast back to ℝ.
  have hcomplex :
      (∑ ξ ∈ freqSubgroup p L j, ((‖trigPoly A ξ‖ ^ 2 : ℝ) : ℂ)) =
      ((p ^ j : ℕ) : ℂ) * (collSum p L j A : ℂ) := by
    rw [← himg, Finset.sum_image (fun _ _ _ _ h => hf_inj h)]
    have hterm : ∀ u : ZMod (p ^ j),
        ((‖trigPoly A (f u)‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ A, ∑ b ∈ A, zmodChar (p ^ j) ((a.val : ZMod (p ^ j)) - (b.val : ZMod (p ^ j))) u := by
      intro u
      have h1 : ((‖trigPoly A (f u)‖ ^ 2 : ℝ) : ℂ) =
          trigPoly A (f u) * starRingEnd ℂ (trigPoly A (f u)) := by
        rw [Complex.mul_conj, Complex.normSq_eq_abs, Complex.norm_eq_abs]
      rw [h1]
      have hP : trigPoly A (f u) = ∑ a ∈ A, zmodChar (p ^ j) (a.val : ZMod (p ^ j)) u := by
        unfold trigPoly; exact Finset.sum_congr rfl (fun a _ => hchar a u)
      have hPc : starRingEnd ℂ (trigPoly A (f u)) =
          ∑ b ∈ A, zmodChar (p ^ j) (-(b.val : ZMod (p ^ j))) u := by
        rw [hP, map_sum]
        exact Finset.sum_congr rfl (fun b _ => zmodChar_conj _ _)
      rw [hPc, hP, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← zmodChar_add_left, sub_eq_add_neg]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner : ∀ a ∈ A,
        ∑ u : ZMod (p ^ j), ∑ b ∈ A, zmodChar (p ^ j) ((a.val : ZMod (p ^ j)) - (b.val : ZMod (p ^ j))) u =
        ∑ b ∈ A, if (a.val : ZMod (p ^ j)) = (b.val : ZMod (p ^ j)) then ((p ^ j : ℕ) : ℂ) else 0 := by
      intro a _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [sum_zmodChar_orthog, sub_eq_zero]
    rw [Finset.sum_congr rfl hinner]
    -- Count pairs (a, b) ∈ A × A with same projection mod p^j = collSum p L j A.
    have hcount :
        (∑ a ∈ A, ∑ b ∈ A, if (a.val : ZMod (p ^ j)) = (b.val : ZMod (p ^ j)) then (1 : ℕ) else 0) =
        collSum p L j A := by
      unfold collSum
      have h1 : ∀ a ∈ A,
          (∑ b ∈ A, if (a.val : ZMod (p ^ j)) = (b.val : ZMod (p ^ j)) then (1 : ℕ) else 0) =
          (A.filter (fun b => (b.val : ZMod (p ^ j)) = (a.val : ZMod (p ^ j)))).card := by
        intro a _
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases h : (a.val : ZMod (p ^ j)) = (b.val : ZMod (p ^ j))
        · simp [h]
        · simp only [h, Ne.symm h, if_false]
      rw [Finset.sum_congr rfl h1]
      rw [← Finset.sum_fiberwise_of_maps_to (s := A) (t := Finset.univ)
        (g := fun a => (a.val : ZMod (p ^ j))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hconst : ∀ a ∈ A.filter (fun a => (a.val : ZMod (p ^ j)) = y),
          (A.filter (fun b => (b.val : ZMod (p ^ j)) = (a.val : ZMod (p ^ j)))).card =
          (A.filter (fun b => (b.val : ZMod (p ^ j)) = y)).card := by
        intro a ha; rw [(Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, sq]
    have hpull :
        (∑ a ∈ A, ∑ b ∈ A, if (a.val : ZMod (p ^ j)) = (b.val : ZMod (p ^ j)) then ((p ^ j : ℕ) : ℂ) else 0) =
        ((p ^ j : ℕ) : ℂ) * ((∑ a ∈ A, ∑ b ∈ A,
          if (a.val : ZMod (p ^ j)) = (b.val : ZMod (p ^ j)) then (1 : ℕ) else 0 : ℕ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
    rw [hpull, hcount]
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero] at hre
  simpa using hre

private lemma sum_pow_le_card_pow_mul {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {r : ℕ} (hr : 1 ≤ r) :
    (∑ i ∈ s, f i) ^ r ≤ (s.card : ℝ) ^ (r - 1) * ∑ i ∈ s, f i ^ r := by
  by_cases hs : s = ∅
  · simp [hs, show r ≠ 0 by omega]
  have hc : (0 : ℝ) < s.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  have h := Real.pow_arith_mean_le_arith_mean_pow s (fun _ => (s.card : ℝ)⁻¹) f
    (fun _ _ => inv_nonneg.mpr hc.le) (by simp [hc.ne']) hf r
  simp_rw [← Finset.mul_sum, mul_pow, inv_pow] at h
  rw [← div_eq_inv_mul, ← div_eq_inv_mul] at h
  rw [div_le_div_iff₀ (pow_pos hc _) hc] at h
  have he : (s.card : ℝ) ^ r = (s.card : ℝ) ^ (r - 1) * s.card := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
  rw [he] at h
  apply le_of_mul_le_mul_right _ hc
  nlinarith only [h]

private lemma weighted_recurrence {r n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (u v : ℕ → ℝ) (hu : ∀ j ≤ n, 0 ≤ u j) (hv : ∀ j ≤ n, 0 ≤ v j)
    (hzero : u 0 = (1 - ρ) * v 0)
    (hsucc : ∀ j < n, u (j + 1) = (1 - ρ) * v (j + 1) + ρ * u j) :
    (∑ j ∈ range (n + 1), u j ^ r) ≤ ∑ j ∈ range (n + 1), v j ^ r := by
  have hstep : ∀ j < n, u (j + 1) ^ r ≤ (1 - ρ) * v (j + 1) ^ r + ρ * u j ^ r := by
    intro j hj
    rw [hsucc j hj]
    exact convexOn_pow r |>.2 (hv _ (by omega)) (hu _ hj.le)
      (sub_nonneg.mpr hρ') hρ (by ring)
  have hbase : u 0 ^ r ≤ (1 - ρ) * v 0 ^ r + ρ * (0 : ℝ) ^ r := by
    rw [hzero]
    simpa only [smul_eq_mul, mul_zero, add_zero] using (convexOn_pow r |>.2 (hv _ (Nat.zero_le _)) (by simp : (0 : ℝ) ∈ Set.Ici 0)
      (sub_nonneg.mpr hρ') hρ (by ring))
  have haux : ∀ m ≤ n,
      (∑ j ∈ range (m + 1), u j ^ r) ≤
      (1 - ρ) * (∑ j ∈ range (m + 1), v j ^ r) +
        ρ * (∑ j ∈ range m, u j ^ r) + ρ * (0 : ℝ) ^ r := by
    intro m
    induction m with
    | zero => simpa using fun _ : 0 ≤ n => hbase
    | succ m ih =>
      intro hm
      change (∑ j ∈ range ((m + 1) + 1), u j ^ r) ≤
        (1 - ρ) * (∑ j ∈ range ((m + 1) + 1), v j ^ r) +
          ρ * (∑ j ∈ range (m + 1), u j ^ r) + ρ * (0 : ℝ) ^ r
      have h := add_le_add (ih (by omega)) (hstep m (by omega))
      simp only [sum_range_succ] at h ⊢
      linarith only [h]
  have hs := haux n le_rfl
  by_cases hr : r = 0
  · simp [hr]
  have ht : (∑ j ∈ range n, u j ^ r) ≤ ∑ j ∈ range (n + 1), u j ^ r := by
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (pow_nonneg (hu n le_rfl) _)
  have hs' := mul_le_mul_of_nonneg_left ht hρ
  rw [zero_pow hr, mul_zero, add_zero] at hs
  by_cases hEq : ρ = 1
  · subst ρ
    have hvan : ∀ j ≤ n, u j = 0 := by
      intro j
      induction j with
      | zero => simpa using fun _ : 0 ≤ n => hzero
      | succ j ih =>
        intro hj
        simpa [ih (by omega)] using hsucc j (by omega)
    simp_rw [sum_congr rfl (fun j hj => show u j ^ r = 0 by
      rw [hvan j (by simpa using Nat.le_of_lt_succ (mem_range.mp hj)), zero_pow hr]), sum_const_zero]
    exact sum_nonneg fun j hj => pow_nonneg (hv _ (Nat.le_of_lt_succ (mem_range.mp hj))) _
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr (lt_of_le_of_ne hρ' hEq))
    linarith only [hs, hs']

/-- The energy controls the sum of the collision bounds over all projections. -/
theorem projection_inequality {p L r : ℕ} (hp : Nat.Prime p) (hr : 2 ≤ r)
    {A : Finset (ZMod (p ^ L))} (hA : A.Nonempty) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (1 - (p : ℝ) ^ (-((r - 1 : ℝ) / (r : ℝ)))) ^ r *
      (((A.card : ℝ) ^ r / ((p ^ L : ℕ) : ℝ)) ^ 2) *
      ∑ j ∈ range (L + 1), ((p ^ j : ℕ) : ℝ) / collSupport p L j A ^ r ≤
    (energy r A : ℝ) / ((p ^ L : ℕ) : ℝ) := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  change _ ≤ _
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  let ρ := (p : ℝ) ^ (-((r - 1 : ℝ) / (r : ℝ)))
  have hρ : 0 ≤ ρ := Real.rpow_nonneg hp0.le _
  have hρ' : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1
    (neg_neg_of_pos (div_pos (sub_pos.mpr hr1) (zero_lt_one.trans hr1)))
  have hρpow : ρ ^ r * (p : ℝ) ^ (r - 1) = 1 := by
    unfold ρ
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    rw [show -(((r : ℝ) - 1) / r) * r = -((r : ℝ) - 1) by field_simp]
    rw [Real.rpow_neg hp0.le, ← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    exact inv_mul_cancel₀ (Real.rpow_pos_of_pos hp0 _).ne'
  let F := freqSubgroup p L
  let S := fun j => F j \ (match j with | 0 => ∅ | j + 1 => F j)
  let f : ZMod (p ^ L) → ℝ := fun ξ => ‖trigPoly A ξ‖ ^ 2
  let u := fun j => (1 - ρ) * (ρ ^ j * ∑ ξ ∈ F j, f ξ)
  let v := fun j => ρ ^ j * ∑ ξ ∈ S j, f ξ
  have hf : ∀ ξ, 0 ≤ f ξ := fun _ => sq_nonneg _
  have hsplit (j : ℕ) (g : ZMod (p ^ L) → ℝ) :
      (∑ ξ ∈ S (j + 1), g ξ) + ∑ ξ ∈ F j, g ξ = ∑ ξ ∈ F (j + 1), g ξ :=
    sum_sdiff (freqSubgroup_mono (Nat.le_succ j))
  have hrec : (∑ j ∈ range (L + 1), u j ^ r) ≤ ∑ j ∈ range (L + 1), v j ^ r := by
    refine weighted_recurrence hρ hρ'.le u v
      (fun j _ => mul_nonneg (sub_nonneg.mpr hρ'.le) (mul_nonneg (pow_nonneg hρ _) (sum_nonneg fun ξ _ => hf ξ)))
      (fun j _ => mul_nonneg (pow_nonneg hρ _) (sum_nonneg fun ξ _ => hf ξ)) ?_ ?_
    · simp [u, v, S]
    · intro j _
      simp only [u, v, pow_succ ρ]
      rw [← hsplit j f]
      ring
  have hvle (j : ℕ) (hj : j ≤ L) : v j ^ r ≤ ∑ ξ ∈ S j, f ξ ^ r := by
    have hcard : (S j).card ≤ p ^ j :=
      (card_le_card sdiff_subset).trans (card_freqSubgroup hp.pos hj).le
    have hc : ((S j).card : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast hcard
    have hcancel : (ρ ^ j) ^ r * ((p : ℝ) ^ j) ^ (r - 1) = 1 := by
      rw [pow_right_comm ρ, pow_right_comm (p : ℝ), ← mul_pow, hρpow, one_pow]
    dsimp only [v]
    rw [mul_pow]
    calc
      _ ≤ (ρ ^ j) ^ r * ((S j).card : ℝ) ^ (r - 1) * ∑ ξ ∈ S j, f ξ ^ r := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (sum_pow_le_card_pow_mul _ _ (fun ξ _ => hf ξ) (by omega))
          (by positivity)
      _ ≤ (ρ ^ j) ^ r * ((p : ℝ) ^ j) ^ (r - 1) * ∑ ξ ∈ S j, f ξ ^ r := by
        gcongr
      _ = _ := by rw [hcancel, one_mul]
  have htel (j : ℕ) : (∑ m ∈ range (j + 1), ∑ ξ ∈ S m, f ξ ^ r) = ∑ ξ ∈ F j, f ξ ^ r := by
    induction j with
    | zero => simp [S]
    | succ j ih => rw [sum_range_succ, ih, add_comm, hsplit]
  have htop : F L = univ := by ext ξ; simp [F, freqSubgroup, ZMod.natCast_self]
  have hbound := hrec.trans (sum_le_sum fun j hj => hvle j (Nat.le_of_lt_succ (mem_range.mp hj)))
  rw [htel, htop] at hbound
  have hu_eq (j : ℕ) (hj : j ≤ L) : u j ^ r =
      (1 - ρ) ^ r * (A.card : ℝ) ^ (2 * r) *
        (((p ^ j : ℕ) : ℝ) / collSupport p L j A ^ r) := by
    have hq : (ρ ^ j * (p : ℝ) ^ j) ^ r = (p : ℝ) ^ j := by
      rw [mul_pow, pow_right_comm ρ, pow_right_comm (p : ℝ), ← mul_pow]
      congr 1
      rw [show (p : ℝ) ^ r = (p : ℝ) ^ (r - 1) * p by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]]
      rw [← mul_assoc, hρpow, one_mul]
    have hcoll : (0 : ℝ) < collSum p L j A := by exact_mod_cast collSum_pos hp.pos hA
    have hcard : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
    dsimp only [u]
    rw [show (∑ ξ ∈ F j, f ξ) = (p : ℝ) ^ j * collSum p L j A from
      parseval_freqSubgroup hp.pos hj A, ← mul_assoc (ρ ^ j), mul_pow, mul_pow, hq]
    unfold collSupport
    push_cast
    rw [div_pow, pow_mul]
    field_simp
    ring
  rw [sum_congr rfl (fun j hj => hu_eq j (Nat.le_of_lt_succ (mem_range.mp hj))), ← mul_sum] at hbound
  simp only [f, ← pow_mul, sum_norm_trigPoly_pow] at hbound
  have hM : (0 : ℝ) < ((p ^ L : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos L
  apply (le_div_iff₀ hM).mpr
  calc
    _ = ((1 - ρ) ^ r * (A.card : ℝ) ^ (2 * r) *
        ∑ j ∈ range (L + 1), ((p ^ j : ℕ) : ℝ) / collSupport p L j A ^ r) / ((p ^ L : ℕ) : ℝ) := by
      rw [div_pow, ← pow_mul, mul_comm r 2]
      change ((1 - ρ) ^ r * (_ / _) * _) * _ = _
      field_simp
      ring
    _ ≤ _ := (div_le_iff₀ hM).mpr (by simpa [mul_comm] using hbound)

private lemma char_pow {M : ℕ} [NeZero M] (ξ : ZMod M) (a : ℕ) :
    zmodChar M (a : ZMod M) ξ = (zmodChar M 1 ξ) ^ a := by
  induction a with
  | zero => simp [zmodChar_zero_left]
  | succ a ih => rw [Nat.cast_succ, zmodChar_add_left, ih, pow_succ]

private lemma char_primitive_on_shell {p L j : ℕ} [NeZero p] (hp : Nat.Prime p)
    (hj : j + 1 ≤ L) {ξ : ZMod (p ^ L)}
    (hξ : ξ ∈ freqSubgroup p L (j + 1) \ freqSubgroup p L j) :
    IsPrimitiveRoot (zmodChar (p ^ L) 1 ξ) (p ^ (j + 1)) := by
  have hM : 1 < p ^ L := one_lt_pow₀ hp.one_lt (by omega)
  let μ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p ^ L : ℕ))
  have hμ : IsPrimitiveRoot μ (p ^ L) := Complex.isPrimitiveRoot_exp _ (pow_pos hp.pos L).ne'
  have hchar : zmodChar (p ^ L) 1 ξ = μ ^ ξ.val := by
    rw [← Complex.exp_nat_mul, zmodChar]
    have h1 : (1 : ZMod (p ^ L)).val = 1 := by
      simpa only [Nat.cast_one] using (ZMod.val_natCast_of_lt hM)
    rw [h1]
    push_cast
    ring_nf
  have hiff (m : ℕ) : (zmodChar (p ^ L) 1 ξ) ^ (p ^ m) = 1 ↔ ξ ∈ freqSubgroup p L m := by
    rw [hchar, ← pow_mul, hμ.pow_eq_one_iff_dvd]
    simp only [freqSubgroup, mem_filter, mem_univ, true_and]
    rw [mul_comm ξ.val, ← ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.cast_mul, ZMod.natCast_zmod_val]
  obtain ⟨hmem, hnot⟩ := mem_sdiff.mp hξ
  have hpow := (hiff (j + 1)).mpr hmem
  obtain ⟨e, he, heq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hpow)
  have he' : e = j + 1 := by
    by_contra hne
    apply hnot
    exact (hiff j).mp (orderOf_dvd_iff_pow_eq_one.mp (heq ▸ Nat.pow_dvd_pow p (by omega)))
  exact ⟨hpow, fun m hm => by
    rw [← he', ← heq]
    exact orderOf_dvd_of_pow_eq_one hm⟩

private lemma char_prod_eq {p L r lam : ℕ} [NeZero p]
    (A : Fin r → Finset (ZMod (p ^ L)))
    (ht : ∀ t, ((Fintype.piFinset A).filter (fun f => ∑ i, f i = t)).card = lam)
    (ξ : ZMod (p ^ L)) :
    (∏ i, trigPoly (A i) ξ) = (lam : ℂ) * ∑ t : ZMod (p ^ L), zmodChar (p ^ L) t ξ := by
  classical
  unfold trigPoly
  rw [Finset.prod_univ_sum]
  simp_rw [← zmodChar_sum_left]
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := fun f => ∑ i, f i)
    (fun _ _ => mem_univ _), mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_congr rfl (fun f hf => by rw [(mem_filter.mp hf).2]), sum_const, ht, nsmul_eq_mul]

open Polynomial in
private lemma collSupport_growth {p L r lam j : ℕ} [NeZero p]
    (hp : Nat.Prime p) (hj : j + 1 ≤ L)
    (A : Fin r → Finset (ZMod (p ^ L))) (hA : ∀ i, (A i).Nonempty)
    (ht : ∀ t, ((Fintype.piFinset A).filter (fun f => ∑ i, f i = t)).card = lam) :
    ∃ i, collSupport p L (j + 1) (A i) = (p : ℝ) * collSupport p L j (A i) := by
  classical
  let ξ₀ : ZMod (p ^ L) := ((p ^ (L - (j + 1)) : ℕ) : ZMod (p ^ L))
  have hξ₀ : ξ₀ ∈ freqSubgroup p L (j + 1) \ freqSubgroup p L j := by
    simp only [mem_sdiff, freqSubgroup, mem_filter, mem_univ, true_and, ξ₀, ← Nat.cast_mul,
      ZMod.natCast_zmod_eq_zero_iff_dvd, ← pow_add]
    refine ⟨by rw [Nat.add_sub_of_le hj], ?_⟩
    intro hd
    have hlt : p ^ (j + (L - (j + 1))) < p ^ L :=
      pow_lt_pow_right₀ hp.one_lt (by omega)
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (pow_pos hp.pos _) hd)
  have hξ₀' : ξ₀ ≠ 0 := fun h => (mem_sdiff.mp hξ₀).2 (by simp [freqSubgroup, h])
  have hprod := char_prod_eq A ht ξ₀
  have horth : (∑ t : ZMod (p ^ L), zmodChar (p ^ L) t ξ₀) = 0 := by
    simpa only [zmodChar, mul_comm ξ₀.val, if_neg hξ₀'] using
      (sum_zmodChar_orthog ξ₀)
  rw [horth, mul_zero] at hprod
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
  refine ⟨i, ?_⟩
  let P : ℚ[X] := ∑ a ∈ A i, X ^ a.val
  have heval (ξ : ZMod (p ^ L)) : aeval (zmodChar (p ^ L) 1 ξ) P = trigPoly (A i) ξ := by
    simp only [P, map_sum, map_pow, aeval_X, trigPoly]
    exact sum_congr rfl fun a _ => by rw [← char_pow, ZMod.natCast_zmod_val]
  have hdiv : cyclotomic (p ^ (j + 1)) ℚ ∣ P := by
    rw [cyclotomic_eq_minpoly_rat (char_primitive_on_shell hp hj hξ₀) (pow_pos hp.pos _)]
    exact minpoly.dvd ℚ _ (by rw [heval, hi])
  have hv (ξ) (hξ : ξ ∈ freqSubgroup p L (j + 1) \ freqSubgroup p L j) :
      trigPoly (A i) ξ = 0 := by
    rw [← heval]
    apply minpoly.dvd_iff.mp
    rw [← cyclotomic_eq_minpoly_rat (char_primitive_on_shell hp hj hξ) (pow_pos hp.pos _)]
    exact hdiv
  have hsum := sum_sdiff (f := fun ξ => ‖trigPoly (A i) ξ‖ ^ 2)
    (freqSubgroup_mono (p := p) (L := L) (Nat.le_succ j))
  rw [sum_congr rfl (fun ξ hξ => show ‖trigPoly (A i) ξ‖ ^ 2 = (0 : ℝ) by simp [hv ξ hξ]), sum_const_zero, zero_add,
    parseval_freqSubgroup hp.pos (by omega : j ≤ L) (A i),
    parseval_freqSubgroup hp.pos hj (A i), pow_succ] at hsum
  have hpj : (0 : ℝ) < (p : ℝ) ^ j := pow_pos (by exact_mod_cast hp.pos) _
  have hc : (collSum p L j (A i) : ℝ) = (p : ℝ) * collSum p L (j + 1) (A i) := by
    apply mul_left_cancel₀ hpj.ne'
    simpa only [mul_assoc] using hsum
  have hc' : (0 : ℝ) < collSum p L (j + 1) (A i) := by
    exact_mod_cast collSum_pos hp.pos (hA i)
  unfold collSupport
  rw [hc]
  field_simp [hc'.ne', show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
  ring

/-- Constant representation counts force the mean energy to grow with the number of projections. -/
theorem tiling_obstruction {p L r lam : ℕ} (hp : Nat.Prime p) (_hL : 1 ≤ L) (hr : 2 ≤ r)
    (hlam : 1 ≤ lam) (A : Fin r → Finset (ZMod (p ^ L)))
    (ht : ∀ t : ZMod (p ^ L), ((Fintype.piFinset A).filter (fun f => ∑ i, f i = t)).card = lam) :
    (1 - (p : ℝ) ^ (-((r - 1 : ℝ) / (r : ℝ)))) ^ r * (lam : ℝ) * ((L + 1 : ℕ) : ℝ) ≤
      (1 / (r : ℝ)) * ∑ i : Fin r, (energy r (A i) : ℝ) / ((p ^ L : ℕ) : ℝ) := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hA : ∀ i, (A i).Nonempty := by
    have ht₀ : 0 < ((Fintype.piFinset A).filter (fun f => ∑ i, f i = 0)).card := by
      rw [ht]; exact hlam
    obtain ⟨f, hf⟩ := card_pos.mp ht₀
    exact fun i => ⟨f i, Fintype.mem_piFinset.mp (mem_filter.mp hf).1 i⟩
  let M : ℝ := ((p ^ L : ℕ) : ℝ)
  let P (j : ℕ) (i : Fin r) := collSupport p L j (A i)
  let C (i : Fin r) : ℝ := A i |>.card
  have hM : 0 < M := by dsimp [M]; exact_mod_cast pow_pos hp.pos L
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hlam0 : (0 : ℝ) < lam := by exact_mod_cast hlam
  have hP (j i) : 0 < P j i := collSupport_pos hp.pos (hA i)
  have hC (i) : 0 < C i := by dsimp [C]; exact_mod_cast card_pos.mpr (hA i)
  have hcard : ∏ i, C i = (lam : ℝ) * M := by
    have hcount : ∏ i, (A i).card = lam * p ^ L := by
      rw [← Fintype.card_piFinset, card_eq_sum_ones,
        ← sum_fiberwise_of_maps_to (t := univ) (g := fun f => ∑ i, f i)
          (fun _ _ => mem_univ _)]
      simp_rw [sum_const, nsmul_eq_mul, mul_one, ht]
      simp [ZMod.card, mul_comm]
    dsimp [C, M]
    exact_mod_cast hcount
  let D j := (∏ i, P j i) / (p : ℝ) ^ j
  have hmono (j : ℕ) (hj : j < L) : D j ≤ D (j + 1) := by
    have hle : (p : ℝ) * (∏ i, P j i) ≤ ∏ i, P (j + 1) i := by
      obtain ⟨i, hi⟩ := collSupport_growth hp (by omega : j + 1 ≤ L) A hA ht
      have hi' : P (j + 1) i = (p : ℝ) * P j i := hi
      rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i),
        hi', ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp0.le (hP j i).le)
      exact prod_le_prod (fun b _ => (hP j b).le) fun b _ => collSupport_mono hp.pos (hA b)
    unfold D
    rw [pow_succ, mul_comm ((p : ℝ) ^ j), ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ hp0).mpr (by simpa only [mul_comm (p : ℝ)] using hle))
      (pow_nonneg hp0.le _)
  have hD (j : ℕ) (hj : j ≤ L) : D j ≤ lam := by
    have htop : D L = lam := by
      unfold D
      change (∏ i, collSupport p L L (A i)) / _ = _
      simp_rw [collSupport_top hp.pos (hA _)]
      change (∏ i, C i) / _ = _
      rw [hcard]
      have hcast : (p : ℝ) ^ L = M := by simp [M]
      rw [hcast, mul_div_cancel_right₀ _ hM.ne']
    have hchain : ∀ n, j ≤ n → n ≤ L → D j ≤ D n := by
      intro n
      induction n with
      | zero =>
        intro h _
        obtain rfl : j = 0 := by omega
        exact le_rfl
      | succ n ih =>
        intro hn hnL
        by_cases he : j = n + 1
        · simp [he]
        · exact (ih (by omega) (by omega)).trans (hmono n (by omega))
    rw [← htop]
    exact hchain L hj le_rfl
  let ρ := (p : ℝ) ^ (-((r - 1 : ℝ) / (r : ℝ)))
  have hρ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1
    (neg_neg_of_pos (div_pos (sub_pos.mpr hr1) (zero_lt_one.trans hr1)))
  let b (j : ℕ) (i : Fin r) := C i ^ 2 / P j i
  have hb (j i) : 0 ≤ b j i := div_nonneg (sq_nonneg _) (hP j i).le
  have hlevel (j : ℕ) (hj : j ≤ L) :
      (lam : ℝ) ≤ (p : ℝ) ^ j / M ^ 2 * ((1 / (r : ℝ)) * ∑ i, b j i ^ r) := by
    have hAG := Real.geom_mean_le_arith_mean_weighted (univ : Finset (Fin r))
      (fun _ => 1 / (r : ℝ)) (fun i => b j i ^ r) (fun _ _ => by positivity)
      (by simp [show (r : ℝ) ≠ 0 by positivity]) (fun i _ => pow_nonneg (hb j i) _)
    simp_rw [← Real.rpow_natCast, ← Real.rpow_mul (hb j _),
      show (r : ℝ) * (1 / (r : ℝ)) = 1 by field_simp, Real.rpow_one, ← mul_sum] at hAG
    simp only [Real.rpow_natCast] at hAG
    have hprod : ∏ i, b j i = ((lam : ℝ) * M) ^ 2 / ∏ i, P j i := by
      simp only [b, prod_div_distrib, prod_pow, hcard]
    have hD' : (∏ i, P j i) ≤ lam * (p : ℝ) ^ j :=
      (div_le_iff₀ (pow_pos hp0 _)).mp (hD j hj)
    have hPP : 0 < ∏ i, P j i := prod_pos fun i _ => hP j i
    calc
      _ ≤ (p : ℝ) ^ j / M ^ 2 * ∏ i, b j i := by
        rw [hprod]
        rw [div_mul_div_comm, le_div_iff₀ (mul_pos (pow_pos hM _) hPP)]
        calc
          _ ≤ (lam : ℝ) * (M ^ 2 * ((lam : ℝ) * (p : ℝ) ^ j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD' (sq_nonneg M)) hlam0.le
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hAG (by positivity)
  have hproj i := projection_inequality hp hr (hA i)
  have hsum := mul_le_mul_of_nonneg_left (sum_le_sum (fun i (_ : i ∈ univ) => hproj i))
    (show 0 ≤ 1 / (r : ℝ) by positivity)
  refine le_trans ?_ hsum
  calc
    _ = (1 - ρ) ^ r * ∑ j ∈ range (L + 1), (lam : ℝ) := by simp [ρ, mul_assoc, mul_comm (lam : ℝ)]
    _ ≤ (1 - ρ) ^ r * ∑ j ∈ range (L + 1),
        ((p : ℝ) ^ j / M ^ 2 * ((1 / (r : ℝ)) * ∑ i, b j i ^ r)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => hlevel j (Nat.le_of_lt_succ (mem_range.mp hj)))
        (pow_nonneg (sub_nonneg.mpr hρ.le) _)
    _ = _ := by
      simp only [mul_sum, M, b, ρ, C, P, div_pow]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      push_cast
      rw [← pow_mul, ← pow_mul, mul_comm 2 r]
      ring

/-- A set containing all the tiles has at least their mean energy. -/
theorem tiling_obstruction_superset {p L r lam : ℕ} (hp : Nat.Prime p) (hL : 1 ≤ L)
    (hr : 2 ≤ r) (hlam : 1 ≤ lam) (A : Fin r → Finset (ZMod (p ^ L)))
    (ht : ∀ t : ZMod (p ^ L), ((Fintype.piFinset A).filter (fun f => ∑ i, f i = t)).card = lam)
    (B : Finset (ZMod (p ^ L))) (hB : ∀ i, A i ⊆ B) :
    (1 - (p : ℝ) ^ (-((r - 1 : ℝ) / (r : ℝ)))) ^ r * (lam : ℝ) * ((L + 1 : ℕ) : ℝ) *
      ((p ^ L : ℕ) : ℝ) ≤ (energy r B : ℝ) := by
  have hM : (0 : ℝ) < ((p ^ L : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos L
  apply (le_div_iff₀ hM).mp
  refine (tiling_obstruction hp hL hr hlam A ht).trans ?_
  calc
    _ ≤ (1 / (r : ℝ)) * ∑ _i : Fin r, (energy r B : ℝ) / ((p ^ L : ℕ) : ℝ) := by
      gcongr with i
      exact_mod_cast energy_mono (j := r) (hB i)
    _ = _ := by simp [show (r : ℝ) ≠ 0 by positivity, div_eq_mul_inv, ← mul_assoc]

end TilingObstruction

/-- Cauchy–Schwarz applied to the representation counts on the interval of possible sums. -/
theorem cauchy_schwarz_thinness {r x : ℕ} (hr : 1 ≤ r) (_hx : 1 ≤ x)
    (Ax : Finset ℕ) (hAx : Ax ⊆ Icc 1 x) :
    (Ax.card : ℝ) ^ (2 * r) ≤
      (r * x : ℝ) * ∑ n ∈ Icc 1 (r * x), (repCount r (Ax.image (fun a : ℕ => (a : ℤ))) (n : ℤ) : ℝ) ^ 2 := by
  classical
  let A := Ax.image (fun a : ℕ => (a : ℤ))
  let T := Fintype.piFinset (fun _ : Fin r => A)
  let f : (Fin r → ℤ) → ℕ := fun g => (∑ i, g i).toNat
  have hsum (g) (hg : g ∈ T) : (1 : ℤ) ≤ ∑ i, g i ∧ ∑ i, g i ≤ (r * x : ℤ) := by
    have hmem i := Fintype.mem_piFinset.mp hg i
    have hb (i : Fin r) : (1 : ℤ) ≤ g i ∧ g i ≤ x := by
      obtain ⟨a, ha, he⟩ := mem_image.mp (hmem i)
      have ha' := mem_Icc.mp (hAx ha)
      rw [← he]
      exact ⟨by exact_mod_cast ha'.1, by exact_mod_cast ha'.2⟩
    have hlo := sum_le_sum (fun i (_ : i ∈ univ) => (hb i).1)
    have hup := sum_le_sum (fun i (_ : i ∈ univ) => (hb i).2)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlo hup
    exact ⟨le_trans (by exact_mod_cast hr) hlo, hup⟩
  have hmaps : ∀ g ∈ T, f g ∈ Icc 1 (r * x) := by
    intro g hg
    have hh := hsum g hg
    have hcast : (f g : ℤ) = ∑ i, g i := Int.toNat_of_nonneg (by omega)
    exact mem_Icc.mpr ⟨by exact_mod_cast hcast ▸ hh.1, by exact_mod_cast hcast ▸ hh.2⟩
  have hfiber (n : ℕ) : T.filter (fun g => f g = n) =
      T.filter (fun g => ∑ i, g i = (n : ℤ)) := by
    ext g
    simp only [mem_filter, and_congr_right_iff]
    intro hg
    have hh := (hsum g hg).1
    have hcast : (f g : ℤ) = ∑ i, g i := Int.toNat_of_nonneg (by omega)
    exact ⟨fun he => by rw [← hcast, he], fun he => by exact_mod_cast hcast.trans he⟩
  have hc : T.card = Ax.card ^ r := by
    dsimp [T, A]
    rw [Fintype.card_piFinset_const, card_image_of_injective _ Nat.cast_injective]
  have hcount : (∑ n ∈ Icc 1 (r * x), repCount r A (n : ℤ)) = Ax.card ^ r := by
    rw [← hc, card_eq_sum_card_fiberwise hmaps]
    simp only [hfiber, repCount, T]
  have hcount' : (∑ n ∈ Icc 1 (r * x), (repCount r A (n : ℤ) : ℝ)) = (Ax.card : ℝ) ^ r := by
    exact_mod_cast hcount
  have h := sum_pow_le_card_pow_mul (Icc 1 (r * x))
    (fun n => (repCount r A (n : ℤ) : ℝ)) (fun _ _ => Nat.cast_nonneg _) (r := 2) (by omega)
  rw [hcount', ← pow_mul] at h
  simpa [A, mul_comm r 2, Nat.card_Icc] using h

private def binaryDigits {k : ℕ} (q : ℕ) (b : Fin k → Bool) : ℕ :=
  ∑ m : Fin k, if b m then q ^ m.val else 0

private lemma binaryDigits_injective {k q : ℕ} (hq : 1 < q) :
    Function.Injective (binaryDigits (k := k) q) := by
  induction k with
  | zero =>
    intro a b _
    exact funext fun i => Fin.elim0 i
  | succ k ih =>
    intro a b h
    have hsplit (c : Fin (k + 1) → Bool) : binaryDigits q c =
        (if c 0 then 1 else 0) + q * binaryDigits q (fun m => c m.succ) := by
      unfold binaryDigits
      rw [Fin.sum_univ_succ, mul_sum]
      congr 1
      exact sum_congr rfl fun m _ => by
        simp only [Fin.val_succ, pow_succ]
        split_ifs <;> simp [mul_comm]
    have ha (c : Fin (k + 1) → Bool) : binaryDigits q c % q = if c 0 then 1 else 0 := by
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by split_ifs <;> omega)]
    have h0 : a 0 = b 0 := by
      have hh := congrArg (fun n => n % q) h
      change binaryDigits q a % q = binaryDigits q b % q at hh
      rw [ha, ha] at hh
      cases hac : a 0 <;> cases hbc : b 0 <;> simp_all
    have ht : (fun m : Fin k => a m.succ) = fun m : Fin k => b m.succ := by
      apply ih
      rw [hsplit, hsplit, h0] at h
      exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)
    exact funext fun m => Fin.cases h0 (fun i => congrFun ht i) m

/-- Integers with binary digits in one residue class of positions. -/
def raikovStohrSet (r i k : ℕ) : Finset ℤ :=
  univ.image fun b : Fin k → Bool =>
    ∑ m : Fin k, if b m then (2 : ℤ) ^ (r * m.val + i) else 0

/-- Each column gives an independent choice of a balanced pair of binary digit vectors. -/
theorem raikov_stohr_energy_lower_bound {r i k : ℕ} (hr : 2 ≤ r) (hi : i < r) (_hk : 1 ≤ k) :
    (Nat.choose (2 * r) r) ^ k ≤ energy r (raikovStohrSet r i k) ∧
      ∀ a ∈ raikovStohrSet r i k, 0 ≤ a ∧ a < (2 : ℤ) ^ (r * k) := by
  classical
  let encode (b : Fin k → Bool) : ℤ :=
    ∑ m : Fin k, if b m then (2 : ℤ) ^ (r * m.val + i) else 0
  have henc (b : Fin k → Bool) : encode b = (2 : ℤ) ^ i * (binaryDigits (2 ^ r) b : ℕ) := by
    simp only [encode, binaryDigits, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    split_ifs <;> simp [pow_add, pow_mul, mul_comm]
  have hq : 1 < (2 : ℕ) ^ r := one_lt_pow₀ (by omega) (by omega)
  have hInj : Function.Injective encode := by
    intro a b hab
    rw [henc, henc] at hab
    apply binaryDigits_injective hq
    exact_mod_cast mul_left_cancel₀ (by positivity : (2 : ℤ) ^ i ≠ 0) hab
  constructor
  · rw [energy_eq_card_pairs]
    let Col := (univ : Finset (Fin r ⊕ Fin r)).powersetCard r
    let left (c : Fin k → Finset (Fin r ⊕ Fin r)) (a : Fin r) :=
      encode fun m => decide (Sum.inl a ∈ c m)
    let right (c : Fin k → Finset (Fin r ⊕ Fin r)) (a : Fin r) :=
      encode fun m => decide (Sum.inr a ∉ c m)
    let T := Fintype.piFinset (fun _ : Fin k => Col)
    have hm (c : Fin k → Finset (Fin r ⊕ Fin r)) (hc : c ∈ T) (m : Fin k) :
        (∑ a : Fin r, if Sum.inl a ∈ c m then (1 : ℤ) else 0) =
          ∑ a : Fin r, if Sum.inr a ∉ c m then (1 : ℤ) else 0 := by
      have hcard := (mem_powersetCard.mp (Fintype.mem_piFinset.mp hc m)).2
      have hsum : (∑ a : Fin r ⊕ Fin r, if a ∈ c m then (1 : ℤ) else 0) = r := by
        simp [sum_boole, hcard]
      rw [Fintype.sum_sum_type] at hsum
      have hflip :
          (∑ a : Fin r, if Sum.inr a ∈ c m then (1 : ℤ) else 0) +
            (∑ a : Fin r, if Sum.inr a ∉ c m then (1 : ℤ) else 0) = r := by
        rw [← sum_add_distrib]
        calc
          _ = ∑ _a : Fin r, (1 : ℤ) := sum_congr rfl fun a _ => by split_ifs <;> simp_all
          _ = r := by simp
      linarith only [hsum, hflip]
    have hmaps : ∀ c ∈ T, (left c, right c) ∈
        ((Fintype.piFinset (fun _ : Fin r => raikovStohrSet r i k) ×ˢ
          Fintype.piFinset (fun _ : Fin r => raikovStohrSet r i k)).filter
            (fun p => ∑ a, p.1 a = ∑ a, p.2 a)) := by
      intro c hc
      refine mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun a =>
        mem_image.mpr ⟨_, mem_univ _, rfl⟩, Fintype.mem_piFinset.mpr fun a =>
        mem_image.mpr ⟨_, mem_univ _, rfl⟩⟩, ?_⟩
      simp only [left, right, encode, decide_eq_true_eq]
      rw [sum_comm, sum_comm (s := (univ : Finset (Fin r)))]
      refine sum_congr rfl fun m _ => ?_
      have h (s : Fin r → Prop) [DecidablePred s] :
          (∑ a : Fin r, if s a then (2 : ℤ) ^ (r * m.val + i) else 0) =
            (∑ a : Fin r, if s a then (1 : ℤ) else 0) * (2 : ℤ) ^ (r * m.val + i) := by
        rw [sum_mul]
        exact sum_congr rfl fun a _ => by split_ifs <;> simp
      rw [h, h, hm c hc m]
    have hinj : Function.Injective (fun c => (left c, right c)) := by
      intro a b hab
      have hl (c : Fin r) := hInj (congrFun (congrArg Prod.fst hab) c)
      have hh (c : Fin r) := hInj (congrFun (congrArg Prod.snd hab) c)
      funext m
      ext z
      cases z with
      | inl c => exact decide_eq_decide.mp (congrFun (hl c) m)
      | inr c => simpa only [not_congr] using (not_iff_not.mp (decide_eq_decide.mp (congrFun (hh c) m)))
    have hT : T.card = (Nat.choose (2 * r) r) ^ k := by
      simp [T, Col, Fintype.card_piFinset_const, Fintype.card_sum, two_mul]
    rw [← hT]
    exact card_le_card_of_injOn _ hmaps hinj.injOn
  · intro a ha
    obtain ⟨b, _, rfl⟩ := mem_image.mp ha
    change 0 ≤ encode b ∧ encode b < _
    refine ⟨sum_nonneg (fun m _ => by split_ifs <;> positivity), ?_⟩
    let ex (m : Fin k) := r * m.val + i
    have he (m : Fin k) : ex m < r * k := by
      have h := Nat.mul_le_mul_left r (show m.val + 1 ≤ k by omega)
      simp only [Nat.mul_add, mul_one] at h
      dsimp [ex]
      omega
    have hinj : Function.Injective ex := by
      intro m n heq
      apply Fin.ext
      exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel heq)
    calc
      encode b ≤ ∑ m : Fin k, (2 : ℤ) ^ ex m :=
        sum_le_sum fun m _ => by dsimp [encode, ex]; split_ifs <;> first | exact le_rfl | positivity
      _ = ∑ e ∈ univ.image ex, (2 : ℤ) ^ e := by rw [sum_image hinj.injOn]
      _ ≤ ∑ e ∈ range (r * k), (2 : ℤ) ^ e :=
        sum_le_sum_of_subset_of_nonneg (by
          intro e he'
          obtain ⟨m, _, rfl⟩ := mem_image.mp he'
          exact mem_range.mpr (he m)) (fun _ _ _ => by positivity)
      _ < (2 : ℤ) ^ (r * k) := by
        have h := geom_sum_mul_add (1 : ℤ) (r * k)
        have heq : (∑ e ∈ range (r * k), (2 : ℤ) ^ e) + 1 = (2 : ℤ) ^ (r * k) := by
          simpa only [show (1 : ℤ) + 1 = 2 by norm_num, mul_one] using h
        omega

private lemma sum_char_freqSubgroup {p L j : ℕ} [NeZero p] (hp : 0 < p) (hj : j ≤ L)
    (a : ZMod (p ^ L)) :
    ∑ ξ ∈ freqSubgroup p L j, zmodChar (p ^ L) a ξ =
      if (a.val : ZMod (p ^ j)) = 0 then ((p ^ j : ℕ) : ℂ) else 0 := by
  let f : ZMod (p ^ j) → ZMod (p ^ L) := fun u => ((p ^ (L - j) * u.val : ℕ) : ZMod (p ^ L))
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ h
    have hpow : p ^ L = p ^ (L - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
    have hlt₁ : p ^ (L - j) * u₁.val < p ^ L := by
      apply (congrArg (fun M => _ < M) hpow).mpr
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt u₁) (pow_pos hp _)
    have hlt₂ : p ^ (L - j) * u₂.val < p ^ L := by
      apply (congrArg (fun M => _ < M) hpow).mpr
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt u₂) (pow_pos hp _)
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact ZMod.val_injective (p ^ j) (mul_left_cancel₀ (pow_pos hp _).ne' hval)
  have himg : Finset.univ.image f = freqSubgroup p L j := by
    ext ξ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_freqSubgroup_iff hp hj]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩
  have hchar : ∀ (a : ZMod (p ^ L)) (u : ZMod (p ^ j)),
      zmodChar (p ^ L) a (f u) = zmodChar (p ^ j) (a.val : ZMod (p ^ j)) u := by
    intro a u
    have hpow : p ^ L = p ^ (L - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
    have hlt : p ^ (L - j) * u.val < p ^ L := by
      apply (congrArg (fun M => _ < M) hpow).mpr
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt u) (pow_pos hp _)
    have hfval : (f u).val = p ^ (L - j) * u.val := ZMod.val_natCast_of_lt hlt
    unfold zmodChar
    rw [hfval, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨((a.val / p ^ j) * u.val : ℕ), ?_⟩
    have hdiv : a.val = (a.val % p ^ j) + p ^ j * (a.val / p ^ j) := by
      rw [add_comm]; exact (Nat.div_add_mod a.val (p ^ j)).symm
    have hval_mod : ((a.val : ZMod (p ^ j))).val = a.val % p ^ j := ZMod.val_natCast a.val
    have hpL_ne : ((p ^ L : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp L).ne'
    have hpj_ne : ((p ^ j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp j).ne'
    have hpow_c : ((p ^ L : ℕ) : ℂ) = ((p ^ (L - j) : ℕ) : ℂ) * ((p ^ j : ℕ) : ℂ) := by
      exact_mod_cast hpow
    have hdiv_c : (a.val : ℂ) = ((a.val % p ^ j : ℕ) : ℂ) + ((p ^ j : ℕ) : ℂ) * ((a.val / p ^ j : ℕ) : ℂ) := by
      exact_mod_cast hdiv
    rw [hval_mod]
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [hpow_c, hdiv_c]
    generalize h1 : ((p ^ j : ℕ) : ℂ) = q at hpj_ne ⊢
    generalize h2 : ((p ^ (L - j) : ℕ) : ℂ) = t
    have ht : t ≠ 0 := h2 ▸ Nat.cast_ne_zero.mpr (pow_pos hp (L - j)).ne'
    field_simp [hpj_ne, ht]
    ring
  rw [← himg, sum_image hf_inj.injOn]
  simp_rw [hchar]
  exact sum_zmodChar_orthog _

section DigitEnergy

variable {p k r : ℕ} [NeZero p]

private def boxFreq (e : Fin r → ℕ) : Finset (ProdGroup p k r) :=
  Fintype.piFinset (fun c => freqSubgroup p k (e c))

private noncomputable def productChar (a ξ : ProdGroup p k r) : ℂ :=
  ∏ c, zmodChar (p ^ k) (a c) (ξ c)

private lemma productChar_add (a b ξ : ProdGroup p k r) :
    productChar (a + b) ξ = productChar a ξ * productChar b ξ := by
  simp only [productChar, Pi.add_apply, zmodChar_add_left, prod_mul_distrib]

private lemma productChar_sum {ι : Type*} (s : Finset ι) (a : ι → ProdGroup p k r)
    (ξ : ProdGroup p k r) : productChar (∑ i ∈ s, a i) ξ = ∏ i ∈ s, productChar (a i) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [productChar, zmodChar_zero_left]
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, productChar_add, ih]

private lemma productChar_conj (a ξ : ProdGroup p k r) :
    starRingEnd ℂ (productChar a ξ) = productChar (-a) ξ := by
  simp only [productChar, map_prod, Pi.neg_apply, zmodChar_conj]

private lemma card_boxFreq (hp : 0 < p) (e : Fin r → ℕ) (he : ∀ c, e c ≤ k) :
    (boxFreq (p := p) (k := k) e).card = ∏ c, p ^ e c := by
  simp only [boxFreq, Fintype.card_piFinset, card_freqSubgroup hp (he _)]

private lemma sum_productChar_box (hp : 0 < p) (e : Fin r → ℕ) (he : ∀ c, e c ≤ k)
    (a : ProdGroup p k r) :
    ∑ ξ ∈ boxFreq e, productChar a ξ =
      if ∀ c, ((a c).val : ZMod (p ^ e c)) = 0 then ((boxFreq (p := p) (k := k) e).card : ℂ) else 0 := by
  classical
  simp only [boxFreq, productChar, ← Finset.prod_univ_sum]
  simp_rw [sum_char_freqSubgroup hp (he _)]
  by_cases hh : ∀ c, ((a c).val : ZMod (p ^ e c)) = 0
  · rw [if_pos hh]
    simp only [hh, if_true, ← Nat.cast_prod, Fintype.card_piFinset, card_freqSubgroup hp (he _)]
  · obtain ⟨c, hc⟩ := not_forall.mp hh
    rw [if_neg hh]
    exact prod_eq_zero (mem_univ c) (if_neg hc)

private noncomputable def boxTrig (D : Finset (ProdGroup p k r)) (ξ : ProdGroup p k r) : ℂ :=
  ∑ a ∈ D, productChar a ξ

private lemma box_parseval (hp : 0 < p) (e : Fin r → ℕ) (he : ∀ c, e c ≤ k)
    (D : Finset (ProdGroup p k r)) (m : ℕ) :
    letI : DecidablePred (fun z : (Fin m → ProdGroup p k r) × (Fin m → ProdGroup p k r) =>
      ∀ c, (((∑ i, z.1 i - ∑ i, z.2 i : ProdGroup p k r) c).val : ZMod (p ^ e c)) = 0) :=
      Classical.decPred _
    ∑ ξ ∈ boxFreq e, (‖boxTrig D ξ‖ ^ 2) ^ m =
      ((boxFreq (p := p) (k := k) e).card : ℝ) *
        (((Fintype.piFinset (fun _ : Fin m => D) ×ˢ Fintype.piFinset (fun _ : Fin m => D)).filter
          (fun z => ∀ c, (((∑ i, z.1 i - ∑ i, z.2 i : ProdGroup p k r) c).val : ZMod (p ^ e c)) = 0)).card : ℝ) := by
  classical
  let T := Fintype.piFinset (fun _ : Fin m => D)
  let diff (z : (Fin m → ProdGroup p k r) × (Fin m → ProdGroup p k r)) : ProdGroup p k r :=
    (∑ i, z.1 i) - (∑ i, z.2 i)
  have hterm (ξ : ProdGroup p k r) :
      (((‖boxTrig D ξ‖ ^ 2) ^ m : ℝ) : ℂ) =
        ∑ z ∈ T ×ˢ T, productChar (diff z) ξ := by
    have hsq : ((‖boxTrig D ξ‖ ^ 2 : ℝ) : ℂ) = boxTrig D ξ * starRingEnd ℂ (boxTrig D ξ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_abs, Complex.norm_eq_abs]
    have hleft : (boxTrig D ξ) ^ m = ∑ f ∈ T, productChar (∑ i, f i) ξ := by
      rw [boxTrig, sum_pow']
      exact sum_congr rfl fun f _ => (productChar_sum univ f ξ).symm
    have hright : (starRingEnd ℂ (boxTrig D ξ)) ^ m =
        ∑ g ∈ T, productChar (-(∑ i, g i)) ξ := by
      rw [boxTrig, map_sum]
      simp_rw [productChar_conj]
      rw [sum_pow']
      exact sum_congr rfl fun g _ => by
        rw [← sum_neg_distrib, productChar_sum]
    rw [Complex.ofReal_pow, hsq, mul_pow, hleft, hright, sum_mul_sum, ← sum_product']
    exact sum_congr rfl fun z _ => by dsimp only [diff]; rw [sub_eq_add_neg, productChar_add]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [hterm]
  rw [sum_comm]
  simp_rw [sum_productChar_box hp e he]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  apply congrArg Finset.card
  ext z
  simp [T, diff]

private lemma full_box_parseval (hp : 0 < p) (D : Finset (ProdGroup p k r)) :
    ∑ ξ : ProdGroup p k r, (‖boxTrig D ξ‖ ^ 2) ^ r =
      ((p : ℝ) ^ k) ^ r * (energy r D : ℝ) := by
  classical
  have h := box_parseval hp (fun _ : Fin r => k) (fun _ => le_rfl) D r
  rw [card_boxFreq hp _ (fun _ => le_rfl)] at h
  have htop : boxFreq (p := p) (k := k) (fun _ : Fin r => k) = univ := by
    ext ξ
    simp [boxFreq, Fintype.mem_piFinset, freqSubgroup, ZMod.natCast_self]
  rw [htop] at h
  rw [energy_eq_card_pairs]
  push_cast at h
  simpa [ZMod.natCast_zmod_val, sub_eq_zero, funext_iff] using h

private def digitFreq (j : ℕ) (c : Fin r) : ℕ :=
  if c.val = 0 then j else j + 1

private lemma card_digitFreq (hp : 0 < p) {j : ℕ} (hj : j < k) (hr : 0 < r) :
    ((boxFreq (p := p) (k := k) (digitFreq (r := r) j)).card : ℝ) =
      (p : ℝ) ^ (r - 1) * ((p : ℝ) ^ j) ^ r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [card_boxFreq hp _ (fun c => by unfold digitFreq; split_ifs <;> omega), Fin.prod_univ_succ]
  simp [digitFreq, pow_succ', mul_pow, mul_left_comm, mul_comm]

private lemma digit_box_mass (hp : Nat.Prime p) (hr : 0 < r) (ω : DigitTable p k r)
    {j : ℕ} (hj : j < k) :
    ∑ ξ ∈ boxFreq (digitFreq j), ‖boxTrig (digitGraph hp.pos ω) ξ‖ ^ 2 =
      (p : ℝ) ^ (r - 1) * ((p : ℝ) ^ j) ^ (r - 1) * ((p : ℝ) ^ k) ^ 2 := by
  classical
  let D := digitGraph hp.pos ω
  let e := digitFreq (r := r) j
  have he (c : Fin r) : e c ≤ k := by dsimp [e, digitFreq]; split_ifs <;> omega
  have h := box_parseval hp.pos e he D 1
  simp only [pow_one, Fin.sum_univ_one] at h
  let T := Fintype.piFinset (fun _ : Fin 1 => D)
  let tests (a b : Fin (p ^ k)) : Prop :=
    ∀ c, ((((pointOfParam hp.pos ω a - pointOfParam hp.pos ω b) c).val : ℕ) : ZMod (p ^ e c)) = 0
  have htest (a b) : tests a b ↔ a.val % p ^ j = b.val % p ^ j := by
    have hcoord (c : Fin r) :
        (((pointOfParam hp.pos ω a - pointOfParam hp.pos ω b) c).val : ZMod (p ^ e c)) =
          ZMod.castHom (Nat.pow_dvd_pow p (he c)) (ZMod (p ^ e c)) (pointOfParam hp.pos ω a c) -
          ZMod.castHom (Nat.pow_dvd_pow p (he c)) (ZMod (p ^ e c)) (pointOfParam hp.pos ω b c) := by
      rw [← map_sub, ← Pi.sub_apply, ZMod.castHom_apply, ZMod.cast_eq_val]
    have hproj (c : Fin r) :
        (((pointOfParam hp.pos ω a - pointOfParam hp.pos ω b) c).val : ZMod (p ^ e c)) = 0 ↔
        (if hc : c.val = 0 then (a.val : ZMod (p ^ e c))
          else (evalCoord hp.pos (ω ⟨c.val - 1, by omega⟩) a.val : ZMod (p ^ e c))) =
        (if hc : c.val = 0 then (b.val : ZMod (p ^ e c))
          else (evalCoord hp.pos (ω ⟨c.val - 1, by omega⟩) b.val : ZMod (p ^ e c))) := by
      rw [hcoord, sub_eq_zero]
      simp only [pointOfParam]
      split_ifs <;> simp only [map_natCast]
    constructor
    · intro hab
      have h0 := (hproj ⟨0, hr⟩).mp (hab ⟨0, hr⟩)
      change (a.val : ZMod (p ^ j)) = (b.val : ZMod (p ^ j)) at h0
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h0
    · intro hab c
      apply (hproj c).mpr
      by_cases hc : c.val = 0
      · simp only [hc, dite_true]
        rw [show e c = j from if_pos hc]
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hab
      · simp only [hc, dite_false]
        rw [show e c = j + 1 from if_neg hc]
        exact evalCoordPrefix_zmod_eq_of_mod_eq hp.pos _ hab
  let U := (univ : Finset (Fin (p ^ k) × Fin (p ^ k))).filter
    (fun z => z.1.val % p ^ j = z.2.val % p ^ j)
  have hu : U.card = p ^ k * p ^ (k - j) := by
    let f (a : Fin (p ^ k)) (u : Fin (p ^ (k - j))) : Fin (p ^ k) :=
      ⟨a.val % p ^ j + p ^ j * u.val, by
        have h1 := Nat.mod_lt a.val (pow_pos hp.pos j)
        have h2 := Nat.mul_le_mul_left (p ^ j) (show u.val + 1 ≤ p ^ (k - j) by omega)
        rw [Nat.mul_add, mul_one, ← pow_add, Nat.add_sub_of_le hj.le] at h2
        omega⟩
    have hm (a u) : (f a u).val % p ^ j = a.val % p ^ j := by simp [f, Nat.add_mul_mod_self_left]
    calc
      U.card = (univ : Finset (Fin (p ^ k) × Fin (p ^ (k - j)))).card := by
        symm
        refine card_bij (fun z _ => (z.1, f z.1 z.2)) ?_ ?_ ?_
        · intro z _
          exact mem_filter.mpr ⟨mem_univ _, (hm z.1 z.2).symm⟩
        · rintro ⟨a, u⟩ _ ⟨b, v⟩ _ hab
          obtain rfl : a = b := congrArg Prod.fst hab
          congr 1
          apply Fin.ext
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (Nat.add_left_cancel
            (congrArg (fun z => z.2.val) hab))
        · rintro ⟨a, b⟩ hb
          have hb' := (mem_filter.mp hb).2
          have hlt : b.val / p ^ j < p ^ (k - j) := by
            rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), mul_comm, ← pow_add, Nat.add_sub_of_le hj.le]
            exact b.isLt
          refine ⟨(a, ⟨b.val / p ^ j, hlt⟩), mem_univ _, Prod.ext rfl (Fin.ext ?_)⟩
          change a.val % p ^ j = b.val % p ^ j at hb'
          change a.val % p ^ j + p ^ j * (b.val / p ^ j) = b.val
          rw [hb', Nat.mod_add_div]
      _ = _ := by simp
  have hcount : ((T ×ˢ T).filter (fun z => ∀ c,
        ((((z.1 0 - z.2 0 : ProdGroup p k r) c).val : ℕ) : ZMod (p ^ e c)) = 0)).card = U.card := by
    symm
    let f (a : Fin (p ^ k)) : Fin 1 → ProdGroup p k r := fun _ => pointOfParam hp.pos ω a
    refine card_bij (fun z _ => (f z.1, f z.2)) ?_ ?_ ?_
    · intro z hz
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, (htest z.1 z.2).mpr (mem_filter.mp hz).2⟩
      · exact Fintype.mem_piFinset.mpr (fun _ => mem_image.mpr ⟨_, mem_univ _, rfl⟩)
      · exact Fintype.mem_piFinset.mpr (fun _ => mem_image.mpr ⟨_, mem_univ _, rfl⟩)
    · intro a _ b _ hab
      exact Prod.ext
        (pointOfParam_injective hp.pos hr ω (congrFun (congrArg Prod.fst hab) 0))
        (pointOfParam_injective hp.pos hr ω (congrFun (congrArg Prod.snd hab) 0))
    · rintro ⟨a, b⟩ hab
      have ht := mem_product.mp (mem_filter.mp hab).1
      obtain ⟨u, _, hu⟩ := mem_image.mp (Fintype.mem_piFinset.mp ht.1 0)
      obtain ⟨v, _, hv⟩ := mem_image.mp (Fintype.mem_piFinset.mp ht.2 0)
      have heq : (f u, f v) = (a, b) := Prod.ext
        (funext fun c => by simpa [f, Subsingleton.elim c 0] using hu)
        (funext fun c => by simpa [f, Subsingleton.elim c 0] using hv)
      refine ⟨(u, v), mem_filter.mpr ⟨mem_univ _, (htest u v).mp ?_⟩, heq⟩
      simpa only [tests, hu, hv] using (mem_filter.mp hab).2
  change (∑ ξ ∈ boxFreq e, ‖boxTrig D ξ‖ ^ 2) = _
  rw [h, hcount, hu, card_digitFreq hp.pos hj hr]
  push_cast
  have hpow : (p : ℝ) ^ j * (p : ℝ) ^ (k - j) = (p : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hj.le]
  rw [show ((p : ℝ) ^ j) ^ r = ((p : ℝ) ^ j) ^ (r - 1) * (p : ℝ) ^ j by
    conv_lhs => rw [show r = r - 1 + 1 by omega, pow_succ]]
  calc
    _ = (p : ℝ) ^ (r - 1) * ((p : ℝ) ^ j) ^ (r - 1) *
        ((p : ℝ) ^ j * (p : ℝ) ^ (k - j)) * (p : ℝ) ^ k := by ring
    _ = _ := by rw [hpow]; ring

private lemma digit_energy_lower_bound (hp : Nat.Prime p) (hpr : r < p)
    (hr : 2 ≤ r) (hk : 3 ≤ k) (ω : DigitTable p k r) :
    ((k - 2 : ℕ) : ℝ) / 4 * (p : ℝ) ^ (r - 1) * ((p ^ k : ℕ) : ℝ) ^ r ≤
      (energy r (digitGraph hp.pos ω) : ℝ) := by
  classical
  let F (j : ℕ) := boxFreq (p := p) (k := k) (digitFreq (r := r) j)
  let D := digitGraph hp.pos ω
  let f (ξ : ProdGroup p k r) := ‖boxTrig D ξ‖ ^ 2
  let Q := (p : ℝ) ^ (r - 1)
  let N := (p : ℝ) ^ k
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hQ : 0 < Q := pow_pos hp0 _
  have hN : 0 < N := pow_pos hp0 _
  have hf (ξ) : 0 ≤ f ξ := sq_nonneg _
  have hmono (j : ℕ) : F j ⊆ F (j + 1) := by
    intro ξ hξ
    apply Fintype.mem_piFinset.mpr
    intro c
    exact freqSubgroup_mono (by unfold digitFreq; split_ifs <;> omega)
      (Fintype.mem_piFinset.mp hξ c)
  have h4r : (4 : ℝ) * r ≤ 3 * Q := by
    by_cases h2 : r = 2
    · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
      subst r
      dsimp [Q]
      norm_num
      linarith
    · have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
      have hrp : (r : ℝ) ≤ p := by exact_mod_cast hpr.le
      have hQ2 : (p : ℝ) ^ 2 ≤ Q := pow_le_pow_right₀ hp1 (by omega)
      nlinarith only [mul_nonneg (show 0 ≤ (p : ℝ) - 4 by linarith) hp0.le, hQ2, hrp, hp4]
  let γ := 1 - 1 / Q
  have hγ : 0 ≤ γ := by
    have h := one_le_pow₀ hp1 (n := r - 1)
    exact sub_nonneg.mpr ((div_le_iff₀ hQ).mpr (by simpa [Q] using h))
  have hγr : (1 : ℝ) / 4 ≤ γ ^ r := by
    refine le_trans ?_ (one_add_mul_sub_le_pow (a := γ) (by linarith) r)
    have hh : (r : ℝ) / Q ≤ 3 / 4 := (div_le_iff₀ hQ).mpr (by linarith only [h4r])
    dsimp only [γ]
    nlinarith only [hh, show (r : ℝ) * (1 / Q) = (r : ℝ) / Q by ring]
  have hstep (j : ℕ) (hj : j + 1 < k) :
      1 / 4 * Q * N ^ (2 * r) ≤ ∑ ξ ∈ F (j + 1) \ F j, f ξ ^ r := by
    let a := (p : ℝ) ^ (j + 1)
    have ha : 0 < a := pow_pos hp0 _
    have hsize : ((F (j + 1)).card : ℝ) = Q * a ^ r := card_digitFreq hp.pos hj (by omega)
    have hmass (m : ℕ) (hm : m < k) :
        (∑ ξ ∈ F m, f ξ) = Q * ((p : ℝ) ^ m) ^ (r - 1) * N ^ 2 :=
      digit_box_mass hp (by omega) ω hm
    have hm0 := hmass j (by omega)
    have hm1 := hmass (j + 1) hj
    have hh := sum_sdiff (f := f) (hmono j)
    rw [hm0, hm1] at hh
    have heq : a ^ (r - 1) = ((p : ℝ) ^ j) ^ (r - 1) * Q := by
      simp [a, Q, pow_succ, mul_pow]
    have hsum : (∑ ξ ∈ F (j + 1) \ F j, f ξ) = γ * (Q * a ^ (r - 1) * N ^ 2) := by
      rw [show (p : ℝ) ^ (j + 1) = a from rfl, heq] at hh
      rw [heq]
      dsimp [γ]
      field_simp [hQ.ne']
      linear_combination Q * hh
    have hc : (((F (j + 1) \ F j).card : ℕ) : ℝ) ≤ Q * a ^ r := by
      rw [← hsize]
      exact_mod_cast card_le_card sdiff_subset
    have hpow := sum_pow_le_card_pow_mul (F (j + 1) \ F j) f (fun ξ _ => hf ξ)
      (show 1 ≤ r by omega)
    have hbound :
        (γ * (Q * a ^ (r - 1) * N ^ 2)) ^ r ≤
          (Q * a ^ r) ^ (r - 1) * ∑ ξ ∈ F (j + 1) \ F j, f ξ ^ r := by
      rw [← hsum]
      exact hpow.trans (by gcongr)
    have hsplit : Q ^ r = Q ^ (r - 1) * Q := by
      conv_lhs => rw [show r = r - 1 + 1 by omega, pow_succ]
    have hdiv : γ ^ r * Q * N ^ (2 * r) ≤ ∑ ξ ∈ F (j + 1) \ F j, f ξ ^ r := by
      have hcanc : 0 < (Q * a ^ r) ^ (r - 1) := pow_pos (mul_pos hQ (pow_pos ha _)) _
      refine le_of_mul_le_mul_left ?_ hcanc
      calc
        _ = (γ * (Q * a ^ (r - 1) * N ^ 2)) ^ r := by
          simp only [mul_pow, ← pow_mul, Nat.mul_comm r (r - 1), hsplit]
          ring
        _ ≤ _ := hbound
    exact (by gcongr : 1 / 4 * Q * N ^ (2 * r) ≤ γ ^ r * Q * N ^ (2 * r)).trans hdiv
  have htotal (j : ℕ) (hj : j < k) :
      (j : ℝ) * (1 / 4 * Q * N ^ (2 * r)) ≤ ∑ ξ ∈ F j, f ξ ^ r := by
    induction j with
    | zero => simpa using sum_nonneg (s := F 0) (fun ξ _ => pow_nonneg (hf ξ) r)
    | succ j ih =>
      rw [← sum_sdiff (f := fun ξ => f ξ ^ r) (hmono j), Nat.cast_succ, add_mul, one_mul, add_comm]
      exact add_le_add (hstep j hj) (ih (by omega))
  have hall := (htotal (k - 1) (by omega)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ξ _ _ => pow_nonneg (hf ξ) r))
  have hfou : ∑ ξ : ProdGroup p k r, f ξ ^ r = N ^ r * (energy r D : ℝ) :=
    full_box_parseval hp.pos D
  rw [hfou] at hall
  have hm : ((k - 2 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show k - 2 ≤ k - 1 by omega)
  apply le_of_mul_le_mul_left _ (pow_pos hN r)
  calc
    _ = ((k - 2 : ℕ) : ℝ) * (1 / 4 * Q * N ^ (2 * r)) := by
      simp only [Nat.cast_pow, ← pow_add, two_mul, Q, N]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hm (by positivity)).trans hall

end DigitEnergy

/-- The total energy over digit tables has the stated first-moment lower bound.
The nested frequency boxes give the same lower bound for every digit table. -/
theorem first_moment_lower_bound {p k r : ℕ} (hp : Nat.Prime p) (hpr : r < p)
    (hr : 2 ≤ r) (hk : 3 ≤ k) :
    ((k - 2 : ℕ) : ℝ) / 4 * (p : ℝ) ^ (r - 1) * ((p ^ k : ℕ) : ℝ) ^ r *
        (Fintype.card (DigitTable p k r) : ℝ) ≤
      ∑ ω : DigitTable p k r, (energy r (digitGraph hp.pos ω) : ℝ) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  calc
    _ = ∑ _ω : DigitTable p k r, ((k - 2 : ℕ) : ℝ) / 4 * (p : ℝ) ^ (r - 1) *
        ((p ^ k : ℕ) : ℝ) ^ r := by rw [sum_const, nsmul_eq_mul, card_univ, mul_comm]
    _ ≤ _ := sum_le_sum fun ω _ => digit_energy_lower_bound hp hpr hr hk ω

/-- Positivity of the Raikov–Stöhr excess exponent `c_r = log(choose(2r, r)) / (r log 2) - 1`
and its exact identity `choose(2r, r)^k = (2^{rk})^{1 + c_r}`. -/
theorem raikov_stohr_exponent_pos {r : ℕ} (hr : 2 ≤ r) :
    let c_r : ℝ := Real.log (Nat.choose (2 * r) r : ℝ) / ((r : ℝ) * Real.log 2) - 1
    0 < c_r ∧ ∀ k : ℕ, ((Nat.choose (2 * r) r : ℝ) ^ k) =
      (((2 : ℝ) ^ (r * k)) ^ (1 + c_r)) := by
  intro c_r
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hchoose_gt : 2 ^ r < Nat.choose (2 * r) r := by
    have hstrict : ∀ r' : ℕ, 2 ≤ r' → 2 ^ r' < Nat.choose (2 * r') r' := by
      intro r' hr'
      induction r' with
      | zero => omega
      | succ n ih =>
        by_cases hn : n ≤ 1
        · interval_cases n <;> first | omega | decide
        · have hprev := ih (by omega)
          have hstep : Nat.choose (2 * (n + 1)) (n + 1) * (n + 1) =
              Nat.choose (2 * n) n * (2 * (2 * n + 1)) := by
            have hA : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
              simpa [show 2 * n + 1 - n = n + 1 by omega] using
                Nat.choose_symm (show n ≤ 2 * n + 1 by omega)
            have hC : Nat.choose (2 * n + 2) (n + 1) =
                Nat.choose (2 * n + 1) n + Nat.choose (2 * n + 1) (n + 1) :=
              Nat.choose_succ_succ (2 * n + 1) n
            have hD : Nat.choose (2 * n + 1) n * (n + 1) =
                Nat.choose (2 * n) n * (2 * n + 1) := by
              have h := Nat.choose_mul_succ_eq (2 * n) n
              rw [show 2 * n + 1 - n = n + 1 by omega] at h
              linarith
            have heq : 2 * (n + 1) = 2 * n + 2 := by ring
            rw [heq, hC, hA]
            linarith
          have hmul : 2 ^ (n + 1) * (n + 1) < Nat.choose (2 * (n + 1)) (n + 1) * (n + 1) := by
            rw [hstep, pow_succ]
            nlinarith
          exact Nat.lt_of_mul_lt_mul_right hmul
    exact hstrict r hr
  have hchoose_pos : (0 : ℝ) < (Nat.choose (2 * r) r : ℝ) := by
    exact_mod_cast (show 0 < Nat.choose (2 * r) r by
      exact lt_trans (pow_pos (by omega) r) hchoose_gt)
  have h2r_lt : (2 : ℝ) ^ r < (Nat.choose (2 * r) r : ℝ) := by exact_mod_cast hchoose_gt
  have hlog_lt : (r : ℝ) * Real.log 2 < Real.log (Nat.choose (2 * r) r : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by positivity) h2r_lt
  constructor
  · have : 1 < Real.log (Nat.choose (2 * r) r : ℝ) / ((r : ℝ) * Real.log 2) :=
      (one_lt_div (by positivity)).mpr hlog_lt
    dsimp only [c_r]
    linarith
  · intro k
    have h1c : 1 + c_r = Real.log (Nat.choose (2 * r) r : ℝ) / ((r : ℝ) * Real.log 2) := by
      dsimp only [c_r]; ring
    rw [h1c, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (r * k)),
      Real.log_pow, Nat.cast_mul, ← Real.rpow_natCast,
      Real.rpow_def_of_pos hchoose_pos]
    congr 1
    field_simp [hr_pos.ne', hlog2.ne']
    ring

end Erdos1192
