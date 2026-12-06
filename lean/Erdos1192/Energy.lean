import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Erdos1192

section GeneralGroup

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Number of ordered `j`-tuples in `D` summing to `t`. -/
def repCount (j : ℕ) (D : Finset G) (t : G) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin j => D)).filter (fun f => ∑ i : Fin j, f i = t)).card

/-- The `j`-fold additive energy `E_j(D) = ∑_t R_{j,D}(t)^2`. -/
def energy (j : ℕ) (D : Finset G) : ℕ :=
  ∑ t ∈ (Fintype.piFinset (fun _ : Fin j => D)).image (fun f => ∑ i : Fin j, f i),
    (repCount j D t) ^ 2

lemma repCount_eq_zero_of_not_mem_image {j : ℕ} {D : Finset G} {t : G}
    (ht : t ∉ (Fintype.piFinset (fun _ : Fin j => D)).image (fun f => ∑ i : Fin j, f i)) :
    repCount j D t = 0 := by
  rw [repCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f hf hsum
  exact ht (Finset.mem_image.mpr ⟨f, hf, hsum⟩)

lemma energy_eq_sum_superset {j : ℕ} {D : Finset G} {S : Finset G}
    (hS : (Fintype.piFinset (fun _ : Fin j => D)).image (fun f => ∑ i : Fin j, f i) ⊆ S) :
    energy j D = ∑ t ∈ S, (repCount j D t) ^ 2 := by
  unfold energy
  refine Finset.sum_subset hS ?_
  intro t _ ht
  rw [repCount_eq_zero_of_not_mem_image ht, zero_pow two_ne_zero]

lemma energy_eq_card_pairs (j : ℕ) (D : Finset G) :
    energy j D =
      ((Fintype.piFinset (fun _ : Fin j => D) ×ˢ Fintype.piFinset (fun _ : Fin j => D)).filter
        (fun p => ∑ i : Fin j, p.1 i = ∑ i : Fin j, p.2 i)).card := by
  classical
  let P := Fintype.piFinset (fun _ : Fin j => D)
  let σ : (Fin j → G) → G := fun f => ∑ i : Fin j, f i
  have h1 :
      ((P ×ˢ P).filter (fun p => σ p.1 = σ p.2)).card
        = ∑ t ∈ P.image σ, ((P ×ˢ P).filter (fun p => σ p.1 = t ∧ σ p.2 = t)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, heq⟩
        exact ⟨σ p.1, ⟨p.1, hp1, rfl⟩, ⟨hp1, hp2⟩, rfl, heq.symm⟩
      · rintro ⟨t, _, ⟨hp1, hp2⟩, h1, h2⟩
        exact ⟨⟨hp1, hp2⟩, h1.trans h2.symm⟩
    · intro t1 _ t2 _ hne
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact hne (hp1.2.1.symm.trans hp2.2.1)
  rw [h1]
  unfold energy repCount
  refine Finset.sum_congr rfl ?_
  intro t _
  have hprod :
      (P ×ˢ P).filter (fun p => σ p.1 = t ∧ σ p.2 = t)
        = (P.filter (fun f => σ f = t)) ×ˢ (P.filter (fun f => σ f = t)) := by
    ext p
    simp [Finset.mem_filter, Finset.mem_product, and_assoc, and_left_comm]
  rw [hprod, Finset.card_product, sq]

lemma energy_mono {j : ℕ} {D₁ D₂ : Finset G} (h : D₁ ⊆ D₂) :
    energy j D₁ ≤ energy j D₂ := by
  rw [energy_eq_card_pairs, energy_eq_card_pairs]
  refine Finset.card_le_card ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
  exact ⟨⟨fun i => h (hp.1.1 i), fun i => h (hp.1.2 i)⟩, hp.2⟩

lemma energy_one (D : Finset G) : energy 1 D = D.card := by
  rw [energy_eq_card_pairs]
  refine Finset.card_bij (fun p _ => p.1 0) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp
    exact hp.1.1 0
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Fin.sum_univ_one] at hp₁ hp₂
    ext i
    · fin_cases i; exact heq
    · fin_cases i; exact hp₁.2.symm.trans (heq.trans hp₂.2)
  · intro a ha
    refine ⟨(fun _ => a, fun _ => a), ?_, rfl⟩
    simp [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, ha]

lemma energy_translate (j : ℕ) (D : Finset G) (c : G) :
    energy j (D.image (· + c)) = energy j D := by
  rw [energy_eq_card_pairs, energy_eq_card_pairs]
  refine Finset.card_bij
    (fun p _ => (fun i => p.1 i - c, fun i => p.2 i - c)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_image] at hp ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      rcases hp.1.1 i with ⟨a, ha, heq⟩
      rw [← heq]; simpa using ha
    · intro i
      rcases hp.1.2 i with ⟨a, ha, heq⟩
      rw [← heq]; simpa using ha
    · simp only [Finset.sum_sub_distrib, hp.2]
  · intro p₁ _ p₂ _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    ext i
    · have := congrFun h1 i; exact sub_left_inj.mp this
    · have := congrFun h2 i; exact sub_left_inj.mp this
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp
    refine ⟨(fun i => p.1 i + c, fun i => p.2 i + c), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_image, Finset.sum_add_distrib, hp.2, and_true]
      exact ⟨fun i => ⟨p.1 i, hp.1.1 i, rfl⟩, fun i => ⟨p.2 i, hp.1.2 i, rfl⟩⟩
    · ext i <;> simp

lemma energy_map_addEquiv {H : Type*} [AddCommGroup H] [DecidableEq H]
    (j : ℕ) (D : Finset G) (e : G ≃+ H) :
    energy j (D.image e) = energy j D := by
  rw [energy_eq_card_pairs, energy_eq_card_pairs]
  refine Finset.card_bij
    (fun p _ => (fun i => e.symm (p.1 i), fun i => e.symm (p.2 i))) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_image] at hp ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i; rcases hp.1.1 i with ⟨a, ha, heq⟩; rw [← heq]; simpa using ha
    · intro i; rcases hp.1.2 i with ⟨a, ha, heq⟩; rw [← heq]; simpa using ha
    · rw [← map_sum, ← map_sum, hp.2]
  · intro p₁ _ p₂ _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    ext i
    · exact e.symm.injective (congrFun h1 i)
    · exact e.symm.injective (congrFun h2 i)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp
    refine ⟨(fun i => e (p.1 i), fun i => e (p.2 i)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_image]
      refine ⟨⟨fun i => ⟨p.1 i, hp.1.1 i, rfl⟩, fun i => ⟨p.2 i, hp.1.2 i, rfl⟩⟩, ?_⟩
      rw [← map_sum, ← map_sum, hp.2]
    · ext i <;> simp

/-- Shift Cauchy–Schwarz inequality (equation (1) in the paper):
    `∑_t R_{j,D}(t) R_{j,D}(t - u) ≤ E_j(D)`. -/
lemma sum_repCount_mul_shift_le (j : ℕ) (D : Finset G) (u : G) (S : Finset G) :
    ∑ t ∈ S, repCount j D t * repCount j D (t - u) ≤ energy j D := by
  let I := (Fintype.piFinset (fun _ : Fin j => D)).image (fun f => ∑ i : Fin j, f i)
  let U := S ∪ I ∪ I.image (· + u)
  have h1 : 2 * ∑ t ∈ S, repCount j D t * repCount j D (t - u)
      ≤ ∑ t ∈ U, (repCount j D t ^ 2 + repCount j D (t - u) ^ 2) := by
    calc
      2 * ∑ t ∈ S, repCount j D t * repCount j D (t - u)
          = ∑ t ∈ S, 2 * (repCount j D t * repCount j D (t - u)) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ t ∈ S, (repCount j D t ^ 2 + repCount j D (t - u) ^ 2) := by
            refine Finset.sum_le_sum fun t _ => ?_
            nlinarith [sq_nonneg ((repCount j D t : ℤ) - repCount j D (t - u))]
      _ ≤ ∑ t ∈ U, (repCount j D t ^ 2 + repCount j D (t - u) ^ 2) := by
            refine Finset.sum_le_sum_of_subset ?_
            exact Finset.subset_union_left.trans Finset.subset_union_left
  have hI1 : I ⊆ U := Finset.subset_union_right.trans Finset.subset_union_left
  have hI2 : I ⊆ U.image (· - u) := by
    intro x hx
    rw [Finset.mem_image]
    refine ⟨x + u, Finset.subset_union_right (Finset.mem_image_of_mem _ hx), add_sub_cancel_right x u⟩
  have hsum1 : ∑ t ∈ U, repCount j D t ^ 2 = energy j D :=
    (energy_eq_sum_superset hI1).symm
  have hsum2 : ∑ t ∈ U, repCount j D (t - u) ^ 2 = energy j D := by
    have hinj : Set.InjOn (fun t : G => t - u) (U : Set G) := fun a _ b _ hab => sub_left_inj.mp hab
    have hEq := Finset.sum_image (f := fun t => repCount j D t ^ 2) hinj
    rw [← hEq]
    exact (energy_eq_sum_superset hI2).symm
  rw [Finset.sum_add_distrib, hsum1, hsum2] at h1
  omega

/-- Pairs with fixed difference `u` are bounded by `E_j(D)`. -/
lemma card_pairs_shift_le (j : ℕ) (D : Finset G) (u : G) :
    ((Fintype.piFinset (fun _ : Fin j => D) ×ˢ Fintype.piFinset (fun _ : Fin j => D)).filter
      (fun p => ∑ i : Fin j, p.1 i - ∑ i : Fin j, p.2 i = u)).card ≤ energy j D := by
  classical
  let P := Fintype.piFinset (fun _ : Fin j => D)
  let σ : (Fin j → G) → G := fun f => ∑ i : Fin j, f i
  have hcard :
      ((P ×ˢ P).filter (fun p => σ p.1 - σ p.2 = u)).card
        = ∑ t ∈ P.image σ, repCount j D t * repCount j D (t - u) := by
    have hbi :
        ((P ×ˢ P).filter (fun p => σ p.1 - σ p.2 = u)).card
          = ∑ t ∈ P.image σ, ((P ×ˢ P).filter (fun p => σ p.1 = t ∧ σ p.2 = t - u)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
        constructor
        · rintro ⟨⟨hp1, hp2⟩, hsub⟩
          refine ⟨σ p.1, ⟨p.1, hp1, rfl⟩, ⟨hp1, hp2⟩, rfl, ?_⟩
          rw [← hsub, sub_sub_cancel]
        · rintro ⟨t, _, ⟨hp1, hp2⟩, h1, h2⟩
          refine ⟨⟨hp1, hp2⟩, ?_⟩
          rw [h1, h2, sub_sub_cancel]
      · intro t1 _ t2 _ hne
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2
        exact hne (hp1.2.1.symm.trans hp2.2.1)
    rw [hbi]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hprod :
        (P ×ˢ P).filter (fun p => σ p.1 = t ∧ σ p.2 = t - u)
          = (P.filter (fun f => σ f = t)) ×ˢ (P.filter (fun f => σ f = t - u)) := by
      ext p
      simp [Finset.mem_filter, Finset.mem_product, and_assoc, and_left_comm]
    rw [hprod, Finset.card_product]
    rfl
  rw [hcard]
  exact sum_repCount_mul_shift_le j D u (P.image σ)

end GeneralGroup

section FourierUnion

/-- Additive character `e(a * ξ / M)` on `ZMod M`. -/
noncomputable def zmodChar (M : ℕ) (a ξ : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val * ξ.val : ℕ) : ℂ) / (M : ℂ))

lemma zmodChar_zero_left (M : ℕ) (ξ : ZMod M) : zmodChar M 0 ξ = 1 := by
  simp [zmodChar]

lemma zmodChar_add_left {M : ℕ} [NeZero M] (a b ξ : ZMod M) :
    zmodChar M (a + b) ξ = zmodChar M a ξ * zmodChar M b ξ := by
  unfold zmodChar
  rw [← Complex.exp_add]
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hval : ((a + b).val : ℕ) + M * ((a.val + b.val) / M) = a.val + b.val := by
    rw [ZMod.val_add, add_comm]
    exact Nat.div_add_mod (a.val + b.val) M
  have hmul :
      ((a + b).val * ξ.val : ℕ) + M * (((a.val + b.val) / M) * ξ.val)
        = a.val * ξ.val + b.val * ξ.val := by
    have := congrArg (· * ξ.val) hval
    linarith
  have hdiff :
      2 * Real.pi * Complex.I * (((a + b).val * ξ.val : ℕ) : ℂ) / (M : ℂ)
        - (2 * Real.pi * Complex.I * ((a.val * ξ.val : ℕ) : ℂ) / (M : ℂ)
          + 2 * Real.pi * Complex.I * ((b.val * ξ.val : ℕ) : ℂ) / (M : ℂ))
        = (-(↑(((a.val + b.val) / M) * ξ.val) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hcast :
        (((a + b).val * ξ.val : ℕ) : ℂ) - ((a.val * ξ.val : ℕ) : ℂ) - ((b.val * ξ.val : ℕ) : ℂ)
          = -((M : ℂ) * ((((a.val + b.val) / M) * ξ.val : ℕ) : ℂ)) := by
      have hc : (((a + b).val * ξ.val : ℕ) : ℂ) + (M : ℂ) * ((((a.val + b.val) / M) * ξ.val : ℕ) : ℂ)
          = ((a.val * ξ.val : ℕ) : ℂ) + ((b.val * ξ.val : ℕ) : ℂ) := by
        exact_mod_cast hmul
      linear_combination hc
    have hdiv :
        2 * Real.pi * Complex.I * (((a + b).val * ξ.val : ℕ) : ℂ) / (M : ℂ)
          - (2 * Real.pi * Complex.I * ((a.val * ξ.val : ℕ) : ℂ) / (M : ℂ)
            + 2 * Real.pi * Complex.I * ((b.val * ξ.val : ℕ) : ℂ) / (M : ℂ))
          = (2 * Real.pi * Complex.I) *
              ((((a + b).val * ξ.val : ℕ) : ℂ) - ((a.val * ξ.val : ℕ) : ℂ) - ((b.val * ξ.val : ℕ) : ℂ)) / (M : ℂ) := by
      ring
    rw [hdiv, hcast, Int.cast_natCast]
    field_simp [hM]
    ring
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(↑(((a.val + b.val) / M) * ξ.val) : ℤ), ?_⟩
  rw [Int.cast_neg]
  linear_combination hdiff

lemma zmodChar_sum_left {M : ℕ} [NeZero M] {ι : Type*} (s : Finset ι) (f : ι → ZMod M) (ξ : ZMod M) :
    zmodChar M (∑ i ∈ s, f i) ξ = ∏ i ∈ s, zmodChar M (f i) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmodChar_zero_left]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zmodChar_add_left, ih]

lemma zmodChar_conj {M : ℕ} [NeZero M] (a ξ : ZMod M) :
    starRingEnd ℂ (zmodChar M a ξ) = zmodChar M (-a) ξ := by
  have h1 : zmodChar M a ξ * zmodChar M (-a) ξ = 1 := by
    rw [← zmodChar_add_left, add_neg_cancel, zmodChar_zero_left]
  have hnorm : Complex.normSq (zmodChar M a ξ) = 1 := by
    unfold zmodChar
    have hre : (2 * Real.pi * Complex.I * ((a.val * ξ.val : ℕ) : ℂ) / (M : ℂ)).re = 0 := by
      have : (2 * Real.pi * Complex.I * ((a.val * ξ.val : ℕ) : ℂ) / (M : ℂ))
          = ((2 * Real.pi * ((a.val * ξ.val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]; simp
    rw [Complex.normSq_eq_abs, Complex.abs_exp, hre, Real.exp_zero, one_pow]
  have h2 : zmodChar M a ξ * starRingEnd ℂ (zmodChar M a ξ) = 1 := by
    rw [Complex.mul_conj, hnorm]; norm_num
  have hne : zmodChar M a ξ ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

lemma sum_zmodChar_orthog {M : ℕ} [NeZero M] (a : ZMod M) :
    ∑ ξ : ZMod M, zmodChar M a ξ = if a = 0 then (M : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [zmodChar_zero_left, ZMod.card]
  · let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (M : ℂ))
    have hpow : ∀ ξ : ZMod M, zmodChar M a ξ = ζ ^ ξ.val := by
      intro ξ
      unfold zmodChar
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast; ring
    have hsum : ∑ ξ : ZMod M, zmodChar M a ξ = ∑ k ∈ Finset.range M, ζ ^ k := by
      refine Finset.sum_bij (fun ξ _ => ξ.val) ?_ ?_ ?_ ?_
      · intro ξ _; exact Finset.mem_range.mpr (ZMod.val_lt ξ)
      · intro ξ₁ _ ξ₂ _ h; exact ZMod.val_injective M h
      · intro k hk
        refine ⟨(k : ZMod M), Finset.mem_univ _, ?_⟩
        exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
      · intro ξ _; exact hpow ξ
    rw [hsum]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have haM : (a.val : ℂ) = (n : ℂ) * (M : ℂ) := by
        have h1 : 2 * Real.pi * Complex.I * (a.val : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) * (M : ℂ) := by
          have := congrArg (fun z => z * (M : ℂ)) hn
          dsimp only at this
          rwa [div_mul_cancel₀ _ hM] at this
        have h2 : (2 * Real.pi * Complex.I) * (a.val : ℂ)
            = (2 * Real.pi * Complex.I) * ((n : ℂ) * (M : ℂ)) := by
          linear_combination h1
        exact mul_left_cancel₀ hpi h2
      have haM_int : (a.val : ℤ) = n * (M : ℤ) := by exact_mod_cast haM
      have hdvd : (M : ℤ) ∣ (a.val : ℤ) := ⟨n, by linarith⟩
      have hdvdN : M ∣ a.val := Int.natCast_dvd_natCast.mp hdvd
      have hval0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvdN (ZMod.val_lt a)
      exact ha ((ZMod.val_eq_zero a).mp hval0)
    have hζM : ζ ^ M = 1 := by
      rw [← Complex.exp_nat_mul]
      have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
      have : (M : ℂ) * (2 * Real.pi * Complex.I * (a.val : ℂ) / (M : ℂ))
          = (a.val : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hM]; ring
      rw [this]
      exact Complex.exp_nat_mul_two_pi_mul_I a.val
    rw [geom_sum_eq hζ_ne, hζM, sub_self, zero_div]

/-- Trigonometric polynomial `P_D(ξ) = ∑_{a ∈ D} e(a ξ / M)` on `ZMod M`. -/
noncomputable def trigPoly {M : ℕ} (D : Finset (ZMod M)) (ξ : ZMod M) : ℂ :=
  ∑ a ∈ D, zmodChar M a ξ

lemma sum_norm_trigPoly_pow {M : ℕ} [NeZero M] (j : ℕ) (D : Finset (ZMod M)) :
    ∑ ξ : ZMod M, ‖trigPoly D ξ‖ ^ (2 * j) = (M : ℝ) * (energy j D : ℝ) := by
  have hcomplex :
      (∑ ξ : ZMod M, ((‖trigPoly D ξ‖ ^ (2 * j) : ℝ) : ℂ))
        = (M : ℂ) * (energy j D : ℂ) := by
    have hterm : ∀ ξ : ZMod M,
        ((‖trigPoly D ξ‖ ^ (2 * j) : ℝ) : ℂ)
          = (trigPoly D ξ) ^ j * (starRingEnd ℂ (trigPoly D ξ)) ^ j := by
      intro ξ
      rw [pow_mul, ← mul_pow]
      rw [Complex.mul_conj, Complex.normSq_eq_abs, Complex.norm_eq_abs]
      norm_cast
    simp_rw [hterm]
    have hexp : ∀ ξ : ZMod M,
        (trigPoly D ξ) ^ j * (starRingEnd ℂ (trigPoly D ξ)) ^ j
          = ∑ p ∈ Fintype.piFinset (fun _ : Fin j => D) ×ˢ Fintype.piFinset (fun _ : Fin j => D),
              zmodChar M ((∑ i : Fin j, p.1 i) - (∑ i : Fin j, p.2 i)) ξ := by
      intro ξ
      have hp1 : (trigPoly D ξ) ^ j
          = ∑ f ∈ Fintype.piFinset (fun _ : Fin j => D), zmodChar M (∑ i : Fin j, f i) ξ := by
        unfold trigPoly
        rw [Finset.sum_pow']
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [zmodChar_sum_left]
      have hp2 : (starRingEnd ℂ (trigPoly D ξ)) ^ j
          = ∑ g ∈ Fintype.piFinset (fun _ : Fin j => D), zmodChar M (-(∑ i : Fin j, g i)) ξ := by
        have hconj : starRingEnd ℂ (trigPoly D ξ) = ∑ a ∈ D, zmodChar M (-a) ξ := by
          unfold trigPoly
          rw [map_sum]
          refine Finset.sum_congr rfl fun a _ => zmodChar_conj a ξ
        rw [hconj, Finset.sum_pow']
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.sum_neg_distrib, zmodChar_sum_left]
      rw [hp1, hp2, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [sub_eq_add_neg, zmodChar_add_left]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    simp_rw [sum_zmodChar_orthog]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    rw [energy_eq_card_pairs]
    congr 2
    ext p
    simp [sub_eq_zero]
  exact_mod_cast hcomplex

/-- `L^{2j}` union inequality on `ZMod M` (Lemma 2.2 of the paper, cyclic case). -/
lemma energy_biUnion_rpow_le_zmod {M : ℕ} [NeZero M] {j : ℕ} (hj : 1 ≤ j)
    {ι : Type*} (s : Finset ι) (D : ι → Finset (ZMod M)) :
    ((energy j (s.biUnion D) : ℝ)) ^ (1 / (2 * j : ℝ))
      ≤ ∑ i ∈ s, ((energy j (D i) : ℝ)) ^ (1 / (2 * j : ℝ)) := by
  classical
  have hp1 : (1 : ℝ) ≤ (2 * j : ℝ) := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  -- Induction on `s` using disjointification `D' = D a \ (s.biUnion D)`
  induction s using Finset.induction_on with
  | empty =>
    have he : energy j (∅ : Finset (ZMod M)) = 0 := by
      rw [energy_eq_card_pairs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp _
      simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.not_mem_empty] at hp
      exact hp.1 ⟨0, by omega⟩
    rw [Finset.biUnion_empty, he, Finset.sum_empty, Nat.cast_zero,
        Real.zero_rpow (by positivity : (1 / (2 * j : ℝ)) ≠ 0)]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    let U := s.biUnion D
    let A' := D a \ U
    have hdisj : Disjoint A' U := Finset.sdiff_disjoint
    have hunion : D a ∪ U = A' ∪ U := (Finset.sdiff_union_self_eq_union).symm
    have hsub : A' ⊆ D a := Finset.sdiff_subset
    have hMpow : (0 : ℝ) < (M : ℝ) ^ (1 / (2 * j : ℝ)) := Real.rpow_pos_of_pos hMpos _
    have htwo :
        ((M : ℝ) * (energy j (A' ∪ U) : ℝ)) ^ (1 / (2 * j : ℝ))
          ≤ ((M : ℝ) * (energy j A' : ℝ)) ^ (1 / (2 * j : ℝ))
            + ((M : ℝ) * (energy j U : ℝ)) ^ (1 / (2 * j : ℝ)) := by
      rw [← sum_norm_trigPoly_pow j (A' ∪ U), ← sum_norm_trigPoly_pow j A', ← sum_norm_trigPoly_pow j U]
      have hpw : ∀ ξ : ZMod M, ‖trigPoly (A' ∪ U) ξ‖ ≤ ‖trigPoly A' ξ‖ + ‖trigPoly U ξ‖ := by
        intro ξ
        have : trigPoly (A' ∪ U) ξ = trigPoly A' ξ + trigPoly U ξ := by
          unfold trigPoly; exact Finset.sum_union hdisj
        rw [this]
        exact norm_add_le _ _
      have hle1 :
          (∑ ξ : ZMod M, ‖trigPoly (A' ∪ U) ξ‖ ^ (2 * j)) ^ (1 / (2 * j : ℝ))
            ≤ (∑ ξ : ZMod M, (‖trigPoly A' ξ‖ + ‖trigPoly U ξ‖) ^ (2 * j)) ^ (1 / (2 * j : ℝ)) := by
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) ?_ (by positivity)
        refine Finset.sum_le_sum fun ξ _ => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (hpw ξ) (2 * j)
      have hmink :
          (∑ ξ : ZMod M, (‖trigPoly A' ξ‖ + ‖trigPoly U ξ‖) ^ (2 * j : ℝ)) ^ (1 / (2 * j : ℝ))
            ≤ (∑ ξ : ZMod M, ‖trigPoly A' ξ‖ ^ (2 * j : ℝ)) ^ (1 / (2 * j : ℝ))
              + (∑ ξ : ZMod M, ‖trigPoly U ξ‖ ^ (2 * j : ℝ)) ^ (1 / (2 * j : ℝ)) := by
        have h := Real.Lp_add_le (s := (Finset.univ : Finset (ZMod M)))
          (f := fun ξ => ‖trigPoly A' ξ‖) (g := fun ξ => ‖trigPoly U ξ‖) hp1
        simpa only [Pi.add_apply, abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using h
      have hcast : ∀ f : ZMod M → ℝ,
          ∑ ξ : ZMod M, f ξ ^ (2 * j) = ∑ ξ : ZMod M, f ξ ^ (2 * j : ℝ) := by
        intro f
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [show (2 * j : ℝ) = ((2 * j : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
      rw [hcast, hcast] at hle1
      rw [hcast, hcast, hcast]
      exact hle1.trans hmink
    rw [hunion]
    rw [Real.mul_rpow hMpos.le (Nat.cast_nonneg _), Real.mul_rpow hMpos.le (Nat.cast_nonneg _),
      Real.mul_rpow hMpos.le (Nat.cast_nonneg _), ← mul_add] at htwo
    have hstep :
        (energy j (A' ∪ U) : ℝ) ^ (1 / (2 * j : ℝ))
          ≤ (energy j A' : ℝ) ^ (1 / (2 * j : ℝ)) + (energy j U : ℝ) ^ (1 / (2 * j : ℝ)) :=
      le_of_mul_le_mul_left htwo hMpow
    have hA' : (energy j A' : ℝ) ^ (1 / (2 * j : ℝ)) ≤ (energy j (D a) : ℝ) ^ (1 / (2 * j : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (energy_mono hsub)) (by positivity)
    exact hstep.trans (add_le_add hA' ih)

/-- Embedding a bounded finite subset of `ℤ` into `ZMod M` preserves `j`-fold energy
    when `M` exceeds twice the maximum `j`-fold sum magnitude. -/
lemma energy_int_eq_zmod {j M : ℕ} [NeZero M] (D : Finset ℤ)
    (hbound : ∀ f ∈ Fintype.piFinset (fun _ : Fin j => D),
      ∀ g ∈ Fintype.piFinset (fun _ : Fin j => D),
      |∑ i : Fin j, f i - ∑ i : Fin j, g i| < (M : ℤ))
    (hinj : Set.InjOn (fun x : ℤ => (x : ZMod M)) (D : Set ℤ)) :
    energy j (D.image (fun x : ℤ => (x : ZMod M))) = energy j D := by
  rw [energy_eq_card_pairs, energy_eq_card_pairs]
  refine (Finset.card_bij
    (fun p _ => (fun i => (p.1 i : ZMod M), fun i => (p.2 i : ZMod M))) ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_image] at hp ⊢
    refine ⟨⟨fun i => ⟨p.1 i, hp.1.1 i, rfl⟩, fun i => ⟨p.2 i, hp.1.2 i, rfl⟩⟩, ?_⟩
    rw [← Int.cast_sum, ← Int.cast_sum, hp.2]
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp₁ hp₂
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    ext i
    · exact hinj (hp₁.1.1 i) (hp₂.1.1 i) (congrFun h1 i)
    · exact hinj (hp₁.1.2 i) (hp₂.1.2 i) (congrFun h2 i)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_image] at hq
    choose f1 hf1D hf1eq using hq.1.1
    choose f2 hf2D hf2eq using hq.1.2
    refine ⟨(f1, f2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
      refine ⟨⟨hf1D, hf2D⟩, ?_⟩
      have hmod : ((∑ i : Fin j, f1 i - ∑ i : Fin j, f2 i : ℤ) : ZMod M) = 0 := by
        rw [Int.cast_sub, Int.cast_sum, Int.cast_sum]
        simp_rw [hf1eq, hf2eq]
        rw [hq.2, sub_self]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
      have hlt := hbound f1 (Fintype.mem_piFinset.mpr hf1D) f2 (Fintype.mem_piFinset.mpr hf2D)
      have hzero : ∑ i : Fin j, f1 i - ∑ i : Fin j, f2 i = 0 := by
        rcases hmod with ⟨c, hc⟩
        by_contra hne
        have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc; exact hne hc
        have habs : (M : ℤ) ≤ |∑ i : Fin j, f1 i - ∑ i : Fin j, f2 i| := by
          rw [hc, abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
          have hc1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hc0
          nlinarith
        linarith
      exact sub_eq_zero.mp hzero
    · ext i
      · exact hf1eq i
      · exact hf2eq i

/-- `L^{2j}` union inequality on `ℤ` (Lemma 2.2 of the paper, integer case). -/
lemma energy_biUnion_rpow_le_int {j : ℕ} (hj : 1 ≤ j)
    {ι : Type*} (s : Finset ι) (D : ι → Finset ℤ) :
    ((energy j (s.biUnion D) : ℝ)) ^ (1 / (2 * j : ℝ))
      ≤ ∑ i ∈ s, ((energy j (D i) : ℝ)) ^ (1 / (2 * j : ℝ)) := by
  classical
  let U := s.biUnion D
  let B : ℕ := U.sup (fun x => x.natAbs)
  let M : ℕ := 2 * j * B + 2 * B + 2
  haveI : NeZero M := ⟨by omega⟩
  have hinj_U : Set.InjOn (fun x : ℤ => (x : ZMod M)) (U : Set ℤ) := by
    intro a ha b hb hab
    dsimp only at hab
    have hsub : ((a - b : ℤ) : ZMod M) = 0 := by rw [Int.cast_sub, hab, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
    have haB : |a| ≤ (B : ℤ) := by
      have : a.natAbs ≤ B := Finset.le_sup (f := fun x : ℤ => x.natAbs) ha
      rw [← Int.natCast_natAbs]; exact_mod_cast this
    have hbB : |b| ≤ (B : ℤ) := by
      have : b.natAbs ≤ B := Finset.le_sup (f := fun x : ℤ => x.natAbs) hb
      rw [← Int.natCast_natAbs]; exact_mod_cast this
    have hlt : |a - b| < (M : ℤ) := by
      have h1 : |a - b| ≤ |a| + |b| := abs_sub a b
      have hM : (M : ℤ) = 2 * j * B + 2 * B + 2 := by push_cast [M]; ring
      have hjb : (0 : ℤ) ≤ 2 * j * B := by positivity
      linarith
    rcases hsub with ⟨c, hc⟩
    have hzero : a - b = 0 := by
      by_contra hne
      have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc; exact hne hc
      have hc1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hc0
      have habs : (M : ℤ) ≤ |a - b| := by
        rw [hc, abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
        nlinarith
      linarith
    exact sub_eq_zero.mp hzero
  have hbound_sub : ∀ F ⊆ U,
      ∀ f ∈ Fintype.piFinset (fun _ : Fin j => F),
      ∀ g ∈ Fintype.piFinset (fun _ : Fin j => F),
      |∑ i : Fin j, f i - ∑ i : Fin j, g i| < (M : ℤ) := by
    intro F hF f hf g hg
    have hfB : |∑ i : Fin j, f i| ≤ (j : ℤ) * (B : ℤ) := by
      calc |∑ i : Fin j, f i|
          ≤ ∑ i : Fin j, |f i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin j, (B : ℤ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hmem : f i ∈ U := hF (Fintype.mem_piFinset.mp hf i)
            have : (f i).natAbs ≤ B := Finset.le_sup (f := fun x : ℤ => x.natAbs) hmem
            rw [← Int.natCast_natAbs]; exact_mod_cast this
        _ = (j : ℤ) * (B : ℤ) := by simp
    have hgB : |∑ i : Fin j, g i| ≤ (j : ℤ) * (B : ℤ) := by
      calc |∑ i : Fin j, g i|
          ≤ ∑ i : Fin j, |g i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin j, (B : ℤ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hmem : g i ∈ U := hF (Fintype.mem_piFinset.mp hg i)
            have : (g i).natAbs ≤ B := Finset.le_sup (f := fun x : ℤ => x.natAbs) hmem
            rw [← Int.natCast_natAbs]; exact_mod_cast this
        _ = (j : ℤ) * (B : ℤ) := by simp
    have htri : |∑ i : Fin j, f i - ∑ i : Fin j, g i|
        ≤ |∑ i : Fin j, f i| + |∑ i : Fin j, g i| := abs_sub _ _
    have hM : (M : ℤ) = 2 * j * B + 2 * B + 2 := by push_cast [M]; ring
    linarith
  have hU_eq : energy j (U.image (fun x : ℤ => (x : ZMod M))) = energy j U :=
    energy_int_eq_zmod U (hbound_sub U Subset.rfl) hinj_U
  have himg : U.image (fun x : ℤ => (x : ZMod M))
      = s.biUnion (fun i => (D i).image (fun x : ℤ => (x : ZMod M))) := by
    ext y
    simp [U, Finset.mem_image, Finset.mem_biUnion]
    aesop
  rw [← hU_eq, himg]
  calc
    ((energy j (s.biUnion fun i => (D i).image (fun x : ℤ => (x : ZMod M))) : ℝ)) ^ (1 / (2 * j : ℝ))
        ≤ ∑ i ∈ s, ((energy j ((D i).image (fun x : ℤ => (x : ZMod M))) : ℝ)) ^ (1 / (2 * j : ℝ)) :=
          energy_biUnion_rpow_le_zmod hj s _
    _ = ∑ i ∈ s, ((energy j (D i) : ℝ)) ^ (1 / (2 * j : ℝ)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hsub : D i ⊆ U := Finset.subset_biUnion_of_mem D hi
          rw [energy_int_eq_zmod (D i) (hbound_sub (D i) hsub) (hinj_U.mono hsub)]

end FourierUnion

end Erdos1192
