import Erdos1192.Energy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.MeanInequalitiesPow

open Finset
noncomputable section
namespace Erdos1192
set_option autoImplicit false
variable {N r q p : ℕ}

def vecChar (N r : ℕ) (x ξ : Fin r → ZMod N) : ℂ :=
  ∏ k, zmodChar N (x k) (ξ k)

def vecTrigPoly (F : Finset (Fin r → ZMod N)) (ξ : Fin r → ZMod N) : ℂ :=
  ∑ x ∈ F, vecChar N r x ξ

variable [NeZero N]

lemma vecChar_add_left (x y ξ : Fin r → ZMod N) :
    vecChar N r (x+y) ξ = vecChar N r x ξ * vecChar N r y ξ := by
  simp [vecChar, zmodChar_add_left, prod_mul_distrib]

lemma vecChar_conj (x ξ : Fin r → ZMod N) :
    starRingEnd ℂ (vecChar N r x ξ) = vecChar N r (-x) ξ := by
  simp [vecChar, zmodChar_conj]

lemma vecChar_sum_left {ι : Type} (s : Finset ι) (f : ι → Fin r → ZMod N)
    (ξ : Fin r → ZMod N) :
    vecChar N r (∑ i ∈ s, f i) ξ = ∏ i ∈ s, vecChar N r (f i) ξ := by
  simp only [vecChar, sum_apply, zmodChar_sum_left]
  rw [prod_comm]

lemma sum_vecChar_orthog (x : Fin r → ZMod N) :
    ∑ ξ, vecChar N r x ξ = if x = 0 then (N : ℂ)^r else 0 := by
  simp only [vecChar, ← Fintype.prod_sum, sum_zmodChar_orthog]
  split_ifs with h
  · simp [h]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

lemma sum_norm_vecTrigPoly_pow (j : ℕ) (D : Finset (Fin r → ZMod N)) :
    ∑ ξ : Fin r → ZMod N, ‖vecTrigPoly D ξ‖ ^ (2 * j) = (N : ℝ)^r * (energy j D : ℝ) := by
  have hcomplex :
      (∑ ξ : Fin r → ZMod N, ((‖vecTrigPoly D ξ‖ ^ (2 * j) : ℝ) : ℂ))
        = (N : ℂ)^r * (energy j D : ℂ) := by
    have hterm : ∀ ξ : Fin r → ZMod N,
        ((‖vecTrigPoly D ξ‖ ^ (2 * j) : ℝ) : ℂ)
          = (vecTrigPoly D ξ) ^ j * (starRingEnd ℂ (vecTrigPoly D ξ)) ^ j := by
      intro ξ
      rw [pow_mul, ← mul_pow]
      rw [Complex.mul_conj, Complex.normSq_eq_abs, Complex.norm_eq_abs]
      norm_cast
    simp_rw [hterm]
    have hexp : ∀ ξ : Fin r → ZMod N,
        (vecTrigPoly D ξ) ^ j * (starRingEnd ℂ (vecTrigPoly D ξ)) ^ j
          = ∑ p ∈ Fintype.piFinset (fun _ : Fin j => D) ×ˢ Fintype.piFinset (fun _ : Fin j => D),
              vecChar N r ((∑ i : Fin j, p.1 i) - (∑ i : Fin j, p.2 i)) ξ := by
      intro ξ
      have hp1 : (vecTrigPoly D ξ) ^ j
          = ∑ f ∈ Fintype.piFinset (fun _ : Fin j => D), vecChar N r (∑ i : Fin j, f i) ξ := by
        unfold vecTrigPoly
        rw [Finset.sum_pow']
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [vecChar_sum_left]
      have hp2 : (starRingEnd ℂ (vecTrigPoly D ξ)) ^ j
          = ∑ g ∈ Fintype.piFinset (fun _ : Fin j => D), vecChar N r (-(∑ i : Fin j, g i)) ξ := by
        have hconj : starRingEnd ℂ (vecTrigPoly D ξ) = ∑ a ∈ D, vecChar N r (-a) ξ := by
          unfold vecTrigPoly
          rw [map_sum]
          refine Finset.sum_congr rfl fun a _ => vecChar_conj a ξ
        rw [hconj, Finset.sum_pow']
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.sum_neg_distrib, vecChar_sum_left]
      rw [hp1, hp2, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [sub_eq_add_neg, vecChar_add_left]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    simp_rw [sum_vecChar_orthog]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    rw [energy_eq_card_pairs]
    congr 2
    ext p
    simp [sub_eq_zero]
  exact_mod_cast hcomplex

abbrev Vec (N r : ℕ) := Fin r → ZMod N

def red (q : ℕ) (x : Vec N r) : Vec q r := fun i => (x i).val

def liftFreq (N : ℕ) (a : ZMod q) : ZMod N := ↑(N/q * a.val)

private lemma lift_lt [NeZero q] (h : q ∣ N) (a : ZMod q) :
    N/q * a.val < N := by
  have hd := Nat.div_mul_cancel h
  have hp : 0 < N/q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) h) (NeZero.pos q)
  exact (Nat.mul_lt_mul_of_pos_left a.val_lt hp).trans_eq hd

lemma liftFreq_inj [NeZero q] (h : q ∣ N) :
    Function.Injective (liftFreq (q := q) N) := by
  intro a b he
  have e := congrArg ZMod.val he
  simp only [liftFreq, ZMod.val_cast_of_lt (lift_lt h _)] at e
  exact ZMod.val_injective q (Nat.eq_of_mul_eq_mul_left
    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) h) (NeZero.pos q)) e)

lemma liftFreq_char [NeZero q] (h : q ∣ N) (x : ZMod N) (a : ZMod q) :
    zmodChar N x (liftFreq N a) = zmodChar q x.val a := by
  have e : (N/q : ℕ) * (q : ℂ) = N := by exact_mod_cast Nat.div_mul_cancel h
  have one : zmodChar N 1 (liftFreq N a) = zmodChar q 1 a := by
    by_cases hq : q = 1
    · subst q
      have ha : a.val = 0 := Nat.eq_zero_of_le_zero (by have := a.val_lt; omega)
      simp [zmodChar, liftFreq, ha]
    have hn : N ≠ 1 := by intro H; exact hq (Nat.eq_one_of_dvd_one (H ▸ h))
    letI : Fact (1 < N) := ⟨by have := NeZero.pos N; omega⟩
    letI : Fact (1 < q) := ⟨by have := NeZero.pos q; omega⟩
    unfold zmodChar liftFreq
    rw [ZMod.val_cast_of_lt (lift_lt h a), ZMod.val_one, ZMod.val_one]
    congr 1
    push_cast
    apply (div_eq_div_iff (by exact_mod_cast NeZero.ne N) (by exact_mod_cast NeZero.ne q)).2
    linear_combination (2 * Real.pi * Complex.I * a.val) * e
  have aux (n : ℕ) : zmodChar N n (liftFreq N a) = zmodChar q n a := by
    induction n with
    | zero => simp [zmodChar_zero_left]
    | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, zmodChar_add_left,
        zmodChar_add_left, ih, one]
  simpa using aux x.val

/-- Pulled-back frequencies for the coordinate moduli in `d`. -/
def band (N : ℕ) [NeZero N] (d : Fin r → ℕ) : Finset (Vec N r) :=
  Fintype.piFinset fun i => univ.filter fun a : ZMod N => N / d i ∣ a.val

private lemma freq_image [NeZero q] (h : q ∣ N) :
    (univ.filter fun a : ZMod N => N/q ∣ a.val) =
    univ.image (liftFreq (q := q) N) := by
  ext a
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨b,hb⟩
    have hb' : b < q := by
      apply Nat.lt_of_mul_lt_mul_left (a := N/q)
      rw [← hb, Nat.div_mul_cancel h]
      exact a.val_lt
    exact ⟨b, by rw [liftFreq, ZMod.val_cast_of_lt hb', ← hb, ZMod.natCast_zmod_val]⟩
  · rintro ⟨b,rfl⟩
    rw [liftFreq, ZMod.val_cast_of_lt (lift_lt h b)]
    exact dvd_mul_right _ _

def DividesN (N : ℕ) (d : Fin r → ℕ) := ∀ i, d i ∣ N

lemma band_mono {d e : Fin r → ℕ} (he : DividesN N e) (h : ∀ i, d i ∣ e i) :
    band N d ⊆ band N e := by
  intro x hx
  simp only [band, Fintype.mem_piFinset, mem_filter, mem_univ, true_and] at *
  intro i
  apply dvd_trans _ (hx i)
  obtain ⟨b,hb⟩ := h i
  have hd := Nat.pos_of_dvd_of_pos ((h i).trans (he i)) (NeZero.pos N)
  refine ⟨b, Nat.div_eq_of_eq_mul_right hd ?_⟩
  rw [mul_left_comm, ← hb, Nat.div_mul_cancel (he i)]

lemma card_band {d : Fin r → ℕ} (h : DividesN N d) :
    (band N d).card = ∏ i, d i := by
  rw [band, Fintype.card_piFinset]
  refine prod_congr rfl fun i _ => ?_
  letI : NeZero (d i) := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) (h i)⟩
  rw [freq_image (h i), card_image_of_injective _ (liftFreq_inj (h i)), card_univ, ZMod.card]


def mixedRed (d : Fin r → ℕ) (x : Vec N r) : ∀ i, ZMod (d i) :=
  fun i => (x i).val

lemma band_orthog {d : Fin r → ℕ} (h : DividesN N d) (x y : Vec N r) :
    ∑ ξ ∈ band N d, vecChar N r (x-y) ξ =
      if mixedRed d x = mixedRed d y then ((band N d).card : ℂ) else 0 := by
  rw [card_band h]
  unfold band vecChar
  rw [← prod_univ_sum]
  have step (i : Fin r) :
      ∑ a ∈ univ.filter (fun a : ZMod N => N/d i ∣ a.val), zmodChar N ((x-y) i) a =
        if mixedRed d x i = mixedRed d y i then (d i : ℂ) else 0 := by
    letI : NeZero (d i) := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) (h i)⟩
    have e : (((x-y) i).val : ZMod (d i)) = mixedRed d x i - mixedRed d y i := by
      simp only [mixedRed, Pi.sub_apply, ZMod.natCast_val, ← ZMod.castHom_apply (h := h i),
        map_sub]
    rw [freq_image (h i), sum_image (liftFreq_inj (h i)).injOn]
    simp_rw [liftFreq_char (h i), e]
    simp only [sum_zmodChar_orthog, sub_eq_zero]
  simp_rw [step]
  split_ifs with he
  · simp [he]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem band_parseval {d : Fin r → ℕ} (h : DividesN N d) (F : Finset (Vec N r))
    (S : Finset (∀ i, ZMod (d i))) (hs : ∀ x ∈ F, mixedRed d x ∈ S) :
    ∑ ξ ∈ band N d, ‖vecTrigPoly F ξ‖ ^ 2 =
      ((band N d).card : ℝ) * ∑ a ∈ S, (((F.filter fun x => mixedRed d x = a).card : ℝ)^2) := by
  have aux (ξ : Vec N r) : ((‖vecTrigPoly F ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ F, ∑ y ∈ F, vecChar N r (x-y) ξ := by
    rw [Complex.norm_eq_abs, ← Complex.normSq_eq_abs,
      ← Complex.mul_conj]
    simp only [vecTrigPoly, map_sum, sum_mul_sum, sub_eq_add_neg, vecChar_add_left, vecChar_conj]
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.ofReal_pow, aux]
  rw [sum_comm]
  have row (x : Vec N r) :
      ∑ ξ ∈ band N d, ∑ y ∈ F, vecChar N r (x-y) ξ =
        ((F.filter fun y => mixedRed d y = mixedRed d x).card : ℂ) * (band N d).card := by
    rw [sum_comm]
    simp_rw [band_orthog h, @eq_comm _ (mixedRed d x)]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp_rw [row]
  rw [← sum_fiberwise_of_maps_to hs, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl (g := fun _ => ((F.filter fun y => mixedRed d y = a).card : ℂ) *
    (band N d).card) (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const, nsmul_eq_mul]
  ring


def UniformProjection {α β : Type} [DecidableEq β] (F : Finset α) (π : α → β)
    (m : ℕ) : Prop :=
  (F.image π).card = m ∧ ∀ y ∈ F.image π, (F.filter fun x => π x = y).card = F.card / m

theorem projection_parseval [NeZero q] (h : q ∣ N) (F : Finset (Vec N r)) :
    ∑ ξ ∈ band N (fun _ : Fin r => q), ‖vecTrigPoly F ξ‖ ^ 2 =
      (q : ℝ)^r * ∑ a : Vec q r, ((F.filter fun x => red q x = a).card : ℝ)^2 := by
  rw [band_parseval (d := fun _ => q) (fun _ => h) F univ (fun _ _ => mem_univ _),
    card_band (fun _ => h)]
  simp only [prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]; rfl

def weight (F : Finset (Vec N r)) (ξ : Vec N r) : ℝ := ‖vecTrigPoly F ξ‖^2 / (N : ℝ)^2

def cost (F : Finset (Vec N r)) (S : Finset (Vec N r)) : ℝ :=
  ∑ ξ ∈ S, weight F ξ ^ r

/-- Additive energy divided by the size of the ambient group. -/
def density (F : Finset (Vec N r)) := (energy r F : ℝ) / (N : ℝ)^r

lemma cost_univ (F : Finset (Vec N r)) : cost F univ = density F := by
  unfold cost weight density
  simp_rw [div_pow, ← pow_mul]
  rw [← sum_div, sum_norm_vecTrigPoly_pow, pow_mul, ← pow_mul, mul_comm 2 r,
    pow_mul, sq]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp; ring

lemma cost_le (F : Finset (Vec N r)) (S : Finset (Vec N r)) : cost F S ≤ density F := by
  rw [← cost_univ]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; unfold weight; positivity)

lemma uniform_mass {F : Finset (Vec N r)} (hf : F.card = N) {d : Fin r → ℕ}
    (hd : DividesN N d) (hm : q ∣ N) (hu : UniformProjection F (mixedRed d) q) :
    ∑ ξ ∈ band N d, weight F ξ = ((band N d).card : ℝ) / q := by
  have hq := Nat.pos_of_dvd_of_pos hm (NeZero.pos N)
  have e : ((N/q : ℕ) : ℝ) = (N : ℝ) / q :=
    (eq_div_iff (by positivity)).2 (by exact_mod_cast Nat.div_mul_cancel hm)
  unfold weight
  rw [← sum_div, band_parseval hd F (F.image (mixedRed d)) (fun _ hx => mem_image_of_mem _ hx)]
  rw [sum_congr rfl (g := fun _ => ((F.card/q : ℕ) : ℝ)^2) (fun y hy => by rw [hu.2 y hy]),
    sum_const, hu.1, hf, e, nsmul_eq_mul]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp; ring


theorem projection_energy_mono [NeZero q] (h : q ∣ N) (F : Finset (Vec N r))
    (hu : ∀ y ∈ F.image (red q), (F.filter fun x => red q x = y).card = N/q) :
    density (F.image (red q)) ≤ density F := by
  let L : Vec q r → Vec N r := fun a i => liftFreq N (a i)
  have inj : Function.Injective L := fun _ _ e => funext fun i =>
    liftFreq_inj h (congrFun e i)
  have coeff (a : Vec q r) : vecTrigPoly F (L a) =
      ((N/q : ℕ) : ℂ) * vecTrigPoly (F.image (red q)) a := by
    unfold vecTrigPoly
    rw [← sum_fiberwise_of_maps_to (g := red q) (t := F.image (red q))
      (fun _ hx => mem_image_of_mem _ hx), mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [← hu y hy, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    rw [← (mem_filter.mp hx).2]
    simp only [L, vecChar, liftFreq_char h, red]
  rw [← cost_univ]
  refine le_trans (b := cost F (univ.image L)) ?_ (cost_le _ _)
  unfold cost
  rw [sum_image inj.injOn]
  refine sum_le_sum fun a _ => le_of_eq ?_
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have e : ((N/q : ℕ) : ℝ) = (N : ℝ) / q :=
    (eq_div_iff hq).2 (by exact_mod_cast Nat.div_mul_cancel h)
  unfold weight
  rw [coeff, norm_mul, Complex.norm_natCast, e]
  congr 1
  field_simp
  ring

omit [NeZero N] in
private lemma holder_shell (hr : 2 ≤ r) (F : Finset (Vec N r)) {S T : Finset (Vec N r)}
    (hst : S ⊆ T) {C : ℝ} (hc : 0 < C) (hsize : (T.card : ℝ) - S.card ≤ C) :
    ((∑ ξ ∈ T, weight F ξ) - ∑ ξ ∈ S, weight F ξ)^r / C^(r-1) ≤
      cost F T - cost F S := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (T \ S)
    (f := weight F) (p := r) (by exact_mod_cast (show 1 ≤ r by omega))
    (by intros; unfold weight; positivity)
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ r)] at h
  simp only [Real.rpow_natCast_mul, Real.rpow_natCast] at h
  have hs : ((T \ S).card : ℝ) ≤ C := by
    rw [card_sdiff hst, Nat.cast_sub (card_le_card hst)]
    exact hsize
  unfold cost
  rw [← eq_sub_of_add_eq (sum_sdiff (f := weight F) hst),
    ← eq_sub_of_add_eq (sum_sdiff (f := fun x => weight F x ^ r) hst),
    div_le_iff₀ (by positivity), mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs _)
    (sum_nonneg fun _ _ => by unfold weight; positivity))


variable {t : ℕ}

structure RadixChain (N : ℕ) (a : Fin (t+1) → ℕ) : Prop where
  last : a (Fin.last t) = N
  step : ∀ i : Fin t, a i.castSucc ∣ a i.succ ∧ 2 ≤ a i.succ / a i.castSucc

def radix (a : Fin (t+1) → ℕ) (i : Fin t) := a i.succ / a i.castSucc

variable {a : Fin (t+1) → ℕ}

omit [NeZero N] in
lemma RadixChain.dvd (ha : RadixChain N a) (i : Fin (t+1)) : a i ∣ N := by
  induction i using Fin.reverseInduction with
  | last => rw [ha.last]
  | cast i ih => exact (ha.step i).1.trans ih

lemma RadixChain.pos (ha : RadixChain N a) (i : Fin (t+1)) : 0 < a i :=
  Nat.pos_of_dvd_of_pos (ha.dvd i) (NeZero.pos N)

omit [NeZero N] in
lemma RadixChain.mul (ha : RadixChain N a) (i : Fin t) :
    a i.castSucc * radix a i = a i.succ := Nat.mul_div_cancel' (ha.step i).1

def loss (r : ℕ) (b : ℝ) := 1 - b ^ (-(r : ℤ))

lemma loss_pos {b : ℝ} (hb : 1 < b) (hr : 0 < r) : 0 < loss r b := by
  rw [loss, zpow_neg, zpow_natCast, sub_pos]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hb hr.ne')

private lemma shell_calc {u b D : ℝ} (hu : 0 < u) (hb : 1 < b) :
    ((u*b)^(r-1) - u^(r-1))^r / ((u*b)^r * D)^(r-1) =
      loss (r-1) b ^ r / D^(r-1) := by
  have h : 0 < b := by linarith
  have e (n : ℕ) : (u*b)^n - u^n = (u*b)^n * loss n b := by
    rw [loss, zpow_neg, zpow_natCast, mul_pow]
    field_simp
    ring
  rw [e, mul_pow, mul_pow ((u*b)^r), ← pow_mul, ← pow_mul, mul_comm (r-1) r]
  exact mul_div_mul_left _ _ (by positivity)

private lemma shell_bound (hr : 2 ≤ r) (ha : RadixChain N a)
    (F : Finset (Vec N r)) (hf : F.card = N)
    (d : Fin (t+1) → Fin r → ℕ) (hd : ∀ i, DividesN N (d i))
    (hm : ∀ i : Fin t, ∀ k, d i.castSucc k ∣ d i.succ k)
    (mass : ∀ i, ∑ ξ ∈ band N (d i), weight F ξ = (a i : ℝ)^(r-1))
    (D : Fin t → ℝ) (hp : ∀ i, 0 < D i)
    (size : ∀ i : Fin t, ((band N (d i.succ)).card : ℝ) - (band N (d i.castSucc)).card ≤
      (a i.succ : ℝ)^r * D i) :
    1 + ∑ i, loss (r-1) (radix a i) ^ r / D i ^ (r-1) ≤ density F := by
  let g := fun i => cost F (band N (d i))
  have start : 1 ≤ g 0 := by
    have hz : (0 : Vec N r) ∈ band N (d 0) := by simp [band, Fintype.mem_piFinset]
    have e : weight F 0 = 1 := by
      have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
      simp [weight, vecTrigPoly, vecChar, zmodChar, hf, hn]
    exact le_trans (by rw [e, one_pow] : 1 ≤ weight F 0 ^ r)
      (single_le_sum (f := fun x => weight F x ^ r) (fun _ _ => by unfold weight; positivity) hz)
  have step (i : Fin t) : loss (r-1) (radix a i) ^ r / D i ^ (r-1) ≤
      g i.succ - g i.castSucc := by
    have hu := ha.pos i.castSucc
    have hv := ha.pos i.succ
    have hb : (1 : ℝ) < radix a i := by exact_mod_cast (ha.step i).2
    have e : (a i.succ : ℝ) = a i.castSucc * (radix a i : ℝ) := by
      exact_mod_cast (ha.mul i).symm
    have h := holder_shell hr F (band_mono (hd i.succ) (hm i))
      (mul_pos (pow_pos (by positivity) _) (hp i)) (size i)
    rw [mass, mass, e, shell_calc (by positivity) hb] at h
    exact h
  have tel := Fin.sum_univ_succ g
  rw [Fin.sum_univ_castSucc] at tel
  refine le_trans (add_le_add start (sum_le_sum fun i _ => step i)) ?_
  rw [sum_sub_distrib]
  exact le_trans (by linarith : _ ≤ g (Fin.last t)) (cost_le _ _)


/-- The exact shell bound also holds when the initial modulus exceeds one. -/
theorem tree_shell_energy_lower_bound (hr : 2 ≤ r) (ha : RadixChain N a)
    (F : Finset (Vec N r)) (hf : F.card = N)
    (hu : ∀ i, UniformProjection F (red (a i)) (a i)) :
    1 + ∑ i, loss (r-1) (radix a i) ^ r / loss r (radix a i) ^ (r-1) ≤ density F := by
  have card (i : Fin (t+1)) : ((band N (fun _ : Fin r => a i)).card : ℝ) = (a i : ℝ)^r := by
    rw [card_band (fun _ => ha.dvd i)]
    simp
  have hb (i : Fin t) : (1 : ℝ) < radix a i := by exact_mod_cast (ha.step i).2
  refine shell_bound hr ha F hf (fun i _ => a i) (fun i _ => ha.dvd i)
    (fun i _ => (ha.step i).1) ?_ _ (fun i => loss_pos (hb i) (by omega)) ?_
  · intro i
    have hi := ha.pos i
    rw [uniform_mass hf (fun _ => ha.dvd i) (ha.dvd i) (hu i), card]
    exact (eq_div_iff (by positivity : (a i : ℝ) ≠ 0)).2
      (by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]) |>.symm
  · intro i
    have h := hb i
    have bp : (0 : ℝ) < radix a i := by linarith
    have e : (a i.succ : ℝ) = a i.castSucc * (radix a i : ℝ) := by
      exact_mod_cast (ha.mul i).symm
    rw [card, card, e, loss, zpow_neg, zpow_natCast, mul_pow]
    apply le_of_eq
    field_simp
    ring

theorem tree_shell_step_bound_one_add (hr : 2 ≤ r) (ha : RadixChain N a)
    (F : Finset (Vec N r)) (hf : F.card = N)
    (hu : ∀ i, UniformProjection F (red (a i)) (a i)) :
    1 + loss (r-1) 2 ^ r * t ≤ density F := by
  have h := tree_shell_energy_lower_bound hr ha F hf hu
  have e : loss (r-1) 2 ^ r * t = ∑ _i : Fin t, loss (r-1) 2 ^ r := by
    simp [mul_comm]
  rw [e]
  refine le_trans (add_le_add_left ?_ 1) h
  refine sum_le_sum fun i _ => ?_
  have hb : (2 : ℝ) ≤ radix a i := by exact_mod_cast (ha.step i).2
  have hp := loss_pos (show (1 : ℝ) < radix a i by linarith) (show 0 < r by omega)
  have h1 : loss r (radix a i) ≤ 1 := by
    unfold loss
    exact sub_le_self _ (by positivity)
  have h2 : loss (r-1) 2 ≤ loss (r-1) (radix a i) := by
    simp only [loss, zpow_neg, zpow_natCast]
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by norm_num) hb (r-1)) |>.trans_eq (by rw [one_div]) |>.trans'
      (by rw [one_div])) _
  have h0 := loss_pos (by norm_num : (1 : ℝ) < 2) (show 0 < r-1 by omega)
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le h1)).trans
    (pow_le_pow_left₀ h0.le h2 _)

theorem tree_shell_step_bound (hr : 2 ≤ r) (ha : RadixChain N a)
    (F : Finset (Vec N r)) (hf : F.card = N)
    (hu : ∀ i, UniformProjection F (red (a i)) (a i)) :
    loss (r-1) 2 ^ r * t ≤ density F :=
  (le_add_of_nonneg_left zero_le_one).trans (tree_shell_step_bound_one_add hr ha F hf hu)

def mixedDigits (r u v : ℕ) (k : Fin r) := if k.val = 0 then u else v

private lemma mixed_card (hr : 2 ≤ r) (hu : q ∣ N) (hv : p ∣ N) :
    ((band N (mixedDigits r q p)).card : ℝ) = (q : ℝ) * (p : ℝ)^(r-1) := by
  have hd : DividesN N (mixedDigits r q p) := by
    intro i
    unfold mixedDigits
    split <;> assumption
  rw [card_band hd]
  cases r with
  | zero => omega
  | succ n => simp [Fin.prod_univ_succ, mixedDigits]

/-- Consecutive mixed projections have the required masses. We only need an
upper bound on the size of each difference of their frequency sets. -/
theorem strict_graph_energy_lower_bound (hr : 2 ≤ r) (ha : RadixChain N a) (ha0 : a 0 = 1)
    (F : Finset (Vec N r)) (hf : F.card = N)
    (hu : ∀ i : Fin t, UniformProjection F
      (mixedRed (mixedDigits r (a i.castSucc) (a i.succ))) (a i.castSucc)) :
    1 + ∑ i, (radix a i : ℝ)^(r-1) * loss (r-1) (radix a i)^r ≤ density F := by
  let d : Fin (t+1) → Fin r → ℕ := Fin.cases (fun _ => 1)
    (fun i => mixedDigits r (a i.castSucc) (a i.succ))
  have low (i : Fin (t+1)) (k : Fin r) : d i k ∣ a i := by
    cases i using Fin.cases with
    | zero => simp [d]
    | succ j =>
      simp only [d, Fin.cases_succ, mixedDigits]
      split
      · exact (ha.step j).1
      · exact dvd_refl _
  have hd (i) : DividesN N (d i) := fun k => (low i k).trans (ha.dvd i)
  have hb (i : Fin t) : (1 : ℝ) < radix a i := by exact_mod_cast (ha.step i).2
  have e (i : Fin t) : loss (r-1) (radix a i)^r / ((radix a i : ℝ)⁻¹)^(r-1) =
      (radix a i : ℝ)^(r-1) * loss (r-1) (radix a i)^r := by
    rw [inv_pow, div_inv_eq_mul, mul_comm]
  simp_rw [← e]
  refine shell_bound hr ha F hf d hd ?_ ?_ (fun i => (radix a i : ℝ)⁻¹)
    (fun i => inv_pos.mpr (zero_lt_one.trans (hb i))) ?_
  · intro i k
    apply (low i.castSucc k).trans
    simp only [d, Fin.cases_succ, mixedDigits]
    split
    · exact dvd_refl _
    · exact (ha.step i).1
  · intro i
    cases i using Fin.cases with
    | zero =>
      have un : UniformProjection F (mixedRed (d 0)) 1 := by
        have eq (x : Vec N r) : mixedRed (d 0) x = 0 := by
          funext k
          change ((x k).val : ZMod 1) = 0
          exact Subsingleton.elim _ _
        have hn : F.Nonempty := card_pos.mp (hf.symm ▸ NeZero.pos N)
        constructor
        · simp_rw [show mixedRed (N := N) (d 0) = fun _ => 0 from funext eq]
          rw [image_const hn, card_singleton]
        · intro y hy
          obtain ⟨x,_,rfl⟩ := mem_image.mp hy
          simp [eq]
      rw [uniform_mass hf (hd 0) (one_dvd N) un, card_band (hd 0), ha0]
      simp [d]
    | succ j =>
      have hj := ha.pos j.castSucc
      rw [uniform_mass hf (hd j.succ) (ha.dvd j.castSucc) (hu j)]
      simp only [d, Fin.cases_succ]
      rw [mixed_card hr (ha.dvd _) (ha.dvd _)]
      field_simp
  · intro i
    refine (sub_le_self _ (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    simp only [d, Fin.cases_succ]
    rw [mixed_card hr (ha.dvd _) (ha.dvd _), ← div_eq_mul_inv]
    have hp := zero_lt_one.trans (hb i)
    rw [eq_div_iff hp.ne', mul_right_comm]
    have hm : (a i.castSucc : ℝ) * radix a i = a i.succ := by exact_mod_cast ha.mul i
    rw [hm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]


private lemma closed_energy (hr : 1 ≤ r) (S : Finset (Vec N r))
    (hc : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S) : energy r S = S.card^(2*r-1) := by
  have dich (ξ : Vec N r) : vecTrigPoly S ξ = 0 ∨ vecTrigPoly S ξ = (S.card : ℂ) := by
    by_cases hz : vecTrigPoly S ξ = 0
    · exact Or.inl hz
    right
    have val (x) (hx : x ∈ S) : vecChar N r x ξ = 1 := by
      have he : S.image (x + ·) = S := eq_of_subset_of_card_le
        (image_subset_iff.mpr (hc x hx)) (by rw [card_image_of_injective _ (add_right_injective x)])
      apply mul_right_cancel₀ hz
      rw [one_mul]
      unfold vecTrigPoly
      rw [mul_sum]
      simp_rw [← vecChar_add_left]
      rw [← sum_image (f := fun y => vecChar N r y ξ) (add_right_injective x).injOn, he]
    unfold vecTrigPoly
    rw [sum_congr rfl (g := fun _ => (1 : ℂ)) val]
    simp
  have point (ξ : Vec N r) : ‖vecTrigPoly S ξ‖^(2*r) =
      (S.card : ℝ)^(2*r-2) * ‖vecTrigPoly S ξ‖^(2*1) := by
    rcases dich ξ with h|h
    · simp [h, show r ≠ 0 by omega]
    · rw [h, Complex.norm_natCast, ← pow_add, show 2*r-2+2*1 = 2*r by omega]
  have h := sum_norm_vecTrigPoly_pow r S
  simp_rw [point] at h
  rw [← mul_sum, sum_norm_vecTrigPoly_pow, energy_one, mul_left_comm,
    ← pow_succ, show 2*r-2+1 = 2*r-1 by omega] at h
  have hn := NeZero.pos N
  exact_mod_cast (mul_left_cancel₀ (by positivity : (N : ℝ)^r ≠ 0) h).symm

def affineLine (q p : ℕ) (x v : Vec (q*p) r) : Finset (Vec (q*p) r) :=
  univ.image fun t : Fin p => x + (q : ZMod (q*p)) • ((t.val : ZMod (q*p)) • v)

theorem affineLine_energy (hr : 1 ≤ r) (hq : 1 ≤ q) (hp : 2 ≤ p)
    (x v : Vec (q*p) r) (hv : v ⟨0,hr⟩ = 1) :
    energy r (affineLine q p x v) = p^(2*r-1) := by
  letI : NeZero (q*p) := ⟨by positivity⟩
  let f := fun n : ℕ => ((q*n : ℕ) : ZMod (q*p)) • v
  let S := univ.image fun t : Fin p => f t.val
  have inj : Function.Injective (fun t : Fin p => f t.val) := by
    intro i j h
    have e := congrFun h ⟨0,hr⟩
    simp only [f, Pi.smul_apply, smul_eq_mul, hv, mul_one] at e
    have hh := congrArg ZMod.val e
    rw [ZMod.val_cast_of_lt (Nat.mul_lt_mul_of_pos_left i.isLt hq),
      ZMod.val_cast_of_lt (Nat.mul_lt_mul_of_pos_left j.isLt hq)] at hh
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq hh)
  have card : S.card = p := by rw [show S = _ from rfl, card_image_of_injective _ inj,
    card_univ, Fintype.card_fin]
  have hc : ∀ a ∈ S, ∀ b ∈ S, a+b ∈ S := by
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    refine mem_image.mpr ⟨⟨(i.val+j.val)%p, Nat.mod_lt _ (by omega)⟩, mem_univ _, ?_⟩
    have modEq (n : ℕ) : f (n%p) = f n := by
      have e := congrArg (fun m : ℕ => ((q*m : ℕ) : ZMod (q*p))) (Nat.mod_add_div n p)
      simp only [mul_add, ← mul_assoc, Nat.cast_add, Nat.cast_mul] at e
      have z : (q : ZMod (q*p)) * p = 0 := by rw [← Nat.cast_mul, ZMod.natCast_self]
      simp only [z, zero_mul, add_zero] at e
      simp only [f, Nat.cast_mul, e]
    change f ((i.val+j.val)%p) = f i.val + f j.val
    rw [modEq]
    simp [f, mul_add, add_smul]
  have he : affineLine q p x v = S.image (· + x) := by
    simp only [S, image_image, Function.comp_def, f, affineLine, Nat.cast_mul, mul_smul, add_comm x]
  rw [he, energy_translate, closed_energy hr S hc, card]


/-- Each subset can be an affine line, or any subset with the same energy bound. -/
def LineFamily (S : Finset (Vec N r)) (q p : ℕ) : Prop :=
  ∃ L : Fin q → Finset (Vec N r), (∀ i, L i ⊆ S) ∧
    Pairwise (fun i j => Disjoint (L i) (L j)) ∧ ∀ i, p^(2*r-1) ≤ energy r (L i)

omit [NeZero N] in
lemma LineFamily.lower {S : Finset (Vec N r)} (hr : 2 ≤ r) (h : LineFamily S q p) :
    q * p^(2*r-1) ≤ energy r S := by
  obtain ⟨L,hs,hd,he⟩ := h
  let pairs := fun D : Finset (Vec N r) =>
    ((Fintype.piFinset (fun _ : Fin r => D) ×ˢ Fintype.piFinset (fun _ : Fin r => D)).filter
      (fun z => ∑ i, z.1 i = ∑ i, z.2 i))
  have eq (D) : energy r D = (pairs D).card := energy_eq_card_pairs r D
  have dj : ∀ i ∈ univ, ∀ j ∈ univ, i ≠ j → Disjoint (pairs (L i)) (pairs (L j)) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro z hi hj
    simp only [pairs, mem_filter, mem_product, Fintype.mem_piFinset] at hi hj
    exact disjoint_left.mp (hd hij) (hi.1.1 ⟨0,by omega⟩) (hj.1.1 ⟨0,by omega⟩)
  calc
    _ = ∑ _ : Fin q, p^(2*r-1) := by simp
    _ ≤ ∑ i, (pairs (L i)).card := sum_le_sum fun i _ => (he i).trans_eq (eq _)
    _ = _ := (card_biUnion dj).symm
    _ ≤ energy r S := by
      rw [eq]
      apply card_le_card
      intro z hz
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
      simp only [pairs, mem_filter, mem_product, Fintype.mem_piFinset] at hi ⊢
      exact ⟨⟨fun j => hs i (hi.1.1 j), fun j => hs i (hi.1.2 j)⟩,hi.2⟩

theorem line_step_energy_lower_bound (hr : 2 ≤ r) (hq : 1 ≤ q) (hp : 2 ≤ p)
    (hd : q*p ∣ N) (F : Finset (Vec N r))
    (hu : ∀ y ∈ F.image (red (q*p)), (F.filter fun x => red (q*p) x = y).card = N/(q*p))
    (hl : LineFamily (F.image (red (q*p))) q p) :
    ((p : ℝ) / q)^(r-1) ≤ density F := by
  letI : NeZero (q*p) := ⟨by positivity⟩
  refine le_trans ?_ (projection_energy_mono hd F hu)
  unfold density
  rw [div_pow, Nat.cast_mul, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have e : (q : ℝ) * (p : ℝ)^(2*r-1) ≤ energy r (F.image (red (q*p))) := by
    exact_mod_cast hl.lower hr
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right e (by positivity))
  rw [show 2*r-1 = (r-1)+r by omega, pow_add]
  conv_lhs => rhs; lhs; rw [← Nat.sub_add_cancel (show 1 ≤ r by omega), pow_succ]
  ring


private lemma log_step {u b K : ℝ} (hr : 2 ≤ r) (hu : 1 ≤ u) (hb : 2 ≤ b)
    (hk : 1 ≤ K) (h : b^(r-1) / u^(r-1) ≤ K) :
    Real.log (Real.log (10*(u*b)) + K) ≤
      Real.log (Real.log (10*u) + K) + Real.log 3 := by
  have up : 0 < u := by linarith
  have bp : 0 < b := by linarith
  have kp : 0 < K := by linarith
  have hbu : b/u ≤ K := by
    by_cases he : 1 ≤ b/u
    · rw [← div_pow] at h
      exact le_trans (by rw [pow_one] : b/u ≤ (b/u)^1)
        ((pow_le_pow_right₀ he (by omega : 1 ≤ r-1)).trans h)
    · linarith
  have lu := Real.log_nonneg hu
  have lt := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10)
  have lv := Real.log_nonneg (show 1 ≤ 10*(u*b) by nlinarith)
  have lp := Real.log_nonneg (show 1 ≤ 10*u by linarith)
  have lb := Real.log_le_log bp ((div_le_iff₀ up).mp hbu)
  rw [Real.log_mul kp.ne' up.ne'] at lb
  rw [← Real.log_mul (by positivity) (by norm_num)]
  apply Real.log_le_log (by positivity)
  rw [Real.log_mul (by norm_num) (mul_pos up bp).ne',
    Real.log_mul up.ne' bp.ne', Real.log_mul (by norm_num) up.ne']
  linarith [Real.log_le_sub_one_of_pos kp]

def treeConstant (r q₀ : ℕ) : ℝ :=
  Real.log (10 * (q₀ : ℝ)) + 1 + Real.log 3 / loss (r-1) 2 ^ r

lemma treeConstant_pos {q₀ : ℕ} (hr : 2 ≤ r) (hq : 2 ≤ q₀) : 0 < treeConstant r q₀ := by
  have hq' : (2 : ℝ) ≤ q₀ := by exact_mod_cast hq
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ 10*q₀ by linarith)
  have hl' := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hp := loss_pos (by norm_num : (1 : ℝ) < 2) (show 0 < r-1 by omega)
  unfold treeConstant
  positivity

lemma tree_log_estimate {q₀ : ℕ} (hr : 2 ≤ r) (hq : 2 ≤ q₀)
    (ha : RadixChain N a) (ha0 : a 0 = q₀) {K : ℝ} (hk : 1 ≤ K)
    (ht : loss (r-1) 2 ^ r * t ≤ K)
    (hl : ∀ i : Fin t, (radix a i : ℝ)^(r-1) / (a i.castSucc : ℝ)^(r-1) ≤ K) :
    Real.log (Real.log (10 * (N : ℝ))) ≤ treeConstant r q₀ * K := by
  let g := fun i => Real.log (Real.log (10 * (a i : ℝ)) + K)
  have step (i : Fin t) : g i.succ - g i.castSucc ≤ Real.log 3 := by
    apply sub_le_iff_le_add'.mpr
    have e : (a i.succ : ℝ) = a i.castSucc * (radix a i : ℝ) := by
      exact_mod_cast (ha.mul i).symm
    unfold g
    rw [e]
    exact log_step hr (by exact_mod_cast ha.pos i.castSucc) (by exact_mod_cast (ha.step i).2)
      hk (hl i)
  have total := sum_le_sum (s := univ) (fun i _ => step i)
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  have tel := Fin.sum_univ_succ g
  rw [Fin.sum_univ_castSucc] at tel
  have hq' : (2 : ℝ) ≤ q₀ := by exact_mod_cast hq
  have h0 := Real.log_nonneg (show (1 : ℝ) ≤ 10*q₀ by linarith)
  have start : g 0 ≤ (Real.log (10 * (q₀ : ℝ)) + 1) * K := by
    unfold g
    rw [ha0]
    have kp : 0 < K := by linarith
    nlinarith [Real.log_le_sub_one_of_pos (show 0 < Real.log (10*(q₀ : ℝ)) + K by positivity)]
  have hp := loss_pos (by norm_num : (1 : ℝ) < 2) (show 0 < r-1 by omega)
  have ht' : (t : ℝ) * Real.log 3 ≤ Real.log 3 / loss (r-1) 2 ^ r * K := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have l3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    linear_combination Real.log 3 * ht
  have finish : Real.log (Real.log (10 * (N : ℝ))) ≤ g (Fin.last t) := by
    unfold g
    rw [ha.last]
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
    exact Real.log_le_log (Real.log_pos (by linarith)) (by linarith)
  unfold treeConstant
  linarith

theorem affine_line_tree_loglog_lower_bound (hr : 2 ≤ r) {q₀ : ℕ} (hq : 2 ≤ q₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ {N t : ℕ} [NeZero N] (a : Fin (t+1) → ℕ), RadixChain N a →
      a 0 = q₀ → ∀ K : ℝ, 1 ≤ K → loss (r-1) 2 ^ r * t ≤ K →
      (∀ i : Fin t, (radix a i : ℝ)^(r-1) / (a i.castSucc : ℝ)^(r-1) ≤ K) →
      Real.log (Real.log (10 * (N : ℝ))) ≤ (1/c) * K := by
  refine ⟨(treeConstant r q₀)⁻¹, inv_pos.mpr (treeConstant_pos hr hq), ?_⟩
  intro N t inst a ha ha0 K hk ht hl
  rw [one_div, inv_inv]
  exact tree_log_estimate hr hq ha ha0 hk ht hl


/-- A sufficient geometric condition for the internal energy hypothesis. -/
theorem affineLines_lineFamily (hr : 2 ≤ r) (hq : 1 ≤ q) (hp : 2 ≤ p)
    (S : Finset (Vec (q*p) r)) (x v : Fin q → Vec (q*p) r)
    (hv : ∀ j, v j ⟨0,by omega⟩ = 1)
    (hs : ∀ j, affineLine q p (x j) (v j) ⊆ S)
    (hd : Pairwise fun i j =>
      Disjoint (affineLine q p (x i) (v i)) (affineLine q p (x j) (v j))) :
    LineFamily S q p := by
  refine ⟨fun i => affineLine q p (x i) (v i), hs, hd, fun i => ?_⟩
  exact (affineLine_energy (by omega) hq hp (x i) (v i) (hv i)).ge

/-- The colour with the largest final energy controls every step.
The colour that supplies the lines can change at each step. -/
theorem multiscale_line_tree_energy_lower_bound (hr : 2 ≤ r) {q₀ : ℕ} (hq : 2 ≤ q₀)
    (ha : RadixChain N a) (ha0 : a 0 = q₀) (A : Fin r → Finset (Vec N r))
    (hf : ∀ c, (A c).card = N)
    (hu : ∀ c i, UniformProjection (A c) (red (a i)) (a i))
    (hl : ∀ i : Fin t, ∃ c, LineFamily ((A c).image (red (a i.succ)))
      (a i.castSucc) (radix a i)) :
    ∃ c : Fin r, (treeConstant r q₀)⁻¹ * Real.log (Real.log (10 * (N : ℝ))) ≤
      density (A c) := by
  obtain ⟨c,_,hc⟩ := exists_max_image univ (fun j => density (A j))
    ⟨⟨0,by omega⟩,mem_univ _⟩
  have hk : 1 ≤ density (A c) := by
    refine le_trans (le_add_of_nonneg_right ?_)
      (tree_shell_energy_lower_bound hr ha (A c) (hf c) (hu c))
    apply sum_nonneg
    intro i _
    have hb : (1 : ℝ) < radix a i := by exact_mod_cast (ha.step i).2
    have hp := loss_pos hb (show 0 < r-1 by omega)
    have hp' := loss_pos hb (show 0 < r by omega)
    positivity
  refine ⟨c, (inv_mul_le_iff₀ (treeConstant_pos hr hq)).mpr ?_⟩
  refine tree_log_estimate hr hq ha ha0 hk (tree_shell_step_bound hr ha (A c) (hf c) (hu c)) ?_
  intro i
  obtain ⟨j,hj⟩ := hl i
  refine le_trans ?_ (hc j (mem_univ _))
  rw [← div_pow]
  apply line_step_energy_lower_bound (p := radix a i) hr (ha.pos i.castSucc) (ha.step i).2
  · rw [ha.mul]
    exact ha.dvd _
  · rw [ha.mul]
    intro y hy
    rw [(hu j i.succ).2 y hy, hf]
  · rw [ha.mul]
    exact hj

end Erdos1192

