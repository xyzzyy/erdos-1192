import Erdos1192.VandermondeLift
import Erdos1192.TreeSharpness
import Erdos1192.DigitTiling

open Finset
noncomputable section
namespace Erdos1192
set_option autoImplicit false
open private high low child_inj reduce_pair reduce norm_nonneg lower_nonneg Valid
  from Erdos1192.VandermondeLift

variable {Q p r q N k : ℕ}

private lemma expandProjection {X Y Z T : Type} [DecidableEq Y] [DecidableEq Z]
    [Fintype T] [Nonempty T] (F : Finset X) (f : X × T → Y) (hf : Function.Injective f)
    (π : X → Z) (ρ : Y → Z) (he : ∀ z, ρ (f z) = π z.1)
    (hu : UniformProjection F π q) (hd : q ∣ F.card) :
    let S := (F ×ˢ univ).image f
    S.image ρ = F.image π ∧ UniformProjection S ρ q := by
  intro S
  have e : S.image ρ = F.image π := by
    ext z
    simp [S, image_image, Function.comp_def, he]
  refine ⟨e, e ▸ ?_, ?_⟩
  · exact hu.1
  intro z hz
  rw [e] at hz
  have ef : ((F ×ˢ (univ : Finset T)).filter fun x => ρ (f x) = z) =
      (F.filter fun x => π x = z) ×ˢ univ := by
    ext x
    simp [he]
  unfold S
  rw [filter_image, ef, card_image_of_injective _ hf, card_image_of_injective _ hf,
    card_product, card_product, hu.2 z hz, mul_comm F.card, Nat.mul_div_assoc _ hd, mul_comm]

private lemma uniformInj {X Y : Type} [DecidableEq Y] (F : Finset X)
    (π : X → Y) (hi : Function.Injective π) (hc : F.card = q) (hq : 0 < q) :
    UniformProjection F π q := by
  classical
  refine ⟨by rw [card_image_of_injective _ hi, hc], ?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have e : (F.filter fun a => π a = π x) = {x} := by
    ext a
    simp [hi.eq_iff]
    exact fun h => h.symm ▸ hx
  rw [e, card_singleton, hc, Nat.div_self hq]

section Lift
variable [NeZero Q] [NeZero p] (s : Grid Q r → ZMod p) (b : Grid Q r → Grid p r)

private lemma childRed (hd : q ∣ Q) (x : Grid Q r) (t : ZMod p) :
    red q (child s b x t) = red q x := by
  have h : reduce Q p r (child s b x t) = x := reduce_pair _ _
  funext i
  have e := congrArg (ZMod.castHom hd (ZMod q)) (congrFun h i)
  change ZMod.castHom hd (ZMod q) (ZMod.castHom (dvd_mul_right Q p) (ZMod Q)
    (child s b x t i)) = _ at e
  rw [ZMod.castHom_apply (h := dvd_mul_right Q p), ZMod.cast_eq_val, map_natCast,
    ZMod.castHom_apply, ZMod.cast_eq_val] at e
  exact e

private lemma liftLines (hr : 2 ≤ r) (hp : 2 ≤ p) {F : Finset (Grid Q r)}
    (hc : F.card = Q) : LineFamily (liftColor Q p r F s b) Q p := by
  let a := (equivFinOfCardEq hc).symm
  let w (j : Fin Q) : Grid (Q*p) r := fun i => ↑(vandermondeVec r p (s (a j)) i).val
  let x (j : Fin Q) := low p (a j).val + high Q (b (a j))
  have e (j : Fin Q) (t : Fin p) :
      x j + (Q : ZMod (Q*p)) • ((t.val : ZMod (Q*p)) • w j) =
        child s b (a j) t.val := by
    unfold child x
    rw [map_add, ← add_assoc]
    congr 1
    rw [Nat.cast_smul_eq_nsmul (R := ZMod p), map_nsmul]
    funext i
    simp [w, high, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, mul_left_comm]
  apply affineLines_lineFamily hr (NeZero.pos Q) hp _ x w
  · intro j
    simp only [w, vandermondeVec, pow_zero, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt hp, Nat.cast_one]
  · intro j y hy
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    rw [e]
    exact mem_image.mpr ⟨((a j).val,t.val), by simp, rfl⟩
  intro i j hij
  apply disjoint_left.mpr
  intro y hy hz
  obtain ⟨t,_,rfl⟩ := mem_image.mp hy
  obtain ⟨u,_,h⟩ := mem_image.mp hz
  rw [e,e] at h
  have g : ((a j).val, (↑u.val : ZMod p)) = ((a i).val, ↑t.val) :=
    child_inj (by omega : 0 < r) s b h
  exact hij (a.injective (Subtype.ext (congrArg Prod.fst g.symm)))
end Lift

/-- Index the modulus separately so that adjoining a prime needs no transport. -/
inductive IteratedVandermondeLift (r q : ℕ) :
    List ℕ → {N : ℕ} → Finset (Grid N r) → Prop where
  | base {F : Finset (Grid q r)} (hc : F.card = q) : IteratedVandermondeLift r q [] F
  | step {ps : List ℕ} {Q p : ℕ} [NeZero p] {F : Finset (Grid Q r)}
      (h : IteratedVandermondeLift r q ps F) (hp : Nat.Prime p)
      (s : Grid Q r → ZMod p) (b : Grid Q r → Grid p r) :
      IteratedVandermondeLift r q (ps ++ [p]) (liftColor Q p r F s b)

def liftScale (q : ℕ) (ps : List ℕ) (i : ℕ) := q * (ps.take i).prod

private lemma fullRed [NeZero N] (F : Finset (Grid N r)) :
    F.image (red N) = F := by
  have e : (red N : Grid N r → Grid N r) = id := by
    funext x i
    exact ZMod.natCast_zmod_val _
  rw [e, image_id]

variable {ps : List ℕ} {F : Finset (Grid N r)}

theorem IteratedVandermondeLift.geometry (h : IteratedVandermondeLift r q ps F)
    (hr : 2 ≤ r) (hq : 2 ≤ q) :
    N = q * ps.prod ∧ 0 < N ∧ F.card = N ∧
    (∀ i ≤ ps.length, liftScale q ps i ∣ N ∧
      UniformProjection F (red (liftScale q ps i)) (liftScale q ps i)) ∧
    (∀ i (hi : i < ps.length), LineFamily (F.image (red (liftScale q ps (i+1))))
      (liftScale q ps i) ps[i]) := by
  have top {M : ℕ} (G : Finset (Grid M r)) (hm : 0 < M) (hc : G.card = M) :
      M ∣ M ∧ UniformProjection G (red M) M := by
    letI : NeZero M := ⟨hm.ne'⟩
    refine ⟨dvd_refl _, uniformInj G _ ?_ hc hm⟩
    intro x y e
    funext i
    simpa [red] using congrFun e i
  induction h with
  | base hc =>
    refine ⟨by simp, by omega, hc, ?_, by simp⟩
    intro i _
    rw [show liftScale q [] i = q by simp [liftScale]]
    exact top _ (by omega) hc
  | @step l M p inst G _ hp s b ih =>
    obtain ⟨hm,hM,hc,hu,hl⟩ := ih
    letI : NeZero M := ⟨hM.ne'⟩
    have hc' := lift_card (by omega : 0 < r) hc s b
    have old (i : ℕ) (hi : i ≤ l.length) :
        liftScale q (l ++ [p]) i = liftScale q l i := by
      simp [liftScale, List.take_append_of_le_length hi]
    have last : liftScale q (l ++ [p]) (l.length+1) = M*p := by
      simp [liftScale, List.take_append, hm, mul_assoc]
    have prev (i : ℕ) (hi : i ≤ l.length) :=
      expandProjection G _ (child_inj (by omega : 0 < r) s b) _ _
        (fun z => childRed s b (hu i hi).1 z.1 z.2) (hu i hi).2 (by rw [hc]; exact (hu i hi).1)
    refine ⟨by simp [hm, mul_assoc], Nat.mul_pos hM hp.pos, hc', ?_, ?_⟩
    · intro i hi
      simp at hi
      by_cases h : i ≤ l.length
      · rw [old i h]
        exact ⟨dvd_mul_of_dvd_left (hu i h).1 _, (prev i h).2⟩
      rw [show i = l.length+1 by omega, last]
      exact top _ (Nat.mul_pos hM hp.pos) hc'
    intro i hi
    have hi' : i ≤ l.length := by simp at hi; omega
    rw [old i hi']
    by_cases h : i < l.length
    · rw [old _ h, List.getElem_append_left h, liftColor, (prev _ h).1]
      exact hl i h
    have e : i = l.length := by omega
    subst i
    rw [last, fullRed]
    simpa [liftScale, ← hm] using liftLines s b hr hp.two_le hc

theorem vandermonde_lift_loglog_lower_bound (hr : 2 ≤ r) (hq : 2 ≤ q)
    (h : IteratedVandermondeLift r q ps F) :
    (treeConstant r q)⁻¹ * Real.log (Real.log (10 * (N : ℝ))) ≤
      (energy r F : ℝ) / (N : ℝ)^r := by
  obtain ⟨hn,hN,_,_,_⟩ := h.geometry hr hq
  letI : NeZero N := ⟨hN.ne'⟩
  let a (i : Fin (ps.length+1)) := liftScale q ps i.val
  have hp : ∀ x ∈ ps, Nat.Prime x := by
    have aux {l : List ℕ} {M : ℕ} {G : Finset (Grid M r)}
        (hg : IteratedVandermondeLift r q l G) : ∀ x ∈ l, Nat.Prime x := by
      induction hg with
      | base => simp
      | step _ hp _ _ ih =>
        simp only [List.mem_append, List.mem_singleton]
        rintro x (hx | rfl)
        · exact ih x hx
        · exact hp
    exact aux h
  have rad (i : Fin ps.length) :
      a i.castSucc ∣ a i.succ ∧ radix a i = ps[i.val] := by
    have e : a i.succ = a i.castSucc * ps[i.val] := by
      change q * (ps.take (i.val+1)).prod = q * (ps.take i.val).prod * _
      rw [List.take_succ, List.getElem?_eq_getElem i.isLt]
      simp [mul_assoc]
    unfold radix
    rw [e, Nat.mul_div_cancel_left _ (show 0 < a i.castSucc from
      Nat.pos_of_dvd_of_pos ((h.geometry hr hq).2.2.2.1 _ i.isLt.le).1 hN)]
    exact ⟨dvd_mul_right _ _, rfl⟩
  have chain : RadixChain N a := by
    refine ⟨by simp [a, liftScale, hn], fun i => ⟨(rad i).1, ?_⟩⟩
    change 2 ≤ radix a i
    rw [(rad i).2]
    exact (hp _ (List.getElem_mem _)).two_le
  obtain ⟨_,_,hc,hu,hl⟩ := h.geometry hr hq
  obtain ⟨_,he⟩ := multiscale_line_tree_energy_lower_bound hr hq chain
    (by simp [a, liftScale]) (fun _ => F) (fun _ => hc)
    (fun _ i => (hu i.val (Nat.le_of_lt_succ i.isLt)).2)
    (fun i => ⟨⟨0,by omega⟩, by rw [(rad i).2]; exact hl i.val i.isLt⟩)
  exact he

private lemma sharpAdvance [NeZero Q] (hr : 2 ≤ r) (hpp : Nat.Prime p)
    (hp : r < p) (hu : p ≤ 2*Q) (A : Fin r → Finset (Grid Q r))
    (hA : IsExactTiling Q r A)
    (hg : ∀ i, IteratedVandermondeLift r q ps (A i)) {C H : ℝ} (hC : 0 < C) (hK : 2 * stepK r ≤ C)
    (hl : ∀ i, lowerEnergy (A i) ≤ C) (ht : ∀ i, normEnergy (A i) r ≤ H) :
    ∃ A' : Fin r → Finset (Grid (Q*p) r), IsExactTiling (Q*p) r A' ∧
      (∀ i, IteratedVandermondeLift r q (ps ++ [p]) (A' i)) ∧
      (∀ i, lowerEnergy (A' i) ≤ C) ∧ (∀ i, normEnergy (A' i) r ≤ H+C) := by
  letI : Fact (Nat.Prime p) := ⟨hpp⟩
  choose s c hs hc using fun i => balanced_labels hr hp i (A i) (hA.1 i)
  choose b hb hb' using fun i => exists_good_lift_step (A i) (s i) hr hp hu (c i) (hc i)
  have hi (a : Fin r → Grid Q r) (ha : ∀ i, a i ∈ A i) :
      Function.Injective (fun i => s i (a i)) := by
    intro i k e
    have h := (label_partition (p := p) (r := r) (by omega)).1 (s k (a k))
    apply h.unique _ (hs k ⟨_,ha k⟩)
    change s i (a i) = s k (a k) at e
    rw [← e]
    exact hs i ⟨_,ha i⟩
  refine ⟨_, lift_exact_tiling (by omega) hA s hi b, fun i => (hg i).step hpp _ _, ?_⟩
  have h (i : Fin r) : lowerEnergy (A i) / p ≤ C/3 := by
    exact div_le_div₀ hC.le (hl i) (by norm_num) (by exact_mod_cast (show 3 ≤ p by omega))
  exact ⟨fun i => (hb i).trans (by linarith [h i]),
    fun i => (hb' i).trans (by linarith [h i, ht i])⟩

private lemma sharpIterate (hr : 2 ≤ r) {C : ℝ} (hC : 0 < C) (hK : 2 * stepK r ≤ C)
    (ps : List ℕ) (hv : Valid r Q ps)
    (A : Fin r → Finset (Grid Q r)) (hA : IsExactTiling Q r A)
    (hl : ∀ i, lowerEnergy (A i) ≤ C) (ht : ∀ i, normEnergy (A i) r ≤ C) :
    ∃ B : Fin r → Finset (Grid (Q * ps.prod) r), IsExactTiling (Q * ps.prod) r B ∧
      (∀ i, IteratedVandermondeLift r Q ps (B i)) ∧
      (∀ i, lowerEnergy (B i) ≤ C) ∧
      (∀ i, normEnergy (B i) r ≤ C + C * ps.length) := by
  induction ps using List.reverseRecOn with
  | nil =>
    rw [List.prod_nil, Nat.mul_one, List.length_nil, Nat.cast_zero, mul_zero, add_zero]
    exact ⟨A,hA,fun i => .base (hA.1 i),hl,ht⟩
  | append_singleton l p ih =>
    have hv' : Valid r Q l := by
      intro k hk
      simpa [List.get_eq_getElem, List.getElem_append_left hk,
        List.take_append_of_le_length hk.le] using hv k (by simp; omega)
    have h := hv l.length (by simp)
    simp at h
    obtain ⟨B,hB,hg,hl',ht'⟩ := ih hv'
    letI : NeZero (Q*l.prod) := ⟨by
      intro e
      rw [e, mul_zero] at h
      exact h.1.ne_zero (Nat.eq_zero_of_le_zero h.2.2)⟩
    rw [List.prod_append, List.prod_singleton, ← mul_assoc, List.length_append,
      List.length_singleton, Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← add_assoc]
    exact sharpAdvance hr h.1 h.2.1 h.2.2 B hB hg hC hK hl' ht'

theorem exists_multiscale_tiling_iterated_sharp (r : ℕ) (hr : 2 ≤ r) :
    ∃ (C_low C_top c_low : ℝ), 0 < C_low ∧ 0 < C_top ∧ 0 < c_low ∧
      ∀ (ps : List ℕ),
        (∀ k (hk : k < ps.length),
          Nat.Prime (ps.get ⟨k, hk⟩) ∧
          r < ps.get ⟨k, hk⟩ ∧
          ps.get ⟨k, hk⟩ ≤ 2 * ((2 * r + 2) * (ps.take k).prod)) →
        let N := (2 * r + 2) * ps.prod
        ∃ A : Fin r → Finset (Fin r → ZMod N),
          IsExactTiling N r A ∧
          (∀ i : Fin r, IteratedVandermondeLift r (2 * r + 2) ps (A i)) ∧
          (∀ i : Fin r, ∀ j : ℕ, 1 ≤ j → j < r →
            (energy j (A i) : ℝ) ≤ C_low * (N : ℝ) ^ j) ∧
          (∀ i : Fin r,
            (energy r (A i) : ℝ) ≤ C_top * (1 + ps.length : ℝ) * (N : ℝ) ^ r) ∧
          (∀ i : Fin r, c_low * Real.log (Real.log (10 * (N : ℝ))) ≤
            (energy r (A i) : ℝ) / (N : ℝ)^r) := by
  let q := 2*r+2
  let A := axisSet q r
  let f (i : Fin r) := lowerEnergy (A i) + normEnergy (A i) r
  have hf (i : Fin r) : 0 ≤ f i := add_nonneg (lower_nonneg _) (norm_nonneg _ _)
  let C := 1 + |2 * stepK r| + ∑ i, f i
  have hC : 0 < C := add_pos_of_pos_of_nonneg (by positivity) (sum_nonneg fun i _ => hf i)
  have hK : 2 * stepK r ≤ C := by
    unfold C
    linarith [le_abs_self (2 * stepK r), show 0 ≤ ∑ i, f i from sum_nonneg fun i _ => hf i]
  have hi (i : Fin r) : f i ≤ C := by
    exact (single_le_sum (f := f) (fun k _ => hf k) (mem_univ i)).trans
      (le_add_of_nonneg_left (by positivity))
  have hl (i : Fin r) : lowerEnergy (A i) ≤ C :=
    (le_add_of_nonneg_right (norm_nonneg _ _)).trans (hi i)
  have ht (i : Fin r) : normEnergy (A i) r ≤ C :=
    (le_add_of_nonneg_left (lower_nonneg _)).trans (hi i)
  have hq₂ : 2 ≤ q := by unfold q; omega
  refine ⟨C,C,(treeConstant r q)⁻¹,hC,hC,inv_pos.mpr (treeConstant_pos hr hq₂),?_⟩
  intro ps hv N
  have hq : 0 < q := by unfold q; omega
  have hn : 0 < N := by
    apply Nat.mul_pos hq
    apply Nat.pos_of_ne_zero
    intro he
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp (List.prod_eq_zero_iff.mp he)
    exact (hv k.val k.isLt).1.ne_zero hk
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  obtain ⟨B,hB,hg,h₁,h₂⟩ := sharpIterate hr hC hK ps hv A (axis_exact_tiling hq) hl ht
  refine ⟨B,hB,hg,?_,?_,fun i => vandermonde_lift_loglog_lower_bound hr hq₂ (hg i)⟩
  · intro i j hj hjr
    apply (div_le_iff₀ (pow_pos hn' j)).mp
    exact (single_le_sum (f := normEnergy (B i)) (fun k _ => norm_nonneg _ k)
      (mem_Ico.mpr ⟨hj,hjr⟩)).trans (h₁ i)
  intro i
  apply (div_le_iff₀ (pow_pos hn' r)).mp
  rw [mul_add, mul_one]
  exact h₂ i

theorem exists_multiscale_tiling_sharp (r : ℕ) (hr : 2 ≤ r) :
    ∃ (C_low C_top c_low : ℝ), 0 < C_low ∧ 0 < C_top ∧ 0 < c_low ∧
      ∀ (ps : List ℕ),
        (∀ k (hk : k < ps.length),
          Nat.Prime (ps.get ⟨k, hk⟩) ∧
          r < ps.get ⟨k, hk⟩ ∧
          ps.get ⟨k, hk⟩ ≤ 2 * ((2 * r + 2) * (ps.take k).prod)) →
        let N := (2 * r + 2) * ps.prod
        ∃ A : Fin r → Finset (Fin r → ZMod N),
          IsExactTiling N r A ∧
          (∀ i : Fin r, ∀ j : ℕ, 1 ≤ j → j < r →
            (energy j (A i) : ℝ) ≤ C_low * (N : ℝ) ^ j) ∧
          (∀ i : Fin r,
            (energy r (A i) : ℝ) ≤ C_top * (1 + ps.length : ℝ) * (N : ℝ) ^ r) ∧
          (∀ i : Fin r, c_low * Real.log (Real.log (10 * (N : ℝ))) ≤
            (energy r (A i) : ℝ) / (N : ℝ)^r) := by
  obtain ⟨C_low, C_top, c_low, h1, h2, h3, h⟩ := exists_multiscale_tiling_iterated_sharp r hr
  refine ⟨C_low, C_top, c_low, h1, h2, h3, fun ps hv => ?_⟩
  obtain ⟨A, hA, _, hlow, htop, hsharp⟩ := h ps hv
  exact ⟨A, hA, hlow, htop, hsharp⟩


private lemma uniformMod {Y Z : Type} [DecidableEq Y] [DecidableEq Z]
    (f : Fin N → Y) (hf : Function.Injective f) (ρ : Y → Z)
    (hn : 0 < N) (hq : 0 < q) (hd : q ∣ N)
    (he : ∀ x y, ρ (f x) = ρ (f y) ↔ x.val % q = y.val % q) :
    UniformProjection (univ.image f) ρ q := by
  obtain ⟨m,hm⟩ := hd
  have hm' : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hn : 0 < q*m)
  letI : NeZero m := ⟨hm'.ne'⟩
  let e : Fin q × Fin m ≃ Fin N :=
    (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (by rw [hm, mul_comm])))
  have em (z : Fin q × Fin m) : (e z).val % q = z.1.val := by
    change (z.1.val + q * z.2.val) % q = _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.1.isLt]
  let π (x : Fin q) := ρ (f (e (x,0)))
  have hi : Function.Injective π := by
    intro x y h
    exact Fin.ext (by simpa only [em] using (he _ _).mp h)
  have hu := expandProjection univ (f ∘ e) (hf.comp e.injective) π ρ
    (fun z => (he _ _).mpr (by rw [em,em])) (uniformInj _ _ hi (by simp) hq)
    (by simp)
  have eq : (univ ×ˢ univ).image (f ∘ e) = univ.image f := by
    have eu : univ.image e = univ := by
      ext x
      exact iff_of_true (mem_image.mpr ⟨e.symm x, mem_univ _, e.apply_symm_apply _⟩) (mem_univ _)
    rw [← image_image, univ_product_univ, eu]
  rw [← eq]
  exact hu.2

private lemma reduceNat {m n : ℕ} [NeZero n] (hd : m ∣ n) (x : ℕ) :
    ((x : ZMod n).val : ZMod m) = (x : ZMod m) := by
  rw [← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := hd), map_natCast]

theorem digitGraph_uniform (hp : 0 < p) (hr : 0 < r) (ω : DigitTable p k r)
    (d : Fin k) : UniformProjection (digitGraph hp ω)
      (mixedRed (mixedDigits r (p^d.val) (p^(d.val+1)))) (p^d.val) := by
  letI : NeZero p := ⟨hp.ne'⟩
  have hd := Nat.pow_dvd_pow p d.isLt.le
  apply uniformMod _ (pointOfParam_injective hp hr ω) _ (pow_pos hp _) (pow_pos hp _) hd
  intro x y
  constructor
  · intro h
    have e := congrFun h ⟨0,hr⟩
    simp only [mixedRed, pointOfParam, dite_true, mixedDigits, if_true] at e
    rw [reduceNat hd, reduceNat hd] at e
    simpa only [ZMod.val_natCast] using congrArg ZMod.val e
  intro h
  funext i
  unfold mixedRed
  generalize hm : mixedDigits r (p^d.val) (p^(d.val+1)) i = m
  unfold mixedDigits at hm
  by_cases hi : i.val = 0
  · rw [if_pos hi] at hm
    subst m
    simp only [pointOfParam, dif_pos hi]
    rw [reduceNat hd, reduceNat hd]
    exact ZMod.val_injective _ (by simpa only [ZMod.val_natCast] using h)
  rw [if_neg hi] at hm
  subst m
  simp only [pointOfParam, dif_neg hi]
  rw [reduceNat (Nat.pow_dvd_pow p d.isLt), reduceNat (Nat.pow_dvd_pow p d.isLt)]
  exact evalCoordPrefix_zmod_eq_of_mod_eq hp _ h

theorem digitGraph_strict_energy_lower_bound (hp : 2 ≤ p) (hr : 2 ≤ r)
    (ω : DigitTable p k r) :
    (1 : ℝ) + (k : ℝ) * (p : ℝ)^(r-1) * (1 - (p : ℝ)^(-(r-1 : ℤ)))^r ≤
      (energy r (digitGraph (by omega) ω) : ℝ) / ((p^k : ℕ) : ℝ)^r := by
  letI : NeZero p := ⟨by omega⟩
  let a (i : Fin (k+1)) := p^i.val
  have rad (i : Fin k) : radix a i = p := by
    simp [radix, a, pow_succ, Nat.mul_div_cancel_left _ (pow_pos (NeZero.pos p) _)]
  have ha : RadixChain (p^k) a := by
    refine ⟨rfl, fun i => ⟨Nat.pow_dvd_pow p (Nat.le_succ _), ?_⟩⟩
    change 2 ≤ radix a i
    rw [rad]
    exact hp
  have hc : (digitGraph (by omega) ω).card = p^k := by
    rw [digitGraph, card_image_of_injective _ (pointOfParam_injective _ (by omega) _)]
    simp
  have h := strict_graph_energy_lower_bound hr ha (by simp [a]) _ hc
    (digitGraph_uniform _ (by omega) ω)
  simpa [rad, loss, density, Nat.cast_sub (by omega : 1 ≤ r), mul_assoc] using h

theorem digitGraphRot_strict_energy_lower_bound (hp : 2 ≤ p) (hr : 2 ≤ r)
    (ω : DigitTable p k r) (i : Fin r) :
    (1 : ℝ) + (k : ℝ) * (p : ℝ)^(r-1) * (1 - (p : ℝ)^(-(r-1 : ℤ)))^r ≤
      (energy r (digitGraphRot (by omega) (by omega) ω i) : ℝ) / ((p^k : ℕ) : ℝ)^r := by
  rw [energy_digitGraphRot]
  exact digitGraph_strict_energy_lower_bound hp hr ω

end Erdos1192
end
