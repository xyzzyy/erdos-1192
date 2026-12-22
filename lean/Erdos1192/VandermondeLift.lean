import Erdos1192.Energy
import Mathlib.LinearAlgebra.Vandermonde

open Finset
namespace Erdos1192
noncomputable section
variable {Q p r j : ℕ}

abbrev Grid (Q r : ℕ) := Fin r → ZMod Q

def IsExactTiling (Q r : ℕ) (A : Fin r → Finset (Fin r → ZMod Q)) : Prop :=
  (∀ i : Fin r, (A i).card = Q) ∧
  ∀ y : Fin r → ZMod Q,
    ∃! f : Fin r → (Fin r → ZMod Q), (∀ i, f i ∈ A i) ∧ (∑ i : Fin r, f i) = y

def axisSet (Q r : ℕ) (i : Fin r) : Finset (Grid Q r) :=
  if h : Q = 0 then ∅ else
    letI : NeZero Q := ⟨h⟩
    univ.image (fun t : ZMod Q => fun k => if i = k then t else 0)

private lemma axis_mem [NeZero Q] (i : Fin r) (a : Grid Q r) :
    a ∈ axisSet Q r i ↔ ∀ k, a k = if i = k then a i else 0 := by
  simp only [axisSet, dif_neg (NeZero.ne Q), mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨t, rfl⟩ k
    simp
  · exact fun h => ⟨a i, (funext h).symm⟩

theorem axis_exact_tiling (hQ : 0 < Q) : IsExactTiling Q r (axisSet Q r) := by
  letI : NeZero Q := ⟨hQ.ne'⟩
  constructor
  · intro i
    rw [axisSet, dif_neg hQ.ne', card_image_of_injective, card_univ, ZMod.card]
    intro x y h
    simpa using congrFun h i
  intro y
  refine ⟨fun i k => if i = k then y i else 0, ⟨?_, ?_⟩, ?_⟩
  · intro i
    rw [axis_mem]
    simp
  · ext k
    simp [sum_apply]
  · rintro f ⟨hf, rfl⟩
    funext i k
    have h (l k : Fin r) := (axis_mem l _).mp (hf l) k
    rw [h i k, sum_apply]
    rw [sum_eq_single i]
    · intro l _ hl
      rw [h l i, if_neg hl]
    · simp

def vandermondeVec (r p : ℕ) (s : ZMod p) : Grid p r := fun k => s ^ k.val

theorem vandermonde_independent [Fact (Nat.Prime p)] {d : ℕ} (hd : d ≤ r)
    {s : Fin d → ZMod p} (hs : Function.Injective s) :
    LinearIndependent (ZMod p) (fun i => vandermondeVec r p (s i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have e : g = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hs
    intro k
    simpa [sum_apply, vandermondeVec] using congrFun hg (Fin.castLE hd k)
  rw [e]
  rfl

private def high (Q : ℕ) [NeZero p] : Grid p r →+ Grid (Q*p) r where
  toFun x k := (Q : ZMod (Q*p)) * ((x k).val : ZMod (Q*p))
  map_zero' := by ext; simp
  map_add' x y := by
    funext k
    have e := Nat.mod_add_div ((x k).val + (y k).val) p
    have h : (Q : ZMod (Q*p)) * p = 0 := by rw [← Nat.cast_mul, ZMod.natCast_self]
    simp only [Pi.add_apply, ZMod.val_add]
    conv_rhs => rw [← mul_add, ← Nat.cast_add, ← e]
    push_cast
    rw [mul_add, ← mul_assoc, h, zero_mul, add_zero]

private lemma high_inj [NeZero Q] [NeZero p] :
    Function.Injective (high (p := p) (r := r) Q) := by
  intro x y e
  funext k
  have h := congrFun e k
  change (Q : ZMod (Q*p)) * ↑(x k).val = (Q : ZMod (Q*p)) * ↑(y k).val at h
  rw [← Nat.cast_mul, ← Nat.cast_mul] at h
  have l (a : ZMod p) := Nat.mul_lt_mul_of_pos_left a.val_lt (NeZero.pos Q)
  have t := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (l _), ZMod.val_natCast_of_lt (l _)] at t
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (NeZero.pos Q) t)

private def low (p : ℕ) (a : Grid Q r) : Grid (Q*p) r := fun k => ↑(a k).val

private def reduce (Q p r : ℕ) : Grid (Q*p) r →+ Grid Q r where
  toFun x k := ZMod.castHom (dvd_mul_right Q p) (ZMod Q) (x k)
  map_zero' := by ext; simp
  map_add' x y := by funext k; exact map_add (ZMod.castHom (dvd_mul_right Q p) (ZMod Q)) _ _

private lemma reduce_pair [NeZero Q] [NeZero p] (x : Grid Q r) (y : Grid p r) :
    reduce Q p r (low p x + high Q y) = x := by
  funext k
  simp only [reduce, low, high, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply,
    map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

def child [NeZero p] (s : Grid Q r → ZMod p) (b : Grid Q r → Grid p r)
    (a : Grid Q r) (t : ZMod p) :=
  low p a + high Q (b a + t • vandermondeVec r p (s a))

def liftColor (Q p r : ℕ) [NeZero p] (F : Finset (Grid Q r))
    (s : Grid Q r → ZMod p) (b : Grid Q r → Grid p r) :=
  (F ×ˢ univ).image (fun z => child s b z.1 z.2)

private lemma child_inj [NeZero Q] [NeZero p] (hr : 0 < r)
    (s : Grid Q r → ZMod p) (b : Grid Q r → Grid p r) :
    Function.Injective (fun z : Grid Q r × ZMod p => child s b z.1 z.2) := by
  rintro ⟨x,t⟩ ⟨y,u⟩ h
  simp only [child] at h
  have e := congrArg (reduce Q p r) h
  rw [reduce_pair, reduce_pair] at e
  subst y
  have g := add_left_cancel (high_inj (add_left_cancel h))
  have : t = u := by simpa [vandermondeVec] using congrFun g ⟨0,hr⟩
  rw [this]

theorem lift_card [NeZero Q] [NeZero p] (hr : 0 < r) {F : Finset (Grid Q r)}
    (hF : F.card = Q) (s : Grid Q r → ZMod p) (b : Grid Q r → Grid p r) :
    (liftColor Q p r F s b).card = Q*p := by
  rw [liftColor, card_image_of_injective _ (child_inj hr s b), card_product, hF,
    card_univ, ZMod.card]

private lemma indep_eq {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
    [Fintype I] {v : I → V} (h : LinearIndependent K v) (t u : I → K)
    (e : ∑ i, t i • v i = ∑ i, u i • v i) : t = u := by
  funext i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h (fun l => t l - u l)
    (by simp only [sub_smul, sum_sub_distrib, e, sub_self]) i)

set_option maxHeartbeats 500000 in
theorem lift_exact_tiling [NeZero Q] [Fact (Nat.Prime p)] (hr : 0 < r)
    {A : Fin r → Finset (Grid Q r)} (hA : IsExactTiling Q r A)
    (s : Fin r → Grid Q r → ZMod p)
    (hs : ∀ a : Fin r → Grid Q r, (∀ i, a i ∈ A i) → Function.Injective (fun i => s i (a i)))
    (b : Fin r → Grid Q r → Grid p r) :
    IsExactTiling (Q*p) r (fun i => liftColor Q p r (A i) (s i) (b i)) := by
  let L := fun i => liftColor Q p r (A i) (s i) (b i)
  have hc : ∀ i, (L i).card = Q*p := fun i => lift_card hr (hA.1 i) _ _
  refine ⟨hc, ?_⟩
  let T := Fintype.piFinset L
  let σ : T → Grid (Q*p) r := fun f => ∑ i, f.val i
  have repr (f : T) : ∃ (a : Fin r → Grid Q r) (t : Fin r → ZMod p),
      (∀ i, a i ∈ A i) ∧ ∀ i, f.val i = child (s i) (b i) (a i) (t i) := by
    have h (i : Fin r) := Fintype.mem_piFinset.mp f.property i
    simp only [L, liftColor, mem_image, mem_product, mem_univ, and_true, Prod.exists] at h
    choose a t ht using h
    exact ⟨a,t,fun i => (ht i).1, fun i => (ht i).2.symm⟩
  have hi : Function.Injective σ := by
    intro f g e
    obtain ⟨a,t,ha,hf⟩ := repr f
    obtain ⟨c,u,hc',hg⟩ := repr g
    unfold σ at e
    simp only [hf, hg, child] at e
    have eq := congrArg (reduce Q p r) e
    simp only [map_sum, reduce_pair] at eq
    have : c = a := (hA.2 (∑ i, a i)).unique ⟨hc',eq.symm⟩ ⟨ha,rfl⟩
    subst c
    simp only [sum_add_distrib, ← map_sum, add_right_inj] at e
    have he := high_inj e
    rw [add_right_inj] at he
    have htu := indep_eq (vandermonde_independent (p := p) (r := r) (d := r)
      (s := fun i => s i (a i)) le_rfl (hs a ha)) t u he
    subst u
    exact Subtype.ext (funext fun i => (hf i).trans (hg i).symm)
  have hb := (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hi, by
    rw [Fintype.card_coe, Fintype.card_piFinset]
    simp [hc, Grid, Fintype.card_fun, ZMod.card]⟩
  intro y
  obtain ⟨f,hf⟩ := hb.2 y
  exact ⟨f.val, ⟨Fintype.mem_piFinset.mp f.property,hf⟩, fun g h =>
    congrArg Subtype.val (hi (show σ ⟨g,Fintype.mem_piFinset.mpr h.1⟩ = σ f from
      h.2.trans hf.symm))⟩


private abbrev Tup (G : Type) (j : ℕ) := Fin j → G
private def tuples {G : Type} (F : Finset G) (j : ℕ) := Fintype.piFinset (fun _ : Fin j => F)

private lemma tuple_sum {G X R : Type} [DecidableEq G] [Fintype X] [AddCommMonoid R]
    {F : Finset G} (f : X → G) (hi : Function.Injective f)
    (hm : ∀ a, a ∈ F ↔ ∃ x, f x = a) (w : Tup G j → R) :
    ∑ a ∈ tuples F j, w a = ∑ x : Tup X j, w (fun i => f (x i)) := by
  symm
  apply sum_bij (fun x _ i => f (x i))
  · exact fun x _ => Fintype.mem_piFinset.mpr fun i => (hm _).mpr ⟨x i,rfl⟩
  · exact fun x _ y _ h => funext fun i => hi (congrFun h i)
  · intro a ha
    choose x hx using fun i => (hm _).mp (Fintype.mem_piFinset.mp ha i)
    exact ⟨x,mem_univ _,funext hx⟩
  · intros; rfl

private lemma energy_sum {G : Type} [AddCommGroup G] [DecidableEq G] (F : Finset G) (j : ℕ) :
    energy j F = ∑ a ∈ tuples F j, ∑ c ∈ tuples F j,
      if ∑ i, a i = ∑ i, c i then 1 else 0 := by
  rw [energy_eq_card_pairs, card_filter, sum_product]
  rfl

private lemma uniform_count {X Y : Type} [Fintype X] [Fintype Y]
    (P : X → Prop) [DecidablePred P] (shift : Y → X ≃ X)
    (h : ∀ x, ∃! y, P (shift y x)) :
    Fintype.card Y * (∑ x, if P x then 1 else 0 : ℕ) = Fintype.card X := by
  calc
    _ = ∑ y, ∑ x, if P (shift y x) then 1 else 0 := by
      simp_rw [show ∀ y, (∑ x, if P (shift y x) then 1 else 0 : ℕ) =
        ∑ x, if P x then 1 else 0 from fun y => Equiv.sum_comp (shift y) (fun x => if P x then 1 else 0)]
      simp
    _ = _ := by
      rw [sum_comm]
      have e (x : X) : (∑ y, if P (shift y x) then 1 else 0 : ℕ) = 1 := by
        obtain ⟨y,hy,hu⟩ := h x
        rw [sum_eq_single y, if_pos hy]
        · exact fun z _ hz => if_neg fun h' => hz (hu z h')
        · simp
      simp [e]

theorem energy_axisSet (hQ : 0 < Q) (hj : 1 ≤ j) (i : Fin r) :
    energy j (axisSet Q r i) = Q ^ (2 * j - 1) := by
  letI : NeZero Q := ⟨hQ.ne'⟩
  let f := fun t : ZMod Q => fun k : Fin r => if i = k then t else 0
  have hi : Function.Injective f := by
    intro a b h
    simpa [f] using congrFun h i
  have hm (a : Grid Q r) : a ∈ axisSet Q r i ↔ ∃ x, f x = a := by
    simp [axisSet, hQ.ne', f]
  have e (a : Tup (ZMod Q) j) : ∑ l, f (a l) = f (∑ l, a l) := by
    funext k
    by_cases h : i = k <;> simp [f, h, sum_apply]
  rw [energy_sum]
  simp_rw [tuple_sum f hi hm, e, hi.eq_iff]
  apply Nat.eq_of_mul_eq_mul_left hQ
  rw [mul_sum]
  have h (a : Tup (ZMod Q) j) :
      Q * (∑ c : Tup (ZMod Q) j, if ∑ l, a l = ∑ l, c l then 1 else 0) = Q^j := by
    let k : Fin j := ⟨0,hj⟩
    have u := uniform_count (fun c : Tup (ZMod Q) j => ∑ l, a l = ∑ l, c l)
      (fun y : ZMod Q => Equiv.addRight (fun l => if k = l then y else 0)) (by
        intro c
        simp only [Equiv.coe_addRight, Pi.add_apply, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
        exact ⟨(∑ l, a l) - ∑ l, c l, by abel, fun y hy => by rw [hy, add_sub_cancel_left]⟩)
    simpa [Tup, Fintype.card_fun, ZMod.card] using u
  simp_rw [h]
  simp only [sum_const, card_univ, smul_eq_mul, Tup, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [← pow_add, ← pow_succ']
  congr 1
  omega

section Lift
variable [NeZero Q] [NeZero p] (F : Finset (Grid Q r))
  (s : Grid Q r → ZMod p) (b : Grid Q r → Grid p r)

omit [NeZero Q] in
private lemma parent_sum (w : Tup (Grid Q r) j → ℕ) :
    ∑ a ∈ tuples F j, w a = ∑ x : Tup F j, w (fun i => x i) :=
  tuple_sum Subtype.val Subtype.val_injective (by simp) w

private lemma lifted_sum (hr : 0 < r) (w : Tup (Grid (Q*p) r) j → ℕ) :
    ∑ a ∈ tuples (liftColor Q p r F s b) j, w a =
      ∑ x : Tup F j, ∑ t : Grid p j, w (fun i => child s b (x i) (t i)) := by
  let f := fun z : F × ZMod p => child s b z.1 z.2
  have hi : Function.Injective f := by
    rintro ⟨x,t⟩ ⟨y,u⟩ h
    have e := child_inj hr s b (a₁ := (x.val,t)) (a₂ := (y.val,u)) h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Prod.mk.inj e).2
  have hm (a : Grid (Q*p) r) : a ∈ liftColor Q p r F s b ↔ ∃ x, f x = a := by
    simp [liftColor, f, Prod.exists, Subtype.exists, and_assoc, exists_and_left]
  rw [tuple_sum f hi hm, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow F (ZMod p) (Fin j)) _ _ (fun _ => rfl)

private lemma full_energy {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (D : Finset G) (n : ℕ) : energy n D = ∑ y : G, repCount n D y ^ 2 :=
  energy_eq_sum_superset (subset_univ _)

theorem energy_top_monotone (hr : 0 < r) :
    p^r * energy r F ≤ energy r (liftColor Q p r F s b) := by
  let L := liftColor Q p r F s b
  let φ : Grid Q r × Grid p r → Grid (Q*p) r := fun z => low p z.1 + high Q z.2
  have hb : Function.Bijective φ := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · rintro ⟨x,t⟩ ⟨y,u⟩ h
      change low p x + high Q t = low p y + high Q u at h
      have e := congrArg (reduce Q p r) h
      rw [reduce_pair, reduce_pair] at e
      subst y
      rw [high_inj (add_left_cancel h)]
    · simp [Grid, Fintype.card_fun, ZMod.card, mul_pow]
  have hsum (y : Grid Q r) : ∑ z : Grid p r, repCount r L (φ (y,z)) = p^r * repCount r F y := by
    have e (a : Grid (Q*p) r) :
        (∑ z : Grid p r, if a = φ (y,z) then 1 else 0 : ℕ) =
        if reduce Q p r a = y then 1 else 0 := by
      obtain ⟨⟨x,t⟩,rfl⟩ := hb.2 a
      simp only [hb.1.eq_iff, Prod.mk.injEq]
      unfold φ
      rw [reduce_pair]
      by_cases h : x = y <;> simp [h]
    unfold repCount
    simp only [card_filter]
    rw [sum_comm]
    simp_rw [e]
    change (∑ a ∈ tuples L r, if reduce Q p r (∑ i, a i) = y then 1 else 0) =
      p^r * ∑ a ∈ tuples F r, if ∑ i, a i = y then 1 else 0
    rw [lifted_sum F s b hr, parent_sum, mul_sum]
    simp only [map_sum, child, reduce_pair, sum_const, card_univ, smul_eq_mul]
    simp [Grid, Fintype.card_fun, ZMod.card]
  rw [full_energy, full_energy, ← Equiv.sum_comp (Equiv.ofBijective φ hb),
    Fintype.sum_prod_type, mul_sum]
  apply sum_le_sum
  intro y _
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Grid p r => (1 : ℕ))
    (fun z => repCount r L (φ (y,z)))
  simp only [one_mul, hsum, one_pow, sum_const, card_univ, smul_eq_mul, mul_one] at h
  rw [show Fintype.card (Grid p r) = p^r by simp [Grid, Fintype.card_fun, ZMod.card],
    mul_pow, sq (p^r), mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (pow_pos (NeZero.pos p) r)
end Lift

def labelPart (p r : ℕ) [NeZero p] (i : Fin r) :=
  univ.filter (fun z : ZMod p => z.val % r = i.val)

private lemma label_val [NeZero p] (i : Fin r) (u : ℕ) (hu : u < p/r) :
    (↑(i.val + r*u) : ZMod p).val = i.val + r*u := by
  apply ZMod.val_natCast_of_lt
  have h := Nat.mul_le_mul_left r hu
  have e := Nat.mul_div_le p r
  rw [Nat.mul_succ] at h
  omega

theorem label_partition [NeZero p] (hr : 0 < r) :
    (∀ z : ZMod p, ∃! i : Fin r, z ∈ labelPart p r i) ∧
    ∀ i : Fin r, p/r ≤ (labelPart p r i).card := by
  constructor
  · intro z
    simp only [labelPart, mem_filter, mem_univ, true_and]
    exact ⟨⟨_,Nat.mod_lt z.val hr⟩,rfl,fun _ h => Fin.ext h.symm⟩
  intro i
  let f (u : Fin (p/r)) := (↑(i.val + r*u.val) : ZMod p)
  have hi : Function.Injective f := by
    intro u v h
    have e := congrArg ZMod.val h
    simp only [f, label_val i _ u.isLt, label_val i _ v.isLt] at e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel e))
  have h : univ.image f ⊆ labelPart p r i := by
    intro z hz
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    simp only [labelPart, mem_filter, mem_univ, true_and, f, label_val i _ u.isLt]
    simp [Nat.mod_eq_of_lt i.isLt]
  simpa [card_image_of_injective _ hi] using card_le_card h

def labelCap (Q p r : ℕ) := (Q + p/r - 1)/(p/r)

theorem labelCap_bound (hr : 2 ≤ r) (hp : r < p) (hu : p ≤ 2*Q) :
    labelCap Q p r * p ≤ (2*r+2)*Q := by
  let n := p/r
  have hn : 0 < n := Nat.div_pos (by omega) (by omega)
  have h : p ≤ 2*r*n := by
    have e : p < r*n + r := by
      have := Nat.mod_lt p (show 0 < r by omega)
      have he : r*n + p%r = p := Nat.div_add_mod _ _
      omega
    nlinarith [Nat.mul_le_mul_left r hn]
  let m := labelCap Q p r
  have hm : m*n ≤ Q+n-1 := Nat.div_mul_le_self _ _
  by_cases hz : m = 0
  · change m*p ≤ _
    simp [hz]
  change m*p ≤ _
  calc
    _ = (m-1)*p + p := by rw [← Nat.succ_mul, show (m-1).succ = m by omega]
    _ ≤ (m-1)*(2*r*n) + 2*Q := Nat.add_le_add (Nat.mul_le_mul_left _ h) hu
    _ = 2*r*((m-1)*n) + 2*Q := by ring
    _ ≤ 2*r*Q + 2*Q := by
      have : (m-1)*n ≤ Q := by rw [Nat.sub_mul, one_mul]; omega
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ this) _
    _ = _ := by ring

theorem labelCap_real (hr : 2 ≤ r) (hp : r < p) (hu : p ≤ 2*Q) :
    (labelCap Q p r : ℝ) ≤ (2*(r : ℝ)+2)*Q/p := by
  apply (le_div_iff₀ (by exact_mod_cast (show 0 < p by omega))).mpr
  exact_mod_cast labelCap_bound hr hp hu

theorem label_frequency {F : Finset (Grid Q r)} {M : ℕ}
    (s : Grid Q r → ZMod p) (c : F → Fin M)
    (hc : Function.Injective (fun x : F => (s x,c x))) (z : ZMod p) :
    (univ.filter (fun x : F => s x = z)).card ≤ M := by
  let D := univ.filter (fun x : F => s x = z)
  have hi : Function.Injective (fun x : D => c x) := by
    intro x y h
    exact Subtype.ext (hc (Prod.ext ((mem_filter.mp x.property).2.trans
      (mem_filter.mp y.property).2.symm) h))
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hi

theorem balanced_labels [NeZero p] (hr : 2 ≤ r) (hp : r < p)
    (i : Fin r) (F : Finset (Grid Q r)) (hF : F.card = Q) :
    ∃ (s : Grid Q r → ZMod p) (c : F → Fin (labelCap Q p r)),
      (∀ x : F, s x ∈ labelPart p r i) ∧ Function.Injective (fun x : F => (s x,c x)) := by
  let n := p/r
  have hn : 0 < n := Nat.div_pos (by omega) (by omega)
  let e := Fintype.equivFinOfCardEq (show Fintype.card F = Q by rw [Fintype.card_coe,hF])
  let a (x : F) := (e x).val
  let s (x : Grid Q r) : ZMod p := if h : x ∈ F then ↑(i.val + r*(a ⟨x,h⟩ % n)) else 0
  have hs (x : F) : (s x).val = i.val + r*(a x % n) := by
    simp only [s, dif_pos x.property]
    exact label_val i _ (Nat.mod_lt _ hn)
  have hc (x : F) : a x / n < labelCap Q p r := by
    change a x / n < (Q+n-1)/n
    apply (Nat.le_div_iff_mul_le hn).mpr
    rw [Nat.succ_mul]
    have : a x < Q := (e x).isLt
    have := Nat.div_mul_le_self (a x) n
    omega
  refine ⟨s, fun x => ⟨_,hc x⟩, ?_, ?_⟩
  · intro x
    simp [labelPart, hs, Nat.mod_eq_of_lt i.isLt]
  intro x y h
  have h₁ := congrArg ZMod.val (Prod.mk.inj h).1
  rw [hs, hs] at h₁
  have h₂ : a x / n = a y / n := congrArg Fin.val (Prod.mk.inj h).2
  have h₃ := Nat.eq_of_mul_eq_mul_left (show 0 < r by omega) (Nat.add_left_cancel h₁)
  apply e.injective
  apply Fin.ext
  change a x = a y
  calc
    _ = a x % n + n*(a x / n) := (Nat.mod_add_div _ _).symm
    _ = _ := by rw [h₂, h₃, Nat.mod_add_div]

section Count
variable {X : Type} [DecidableEq X] [Fintype X] [Fact (Nat.Prime p)]

private def freq (x : Tup X j) (a : X) := (univ.filter (fun i => x i = a)).card

private def balanced (x y : Tup X j) := ∀ a, freq x a = freq y a

omit [Fintype X] in
private lemma covered {x y : Tup X j} (h : balanced x y) :
    ∃ n : Fin j → Fin j, ∀ i, y i = x (n i) := by
  have h' (i : Fin j) : ∃ l, y i = x l := by
    have ht : 0 < freq y (y i) := card_pos.mpr ⟨i,by simp⟩
    rw [← h] at ht
    obtain ⟨l,hl⟩ := card_pos.mp ht
    exact ⟨l,(mem_filter.mp hl).2.symm⟩
  exact ⟨fun i => Classical.choose (h' i), fun i => Classical.choose_spec (h' i)⟩

omit [Fact (Nat.Prime p)] in
private lemma repr_map (l : Fin j → ZMod p) :
    ∃ m : Fin j → Fin j, (∀ i, l (m i) = l i) ∧
      ∀ i k, l i = l k → m i = m k := by
  classical
  let f : Fin j → Set.range l := fun i => ⟨l i,i,rfl⟩
  have h (z : Set.range l) : ∃ i, l i = z.val := z.property
  choose g hg using h
  exact ⟨fun i => g (f i),fun i => hg (f i),fun _ _ e => congrArg g (Subtype.ext e)⟩

private lemma sparse_inj (hj : j ≤ r) (l : Fin j → ZMod p) (m : Fin j → Fin j)
    (hm : ∀ i k, l i = l k → m i = m k) (t u : Grid p j)
    (ht : ∀ i, m i ≠ i → t i = u i)
    (he : ∑ i, t i • vandermondeVec r p (l i) = ∑ i, u i • vandermondeVec r p (l i)) :
    t = u := by
  let S := univ.filter (fun i => m i = i)
  let e := (Fintype.equivFin S).symm
  have hS : Fintype.card S ≤ r := by
    rw [Fintype.card_coe]
    exact (card_le_univ S).trans (by simpa using hj)
  have hi : Function.Injective (fun k => l (e k)) := by
    intro a b h
    apply e.injective
    apply Subtype.ext
    have h' := hm _ _ h
    rw [(mem_filter.mp (e a).property).2, (mem_filter.mp (e b).property).2] at h'
    exact h'
  let w := fun i => (t i - u i) • vandermondeVec r p (l i)
  have hw : ∑ i ∈ S, w i = 0 := by
    rw [sum_subset (subset_univ S) (fun i _ h => by
      have h' : m i ≠ i := fun he' => h (mem_filter.mpr ⟨mem_univ _,he'⟩)
      simp [w, ht i h'])]
    simp only [w, sub_smul, sum_sub_distrib, he, sub_self]
  have he' : ∑ k, w (e k) = 0 := by
    rw [Equiv.sum_comp e (fun a => w a.val)]
    exact (sum_attach S w).trans hw
  have hz := Fintype.linearIndependent_iff.mp
    (vandermonde_independent (p := p) (s := fun k => l (e k)) hS hi)
    (fun k => t (e k) - u (e k)) he'
  funext i
  by_cases h : m i = i
  · obtain ⟨k,hk⟩ := e.surjective ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    simpa [hk] using sub_eq_zero.mp (hz k)
  exact ht i h

private def total (a : X → Grid Q r) (s : X → ZMod p) (b : X → Grid p r)
    (x : Tup X j) (t : Grid p j) :=
  (∑ i, low p (a (x i))) + high Q ((∑ i, b (x i)) +
    ∑ i, t i • vandermondeVec r p (s (x i)))

private lemma offset_count [NeZero Q] (hj : j < p)
    (a : X → Grid Q r) (s : X → ZMod p) (x y : Tup X j) (h : ¬ balanced x y)
    (t u : Grid p j) :
    p^r * (∑ b : X → Grid p r, if total a s b x t = total a s b y u then 1 else 0) ≤
      Fintype.card (X → Grid p r) := by
  classical
  unfold balanced at h
  push_neg at h
  obtain ⟨z,hz⟩ := h
  have lt (v : Tup X j) : freq v z < p :=
    lt_of_le_of_lt (card_le_univ _) (by simpa using hj)
  have hn : (freq x z : ZMod p) - (freq y z : ZMod p) ≠ 0 := by
    intro he
    have e := congrArg ZMod.val (sub_eq_zero.mp he)
    rw [ZMod.val_natCast_of_lt (lt x), ZMod.val_natCast_of_lt (lt y)] at e
    exact hz e
  let shift (v : Grid p r) := Equiv.addRight (fun w : X => if w = z then v else 0)
  have hs (b : X → Grid p r) (v : Grid p r) (l : Tup X j) (d : Grid p j) :
      total a s (shift v b) l d = total a s b l d + high Q ((freq l z : ZMod p) • v) := by
    have eq : (∑ i, if l i = z then v else 0) = (freq l z : ZMod p) • v := by
      rw [← sum_filter, sum_const, Nat.cast_smul_eq_nsmul]
      rfl
    simp only [total, shift, Equiv.coe_addRight, Pi.add_apply, sum_add_distrib, eq, map_add]
    abel
  let P := fun b => total a s b x t = total a s b y u
  have h1 (b : X → Grid p r) : (∑ v, if P (shift v b) then 1 else 0 : ℕ) ≤ 1 := by
    rw [← card_filter, card_le_one]
    intro v hv w hw
    have hv' := (mem_filter.mp hv).2
    have hw' := (mem_filter.mp hw).2
    unfold P at hv' hw'
    rw [hs, hs] at hv' hw'
    apply smul_right_injective (Grid p r) hn
    apply high_inj (Q := Q)
    simp only [sub_smul, map_sub]
    have eq {G : Type} [AddCommGroup G] {A B x y : G} (h : A+x = B+y) :
        x-y = B-A := by
      calc
        _ = (A+x)-y-A := by abel
        _ = _ := by rw [h]; abel
    exact (eq hv').trans (eq hw').symm
  have h2 := sum_le_sum (s := univ) (fun b _ => h1 b)
  rw [sum_comm] at h2
  have eq (v : Grid p r) : (∑ b, if P (shift v b) then 1 else 0 : ℕ) =
      ∑ b, if P b then 1 else 0 := Equiv.sum_comp (shift v) (fun b => if P b then 1 else 0)
  simp only [eq, sum_const, card_univ, smul_eq_mul, mul_one] at h2
  simpa only [Grid, Fintype.card_fun, Fintype.card_fin, ZMod.card] using h2

private abbrev DataPair (X : Type) (j p : ℕ) :=
  Tup X j × Tup X j × Grid p j × Grid p j

open scoped Classical in
-- Store one label in place of one parameter for each label class.
-- The other parameters and the total determine the omitted parameters by independence.
private lemma diagonal_count [NeZero Q] {M : ℕ} (hj : j ≤ r)
    (a : X → Grid Q r) (s : X → ZMod p) (c : X → Fin M)
    (hc : Function.Injective (fun x => (s x,c x))) (b : X → Grid p r) :
    (∑ z : DataPair X j p, if balanced z.1 z.2.1 ∧
      total a s b z.1 z.2.2.1 = total a s b z.2.1 z.2.2.2 then 1 else 0 : ℕ) ≤
      (j^j * (j^j * (M^j * (p^j * p^j)))) := by
  classical
  let D := univ.filter (fun z : DataPair X j p => balanced z.1 z.2.1 ∧
    total a s b z.1 z.2.2.1 = total a s b z.2.1 z.2.2.2)
  let x (z : D) := z.val.1
  let y (z : D) := z.val.2.1
  let t (z : D) := z.val.2.2.1
  let u (z : D) := z.val.2.2.2
  have h (z : D) : balanced (x z) (y z) ∧ total a s b (x z) (t z) = total a s b (y z) (u z) :=
    (mem_filter.mp z.property).2
  choose n hn using fun z => covered (h z).1
  choose m hm hmi using fun z => repr_map (fun i => s (x z i))
  let w (z : D) (i : Fin j) := if m z i = i then s (x z i) else t z i
  let code (z : D) := (m z,n z,(fun i => c (x z i)),w z,u z)
  have hi : Function.Injective code := by
    intro z v e
    simp only [code, Prod.mk.injEq] at e
    obtain ⟨em,en,ec,ew,eu⟩ := e
    have key (z : D) (i : Fin j) : w z (m z i) = s (x z i) := by
      rw [show w z (m z i) = _ from if_pos (hmi z _ _ (hm z i)), hm]
    have ex : x z = x v := by
      funext i
      apply hc
      exact Prod.ext (by dsimp only; rw [← key z i, ← key v i, ew, em]) (congrFun ec i)
    have ey : y z = y v := by
      funext i
      rw [hn, hn v, en, ex]
    have he := (h z).2
    rw [ey, eu, ← (h v).2, ← ex] at he
    unfold total at he
    have ht := add_left_cancel (high_inj (add_left_cancel he))
    have et : t z = t v := by
      apply sparse_inj hj (fun i => s (x z i)) (m z) (hmi z) _ _ _ ht
      intro i hne
      have e' := congrFun ew i
      simpa only [w, ← em, if_neg hne] using e'
    exact Subtype.ext (Prod.ext ex (Prod.ext ey (Prod.ext et eu)))
  rw [← card_filter, ← Fintype.card_coe]
  exact (Fintype.card_le_of_injective code hi).trans (by
    simp [Grid, Fintype.card_fun, ZMod.card])

end Count

def liftK (r j : ℕ) := j^j * (j^j * (2*r+2)^j)

section Moment
variable [NeZero Q] [Fact (Nat.Prime p)] (F : Finset (Grid Q r))
    (s : Grid Q r → ZMod p)

def extendOffset (b : F → Grid p r) (a : Grid Q r) :=
  if h : a ∈ F then b ⟨a,h⟩ else 0

omit [NeZero Q] in
private lemma child_total (b : F → Grid p r) (x : Tup F j) (t : Grid p j) :
    ∑ i, child s (extendOffset F b) (x i) (t i) =
      total Subtype.val (fun a : F => s a) b x t := by
  simp only [child, extendOffset, dif_pos (Subtype.property _), sum_add_distrib, ← map_sum, total]

set_option maxHeartbeats 800000 in
private lemma moment_nat (hr : 2 ≤ r) (hp : r < p) (hu : p ≤ 2*Q) (hj : j ≤ r)
    (c : F → Fin (labelCap Q p r)) (hc : Function.Injective (fun x : F => (s x,c x))) :
    p^r * (∑ b : F → Grid p r, energy j (liftColor Q p r F s (extendOffset F b))) ≤
      Fintype.card (F → Grid p r) *
        (p^j * p^j * energy j F + p^r * (liftK r j * (Q*p)^j)) := by
  classical
  let B := F → Grid p r
  let N := Fintype.card B
  let T := DataPair F j p
  let E (b : B) (z : T) := total Subtype.val (fun x : F => s x) b z.1 z.2.2.1 =
    total Subtype.val (fun x : F => s x) b z.2.1 z.2.2.2
  let P (z : T) := ∑ i, (z.1 i).val = ∑ i, (z.2.1 i).val
  let D (b : B) (z : T) := balanced z.1 z.2.1 ∧ E b z
  have hE (b : B) : energy j (liftColor Q p r F s (extendOffset F b)) =
      ∑ z : T, if E b z then 1 else 0 := by
    rw [energy_sum]
    simp only [lifted_sum F s _ (show 0 < r by omega), child_total, T, DataPair,
      Fintype.sum_prod_type, E]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
  have hP : (∑ z : T, if P z then 1 else 0 : ℕ) = p^j*p^j*energy j F := by
    rw [energy_sum]
    simp only [T, DataPair, Fintype.sum_prod_type, P, sum_const, card_univ,
      smul_eq_mul, parent_sum, mul_sum, Grid, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, Fintype.card_prod, mul_assoc]
  have hD (b : B) : (∑ z : T, if D b z then 1 else 0 : ℕ) ≤ liftK r j * (Q*p)^j := by
    apply (diagonal_count hj Subtype.val (fun x : F => s x) c hc b).trans
    calc
      _ = j^j * (j^j * ((labelCap Q p r * p)^j * p^j)) := by rw [mul_pow]; ring
      _ ≤ j^j * (j^j * (((2*r+2)*Q)^j * p^j)) := by
        have := Nat.pow_le_pow_left (labelCap_bound hr hp hu) j
        gcongr
      _ = _ := by unfold liftK; simp only [mul_pow]; ring
  have hred (b : B) (z : T) (h : E b z) : P z := by
    unfold E at h
    rw [← child_total, ← child_total] at h
    have e := congrArg (reduce Q p r) h
    simp only [map_sum, child, reduce_pair] at e
    exact e
  have h (z : T) :
      p^r * (∑ b : B, if E b z then 1 else 0 : ℕ) ≤
      N * (if P z then 1 else 0) + p^r * ∑ b : B, if D b z then 1 else 0 := by
    by_cases hz : balanced z.1 z.2.1
    · apply le_add_left
      simp only [D, hz, true_and, le_refl]
    apply le_add_right
    by_cases he : P z
    · rw [if_pos he, mul_one]
      exact offset_count (lt_of_le_of_lt hj hp) Subtype.val (fun x : F => s x) _ _ hz _ _
    simp [show ∀ b, ¬ E b z from fun b e => he (hred b z e)]
  simp_rw [hE]
  rw [sum_comm, mul_sum]
  apply (sum_le_sum (fun z _ => h z)).trans
  rw [sum_add_distrib, ← mul_sum, hP, ← mul_sum, sum_comm, mul_add]
  apply Nat.add_le_add_left
  have hd := sum_le_sum (s := univ) (fun b _ => hD b)
  rw [sum_const, card_univ, smul_eq_mul] at hd
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ hd

end Moment

def normEnergy {n r : ℕ} (F : Finset (Grid n r)) (j : ℕ) : ℝ :=
  (energy j F : ℝ) / (n : ℝ)^j

def lowerEnergy {n r : ℕ} (F : Finset (Grid n r)) : ℝ :=
  ∑ j ∈ Ico 1 r, normEnergy F j

def stepK (r : ℕ) : ℝ := (liftK r r : ℝ) + ∑ j ∈ Ico 1 r, (liftK r j : ℝ)

private lemma norm_nonneg {n : ℕ} (F : Finset (Grid n r)) (j : ℕ) :
    0 ≤ normEnergy F j := by unfold normEnergy; positivity

private lemma lower_nonneg {n : ℕ} (F : Finset (Grid n r)) :
    0 ≤ lowerEnergy F := sum_nonneg fun i _ => norm_nonneg F i

section Average
variable [NeZero Q] [Fact (Nat.Prime p)] (F : Finset (Grid Q r))
    (s : Grid Q r → ZMod p)

theorem lift_first_moment (hr : 2 ≤ r) (hp : r < p) (hu : p ≤ 2*Q) (hj : j ≤ r)
    (c : F → Fin (labelCap Q p r)) (hc : Function.Injective (fun x : F => (s x,c x))) :
    (∑ b : F → Grid p r, normEnergy (liftColor Q p r F s (extendOffset F b)) j) ≤
      (Fintype.card (F → Grid p r) : ℝ) *
        ((p : ℝ)^j / (p : ℝ)^r * normEnergy F j + liftK r j) := by
  have h := moment_nat F s hr hp hu hj c hc
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at h'
  have hq : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hp' : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  unfold normEnergy
  rw [← sum_div, Nat.cast_mul, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ (pow_pos hp' r)
  apply h'.trans
  simp only [mul_pow]
  have alg (A B D N E K : ℝ) (hB : B ≠ 0) (hD : D ≠ 0) :
      N * (A * A * E + B * (K * (D*A))) =
        B * (N * (A / B * (E / D) + K) * (D*A)) := by
    field_simp
    ring
  exact le_of_eq (alg _ _ _ _ _ _ (pow_ne_zero _ hp'.ne') (pow_ne_zero _ hq.ne'))

set_option maxHeartbeats 800000 in
/-- First-moment bound for any label map whose fibres on `F` have size at most `M`
with `M ≤ (2 * r + 2) * Q / p` (matching Proposition 8(ii) literally). -/
theorem lift_first_moment_general {M : ℕ} (hr : 2 ≤ r) (hp : r < p) (hj : j ≤ r)
    (hM : (M : ℝ) ≤ (2 * r + 2 : ℝ) * (Q : ℝ) / (p : ℝ))
    (c : F → Fin M) (hc : Function.Injective (fun x : F => (s x, c x))) :
    (∑ b : F → Grid p r, normEnergy (liftColor Q p r F s (extendOffset F b)) j) ≤
      (Fintype.card (F → Grid p r) : ℝ) *
        ((p : ℝ)^j / (p : ℝ)^r * normEnergy F j + liftK r j) := by
  classical
  have hq : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hp' : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hM_nat : M * p ≤ (2 * r + 2) * Q := by
    have h1 : (M : ℝ) * (p : ℝ) ≤ ((2 * r + 2 : ℝ) * (Q : ℝ)) :=
      (le_div_iff₀ hp').mp hM
    exact_mod_cast h1
  let B := F → Grid p r
  let N := Fintype.card B
  let T := DataPair F j p
  let E (b : B) (z : T) := total Subtype.val (fun x : F => s x) b z.1 z.2.2.1 =
    total Subtype.val (fun x : F => s x) b z.2.1 z.2.2.2
  let P (z : T) := ∑ i, (z.1 i).val = ∑ i, (z.2.1 i).val
  let D (b : B) (z : T) := balanced z.1 z.2.1 ∧ E b z
  have hE (b : B) : energy j (liftColor Q p r F s (extendOffset F b)) =
      ∑ z : T, if E b z then 1 else 0 := by
    rw [energy_sum]
    simp only [lifted_sum F s _ (show 0 < r by omega), child_total, T, DataPair,
      Fintype.sum_prod_type, E]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
  have hP : (∑ z : T, if P z then 1 else 0 : ℕ) = p^j*p^j*energy j F := by
    rw [energy_sum]
    simp only [T, DataPair, Fintype.sum_prod_type, P, sum_const, card_univ,
      smul_eq_mul, parent_sum, mul_sum, Grid, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, Fintype.card_prod, mul_assoc]
  have hD (b : B) : (∑ z : T, if D b z then 1 else 0 : ℕ) ≤ liftK r j * (Q*p)^j := by
    apply (diagonal_count hj Subtype.val (fun x : F => s x) c hc b).trans
    calc
      _ = j^j * (j^j * ((M * p)^j * p^j)) := by rw [mul_pow]; ring
      _ ≤ j^j * (j^j * (((2*r+2)*Q)^j * p^j)) := by
        have := Nat.pow_le_pow_left hM_nat j
        gcongr
      _ = _ := by unfold liftK; simp only [mul_pow]; ring
  have hred (b : B) (z : T) (h : E b z) : P z := by
    unfold E at h
    rw [← child_total, ← child_total] at h
    have e := congrArg (reduce Q p r) h
    simp only [map_sum, child, reduce_pair] at e
    exact e
  have hstep (z : T) :
      p^r * (∑ b : B, if E b z then 1 else 0 : ℕ) ≤
      N * (if P z then 1 else 0) + p^r * ∑ b : B, if D b z then 1 else 0 := by
    by_cases hz : balanced z.1 z.2.1
    · apply le_add_left
      simp only [D, hz, true_and, le_refl]
    apply le_add_right
    by_cases he : P z
    · rw [if_pos he, mul_one]
      exact offset_count (lt_of_le_of_lt hj hp) Subtype.val (fun x : F => s x) _ _ hz _ _
    simp [show ∀ b, ¬ E b z from fun b e => he (hred b z e)]
  have hnat :
      p^r * (∑ b : F → Grid p r, energy j (liftColor Q p r F s (extendOffset F b))) ≤
        Fintype.card (F → Grid p r) *
          (p^j * p^j * energy j F + p^r * (liftK r j * (Q*p)^j)) := by
    simp_rw [hE]
    rw [sum_comm, mul_sum]
    apply (sum_le_sum (fun z _ => hstep z)).trans
    rw [sum_add_distrib, ← mul_sum, hP, ← mul_sum, sum_comm, mul_add]
    apply Nat.add_le_add_left
    have hd := sum_le_sum (s := univ) (fun b _ => hD b)
    rw [sum_const, card_univ, smul_eq_mul] at hd
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hd
  have h' := Nat.cast_le (α := ℝ) |>.mpr hnat
  push_cast at h'
  unfold normEnergy
  rw [← sum_div, Nat.cast_mul, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ (pow_pos hp' r)
  apply h'.trans
  simp only [mul_pow]
  have alg (A B D N E K : ℝ) (hB : B ≠ 0) (hD : D ≠ 0) :
      N * (A * A * E + B * (K * (D*A))) =
        B * (N * (A / B * (E / D) + K) * (D*A)) := by
    field_simp
    ring
  exact le_of_eq (alg _ _ _ _ _ _ (pow_ne_zero _ hp'.ne') (pow_ne_zero _ hq.ne'))

theorem norm_top (hr : 0 < r) (b : Grid Q r → Grid p r) :
    normEnergy F r ≤ normEnergy (liftColor Q p r F s b) r := by
  have hq : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hp' : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  unfold normEnergy
  rw [Nat.cast_mul, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := Nat.cast_le (α := ℝ) |>.mpr (energy_top_monotone F s b hr)
  push_cast at h
  rw [mul_left_comm, mul_comm (energy r F : ℝ), mul_comm ((Q : ℝ)^r)]
  exact mul_le_mul_of_nonneg_right h (by positivity)

set_option maxHeartbeats 600000 in
theorem exists_good_lift_step (hr : 2 ≤ r) (hp : r < p) (hu : p ≤ 2*Q)
    (c : F → Fin (labelCap Q p r)) (hc : Function.Injective (fun x : F => (s x,c x))) :
    ∃ b : Grid Q r → Grid p r,
      lowerEnergy (liftColor Q p r F s b) ≤ stepK r + lowerEnergy F / p ∧
      normEnergy (liftColor Q p r F s b) r ≤ normEnergy F r + stepK r + lowerEnergy F / p := by
  let B := F → Grid p r
  let L (b : B) := liftColor Q p r F s (extendOffset F b)
  let N : ℝ := Fintype.card B
  have hp' : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have htop : ∑ b : B, normEnergy (L b) r ≤ N * (normEnergy F r + liftK r r) := by
    simpa only [div_self (pow_ne_zero r hp'.ne'), one_mul] using
      lift_first_moment F s hr hp hu le_rfl c hc
  have hlow : ∑ b : B, lowerEnergy (L b) ≤
      N * (lowerEnergy F / p + ∑ j ∈ Ico 1 r, (liftK r j : ℝ)) := by
    unfold lowerEnergy
    rw [sum_comm, sum_div, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro j hj
    have h := (mem_Ico.mp hj).2
    apply (lift_first_moment F s hr hp hu h.le c hc).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply add_le_add_right
    have he : (p : ℝ)^j / (p : ℝ)^r ≤ 1 / (p : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hp', one_mul, ← pow_succ]
      exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) h
    simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using
      mul_le_mul_of_nonneg_right he (norm_nonneg F j)
  have ha : (∑ b : B, (normEnergy (L b) r + lowerEnergy (L b))) ≤
      ∑ _ : B, (normEnergy F r + stepK r + lowerEnergy F / p) := by
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    apply (add_le_add htop hlow).trans
    unfold N stepK
    exact le_of_eq (by ring)
  obtain ⟨b,_,hb⟩ := exists_le_of_sum_le univ_nonempty ha
  have hm : normEnergy F r ≤ normEnergy (L b) r := norm_top F s (by omega) _
  refine ⟨extendOffset F b, ?_, ?_⟩
  · change lowerEnergy (L b) ≤ _
    linarith
  · exact (le_add_of_nonneg_right (lower_nonneg (L b))).trans hb

end Average

private lemma advance [NeZero Q] (hr : 2 ≤ r) (hpp : Nat.Prime p)
    (hp : r < p) (hu : p ≤ 2*Q) (A : Fin r → Finset (Grid Q r))
    (hA : IsExactTiling Q r A) {C H : ℝ} (hC : 0 < C) (hK : 2 * stepK r ≤ C)
    (hl : ∀ i, lowerEnergy (A i) ≤ C) (ht : ∀ i, normEnergy (A i) r ≤ H) :
    ∃ A' : Fin r → Finset (Grid (Q*p) r), IsExactTiling (Q*p) r A' ∧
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
  refine ⟨_, lift_exact_tiling (by omega) hA s hi b, ?_⟩
  have h (i : Fin r) : lowerEnergy (A i) / p ≤ C/3 := by
    exact div_le_div₀ hC.le (hl i) (by norm_num) (by exact_mod_cast (show 3 ≤ p by omega))
  exact ⟨fun i => (hb i).trans (by linarith [h i]),
    fun i => (hb' i).trans (by linarith [h i, ht i])⟩

private def Valid (r Q : ℕ) (ps : List ℕ) : Prop :=
  ∀ k (hk : k < ps.length), Nat.Prime (ps.get ⟨k,hk⟩) ∧
    r < ps.get ⟨k,hk⟩ ∧ ps.get ⟨k,hk⟩ ≤ 2 * (Q * (ps.take k).prod)

private lemma iterate_lift (hr : 2 ≤ r) {C : ℝ} (hC : 0 < C) (hK : 2 * stepK r ≤ C)
    (ps : List ℕ) (hQ : 0 < Q) (hv : Valid r Q ps)
    (A : Fin r → Finset (Grid Q r)) (hA : IsExactTiling Q r A)
    (H : ℝ) (hl : ∀ i, lowerEnergy (A i) ≤ C) (ht : ∀ i, normEnergy (A i) r ≤ H) :
    ∃ A' : Fin r → Finset (Grid (Q * ps.prod) r), IsExactTiling (Q * ps.prod) r A' ∧
      (∀ i, lowerEnergy (A' i) ≤ C) ∧
      (∀ i, normEnergy (A' i) r ≤ H + C * ps.length) := by
  induction ps generalizing Q H with
  | nil =>
    rw [List.prod_nil, Nat.mul_one, List.length_nil, Nat.cast_zero, mul_zero, add_zero]
    exact ⟨A,hA,hl,ht⟩
  | cons p ps ih =>
    letI : NeZero Q := ⟨hQ.ne'⟩
    have h := hv 0 (by simp)
    simp at h
    obtain ⟨A',hA',hl',ht'⟩ := advance hr h.1 h.2.1 h.2.2 A hA hC hK hl ht
    have hv' : Valid r (Q*p) ps := by
      intro k hk
      simpa [mul_assoc] using hv (k+1) (by simpa using hk)
    rw [List.prod_cons, ← mul_assoc, List.length_cons, Nat.cast_add, Nat.cast_one,
      show H + C * ((ps.length : ℝ) + 1) = H + C + C * ps.length by ring]
    exact ih (Nat.mul_pos hQ h.1.pos) hv' A' hA' (H+C) hl' ht'

theorem exists_multiscale_tiling (r : ℕ) (hr : 2 ≤ r) :
    ∃ (C_low C_top : ℝ), 0 < C_low ∧ 0 < C_top ∧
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
            (energy r (A i) : ℝ) ≤ C_top * (1 + ps.length : ℝ) * (N : ℝ) ^ r) := by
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
  refine ⟨C,C,hC,hC,?_⟩
  intro ps hv N
  have hq : 0 < q := by unfold q; omega
  have hn : 0 < N := by
    apply Nat.mul_pos hq
    apply Nat.pos_of_ne_zero
    intro he
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp (List.prod_eq_zero_iff.mp he)
    exact (hv k.val k.isLt).1.ne_zero hk
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  obtain ⟨B,hB,h₁,h₂⟩ := iterate_lift hr hC hK ps hq hv A (axis_exact_tiling hq) C hl ht
  refine ⟨B,hB,?_,?_⟩
  · intro i j hj hjr
    apply (div_le_iff₀ (pow_pos hn' j)).mp
    exact (single_le_sum (f := normEnergy (B i)) (fun k _ => norm_nonneg _ k)
      (mem_Ico.mpr ⟨hj,hjr⟩)).trans (h₁ i)
  intro i
  apply (div_le_iff₀ (pow_pos hn' r)).mp
  rw [mul_add, mul_one]
  exact h₂ i

end
end Erdos1192
