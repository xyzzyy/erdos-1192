import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.GeomSum
import Erdos1192.Energy

/-!
# Exact Mixed Digit Tiling and First-Moment Energy Bounds

This file formalizes Section 3 and Section 4 of the paper:
- Causal base-`p` digit tables `DigitTable p k r` for `N = p ^ k` and prime `p > r`.
- The product group `ProdGroup p k r = Fin r → ZMod (p ^ k)`, the graph `D ω`,
  and its coordinate rotations `D_rot ω i`.
- Exact tiling: the sum map `D_rot ω 0 × ⋯ × D_rot ω (r - 1) → ProdGroup p k r` is bijective.
- First-moment energy bound: averaging `energy j (D ω)` over all `ω : DigitTable p k r`
  gives `≤ HBound p k r j`.
- Existence (Markov + union bound): there exists `ω` with `energy j (D ω) ≤ 2 * r * HBound p k r j`
  simultaneously for all `1 ≤ j ≤ r`.
-/

open scoped BigOperators
open Finset

namespace Erdos1192

/-- Prefix of a single-coordinate digit table covering digit places `1, …, M`. -/
abbrev CoordTablePrefix (p M : ℕ) :=
  (d : Fin M) → Fin (p ^ (d.val + 1)) → Fin p

/-- A single-coordinate digit table for depth `k` (digit places `1, …, k - 1`). -/
abbrev CoordTable (p k : ℕ) :=
  CoordTablePrefix p (k - 1)

/-- Full digit table for `r - 1` coordinates and depth `k`. -/
abbrev DigitTable (p k r : ℕ) :=
  Fin (r - 1) → CoordTable p k

/-- The product group `(ℤ / p^k ℤ)^r`. -/
abbrev ProdGroup (p k r : ℕ) :=
  Fin r → ZMod (p ^ k)

/-- Evaluate a single-coordinate prefix table on a natural number `t`. -/
def evalCoordPrefix {p M : ℕ} (hp : 0 < p) (c : CoordTablePrefix p M) (t : ℕ) : ℕ :=
  ∑ d : Fin M, p ^ (d.val + 1) * (c d ⟨t % p ^ (d.val + 1), Nat.mod_lt t (pow_pos hp _)⟩).val

/-- Evaluate a single-coordinate digit table on a natural number `t`. -/
def evalCoord {p k : ℕ} (hp : 0 < p) (c : CoordTable p k) (t : ℕ) : ℕ :=
  evalCoordPrefix hp c t

/-- Causal dependence: `evalCoordPrefix c t` modulo `p ^ (m + 1)` depends only on `t % p ^ m`. -/
lemma evalCoordPrefix_zmod_eq_of_mod_eq {p M m : ℕ} (hp : 0 < p)
    (c : CoordTablePrefix p M) {t₁ t₂ : ℕ} (h : t₁ % p ^ m = t₂ % p ^ m) :
    (evalCoordPrefix hp c t₁ : ZMod (p ^ (m + 1))) =
      (evalCoordPrefix hp c t₂ : ZMod (p ^ (m + 1))) := by
  unfold evalCoordPrefix
  push_cast
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d.val < m
  · have hdle : d.val + 1 ≤ m := hd
    have hdvd : p ^ (d.val + 1) ∣ p ^ m := Nat.pow_dvd_pow p hdle
    have hmod : t₁ % p ^ (d.val + 1) = t₂ % p ^ (d.val + 1) := by
      rw [← Nat.mod_mod_of_dvd t₁ hdvd, h, Nat.mod_mod_of_dvd t₂ hdvd]
    have hfin : (⟨t₁ % p ^ (d.val + 1), Nat.mod_lt t₁ (pow_pos hp _)⟩ : Fin (p ^ (d.val + 1))) =
        ⟨t₂ % p ^ (d.val + 1), Nat.mod_lt t₂ (pow_pos hp _)⟩ := Fin.ext hmod
    rw [hfin]
  · have hmle : m + 1 ≤ d.val + 1 := by omega
    have hdvd : p ^ (m + 1) ∣ p ^ (d.val + 1) := Nat.pow_dvd_pow p hmle
    have hz : ((p ^ (d.val + 1) : ℕ) : ZMod (p ^ (m + 1))) = 0 :=
      (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    push_cast at hz ⊢
    rw [hz, zero_mul, zero_mul]

/-- The point `(t, g_1(t), …, g_{r-1}(t))` in `ProdGroup p k r`. -/
def pointOfParam {p k r : ℕ} (hp : 0 < p) (ω : DigitTable p k r) (t : Fin (p ^ k)) :
    ProdGroup p k r :=
  fun c =>
    if h : c.val = 0 then (t.val : ZMod (p ^ k))
    else (evalCoord hp (ω ⟨c.val - 1, by omega⟩) t.val : ZMod (p ^ k))

lemma pointOfParam_injective {p k r : ℕ} (hp : 0 < p) (hr : 0 < r) (ω : DigitTable p k r) :
    Function.Injective (pointOfParam hp ω) := by
  intro t₁ t₂ h
  have h0 := congr_fun h ⟨0, hr⟩
  simp only [pointOfParam, dite_true] at h0
  have h1 : t₁.val % p ^ k = t₂.val % p ^ k := by
    have := congr_arg ZMod.val h0
    simpa [ZMod.val_natCast] using this
  rw [Nat.mod_eq_of_lt t₁.isLt, Nat.mod_eq_of_lt t₂.isLt] at h1
  exact Fin.ext h1

/-- Index rotation sending `c` to `c - i (mod r)`. -/
def rotIdx {r : ℕ} (hr : 0 < r) (i c : Fin r) : Fin r :=
  ⟨(c.val + r - i.val) % r, Nat.mod_lt _ hr⟩

/-- Inverse index rotation sending `c` to `c + i (mod r)`. -/
def rotIdxInv {r : ℕ} (hr : 0 < r) (i c : Fin r) : Fin r :=
  ⟨(c.val + i.val) % r, Nat.mod_lt _ hr⟩

lemma rotIdx_rotIdxInv {r : ℕ} (hr : 0 < r) (i c : Fin r) :
    rotIdx hr i (rotIdxInv hr i c) = c := by
  apply Fin.ext
  simp only [rotIdx, rotIdxInv]
  have hc := c.isLt
  have hi := i.isLt
  by_cases h : c.val + i.val < r
  · rw [Nat.mod_eq_of_lt h]
    have h1 : c.val + i.val + r - i.val = c.val + r := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  · have hmod : (c.val + i.val) % r = c.val + i.val - r := by
      have h1 : c.val + i.val = (c.val + i.val - r) + r := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have h1 : c.val + i.val - r + r - i.val = c.val := by omega
    rw [h1, Nat.mod_eq_of_lt hc]

lemma rotIdxInv_rotIdx {r : ℕ} (hr : 0 < r) (i c : Fin r) :
    rotIdxInv hr i (rotIdx hr i c) = c := by
  apply Fin.ext
  simp only [rotIdx, rotIdxInv]
  have hc := c.isLt
  have hi := i.isLt
  by_cases h : c.val + r - i.val < r
  · rw [Nat.mod_eq_of_lt h]
    have h1 : c.val + r - i.val + i.val = c.val + r := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  · have hmod : (c.val + r - i.val) % r = c.val - i.val := by
      have h1 : c.val + r - i.val = (c.val - i.val) + r := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have h1 : c.val - i.val + i.val = c.val := by omega
    rw [h1, Nat.mod_eq_of_lt hc]

lemma rotIdx_eq_zero_iff {r : ℕ} (hr : 0 < r) (i c : Fin r) :
    (rotIdx hr i c).val = 0 ↔ c = i := by
  simp only [rotIdx]
  have hc := c.isLt
  have hi := i.isLt
  constructor
  · intro h
    apply Fin.ext
    by_cases hlt : c.val + r - i.val < r
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have h1 : c.val + r - i.val = (c.val - i.val) + r := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      omega
  · rintro rfl
    have h1 : c.val + r - c.val = r := by omega
    rw [h1, Nat.mod_self]

/-- Coordinate rotation as an additive equivalence of `ProdGroup p k r`. -/
def rotEquiv {p k r : ℕ} (hr : 0 < r) (i : Fin r) :
    ProdGroup p k r ≃+ ProdGroup p k r where
  toFun z c := z (rotIdx hr i c)
  invFun z c := z (rotIdxInv hr i c)
  left_inv z := by funext c; exact congr_arg z (rotIdx_rotIdxInv hr i c)
  right_inv z := by funext c; exact congr_arg z (rotIdxInv_rotIdx hr i c)
  map_add' _ _ := rfl

/-- The base digit graph `D(ω) ⊆ ProdGroup p k r`. -/
def digitGraph {p k r : ℕ} (hp : 0 < p) (ω : DigitTable p k r) : Finset (ProdGroup p k r) :=
  Finset.univ.image (pointOfParam hp ω)

/-- The `i`-th rotated copy `D_i(ω) ⊆ ProdGroup p k r`. -/
def digitGraphRot {p k r : ℕ} (hp : 0 < p) (hr : 0 < r) (ω : DigitTable p k r) (i : Fin r) :
    Finset (ProdGroup p k r) :=
  (digitGraph hp ω).image (rotEquiv hr i)

lemma energy_digitGraphRot {p k r : ℕ} (hp : 0 < p) (hr : 0 < r) (ω : DigitTable p k r)
    (i : Fin r) (j : ℕ) :
    energy j (digitGraphRot hp hr ω i) = energy j (digitGraph hp ω) := by
  unfold digitGraphRot
  exact energy_map_addEquiv j (digitGraph hp ω) (rotEquiv hr i)

/-- Exact tiling: the mixed sum map `(t_0, …, t_{r-1}) ↦ ∑_i ρ_i(φ_ω(t_i))` is a bijection. -/
theorem exact_tiling {p k r : ℕ} (hp : 0 < p) (hr : 0 < r) (ω : DigitTable p k r) :
    Function.Bijective
      (fun t : Fin r → Fin (p ^ k) =>
        ∑ i : Fin r, rotEquiv hr i (pointOfParam hp ω (t i))) := by
  haveI : NeZero (p ^ k) := ⟨(pow_pos hp k).ne'⟩
  have hcard : Fintype.card (Fin r → Fin (p ^ k)) = Fintype.card (ProdGroup p k r) := by
    simp [ProdGroup, ZMod.card]
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, hcard⟩
  intro t u htu
  -- Prove by induction on m ≤ k that ∀ i, (t i).val % p ^ m = (u i).val % p ^ m.
  have hmod : ∀ m : ℕ, m ≤ k → ∀ i : Fin r, (t i).val % p ^ m = (u i).val % p ^ m := by
    intro m
    induction m with
    | zero =>
      intro _ i
      simp [Nat.mod_one]
    | succ m ih =>
      intro hmk i
      have ihm := ih (by omega)
      -- Evaluate htu at coordinate i, and reduce from ZMod (p^k) to ZMod (p^(m+1)).
      have hcoord : (∑ j : Fin r, rotEquiv hr j (pointOfParam hp ω (t j))) i =
          (∑ j : Fin r, rotEquiv hr j (pointOfParam hp ω (u j))) i := congr_fun htu i
      simp only [Finset.sum_apply] at hcoord
      have hdvd : p ^ (m + 1) ∣ p ^ k := Nat.pow_dvd_pow p hmk
      have hcast := congr_arg (ZMod.castHom hdvd (ZMod (p ^ (m + 1)))) hcoord
      simp only [map_sum] at hcast
      -- Split the sum at j = i: the j ≠ i terms agree by causal dependence!
      have hne : ∀ j : Fin r, j ≠ i →
          ZMod.castHom hdvd (ZMod (p ^ (m + 1))) (rotEquiv hr j (pointOfParam hp ω (t j)) i) =
          ZMod.castHom hdvd (ZMod (p ^ (m + 1))) (rotEquiv hr j (pointOfParam hp ω (u j)) i) := by
        intro j hji
        simp only [rotEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, pointOfParam]
        have hnz : (rotIdx hr j i).val ≠ 0 := by
          intro hz
          exact hji ((rotIdx_eq_zero_iff hr j i).mp hz).symm
        simp only [hnz, dite_false, map_natCast]
        exact evalCoordPrefix_zmod_eq_of_mod_eq hp _ (ihm j)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hcast
      have hsum_eq :
          ∑ x ∈ Finset.univ.erase i,
            ZMod.castHom hdvd (ZMod (p ^ (m + 1))) (rotEquiv hr x (pointOfParam hp ω (t x)) i) =
          ∑ x ∈ Finset.univ.erase i,
            ZMod.castHom hdvd (ZMod (p ^ (m + 1))) (rotEquiv hr x (pointOfParam hp ω (u x)) i) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hne x (Finset.ne_of_mem_erase hx)
      rw [hsum_eq] at hcast
      have hi_eq := add_right_cancel hcast
      have hzero : (rotIdx hr i i).val = 0 := (rotIdx_eq_zero_iff hr i i).mpr rfl
      simp only [rotEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, pointOfParam, hzero, dite_true,
        map_natCast] at hi_eq
      have hval := congr_arg ZMod.val hi_eq
      haveI : NeZero (p ^ (m + 1)) := ⟨(pow_pos hp (m + 1)).ne'⟩
      simpa [ZMod.val_natCast] using hval
  funext i
  have hk_eq := hmod k le_rfl i
  rw [Nat.mod_eq_of_lt (t i).isLt, Nat.mod_eq_of_lt (u i).isLt] at hk_eq
  exact Fin.ext hk_eq

/-! ### First-moment counting and energy bounds -/

/-- Two `j`-tuples of natural numbers have the same multiset of residues modulo `M`. -/
def SameModMultiset {j : ℕ} (M : ℕ) (t u : Fin j → ℕ) : Prop :=
  ∀ v : ℕ, (Finset.univ.filter (fun b : Fin j => t b % M = v)).card =
           (Finset.univ.filter (fun b : Fin j => u b % M = v)).card

lemma sameModMultiset_iff_fin {j M : ℕ} (hM : 0 < M) (t u : Fin j → ℕ) :
    SameModMultiset M t u ↔
      ∀ v : Fin M, (Finset.univ.filter (fun b : Fin j => t b % M = v.val)).card =
                   (Finset.univ.filter (fun b : Fin j => u b % M = v.val)).card := by
  constructor
  · intro h v; exact h v.val
  · intro h v
    by_cases hv : v < M
    · exact h ⟨v, hv⟩
    · have h1 : Finset.univ.filter (fun b : Fin j => t b % M = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro b _ hb
        have := Nat.mod_lt (t b) hM
        omega
      have h2 : Finset.univ.filter (fun b : Fin j => u b % M = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro b _ hb
        have := Nat.mod_lt (u b) hM
        omega
      rw [h1, h2]

instance instDecidableSameModMultiset {j M : ℕ} (hM : 0 < M) (t u : Fin j → ℕ) :
    Decidable (SameModMultiset M t u) :=
  decidable_of_iff _ (sameModMultiset_iff_fin hM t u).symm

lemma sameModMultiset_one {j : ℕ} (t u : Fin j → ℕ) : SameModMultiset 1 t u := by
  intro v
  simp [Nat.mod_one]

lemma sameModMultiset_of_dvd {j M₁ M₂ : ℕ} (hdvd : M₁ ∣ M₂) {t u : Fin j → ℕ}
    (h : SameModMultiset M₂ t u) : SameModMultiset M₁ t u := by
  by_cases hM₂ : M₂ = 0
  · subst hM₂
    intro v
    have hM₁ : M₁ = 0 ∨ 0 < M₁ := Nat.eq_zero_or_pos M₁
    rcases hM₁ with rfl | hM₁pos
    · exact h v
    · -- Every natural agrees mod 0 means exact equality of multisets;
      -- actually we only ever call this for positive powers of p!
      have : ∀ x : ℕ, x % 0 = x := Nat.mod_zero
      -- Sum over fiber of mod M₁ is finite via image
      let S := (Finset.univ.image t ∪ Finset.univ.image u).filter (fun w => w % M₁ = v)
      have hcard_eq : ∀ f : Fin j → ℕ, (∀ b, f b ∈ Finset.univ.image t ∪ Finset.univ.image u) →
          (Finset.univ.filter (fun b => f b % M₁ = v)).card =
            ∑ w ∈ S, (Finset.univ.filter (fun b => f b % 0 = w)).card := by
        intro f hf
        rw [← Finset.card_biUnion]
        · congr 1
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Nat.mod_zero, S]
          constructor
          · intro hb
            exact ⟨f b, ⟨hf b, hb⟩, rfl⟩
          · rintro ⟨w, ⟨_, hw⟩, rfl⟩
            exact hw
        · intro w₁ _ w₂ _ hne
          rw [Finset.disjoint_left]
          intro b hb₁ hb₂
          simp only [Finset.mem_filter, Nat.mod_zero] at hb₁ hb₂
          exact hne (hb₁.2.symm.trans hb₂.2)
      rw [hcard_eq t (fun b => Finset.mem_union_left _ (Finset.mem_image_of_mem t (Finset.mem_univ b))),
          hcard_eq u (fun b => Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ b)))]
      exact Finset.sum_congr rfl (fun w _ => h w)
  · have hM₂pos : 0 < M₂ := Nat.pos_of_ne_zero hM₂
    intro v
    let S := (Finset.range M₂).filter (fun w => w % M₁ = v)
    have hcard_eq : ∀ f : Fin j → ℕ,
        (Finset.univ.filter (fun b => f b % M₁ = v)).card =
          ∑ w ∈ S, (Finset.univ.filter (fun b => f b % M₂ = w)).card := by
      intro f
      rw [← Finset.card_biUnion]
      · congr 1
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range, S]
        constructor
        · intro hb
          refine ⟨f b % M₂, ⟨Nat.mod_lt _ hM₂pos, ?_⟩, rfl⟩
          rwa [Nat.mod_mod_of_dvd _ hdvd]
        · rintro ⟨w, ⟨_, hw⟩, hfb⟩
          rw [← Nat.mod_mod_of_dvd (f b) hdvd, hfb, hw]
      · intro w₁ _ w₂ _ hne
        rw [Finset.disjoint_left]
        intro b hb₁ hb₂
        simp only [Finset.mem_filter] at hb₁ hb₂
        exact hne (hb₁.2.symm.trans hb₂.2)
    rw [hcard_eq t, hcard_eq u]
    exact Finset.sum_congr rfl (fun w _ => h w)

/-- If `SameModMultiset M t u`, there is a permutation `σ` with `u b % M = t (σ b) % M`. -/
lemma exists_perm_of_sameModMultiset {j M : ℕ} (hM : 0 < M) {t u : Fin j → ℕ}
    (h : SameModMultiset M t u) :
    ∃ σ : Equiv.Perm (Fin j), ∀ b : Fin j, u b % M = t (σ b) % M := by
  classical
  -- For each residue v : Fin M, choose a bijection between the u-fiber and t-fiber.
  have hfib : ∀ v : Fin M,
      Nonempty ({b : Fin j // u b % M = v.val} ≃ {b : Fin j // t b % M = v.val}) := by
    intro v
    apply Fintype.card_eq.mp
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (h v.val).symm
  -- Glue the fiber bijections together into a bijection on Fin j.
  let f : Fin j → Fin j := fun b =>
    ( (hfib ⟨u b % M, Nat.mod_lt _ hM⟩).some ⟨b, rfl⟩ ).val
  have hf_mod : ∀ b : Fin j, t (f b) % M = u b % M := fun b =>
    ( (hfib ⟨u b % M, Nat.mod_lt _ hM⟩).some ⟨b, rfl⟩ ).property
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ hEq
    have hmod_eq : u b₁ % M = u b₂ % M := by
      rw [← hf_mod b₁, hEq, hf_mod b₂]
    have hv : (⟨u b₁ % M, Nat.mod_lt _ hM⟩ : Fin M) = ⟨u b₂ % M, Nat.mod_lt _ hM⟩ :=
      Fin.ext hmod_eq
    have hsub : ( (hfib ⟨u b₁ % M, Nat.mod_lt _ hM⟩).some ⟨b₁, rfl⟩ ) =
        ( (hfib ⟨u b₁ % M, Nat.mod_lt _ hM⟩).some ⟨b₂, hmod_eq.symm⟩ ) := by
      apply Subtype.ext
      have hcast : ∀ (v₁ v₂ : Fin M) (h : v₁ = v₂) (x : {b : Fin j // u b % M = v₂.val}),
          ((hfib v₁).some ⟨x.val, x.property.trans (congr_arg Fin.val h.symm)⟩).val =
          ((hfib v₂).some x).val := by
        rintro v _ rfl x; rfl
      change f b₁ = ((hfib ⟨u b₁ % M, Nat.mod_lt _ hM⟩).some ⟨b₂, hmod_eq.symm⟩).val
      rw [hEq]
      exact (hcast ⟨u b₁ % M, Nat.mod_lt _ hM⟩ ⟨u b₂ % M, Nat.mod_lt _ hM⟩ hv ⟨b₂, rfl⟩).symm
    have hinj := (hfib ⟨u b₁ % M, Nat.mod_lt _ hM⟩).some.injective hsub
    exact congr_arg Subtype.val hinj
  let σ : Equiv.Perm (Fin j) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  exact ⟨σ, fun b => (hf_mod b).symm⟩

open Classical in
/-- Counting bound (3): pairs `(t, u)` in `(Fin (p^k))^j` with equal sum mod `p^k` and
`SameModMultiset (p^s) t u` have cardinality at most `j! * (p^k)^j * (p^(k-s))^(j-1)`. -/
lemma card_pairs_sameModMultiset_le {p k j s : ℕ} (hp : 0 < p) (hj : 1 ≤ j) (hsk : s ≤ k) :
    (Finset.univ.filter (fun pair : (Fin j → Fin (p ^ k)) × (Fin j → Fin (p ^ k)) =>
      (∑ b : Fin j, ((pair.1 b).val : ZMod (p ^ k))) =
        (∑ b : Fin j, ((pair.2 b).val : ZMod (p ^ k))) ∧
      SameModMultiset (p ^ s) (fun b => (pair.1 b).val) (fun b => (pair.2 b).val))).card ≤
    j.factorial * (p ^ k) ^ j * (p ^ (k - s)) ^ (j - 1) := by
  classical
  have hNpos : 0 < p ^ k := pow_pos hp k
  haveI : NeZero (p ^ k) := ⟨hNpos.ne'⟩
  have hps_pos : 0 < p ^ s := pow_pos hp s
  have hpks_pos : 0 < p ^ (k - s) := pow_pos hp (k - s)
  have hmul_pow : p ^ s * p ^ (k - s) = p ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hsk]
  -- Parameter space: (t, σ, q) where q specifies the upper digits of u_0, …, u_{j-2}.
  let Param := (Fin j → Fin (p ^ k)) × Equiv.Perm (Fin j) × (Fin (j - 1) → Fin (p ^ (k - s)))
  let recon : Param → (Fin j → Fin (p ^ k)) × (Fin j → Fin (p ^ k)) := fun ⟨t, σ, q⟩ =>
    let uInit : Fin (j - 1) → Fin (p ^ k) := fun b =>
      let b' : Fin j := ⟨b.val, by omega⟩
      ⟨(t (σ b')).val % p ^ s + p ^ s * (q b).val, by
        have h1 : (t (σ b')).val % p ^ s < p ^ s := Nat.mod_lt _ hps_pos
        have h2 : (q b).val + 1 ≤ p ^ (k - s) := (q b).isLt
        calc (t (σ b')).val % p ^ s + p ^ s * (q b).val
            < p ^ s + p ^ s * (q b).val := Nat.add_lt_add_right h1 _
          _ = p ^ s * ((q b).val + 1) := by ring
          _ ≤ p ^ s * p ^ (k - s) := Nat.mul_le_mul_left _ h2
          _ = p ^ k := hmul_pow⟩
    let lastZMod : ZMod (p ^ k) :=
      (∑ b : Fin j, ((t b).val : ZMod (p ^ k))) -
        (∑ b : Fin (j - 1), ((uInit b).val : ZMod (p ^ k)))
    let u : Fin j → Fin (p ^ k) := fun b =>
      if hb : b.val < j - 1 then uInit ⟨b.val, hb⟩
      else ⟨lastZMod.val, ZMod.val_lt lastZMod⟩
    (t, u)
  -- Show every filtered pair is in the image of `recon`.
  have hsub : Finset.univ.filter (fun pair : (Fin j → Fin (p ^ k)) × (Fin j → Fin (p ^ k)) =>
      (∑ b : Fin j, ((pair.1 b).val : ZMod (p ^ k))) =
        (∑ b : Fin j, ((pair.2 b).val : ZMod (p ^ k))) ∧
      SameModMultiset (p ^ s) (fun b => (pair.1 b).val) (fun b => (pair.2 b).val)) ⊆
      Finset.univ.image recon := by
    intro ⟨t, u⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨hsum, hsame⟩
    obtain ⟨σ, hσ⟩ := exists_perm_of_sameModMultiset hps_pos hsame
    let q : Fin (j - 1) → Fin (p ^ (k - s)) := fun b =>
      ⟨(u ⟨b.val, by omega⟩).val / p ^ s, by
        rw [Nat.div_lt_iff_lt_mul hps_pos, mul_comm (p ^ (k - s)), hmul_pow]
        exact (u ⟨b.val, by omega⟩).isLt⟩
    refine Finset.mem_image.mpr ⟨⟨t, σ, q⟩, Finset.mem_univ _, ?_⟩
    simp only [recon, Prod.mk.injEq, true_and]
    funext b
    by_cases hb : b.val < j - 1
    · simp only [hb, dite_true]
      apply Fin.ext
      have hb' : (⟨b.val, by omega⟩ : Fin j) = b := Fin.ext rfl
      simp only [q, hb']
      rw [← hσ b, Nat.mod_add_div]
    · simp only [hb, dite_false]
      have hb_eq : b.val = j - 1 := by have := b.isLt; omega
      -- Show lastZMod = ((u b).val : ZMod (p ^ k))
      have hinit_eq : ∀ c : Fin (j - 1),
          ((t (σ ⟨c.val, by omega⟩)).val % p ^ s + p ^ s * ((u ⟨c.val, by omega⟩).val / p ^ s)) =
            (u ⟨c.val, by omega⟩).val := by
        intro c
        rw [← hσ ⟨c.val, by omega⟩, Nat.mod_add_div]
      have hsum_split :
          (∑ c : Fin j, ((u c).val : ZMod (p ^ k))) =
            (∑ c : Fin (j - 1), ((u ⟨c.val, by omega⟩).val : ZMod (p ^ k))) +
              ((u b).val : ZMod (p ^ k)) := by
        have hlast : b ∈ (Finset.univ : Finset (Fin j)) := Finset.mem_univ b
        rw [← Finset.sum_erase_add _ _ hlast]
        congr 1
        symm
        refine Finset.sum_bij (fun (c : Fin (j - 1)) _ => (⟨c.val, by omega⟩ : Fin j))
          (fun c _ => Finset.mem_erase.mpr ⟨by
            intro heq
            have hval := congr_arg Fin.val heq
            dsimp only at hval
            have hc := c.isLt
            omega, Finset.mem_univ _⟩)
          (fun c₁ _ c₂ _ h => Fin.ext (by simpa using congr_arg Fin.val h))
          (fun c hc => ?_)
          (fun c _ => rfl)
        have hne : c ≠ b := (Finset.mem_erase.mp hc).1
        have hc_lt : c.val < j := c.isLt
        have hlt : c.val < j - 1 := by
          have : c.val ≠ j - 1 := fun h => hne (Fin.ext (by omega))
          omega
        exact ⟨⟨c.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      have hlast_eq :
          (∑ c : Fin j, ((t c).val : ZMod (p ^ k))) -
            (∑ c : Fin (j - 1),
              (((t (σ ⟨c.val, by omega⟩)).val % p ^ s +
                p ^ s * ((u ⟨c.val, by omega⟩).val / p ^ s) : ℕ) : ZMod (p ^ k))) =
            ((u b).val : ZMod (p ^ k)) := by
        have hcongr :
            (∑ c : Fin (j - 1),
              (((t (σ ⟨c.val, by omega⟩)).val % p ^ s +
                p ^ s * ((u ⟨c.val, by omega⟩).val / p ^ s) : ℕ) : ZMod (p ^ k))) =
            (∑ c : Fin (j - 1), ((u ⟨c.val, by omega⟩).val : ZMod (p ^ k))) := by
          apply Finset.sum_congr rfl
          intro c _
          rw [hinit_eq c]
        rw [hcongr, hsum, hsum_split, add_sub_cancel_left]
      apply Fin.ext
      change ((∑ c : Fin j, ((t c).val : ZMod (p ^ k))) -
        (∑ c : Fin (j - 1),
          (((t (σ ⟨c.val, by omega⟩)).val % p ^ s +
            p ^ s * ((u ⟨c.val, by omega⟩).val / p ^ s) : ℕ) : ZMod (p ^ k)))).val = (u b).val
      rw [hlast_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (u b).isLt]
  calc (Finset.univ.filter _).card
      ≤ (Finset.univ.image recon).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset Param).card := Finset.card_image_le
    _ = j.factorial * (p ^ k) ^ j * (p ^ (k - s)) ^ (j - 1) := by
      simp only [Param, Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
        Fintype.card_perm, Finset.prod_const, Finset.card_fin]
      ring

/-- Helper: in a prime modulus `p`, a linear equation `a * x + B = 0` with `a ≠ 0` has at most
one solution `x : Fin p` (in fact, exactly one), so the number of `row : Fin M → Fin p`
satisfying `B + ∑ v, c v * row v = 0` is at most `card(Fin M → Fin p) / p`. -/
lemma card_linear_zmod_eq_zero_le {p M : ℕ} (hp : Nat.Prime p)
    (c : Fin M → ZMod p) (v₀ : Fin M) (hv₀ : c v₀ ≠ 0) (B : ZMod p) :
    p * (Finset.univ.filter (fun row : Fin M → Fin p =>
      B + ∑ v : Fin M, c v * ((row v).val : ZMod p) = 0)).card ≤
      Fintype.card (Fin M → Fin p) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  -- For any two solutions that agree outside v₀, they must also agree at v₀.
  let good := Finset.univ.filter (fun row : Fin M → Fin p =>
    B + ∑ v : Fin M, c v * ((row v).val : ZMod p) = 0)
  let Φ : (Fin p × (Fin M → Fin p)) → (Fin M → Fin p) := fun ⟨δ, row⟩ v =>
    if v = v₀ then ⟨((row v₀).val + δ.val) % p, Nat.mod_lt _ hp.pos⟩ else row v
  -- Φ is injective on Fin p × good!
  have hΦ_inj : Set.InjOn Φ (↑((Finset.univ : Finset (Fin p)) ×ˢ good)) := by
    intro ⟨δ₁, r₁⟩ h₁ ⟨δ₂, r₂⟩ h₂ hEq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, true_and,
      Finset.mem_filter, good] at h₁ h₂
    -- First, r₁ and r₂ agree at all v ≠ v₀.
    have hne : ∀ v : Fin M, v ≠ v₀ → r₁ v = r₂ v := by
      intro v hv
      have := congr_fun hEq v
      simpa [Φ, hv] using this
    -- Since both r₁ and r₂ satisfy the linear equation and agree outside v₀, they agree at v₀!
    have hr_v₀ : r₁ v₀ = r₂ v₀ := by
      have h1 := h₁
      have h2 := h₂
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)] at h1 h2
      have hsum_eq : ∑ v ∈ Finset.univ.erase v₀, c v * ((r₁ v).val : ZMod p) =
          ∑ v ∈ Finset.univ.erase v₀, c v * ((r₂ v).val : ZMod p) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [hne v (Finset.ne_of_mem_erase hv)]
      have hdiff : c v₀ * ((r₁ v₀).val : ZMod p) = c v₀ * ((r₂ v₀).val : ZMod p) := by
        rw [hsum_eq] at h1
        have hsub : (B + (c v₀ * ((r₁ v₀).val : ZMod p) +
              ∑ v ∈ Finset.univ.erase v₀, c v * ((r₂ v).val : ZMod p))) -
            (B + (c v₀ * ((r₂ v₀).val : ZMod p) +
              ∑ v ∈ Finset.univ.erase v₀, c v * ((r₂ v).val : ZMod p))) = 0 := by
          rw [h1, h2, sub_self]
        have hsub' : c v₀ * ((r₁ v₀).val : ZMod p) - c v₀ * ((r₂ v₀).val : ZMod p) = 0 := by
          linear_combination hsub
        exact sub_eq_zero.mp hsub'
      have hval_zmod : ((r₁ v₀).val : ZMod p) = ((r₂ v₀).val : ZMod p) :=
        mul_left_cancel₀ hv₀ hdiff
      have hval := congr_arg ZMod.val hval_zmod
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (r₁ v₀).isLt,
        Nat.mod_eq_of_lt (r₂ v₀).isLt] at hval
      exact Fin.ext hval
    have hr_eq : r₁ = r₂ := by
      funext v
      by_cases hv : v = v₀
      · subst hv; exact hr_v₀
      · exact hne v hv
    subst hr_eq
    have hv₀_eq := congr_arg Fin.val (congr_fun hEq v₀)
    simp only [Φ, ite_true] at hv₀_eq
    have hδ_zmod : (((r₁ v₀).val : ZMod p) + (δ₁.val : ZMod p)) =
        (((r₁ v₀).val : ZMod p) + (δ₂.val : ZMod p)) := by
      have : ((((r₁ v₀).val + δ₁.val) % p : ℕ) : ZMod p) =
          ((((r₁ v₀).val + δ₂.val) % p : ℕ) : ZMod p) := congr_arg Nat.cast hv₀_eq
      simpa [ZMod.natCast_mod] using this
    have hδ_eq : (δ₁.val : ZMod p) = (δ₂.val : ZMod p) := add_left_cancel hδ_zmod
    have hδ_val := congr_arg ZMod.val hδ_eq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt δ₁.isLt,
      Nat.mod_eq_of_lt δ₂.isLt] at hδ_val
    exact Prod.ext (Fin.ext hδ_val) rfl
  calc p * good.card
      = (Finset.univ ×ˢ good).card := by rw [Finset.card_product, Finset.card_fin]
    _ = ((Finset.univ ×ˢ good).image Φ).card := (Finset.card_image_of_injOn hΦ_inj).symm
    _ ≤ (Finset.univ : Finset (Fin M → Fin p)).card := Finset.card_le_univ _
    _ = Fintype.card (Fin M → Fin p) := Finset.card_univ

/-- Single-coordinate counting bound: if `t, u : Fin j → ℕ` have `¬ SameModMultiset (p ^ m) t u`
for every `s < m ≤ M`, then at most `card(CoordTablePrefix p M) / p^(M - s)` prefix tables
give equal sums modulo `p^(M + 1)`. -/
lemma card_coordTablePrefix_eq_le {p j s M : ℕ} (hp : Nat.Prime p) (hjp : j < p)
    (t u : Fin j → ℕ) (hsM : s ≤ M)
    (hneq : ∀ m : ℕ, s < m → m ≤ M → ¬ SameModMultiset (p ^ m) t u) :
    p ^ (M - s) * (Finset.univ.filter (fun c : CoordTablePrefix p M =>
      (∑ b : Fin j, (evalCoordPrefix hp.pos c (t b) : ZMod (p ^ (M + 1)))) =
        (∑ b : Fin j, (evalCoordPrefix hp.pos c (u b) : ZMod (p ^ (M + 1)))))).card ≤
      Fintype.card (CoordTablePrefix p M) := by
  classical
  induction M with
  | zero =>
    have hs0 : s = 0 := by omega
    subst hs0
    simp only [Nat.sub_self, pow_zero, one_mul]
    exact Finset.card_le_univ _
  | succ M ih =>
    by_cases hEq : s = M + 1
    · subst hEq
      simp only [Nat.sub_self, pow_zero, one_mul]
      exact Finset.card_le_univ _
    · have hsM' : s ≤ M := by omega
      have hih := ih hsM' (fun m hm1 hm2 => hneq m hm1 (by omega))
      -- Split CoordTablePrefix p (M + 1) into CoordTablePrefix p M × (Fin (p ^ (M + 1)) → Fin p).
      let splitEquiv : CoordTablePrefix p (M + 1) ≃
          CoordTablePrefix p M × (Fin (p ^ (M + 1)) → Fin p) :=
        { toFun := fun c => (fun d => c d.castSucc, c (Fin.last M))
          invFun := fun ⟨cLo, row⟩ d => Fin.lastCases row cLo d
          left_inv := fun c => by
            funext d
            refine Fin.lastCases ?_ ?_ d
            · simp
            · intro i; simp
          right_inv := fun ⟨cLo, row⟩ => by
            apply Prod.ext
            · funext d; simp
            · simp }
      -- Express evalCoordPrefix on (cLo, row) as evalCoordPrefix cLo + p^(M+1) * row(t % p^(M+1)).
      have heval_split : ∀ (cLo : CoordTablePrefix p M) (row : Fin (p ^ (M + 1)) → Fin p) (x : ℕ),
          evalCoordPrefix hp.pos (splitEquiv.symm (cLo, row)) x =
            evalCoordPrefix hp.pos cLo x +
              p ^ (M + 1) * (row ⟨x % p ^ (M + 1), Nat.mod_lt x (pow_pos hp.pos _)⟩).val := by
        intro cLo row x
        unfold evalCoordPrefix
        rw [Fin.sum_univ_castSucc]
        simp [splitEquiv]
      -- Count good (cLo, row) by fiber over good cLo.
      let goodNext := Finset.univ.filter (fun c : CoordTablePrefix p (M + 1) =>
        (∑ b : Fin j, (evalCoordPrefix hp.pos c (t b) : ZMod (p ^ (M + 2)))) =
          (∑ b : Fin j, (evalCoordPrefix hp.pos c (u b) : ZMod (p ^ (M + 2)))))
      let goodLo := Finset.univ.filter (fun cLo : CoordTablePrefix p M =>
        (∑ b : Fin j, (evalCoordPrefix hp.pos cLo (t b) : ZMod (p ^ (M + 1)))) =
          (∑ b : Fin j, (evalCoordPrefix hp.pos cLo (u b) : ZMod (p ^ (M + 1)))))
      let goodRows (cLo : CoordTablePrefix p M) :=
        Finset.univ.filter (fun row : Fin (p ^ (M + 1)) → Fin p =>
          (∑ b : Fin j, (evalCoordPrefix hp.pos (splitEquiv.symm (cLo, row)) (t b) :
            ZMod (p ^ (M + 2)))) =
          (∑ b : Fin j, (evalCoordPrefix hp.pos (splitEquiv.symm (cLo, row)) (u b) :
            ZMod (p ^ (M + 2)))))
      -- Every good (cLo, row) has cLo ∈ goodLo.
      have hcard_eq : goodNext.card = ∑ cLo ∈ goodLo, (goodRows cLo).card := by
        have h1 : goodNext.card =
            (Finset.univ.filter (fun pair : CoordTablePrefix p M × (Fin (p ^ (M + 1)) → Fin p) =>
              splitEquiv.symm pair ∈ goodNext)).card := by
          rw [← Finset.card_image_of_injective _ splitEquiv.symm.injective]
          congr 1
          ext c
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hc
            exact ⟨splitEquiv c, by simpa using hc, splitEquiv.symm_apply_apply c⟩
          · rintro ⟨pair, hpair, rfl⟩
            exact hpair
        rw [h1, ← Finset.card_sigma]
        refine Finset.card_bij
          (fun pair _ => (⟨pair.1, pair.2⟩ : Sigma (fun _ => Fin (p ^ (M + 1)) → Fin p)))
          ?_ ?_ ?_
        · intro ⟨cLo, row⟩ hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodNext] at hmem
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
            goodLo, goodRows]
          refine ⟨?_, hmem⟩
          -- Reduce hmem from ZMod (p^(M+2)) to ZMod (p^(M+1))
          have hdvd : p ^ (M + 1) ∣ p ^ (M + 2) := Nat.pow_dvd_pow p (by omega)
          have hred := congr_arg (ZMod.castHom hdvd (ZMod (p ^ (M + 1)))) hmem
          rw [map_sum, map_sum] at hred
          have hz : ((p ^ (M + 1) : ℕ) : ZMod (p ^ (M + 1))) = 0 :=
            (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr dvd_rfl
          have hterm_red : ∀ x : ℕ,
              ZMod.castHom hdvd (ZMod (p ^ (M + 1)))
                (evalCoordPrefix hp.pos (splitEquiv.symm (cLo, row)) x : ZMod (p ^ (M + 2))) =
              (evalCoordPrefix hp.pos cLo x : ZMod (p ^ (M + 1))) := by
            intro x
            rw [map_natCast, heval_split, Nat.cast_add, Nat.cast_mul, hz, zero_mul, add_zero]
          simpa only [hterm_red] using hred
        · intro ⟨c₁, r₁⟩ _ ⟨c₂, r₂⟩ _ h
          cases h; rfl
        · intro ⟨cLo, row⟩ hmem
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
            goodLo, goodRows] at hmem
          exact ⟨(cLo, row), by simpa [goodNext] using hmem.2, rfl⟩
      -- For each cLo ∈ goodLo, p * (goodRows cLo).card ≤ Fintype.card (Fin (p^(M+1)) → Fin p).
      have hrow_bound : ∀ cLo ∈ goodLo,
          p * (goodRows cLo).card ≤ Fintype.card (Fin (p ^ (M + 1)) → Fin p) := by
        intro cLo hcLo
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodLo] at hcLo
        -- Since ¬ SameModMultiset (p^(M+1)) t u, there exists v₀ with nonzero multiplicity diff.
        have hnot := hneq (M + 1) (by omega) le_rfl
        rw [sameModMultiset_iff_fin (pow_pos hp.pos (M + 1))] at hnot
        push_neg at hnot
        obtain ⟨v₀, hv₀_ne⟩ := hnot
        -- Define coefficients c_v : ZMod p as (#{t_b ≡ v} - #{u_b ≡ v} : ℤ).
        let coeffInt : Fin (p ^ (M + 1)) → ℤ := fun v =>
          ((Finset.univ.filter (fun b : Fin j => t b % p ^ (M + 1) = v.val)).card : ℤ) -
          ((Finset.univ.filter (fun b : Fin j => u b % p ^ (M + 1) = v.val)).card : ℤ)
        let coeff : Fin (p ^ (M + 1)) → ZMod p := fun v => (coeffInt v : ZMod p)
        have hcoeff_ne : coeff v₀ ≠ 0 := by
          intro hzero
          have hdvd : (p : ℤ) ∣ coeffInt v₀ :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd (coeffInt v₀) p).mp hzero
          have hcard_t : (Finset.univ.filter (fun b : Fin j => t b % p ^ (M + 1) = v₀.val)).card ≤ j :=
            (Finset.card_filter_le _ _).trans (by simp)
          have hcard_u : (Finset.univ.filter (fun b : Fin j => u b % p ^ (M + 1) = v₀.val)).card ≤ j :=
            (Finset.card_filter_le _ _).trans (by simp)
          have habs : |coeffInt v₀| < (p : ℤ) := by
            simp only [coeffInt]
            rw [abs_lt]
            omega
          have hne0 : coeffInt v₀ ≠ 0 := by
            simp only [coeffInt]
            omega
          have hle : (p : ℤ) ≤ |coeffInt v₀| :=
            Int.le_of_dvd (abs_pos.mpr hne0) ((dvd_abs (p : ℤ) (coeffInt v₀)).mpr hdvd)
          omega
        -- Integer difference of lower contributions is divisible by p^(M+1).
        let diffLo : ℤ :=
          (∑ b : Fin j, (evalCoordPrefix hp.pos cLo (t b) : ℤ)) -
          (∑ b : Fin j, (evalCoordPrefix hp.pos cLo (u b) : ℤ))
        have hdiffLo_dvd : ((p ^ (M + 1) : ℕ) : ℤ) ∣ diffLo := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simp only [diffLo, Int.cast_sub, Int.cast_sum, Int.cast_natCast]
          exact sub_eq_zero.mpr hcLo
        obtain ⟨B_int, hB_int⟩ := hdiffLo_dvd
        -- Show every row ∈ goodRows cLo satisfies (B_int : ZMod p) + ∑ v, coeff v * row v = 0.
        have hsub_rows : goodRows cLo ⊆
            Finset.univ.filter (fun row : Fin (p ^ (M + 1)) → Fin p =>
              (B_int : ZMod p) + ∑ v : Fin (p ^ (M + 1)), coeff v * ((row v).val : ZMod p) = 0) := by
          intro row hrow
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodRows] at hrow ⊢
          -- Convert hrow to divisibility by p^(M+2) in ℤ.
          have hdvd2 : ((p ^ (M + 2) : ℕ) : ℤ) ∣
              ((∑ b : Fin j, (evalCoordPrefix hp.pos (splitEquiv.symm (cLo, row)) (t b) : ℤ)) -
               (∑ b : Fin j, (evalCoordPrefix hp.pos (splitEquiv.symm (cLo, row)) (u b) : ℤ))) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            simp only [Int.cast_sub, Int.cast_sum, Int.cast_natCast]
            exact sub_eq_zero.mpr hrow
          -- Rewrite the sum of row values grouped by residue v.
          have hgroup : ∀ f : Fin j → ℕ,
              (∑ b : Fin j, ((row ⟨f b % p ^ (M + 1), Nat.mod_lt _ (pow_pos hp.pos _)⟩).val : ℤ)) =
              ∑ v : Fin (p ^ (M + 1)),
                ((Finset.univ.filter (fun b : Fin j => f b % p ^ (M + 1) = v.val)).card : ℤ) *
                  ((row v).val : ℤ) := by
            intro f
            have := Finset.sum_fiberwise_of_maps_to
              (s := (Finset.univ : Finset (Fin j)))
              (t := (Finset.univ : Finset (Fin (p ^ (M + 1)))))
              (g := fun b => (⟨f b % p ^ (M + 1), Nat.mod_lt _ (pow_pos hp.pos _)⟩ : Fin (p ^ (M + 1))))
              (fun _ _ => Finset.mem_univ _)
              (fun b => ((row ⟨f b % p ^ (M + 1), Nat.mod_lt _ (pow_pos hp.pos _)⟩).val : ℤ))
            rw [← this]
            apply Finset.sum_congr rfl
            intro v _
            have hfilt : Finset.univ.filter
                (fun b : Fin j => (⟨f b % p ^ (M + 1), Nat.mod_lt _ (pow_pos hp.pos _)⟩ :
                  Fin (p ^ (M + 1))) = v) =
                Finset.univ.filter (fun b : Fin j => f b % p ^ (M + 1) = v.val) := by
              ext b; simp [Fin.ext_iff]
            rw [hfilt]
            have hconst : ∀ b ∈ Finset.univ.filter (fun b : Fin j => f b % p ^ (M + 1) = v.val),
                ((row ⟨f b % p ^ (M + 1), Nat.mod_lt _ (pow_pos hp.pos _)⟩).val : ℤ) =
                  ((row v).val : ℤ) := by
              intro b hb
              have hv' : f b % p ^ (M + 1) = v.val := (Finset.mem_filter.mp hb).2
              have hfin : (⟨f b % p ^ (M + 1), Nat.mod_lt _ (pow_pos hp.pos _)⟩ :
                  Fin (p ^ (M + 1))) = v := Fin.ext hv'
              rw [hfin]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          have hexpand :
              (∑ b : Fin j, (evalCoordPrefix hp.pos (splitEquiv.symm (cLo, row)) (t b) : ℤ)) -
              (∑ b : Fin j, (evalCoordPrefix hp.pos (splitEquiv.symm (cLo, row)) (u b) : ℤ)) =
              ((p ^ (M + 1) : ℕ) : ℤ) *
                (B_int + ∑ v : Fin (p ^ (M + 1)), coeffInt v * ((row v).val : ℤ)) := by
            simp only [heval_split, Nat.cast_add, Nat.cast_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum]
            have h1 : (∑ b : Fin j, (evalCoordPrefix hp.pos cLo (t b) : ℤ)) +
                ((p ^ (M + 1) : ℕ) : ℤ) *
                  (∑ b : Fin j, ((row ⟨t b % p ^ (M + 1), Nat.mod_lt _ (pow_pos hp.pos _)⟩).val : ℤ)) -
                ((∑ b : Fin j, (evalCoordPrefix hp.pos cLo (u b) : ℤ)) +
                  ((p ^ (M + 1) : ℕ) : ℤ) *
                    (∑ b : Fin j, ((row ⟨u b % p ^ (M + 1), Nat.mod_lt _ (pow_pos hp.pos _)⟩).val : ℤ))) =
                diffLo + ((p ^ (M + 1) : ℕ) : ℤ) *
                  ((∑ b : Fin j, ((row ⟨t b % p ^ (M + 1), Nat.mod_lt _ (pow_pos hp.pos _)⟩).val : ℤ)) -
                   (∑ b : Fin j, ((row ⟨u b % p ^ (M + 1), Nat.mod_lt _ (pow_pos hp.pos _)⟩).val : ℤ))) := by
              simp only [diffLo]; ring
            rw [h1, hB_int, hgroup t, hgroup u, ← Finset.sum_sub_distrib]
            have hsub_c : ∀ v : Fin (p ^ (M + 1)),
                ((Finset.univ.filter (fun b : Fin j => t b % p ^ (M + 1) = v.val)).card : ℤ) *
                  ((row v).val : ℤ) -
                ((Finset.univ.filter (fun b : Fin j => u b % p ^ (M + 1) = v.val)).card : ℤ) *
                  ((row v).val : ℤ) = coeffInt v * ((row v).val : ℤ) := by
              intro v; simp only [coeffInt]; ring
            simp_rw [hsub_c]
            ring
          rw [hexpand] at hdvd2
          have hpow : ((p ^ (M + 2) : ℕ) : ℤ) = ((p ^ (M + 1) : ℕ) : ℤ) * (p : ℤ) := by
            push_cast; rw [pow_succ]
          rw [hpow] at hdvd2
          have hp_pos_z : ((p ^ (M + 1) : ℕ) : ℤ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (pow_pos hp.pos _).ne'
          have hdvd_p : (p : ℤ) ∣ (B_int + ∑ v : Fin (p ^ (M + 1)), coeffInt v * ((row v).val : ℤ)) :=
            (mul_dvd_mul_iff_left hp_pos_z).mp hdvd2
          have hzero_zmod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_p
          simpa [coeff] using hzero_zmod
        exact (Nat.mul_le_mul_left p (Finset.card_le_card hsub_rows)).trans
          (card_linear_zmod_eq_zero_le hp coeff v₀ hcoeff_ne (B_int : ZMod p))
      -- Combine the induction hypothesis and the fiber bound.
      have hexp : M + 1 - s = (M - s) + 1 := by omega
      calc p ^ (M + 1 - s) * goodNext.card
          = p ^ (M - s) * (p * ∑ cLo ∈ goodLo, (goodRows cLo).card) := by
            rw [hexp, pow_succ, hcard_eq]; ring
        _ = p ^ (M - s) * (∑ cLo ∈ goodLo, p * (goodRows cLo).card) := by
            rw [Finset.mul_sum]
        _ ≤ p ^ (M - s) * (∑ _cLo ∈ goodLo, Fintype.card (Fin (p ^ (M + 1)) → Fin p)) := by
            exact Nat.mul_le_mul_left _ (Finset.sum_le_sum hrow_bound)
        _ = (p ^ (M - s) * goodLo.card) * Fintype.card (Fin (p ^ (M + 1)) → Fin p) := by
            rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ Fintype.card (CoordTablePrefix p M) * Fintype.card (Fin (p ^ (M + 1)) → Fin p) :=
            Nat.mul_le_mul_right _ hih
        _ = Fintype.card (CoordTablePrefix p (M + 1)) := by
            rw [← Fintype.card_prod, Fintype.card_congr splitEquiv.symm]

/-- Full `(r - 1)`-coordinate counting bound for a fixed pair `(t, u)` with maximal matching
modulus `p ^ s` (`s < k`). -/
lemma card_digitTable_eq_le {p k r j s : ℕ} (hp : Nat.Prime p) (hjp : j < p)
    (hk : 1 ≤ k) (hsk : s < k) (t u : Fin j → ℕ)
    (hneq : ∀ m : ℕ, s < m → m ≤ k - 1 → ¬ SameModMultiset (p ^ m) t u) :
    p ^ ((r - 1) * (k - 1 - s)) *
      (Finset.univ.filter (fun ω : DigitTable p k r =>
        ∀ a : Fin (r - 1),
          (∑ b : Fin j, (evalCoord hp.pos (ω a) (t b) : ZMod (p ^ k))) =
          (∑ b : Fin j, (evalCoord hp.pos (ω a) (u b) : ZMod (p ^ k))))).card ≤
      Fintype.card (DigitTable p k r) := by
  classical
  cases k with
  | zero => omega
  | succ k' =>
    let goodCoord := Finset.univ.filter (fun c : CoordTable p (k' + 1) =>
      (∑ b : Fin j, (evalCoord hp.pos c (t b) : ZMod (p ^ (k' + 1)))) =
      (∑ b : Fin j, (evalCoord hp.pos c (u b) : ZMod (p ^ (k' + 1)))))
    have hsingle : p ^ (k' - s) * goodCoord.card ≤ Fintype.card (CoordTable p (k' + 1)) :=
      card_coordTablePrefix_eq_le (p := p) (j := j) (s := s) (M := k')
        hp hjp t u (by omega) (fun m hm1 hm2 => hneq m hm1 (by omega))
    -- The filtered DigitTable is just (Fin (r - 1) → goodCoord).
    have hcard_prod :
        (Finset.univ.filter (fun ω : DigitTable p (k' + 1) r =>
          ∀ a : Fin (r - 1),
            (∑ b : Fin j, (evalCoord hp.pos (ω a) (t b) : ZMod (p ^ (k' + 1)))) =
            (∑ b : Fin j, (evalCoord hp.pos (ω a) (u b) : ZMod (p ^ (k' + 1)))))).card =
        goodCoord.card ^ (r - 1) := by
      have hpi :
          Finset.univ.filter (fun ω : DigitTable p (k' + 1) r =>
            ∀ a : Fin (r - 1),
              (∑ b : Fin j, (evalCoord hp.pos (ω a) (t b) : ZMod (p ^ (k' + 1)))) =
              (∑ b : Fin j, (evalCoord hp.pos (ω a) (u b) : ZMod (p ^ (k' + 1))))) =
          Fintype.piFinset (fun _ : Fin (r - 1) => goodCoord) := by
        ext ω
        simp [Fintype.mem_piFinset, goodCoord]
      rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin]
    have hcard_tot : Fintype.card (DigitTable p (k' + 1) r) =
        (Fintype.card (CoordTable p (k' + 1))) ^ (r - 1) := by
      simp [DigitTable]
    simp only [Nat.add_sub_cancel]
    rw [hcard_prod, hcard_tot, mul_comm (r - 1), pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left hsingle (r - 1)

/-- The explicit upper bound `H_j(N, k)` from the paper. -/
noncomputable def HBound (p k r j : ℕ) : ℝ :=
  if j < r then
    (j.factorial : ℝ) * (1 + (p : ℝ) ^ (r - 1) / ((p : ℝ) ^ (r - j) - 1)) *
      ((p ^ k : ℕ) : ℝ) ^ j
  else
    (r.factorial : ℝ) * (1 + (p : ℝ) ^ (r - 1) * (k : ℝ)) *
      ((p ^ k : ℕ) : ℝ) ^ r

lemma HBound_pos {p k r j : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) (_hr : 2 ≤ r) :
    0 < HBound p k r j := by
  unfold HBound
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hNpos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos k
  split_ifs with hlt
  · have hden : (0 : ℝ) < (p : ℝ) ^ (r - j) - 1 := by
      have : (1 : ℝ) < (p : ℝ) ^ (r - j) := one_lt_pow₀ hp1 (by omega)
      linarith
    have hfac : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hbr : (0 : ℝ) < 1 + (p : ℝ) ^ (r - 1) / ((p : ℝ) ^ (r - j) - 1) := by
      positivity
    positivity
  · have hfac : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have hbr : (0 : ℝ) < 1 + (p : ℝ) ^ (r - 1) * (k : ℝ) := by positivity
    positivity

/-- First-moment bound: the sum of `energy j (digitGraph ω)` over all `ω : DigitTable p k r`
is at most `card(DigitTable p k r) * HBound p k r j`. -/
theorem first_moment_bound {p k r j : ℕ} (hp : Nat.Prime p) (hpr : r < p)
    (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    (∑ ω : DigitTable p k r, (energy j (digitGraph hp.pos ω) : ℝ)) ≤
      (Fintype.card (DigitTable p k r) : ℝ) * HBound p k r j := by
  classical
  have hr_pos : 0 < r := by omega
  have hjp : j < p := by omega
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hN_pos_r : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos k
  -- Step 1: Express energy j (digitGraph ω) as the count of agreeing parameter tuple pairs.
  have henergy_eq : ∀ ω : DigitTable p k r,
      energy j (digitGraph hp.pos ω) =
        (Finset.univ.filter (fun pair : (Fin j → Fin (p ^ k)) × (Fin j → Fin (p ^ k)) =>
          (∑ b : Fin j, ((pair.1 b).val : ZMod (p ^ k))) =
            (∑ b : Fin j, ((pair.2 b).val : ZMod (p ^ k))) ∧
          ∀ a : Fin (r - 1),
            (∑ b : Fin j, (evalCoord hp.pos (ω a) (pair.1 b).val : ZMod (p ^ k))) =
            (∑ b : Fin j, (evalCoord hp.pos (ω a) (pair.2 b).val : ZMod (p ^ k))))).card := by
    intro ω
    rw [energy_eq_card_pairs]
    -- Bijection between pairs of tuples in (digitGraph ω)^j and pairs of parameter tuples.
    let emb : ((Fin j → Fin (p ^ k)) × (Fin j → Fin (p ^ k))) →
        ((Fin j → ProdGroup p k r) × (Fin j → ProdGroup p k r)) :=
      fun ⟨t, u⟩ => (fun b => pointOfParam hp.pos ω (t b), fun b => pointOfParam hp.pos ω (u b))
    symm
    refine Finset.card_bij (fun pair _ => emb pair) ?_ ?_ ?_
    · intro ⟨t, u⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, emb, digitGraph,
        Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨⟨fun b => ⟨t b, rfl⟩, fun b => ⟨u b, rfl⟩⟩, ?_⟩
      funext c
      simp only [Finset.sum_apply, pointOfParam]
      split_ifs with hc
      · exact hmem.1
      · exact hmem.2 ⟨c.val - 1, by omega⟩
    · intro ⟨t₁, u₁⟩ _ ⟨t₂, u₂⟩ _ hEq
      simp only [emb, Prod.mk.injEq] at hEq
      have hinj := pointOfParam_injective hp.pos hr_pos ω
      exact Prod.ext
        (funext fun b => hinj (congr_fun hEq.1 b))
        (funext fun b => hinj (congr_fun hEq.2 b))
    · intro ⟨f, g⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, digitGraph,
        Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨⟨hf, hg⟩, hsum⟩
      choose t ht using hf
      choose u hu using hg
      refine ⟨(t, u), ?_, Prod.ext (funext ht) (funext hu)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsum' : (∑ b : Fin j, pointOfParam hp.pos ω (t b)) =
          ∑ b : Fin j, pointOfParam hp.pos ω (u b) := by
        simpa only [ht, hu] using hsum
      refine ⟨?_, ?_⟩
      · have h0 := congr_fun hsum' ⟨0, hr_pos⟩
        simpa [Finset.sum_apply, pointOfParam] using h0
      · intro a
        have ha := congr_fun hsum' ⟨a.val + 1, by omega⟩
        simp only [Finset.sum_apply, pointOfParam, Nat.add_eq_zero, one_ne_zero, and_false,
          dite_false, Nat.add_sub_cancel] at ha
        exact ha
  -- Step 2: Swap the sum over ω and pairs (t, u).
  let BasePairs := Finset.univ.filter (fun pair : (Fin j → Fin (p ^ k)) × (Fin j → Fin (p ^ k)) =>
    (∑ b : Fin j, ((pair.1 b).val : ZMod (p ^ k))) =
      (∑ b : Fin j, ((pair.2 b).val : ZMod (p ^ k))))
  let GoodOmega (pair : (Fin j → Fin (p ^ k)) × (Fin j → Fin (p ^ k))) :=
    Finset.univ.filter (fun ω : DigitTable p k r =>
      ∀ a : Fin (r - 1),
        (∑ b : Fin j, (evalCoord hp.pos (ω a) (pair.1 b).val : ZMod (p ^ k))) =
        (∑ b : Fin j, (evalCoord hp.pos (ω a) (pair.2 b).val : ZMod (p ^ k))))
  have hswap : (∑ ω : DigitTable p k r, energy j (digitGraph hp.pos ω)) =
      ∑ pair ∈ BasePairs, (GoodOmega pair).card := by
    simp_rw [henergy_eq]
    calc (∑ ω : DigitTable p k r, (Finset.univ.filter _).card)
        = ∑ ω : DigitTable p k r, ∑ pair ∈ BasePairs, if ω ∈ GoodOmega pair then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro ω _
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro pair _
          simp only [GoodOmega, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> tauto
      _ = ∑ pair ∈ BasePairs, ∑ ω : DigitTable p k r, if ω ∈ GoodOmega pair then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ pair ∈ BasePairs, (GoodOmega pair).card := by
          apply Finset.sum_congr rfl
          intro pair _
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  -- Step 3: Partition BasePairs by maximal s ∈ {0, …, k} where SameModMultiset (p^s) holds.
  let sSet (pair : (Fin j → Fin (p ^ k)) × (Fin j → Fin (p ^ k))) : Finset ℕ :=
    (Finset.range (k + 1)).filter (fun s =>
      SameModMultiset (p ^ s) (fun b => (pair.1 b).val) (fun b => (pair.2 b).val))
  have hsSet_ne : ∀ pair, (sSet pair).Nonempty := fun pair =>
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by simpa only [pow_zero] using sameModMultiset_one _ _⟩⟩
  let maxS (pair : (Fin j → Fin (p ^ k)) × (Fin j → Fin (p ^ k))) : ℕ :=
    (sSet pair).max' (hsSet_ne pair)
  have hmaxS_mem : ∀ pair, maxS pair ∈ Finset.range (k + 1) := fun pair =>
    (Finset.mem_filter.mp (Finset.max'_mem (sSet pair) (hsSet_ne pair))).1
  have hmaxS_same : ∀ pair,
      SameModMultiset (p ^ (maxS pair)) (fun b => (pair.1 b).val) (fun b => (pair.2 b).val) :=
    fun pair => (Finset.mem_filter.mp (Finset.max'_mem (sSet pair) (hsSet_ne pair))).2
  have hmaxS_gt : ∀ pair m, maxS pair < m → m ≤ k →
      ¬ SameModMultiset (p ^ m) (fun b => (pair.1 b).val) (fun b => (pair.2 b).val) := by
    intro pair m hlt hmk hsame
    have hmem : m ∈ sSet pair :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsame⟩
    have hle : m ≤ maxS pair := Finset.le_max' (sSet pair) m hmem
    omega
  -- Bind Fintype.card (DigitTable p k r) as a real variable so algebra tactics never unfold it.
  set cardΩ : ℝ := (Fintype.card (DigitTable p k r) : ℝ)
  -- Group the sum over BasePairs by s = maxS pair ∈ Finset.range (k + 1).
  have hcast_sum : (∑ ω : DigitTable p k r, (energy j (digitGraph hp.pos ω) : ℝ)) =
      ∑ s ∈ Finset.range (k + 1),
        ∑ pair ∈ BasePairs.filter (fun pair => maxS pair = s), ((GoodOmega pair).card : ℝ) := by
    rw [← Nat.cast_sum, hswap, Nat.cast_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (k + 1)) (g := maxS)
      (fun pair _ => hmaxS_mem pair)]
  rw [hcast_sum, Finset.sum_range_succ]
  -- Bound the s = k term: card(GoodOmega pair) ≤ card(DigitTable).
  have hterm_k :
      (∑ pair ∈ BasePairs.filter (fun pair => maxS pair = k), ((GoodOmega pair).card : ℝ)) ≤
      cardΩ * ((j.factorial : ℝ) * ((p ^ k : ℕ) : ℝ) ^ j) := by
    have hle1 : ∑ pair ∈ BasePairs.filter (fun pair => maxS pair = k), ((GoodOmega pair).card : ℝ) ≤
        ∑ _pair ∈ BasePairs.filter (fun pair => maxS pair = k), cardΩ := by
      apply Finset.sum_le_sum
      intro pair _
      exact Nat.cast_le.mpr (Finset.card_le_univ (GoodOmega pair))
    rw [Finset.sum_const, nsmul_eq_mul] at hle1
    have hcard_k : (BasePairs.filter (fun pair => maxS pair = k)).card ≤
        j.factorial * (p ^ k) ^ j := by
      have hsub : BasePairs.filter (fun pair => maxS pair = k) ⊆
          Finset.univ.filter (fun pair : (Fin j → Fin (p ^ k)) × (Fin j → Fin (p ^ k)) =>
            (∑ b : Fin j, ((pair.1 b).val : ZMod (p ^ k))) =
              (∑ b : Fin j, ((pair.2 b).val : ZMod (p ^ k))) ∧
            SameModMultiset (p ^ k) (fun b => (pair.1 b).val) (fun b => (pair.2 b).val)) := by
        intro pair hmem
        simp only [Finset.mem_filter, BasePairs, Finset.mem_univ, true_and] at hmem ⊢
        refine ⟨hmem.1, ?_⟩
        have hsame := hmaxS_same pair
        rw [hmem.2] at hsame
        exact hsame
      have h3 := card_pairs_sameModMultiset_le (p := p) (k := k) (j := j) (s := k)
        hp.pos hj1 le_rfl
      simp only [Nat.sub_self, pow_zero, one_pow, mul_one] at h3
      exact (Finset.card_le_card hsub).trans h3
    calc ∑ pair ∈ BasePairs.filter (fun pair => maxS pair = k), ((GoodOmega pair).card : ℝ)
        ≤ ((BasePairs.filter (fun pair => maxS pair = k)).card : ℝ) * cardΩ := hle1
      _ ≤ ((j.factorial * (p ^ k) ^ j : ℕ) : ℝ) * cardΩ := by
          gcongr
      _ = cardΩ * ((j.factorial : ℝ) * ((p ^ k : ℕ) : ℝ) ^ j) := by
          push_cast; ring
  -- Bound each s < k term.
  have hterm_s : ∀ s ∈ Finset.range k,
      (∑ pair ∈ BasePairs.filter (fun pair => maxS pair = s), ((GoodOmega pair).card : ℝ)) ≤
      cardΩ *
        ((j.factorial : ℝ) * (p : ℝ) ^ (r - 1) * ((p ^ k : ℕ) : ℝ) ^ j *
          ((p : ℝ) ^ (r - j)) ^ s / ((p ^ k : ℕ) : ℝ) ^ (r - j)) := by
    intro s hs
    have hsk : s < k := Finset.mem_range.mp hs
    -- For each pair with maxS pair = s, card(GoodOmega pair) ≤ cardΩ / p^((r-1)*(k-1-s)).
    have hpair_le : ∀ pair ∈ BasePairs.filter (fun pair => maxS pair = s),
        ((GoodOmega pair).card : ℝ) ≤
          cardΩ / ((p : ℝ) ^ ((r - 1) * (k - 1 - s))) := by
      intro pair hmem
      have hms : maxS pair = s := (Finset.mem_filter.mp hmem).2
      have hcnt : p ^ ((r - 1) * (k - 1 - s)) * (GoodOmega pair).card ≤
          Fintype.card (DigitTable p k r) :=
        card_digitTable_eq_le (p := p) (k := k) (r := r) (j := j) (s := s)
          hp hjp hk hsk (fun b => (pair.1 b).val) (fun b => (pair.2 b).val)
          (fun m hm1 hm2 => hmaxS_gt pair m (by omega) (by omega))
      rw [le_div_iff₀ (pow_pos hp_pos_r _)]
      have hcnt_r : ((p ^ ((r - 1) * (k - 1 - s)) * (GoodOmega pair).card : ℕ) : ℝ) ≤ cardΩ :=
        Nat.cast_le.mpr hcnt
      push_cast at hcnt_r
      linarith
    have hsum_le := Finset.sum_le_sum hpair_le
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hcard_s : (BasePairs.filter (fun pair => maxS pair = s)).card ≤
        j.factorial * (p ^ k) ^ j * (p ^ (k - s)) ^ (j - 1) := by
      have hsub : BasePairs.filter (fun pair => maxS pair = s) ⊆
          Finset.univ.filter (fun pair : (Fin j → Fin (p ^ k)) × (Fin j → Fin (p ^ k)) =>
            (∑ b : Fin j, ((pair.1 b).val : ZMod (p ^ k))) =
              (∑ b : Fin j, ((pair.2 b).val : ZMod (p ^ k))) ∧
            SameModMultiset (p ^ s) (fun b => (pair.1 b).val) (fun b => (pair.2 b).val)) := by
        intro pair hmem
        simp only [Finset.mem_filter, BasePairs, Finset.mem_univ, true_and] at hmem ⊢
        refine ⟨hmem.1, ?_⟩
        have hsame := hmaxS_same pair
        rw [hmem.2] at hsame
        exact hsame
      exact (Finset.card_le_card hsub).trans
        (card_pairs_sameModMultiset_le (p := p) (k := k) (j := j) (s := s) hp.pos hj1 hsk.le)
    -- Simplify the powers of p!
    have hpow_alg :
        (((p ^ (k - s)) ^ (j - 1) : ℕ) : ℝ) / (p : ℝ) ^ ((r - 1) * (k - 1 - s)) =
        (p : ℝ) ^ (r - 1) * ((p : ℝ) ^ (r - j)) ^ s / ((p ^ k : ℕ) : ℝ) ^ (r - j) := by
      push_cast
      have hp_ne : (p : ℝ) ≠ 0 := hp_pos_r.ne'
      rw [div_eq_div_iff (pow_ne_zero _ hp_ne) (pow_ne_zero _ (pow_ne_zero _ hp_ne))]
      simp only [← pow_mul, ← pow_add]
      congr 1
      have h1 : (k - s) * (j - 1) + k * (r - j) =
          (r - 1) + (r - j) * s + (r - 1) * (k - 1 - s) := by
        have hsk_le : s ≤ k := hsk.le
        have hsk1 : s ≤ k - 1 := by omega
        zify [hsk_le, hj1, hjr, hr_pos, hsk1, hk]
        ring
      exact h1
    calc ∑ pair ∈ BasePairs.filter (fun pair => maxS pair = s), ((GoodOmega pair).card : ℝ)
        ≤ ((BasePairs.filter (fun pair => maxS pair = s)).card : ℝ) *
            (cardΩ / (p : ℝ) ^ ((r - 1) * (k - 1 - s))) := hsum_le
      _ ≤ ((j.factorial * (p ^ k) ^ j * (p ^ (k - s)) ^ (j - 1) : ℕ) : ℝ) *
            (cardΩ / (p : ℝ) ^ ((r - 1) * (k - 1 - s))) := by
          gcongr
      _ = cardΩ *
            ((j.factorial : ℝ) * ((p ^ k : ℕ) : ℝ) ^ j *
              ((((p ^ (k - s)) ^ (j - 1) : ℕ) : ℝ) / (p : ℝ) ^ ((r - 1) * (k - 1 - s)))) := by
          push_cast; ring
      _ = cardΩ *
            ((j.factorial : ℝ) * (p : ℝ) ^ (r - 1) * ((p ^ k : ℕ) : ℝ) ^ j *
              ((p : ℝ) ^ (r - j)) ^ s / ((p ^ k : ℕ) : ℝ) ^ (r - j)) := by
          rw [hpow_alg]; ring
  -- Step 4: Sum over s ∈ range k and evaluate the geometric sum.
  have hsum_s :
      (∑ s ∈ Finset.range k,
        ∑ pair ∈ BasePairs.filter (fun pair => maxS pair = s), ((GoodOmega pair).card : ℝ)) ≤
      cardΩ *
        ((j.factorial : ℝ) * (p : ℝ) ^ (r - 1) * ((p ^ k : ℕ) : ℝ) ^ j /
          ((p ^ k : ℕ) : ℝ) ^ (r - j)) *
        (∑ s ∈ Finset.range k, ((p : ℝ) ^ (r - j)) ^ s) := by
    calc _ ≤ ∑ s ∈ Finset.range k,
            cardΩ *
              ((j.factorial : ℝ) * (p : ℝ) ^ (r - 1) * ((p ^ k : ℕ) : ℝ) ^ j *
                ((p : ℝ) ^ (r - j)) ^ s / ((p ^ k : ℕ) : ℝ) ^ (r - j)) :=
          Finset.sum_le_sum hterm_s
      _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _; ring
  -- Combine with hterm_k and compare with HBound p k r j.
  unfold HBound
  by_cases hjlt : j < r
  · simp only [hjlt, ite_true]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hq1 : (1 : ℝ) < (p : ℝ) ^ (r - j) := one_lt_pow₀ hp1 (by omega)
    have hgeom : ∑ s ∈ Finset.range k, ((p : ℝ) ^ (r - j)) ^ s =
        (((p : ℝ) ^ (r - j)) ^ k - 1) / ((p : ℝ) ^ (r - j) - 1) :=
      geom_sum_eq (ne_of_gt hq1) k
    have hgeom_le : ∑ s ∈ Finset.range k, ((p : ℝ) ^ (r - j)) ^ s ≤
        ((p ^ k : ℕ) : ℝ) ^ (r - j) / ((p : ℝ) ^ (r - j) - 1) := by
      rw [hgeom]
      have hpow_comm : ((p : ℝ) ^ (r - j)) ^ k = ((p ^ k : ℕ) : ℝ) ^ (r - j) := by
        push_cast; rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hpow_comm]
      have hden : (0 : ℝ) < (p : ℝ) ^ (r - j) - 1 := by linarith
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    have hstep :
        cardΩ *
          ((j.factorial : ℝ) * (p : ℝ) ^ (r - 1) * ((p ^ k : ℕ) : ℝ) ^ j /
            ((p ^ k : ℕ) : ℝ) ^ (r - j)) *
          (∑ s ∈ Finset.range k, ((p : ℝ) ^ (r - j)) ^ s) ≤
        cardΩ *
          ((j.factorial : ℝ) * ((p : ℝ) ^ (r - 1) / ((p : ℝ) ^ (r - j) - 1)) *
            ((p ^ k : ℕ) : ℝ) ^ j) := by
      have hcard_nn : 0 ≤ cardΩ := Nat.cast_nonneg _
      have hfac_nn : 0 ≤ cardΩ *
          ((j.factorial : ℝ) * (p : ℝ) ^ (r - 1) * ((p ^ k : ℕ) : ℝ) ^ j /
            ((p ^ k : ℕ) : ℝ) ^ (r - j)) := by positivity
      calc _ ≤ cardΩ *
              ((j.factorial : ℝ) * (p : ℝ) ^ (r - 1) * ((p ^ k : ℕ) : ℝ) ^ j /
                ((p ^ k : ℕ) : ℝ) ^ (r - j)) *
              (((p ^ k : ℕ) : ℝ) ^ (r - j) / ((p : ℝ) ^ (r - j) - 1)) :=
            mul_le_mul_of_nonneg_left hgeom_le hfac_nn
        _ = cardΩ *
              ((j.factorial : ℝ) * ((p : ℝ) ^ (r - 1) / ((p : ℝ) ^ (r - j) - 1)) *
                ((p ^ k : ℕ) : ℝ) ^ j) := by
            have hN_ne : ((p ^ k : ℕ) : ℝ) ^ (r - j) ≠ 0 := pow_ne_zero _ hN_pos_r.ne'
            field_simp [hN_ne]
    linarith [hsum_s, hstep, hterm_k]
  · have hjeq : j = r := by omega
    subst hjeq
    simp only [lt_irrefl, ite_false, Nat.sub_self, pow_zero, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, div_one] at hsum_s ⊢
    linarith [hsum_s, hterm_k]

/-- Existence of a good digit table via Markov's inequality + union bound over `1 ≤ j ≤ r`. -/
theorem exists_good_digit_table {p k r : ℕ} (hp : Nat.Prime p) (hpr : r < p)
    (hr : 2 ≤ r) (hk : 1 ≤ k) :
    ∃ ω : DigitTable p k r,
      ∀ j : ℕ, 1 ≤ j → j ≤ r →
        (energy j (digitGraph hp.pos ω) : ℝ) ≤ 2 * (r : ℝ) * HBound p k r j := by
  by_contra hall
  push_neg at hall
  set cardΩ : ℝ := (Fintype.card (DigitTable p k r) : ℝ)
  -- For every ω, ∑_{j=1}^r E_j(D(ω)) / (2 r H_j) > 1.
  have hpoint : ∀ ω : DigitTable p k r,
      (1 : ℝ) < ∑ j ∈ Finset.Icc 1 r,
        (energy j (digitGraph hp.pos ω) : ℝ) / (2 * (r : ℝ) * HBound p k r j) := by
    intro ω
    obtain ⟨j₀, hj₀1, hj₀r, hgt⟩ := hall ω
    have hHpos : 0 < 2 * (r : ℝ) * HBound p k r j₀ := by
      have h1 := HBound_pos (p := p) (k := k) (r := r) (j := j₀) hp hk hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      positivity
    have h1 : (1 : ℝ) < (energy j₀ (digitGraph hp.pos ω) : ℝ) / (2 * (r : ℝ) * HBound p k r j₀) :=
      (one_lt_div hHpos).mpr hgt
    have hmem : j₀ ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨hj₀1, hj₀r⟩
    have hle : (energy j₀ (digitGraph hp.pos ω) : ℝ) / (2 * (r : ℝ) * HBound p k r j₀) ≤
        ∑ j ∈ Finset.Icc 1 r,
          (energy j (digitGraph hp.pos ω) : ℝ) / (2 * (r : ℝ) * HBound p k r j) := by
      apply Finset.single_le_sum _ hmem
      intro j _
      have hH := HBound_pos (p := p) (k := k) (r := r) (j := j) hp hk hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      positivity
    linarith
  -- Sum over all ω : DigitTable p k r (nonempty since p > 0).
  have hne : (Finset.univ : Finset (DigitTable p k r)).Nonempty := by
    refine ⟨fun _ _ _ => ⟨0, hp.pos⟩, Finset.mem_univ _⟩
  have hlt_tot : cardΩ <
      ∑ ω : DigitTable p k r, ∑ j ∈ Finset.Icc 1 r,
        (energy j (digitGraph hp.pos ω) : ℝ) / (2 * (r : ℝ) * HBound p k r j) := by
    have h := Finset.sum_lt_sum_of_nonempty hne (fun ω _ => hpoint ω)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    exact h
  -- Swap sums and apply first_moment_bound.
  have hle_tot :
      (∑ ω : DigitTable p k r, ∑ j ∈ Finset.Icc 1 r,
        (energy j (digitGraph hp.pos ω) : ℝ) / (2 * (r : ℝ) * HBound p k r j)) ≤
      cardΩ / 2 := by
    rw [Finset.sum_comm]
    calc ∑ j ∈ Finset.Icc 1 r, ∑ ω : DigitTable p k r,
            (energy j (digitGraph hp.pos ω) : ℝ) / (2 * (r : ℝ) * HBound p k r j)
        = ∑ j ∈ Finset.Icc 1 r,
            (∑ ω : DigitTable p k r, (energy j (digitGraph hp.pos ω) : ℝ)) /
              (2 * (r : ℝ) * HBound p k r j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.sum_div]
      _ ≤ ∑ j ∈ Finset.Icc 1 r,
            (cardΩ * HBound p k r j) / (2 * (r : ℝ) * HBound p k r j) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
          have hH := HBound_pos (p := p) (k := k) (r := r) (j := j) hp hk hr
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
          exact div_le_div_of_nonneg_right (first_moment_bound hp hpr hk hj1 hjr) (by positivity)
      _ = ∑ _j ∈ Finset.Icc 1 r, cardΩ / (2 * (r : ℝ)) := by
          apply Finset.sum_congr rfl
          intro j _
          have hH_ne : HBound p k r j ≠ 0 := (HBound_pos hp hk hr).ne'
          have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
          field_simp [hH_ne, hr_ne]
          ring
      _ = cardΩ / 2 := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hsub : r + 1 - 1 = r := by omega
          rw [hsub]
          have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
          field_simp [hr_ne]
          ring
  have hcard_pos : (0 : ℝ) < cardΩ :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  linarith

end Erdos1192
