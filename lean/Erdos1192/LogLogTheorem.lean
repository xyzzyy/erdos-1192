import Erdos1192.Energy
import Erdos1192.PrimeChain
import Erdos1192.VandermondeLift
import Erdos1192.GeneralModTransfer
import Erdos1192.MainTheorem
import Erdos1192.Obstruction

open Finset
namespace Erdos1192

private lemma root_pow {x : ℝ} (hx : 0 ≤ x) (r j : ℕ) :
    (x ^ ((1 : ℝ) / r)) ^ j = x ^ ((j : ℝ) / r) := by
  rw [← Real.rpow_mul_natCast hx, one_div, mul_comm, div_eq_mul_inv]

set_option maxHeartbeats 800000 in
private theorem cyclic_pair {r : ℕ} (hr : 2 ≤ r) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ m : ℕ, 2 ≤ m →
        ∃ (B_col : Fin r → Finset (ZMod m)) (B : Finset (ZMod m)) (C_m : Finset ℕ),
          B = univ.biUnion B_col ∧
          (∀ t : ZMod m, ∃ b : Fin r → ZMod m, (∀ i, b i ∈ B_col i) ∧ (∑ i, b i) = t) ∧
          C_m ⊆ range m ∧
          (∀ t : ZMod m, ∃ c : Fin r → ℕ, (∀ i, c i ∈ C_m) ∧ ((∑ i, c i : ℕ) : ZMod m) = t) ∧
          C_m.card = B.card ∧
          (∀ j : ℕ, 1 ≤ j → energy j (C_m.image (fun c : ℕ => (c : ℤ))) ≤ energy j B) ∧
          (B.card : ℝ) ≤ C' * (m : ℝ) ^ ((1 : ℝ) / r) ∧
          (∀ j : ℕ, 1 ≤ j → j < r →
            (energy j B : ℝ) ≤ C' * (m : ℝ) ^ ((j : ℝ) / r)) ∧
          (energy r B : ℝ) ≤ C' * (m : ℝ) * logLog10 m := by
  obtain ⟨D, hD, chain⟩ := exists_prime_chain r hr
  obtain ⟨L, T, hL, hT, tile⟩ := exists_multiscale_tiling r hr
  let q := 2 * r + 2
  let K (j : ℕ) : ℝ := ↑((r ^ 2) ^ (2*j) * (2 * (j * q^r) + 1) * (2*j-1)^(r-1) : ℕ)
  let U (j : ℕ) := K j * L * (q : ℝ)^j
  let V := K r * T * D * (q : ℝ)^r
  let W := ((r^2 : ℕ) : ℝ) * q
  let C := max W (max (∑ j ∈ Ico 1 r, U j) V)
  have hr0 : 0 < r := by omega
  have hW : W ≤ C := le_max_left _ _
  refine ⟨C, lt_of_lt_of_le (by unfold W q; positivity) hW, ?_⟩
  intro m hm
  obtain ⟨ps, hp, hmN, hNm, hroot, hlen⟩ := chain m hm
  let N := q * ps.prod
  have hN : 1 ≤ N := by
    by_contra! h
    have hz : N = 0 := by omega
    change m ≤ N ^ r at hmN
    rw [hz, zero_pow hr0.ne'] at hmN
    omega
  have hn : (N : ℝ) ≤ q * (m : ℝ) ^ ((1 : ℝ) / r) := by
    simpa [N, q] using hroot
  obtain ⟨A, ⟨ha, hc⟩, hlo, htop⟩ := tile ps hp
  obtain ⟨B_col, B, R, he, hb, hcard, hs, heq, hcov, henergy, hrep⟩ :=
    cyclic_transfer_from_tiling hr hm hN hmN A ha (fun y => (hc y).exists)
  have bound (j : ℕ) (hj : 1 ≤ j) :
      ∃ i, (energy j B : ℝ) ≤ K j * (energy j (A i) : ℝ) := by
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ
      ⟨⟨0, hr0⟩, mem_univ _⟩ (fun i => energy j (A i))
    have hd : j * (N ^ r - 1) / m ≤ j * q^r := by
      apply Nat.div_le_of_le_mul
      calc
        _ ≤ j * (q^r * m) := Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans hNm)
        _ = _ := by ring
    have h := henergy j hj
    rw [hi] at h
    refine ⟨i, h.trans ?_⟩
    unfold K
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow (r ^ 2) (2 * j)]
    gcongr
  refine ⟨B_col, B, R, he, hb, hs, hcov, heq, hrep, ?_, ?_, ?_⟩
  · calc
      _ ≤ ((r^2 : ℕ) : ℝ) * N := by exact_mod_cast hcard
      _ ≤ ((r^2 : ℕ) : ℝ) * (q * (m : ℝ) ^ ((1 : ℝ) / r)) := by gcongr
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hW (by positivity)
  · intro j hj hjr
    obtain ⟨i, hi⟩ := bound j hj
    have hu : U j ≤ C := by
      apply le_trans _ (le_trans (le_max_left _ V) (le_max_right W _))
      exact single_le_sum (f := U) (fun k _ => by unfold U K; positivity) (mem_Ico.mpr ⟨hj, hjr⟩)
    have hk : 0 ≤ K j := Nat.cast_nonneg _
    calc
      _ ≤ K j * (L * (N : ℝ)^j) := hi.trans (mul_le_mul_of_nonneg_left (hlo i j hj hjr) hk)
      _ ≤ K j * (L * ((q : ℝ) * (m : ℝ)^((1 : ℝ)/r))^j) := by gcongr
      _ = U j * (m : ℝ)^((j : ℝ)/r) := by rw [mul_pow, root_pow (by positivity)]; unfold U; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hu (by positivity)
  · obtain ⟨i, hi⟩ := bound r (by omega)
    have hv : V ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
    have hk : 0 ≤ K r := Nat.cast_nonneg _
    have hl := logLog10_pos (x := m) (by exact_mod_cast (show 1 ≤ m by omega))
    have hn' : (N : ℝ)^r ≤ (q : ℝ)^r * m := by exact_mod_cast hNm
    calc
      _ ≤ K r * (T * (1 + ps.length : ℝ) * (N : ℝ)^r) :=
        hi.trans (mul_le_mul_of_nonneg_left (htop i) hk)
      _ ≤ K r * (T * (D * logLog10 m) * ((q : ℝ)^r * m)) := by gcongr
      _ = V * m * logLog10 m := by unfold V; ring
      _ ≤ _ := by gcongr

theorem cyclic_theorem_loglog {r : ℕ} (hr : 2 ≤ r) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ m : ℕ, 2 ≤ m →
        ∃ (B_col : Fin r → Finset (ZMod m)) (B : Finset (ZMod m)),
          B = univ.biUnion B_col ∧
          (∀ t : ZMod m, ∃ b : Fin r → ZMod m, (∀ i, b i ∈ B_col i) ∧ (∑ i, b i) = t) ∧
          (B.card : ℝ) ≤ C' * (m : ℝ) ^ ((1 : ℝ) / r) ∧
          (∀ j : ℕ, 1 ≤ j → j < r →
            (energy j B : ℝ) ≤ C' * (m : ℝ) ^ ((j : ℝ) / r)) ∧
          (energy r B : ℝ) ≤ C' * (m : ℝ) * logLog10 m := by
  obtain ⟨C, hC, h⟩ := cyclic_pair hr
  refine ⟨C, hC, fun m hm => ?_⟩
  obtain ⟨F, B, _, he, hc, _, _, _, _, hb⟩ := h m hm
  exact ⟨F, B, he, hc, hb⟩

theorem exists_cyclic_basis_reps_loglog {r : ℕ} (hr : 2 ≤ r) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ m : ℕ, 2 ≤ m →
        ∃ C_m : Finset ℕ,
          C_m ⊆ range m ∧
          (∀ t : ZMod m, ∃ c : Fin r → ℕ, (∀ i, c i ∈ C_m) ∧ ((∑ i, c i : ℕ) : ZMod m) = t) ∧
          (C_m.card : ℝ) ≤ C' * (m : ℝ) ^ ((1 : ℝ) / r) ∧
          (∀ j : ℕ, 1 ≤ j → j < r →
            (energy j (C_m.image (fun c : ℕ => (c : ℤ))) : ℝ) ≤ C' * (m : ℝ) ^ ((j : ℝ) / r)) ∧
          (energy r (C_m.image (fun c : ℕ => (c : ℤ))) : ℝ) ≤ C' * (m : ℝ) * logLog10 m := by
  obtain ⟨C, hC, h⟩ := cyclic_pair hr
  refine ⟨C, hC, fun m hm => ?_⟩
  obtain ⟨_, _, R, _, _, hs, hc, he, hrp, hb, hl, ht⟩ := h m hm
  refine ⟨R, hs, hc, he.symm ▸ hb, fun j hj hjr => ?_, ?_⟩
  · exact (Nat.cast_le.mpr (hrp j hj)).trans (hl j hj hjr)
  · exact (Nat.cast_le.mpr (hrp r (by omega))).trans ht

private lemma weight_pos (x : ℝ) (hx : 2 ≤ x) : 0 < logLog10 x :=
  logLog10_pos (by linarith)

private lemma weight_mono (x y : ℝ) (hx : 2 ≤ x) (hxy : x ≤ y) : logLog10 x ≤ logLog10 y :=
  logLog10_mono (by linarith) hxy

theorem main_theorem_loglog_real {r : ℕ} (hr : 2 ≤ r) :
    ∃ (A : Set ℕ) (C : ℝ) (N₀ : ℕ),
      0 < C ∧
      (∀ a ∈ A, 0 < a) ∧
      (∀ n ≥ N₀, ∃ f : Fin r → ℕ, (∀ i, f i ∈ A) ∧ Function.Injective f ∧ (∑ i, f i) = n) ∧
      (∀ x : ℝ, 2 ≤ x →
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountSet r A n : ℝ) ^ 2) ≤ C * x * logLog10 x) ∧
      (∀ x : ℝ, 1 ≤ x →
        letI := Classical.decPred (· ∈ A)
        (((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ) ≤ C * x ^ ((1 : ℝ) / (r : ℝ))) := by
  obtain ⟨C, hC, h⟩ := exists_cyclic_basis_reps_loglog hr
  apply integer_basis_from_cyclic_family hr logLog10 weight_pos weight_mono C hC
  intro m hm
  obtain ⟨R, hs, hc, hb, _, ht⟩ := h m hm
  exact ⟨R, hs, hc, hb, ht⟩

theorem main_theorem_loglog (r : ℕ) (hr : 2 ≤ r) :
    ∃ (A : Set ℕ) (N₀ : ℕ) (C : ℝ),
      0 < C ∧
      (∀ a ∈ A, 0 < a) ∧
      (∀ n : ℕ, N₀ ≤ n →
        ∃ f : Fin r → ℕ, (∀ i, f i ∈ A) ∧ Function.Injective f ∧ (∑ i : Fin r, f i) = n) ∧
      (∀ x : ℕ, 2 ≤ x →
        (∑ n ∈ Finset.Icc 1 x, ((repCountSet r A n : ℝ) ^ 2)) ≤ C * (x : ℝ) * logLog10 (x : ℝ)) ∧
      (∀ x : ℕ, 1 ≤ x →
        letI := Classical.decPred (· ∈ A)
        (((Finset.Icc 1 x).filter (· ∈ A)).card : ℝ) ≤ C * (x : ℝ) ^ ((1 : ℝ) / (r : ℝ))) := by
  obtain ⟨A, C, N, hC, ha, hc, hm, hd⟩ := main_theorem_loglog_real hr
  refine ⟨A, N, C, hC, ha, hc, ?_, ?_⟩
  · intro x hx
    simpa only [Nat.floor_natCast] using hm x (by exact_mod_cast hx)
  · intro x hx
    simpa only [Nat.floor_natCast] using hd x (by exact_mod_cast hx)

theorem main_theorem_loglog_all_nat {r : ℕ} (hr : 2 ≤ r) :
    ∃ (B : Set ℕ) (C' : ℝ), 0 < C' ∧
      (∀ n : ℕ, ∃ f : Fin r → ℕ, (∀ i, f i ∈ B) ∧ ∑ i, f i = n) ∧
      (∀ x : ℝ, 2 ≤ x →
        (∑ n ∈ Icc 0 ⌊x⌋₊, (repCountNatSet r B n : ℝ) ^ 2) ≤ C' * x * logLog10 x) ∧
      (∀ x : ℝ, 1 ≤ x →
        letI := Classical.decPred (· ∈ B)
        (((Icc 0 ⌊x⌋₊).filter (· ∈ B)).card : ℝ) ≤ C' * x ^ ((1 : ℝ) / r)) := by
  obtain ⟨A, C, N, hC, ha, hc, hm, hd⟩ := main_theorem_loglog_real hr
  exact ⟨A ∪ {0} ∪ {n : ℕ | 1 ≤ n ∧ n ≤ N},
    all_nat_basis_variant hr A N logLog10 weight_pos weight_mono C hC ha hc hm hd⟩

theorem main_theorem_loglog_variants {r : ℕ} (hr : 2 ≤ r) :
    ∃ (A : Set ℕ) (C : ℝ) (N₀ : ℕ),
      0 < C ∧
      (∀ a ∈ A, 0 < a) ∧
      (∀ n ≥ N₀, ∃ f : Fin r → ℕ, (∀ i, f i ∈ A) ∧ Function.Injective f ∧ (∑ i, f i) = n) ∧
      (∀ x : ℝ, 2 ≤ x →
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountSet r A n : ℝ) ^ 2) ≤ C * x * logLog10 x) ∧
      (∀ x : ℝ, 2 ≤ x →
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountDistinctSet r A n : ℝ) ^ 2) ≤ C * x * logLog10 x) ∧
      (∀ x : ℝ, 2 ≤ x →
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountUnorderedSet r A n : ℝ) ^ 2) ≤ C * x * logLog10 x) ∧
      (∀ x : ℝ, 1 ≤ x →
        letI := Classical.decPred (· ∈ A)
        (((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ) ≤ C * x ^ ((1 : ℝ) / (r : ℝ))) ∧
      (∀ j : ℕ, 1 ≤ j → j < r → ∀ x : ℝ, 1 ≤ x →
        letI := Classical.propDecidable
        (((Icc 1 ⌊x⌋₊).filter (fun n => ∃ f : Fin j → ℕ,
          (∀ i, f i ∈ A) ∧ ∑ i, f i = n)).card : ℝ) ≤ C ^ j * x ^ ((j : ℝ) / r)) := by
  obtain ⟨A, C, N, hC, ha, hc, hm, hd⟩ := main_theorem_loglog_real hr
  have smaller (R : ℕ → ℕ) (h : ∀ n, R n ≤ repCountSet r A n) (x : ℝ) (hx : 2 ≤ x) :
      (∑ n ∈ Icc 1 ⌊x⌋₊, (R n : ℝ)^2) ≤ C * x * logLog10 x := by
    apply le_trans _ (hm x hx)
    exact sum_le_sum fun n _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (h n)) _
  refine ⟨A, C, N, hC, ha, hc, hm, smaller _ (repCountDistinctSet_le r A),
    smaller _ (repCountUnorderedSet_le r A), hd, ?_⟩
  intro j hj hjr x hx
  have h := thin_basis_suborder_card A C ha hd j hj hjr x hx
  rwa [mul_pow, root_pow (by linarith : 0 ≤ x)] at h

/-- Exact-order-`r` asymptotic statement: for every `1 ≤ j < r`,
`C^j * x^(j/r) / x → 0` as `x → ∞`, so the `j`-fold sumset has size `o(x)`. -/
theorem thin_basis_suborder_little_o {r j : ℕ} (C : ℝ) (hj : j < r) (hr : 1 ≤ r) :
    Filter.Tendsto (fun x : ℝ => C ^ j * x ^ ((j : ℝ) / (r : ℝ)) / x)
      Filter.atTop (nhds 0) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hexp_pos : 0 < ((r : ℝ) - (j : ℝ)) / (r : ℝ) := by
    have : (j : ℝ) < (r : ℝ) := by exact_mod_cast hj
    exact div_pos (sub_pos.mpr this) hr_pos
  have hlim : Filter.Tendsto (fun x : ℝ => C ^ j * (x ^ (((r : ℝ) - (j : ℝ)) / (r : ℝ)))⁻¹)
      Filter.atTop (nhds (C ^ j * 0)) :=
    (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hexp_pos)).const_mul _
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_neg hx.le, mul_div_assoc]
  congr 1
  rw [show x ^ ((j : ℝ) / (r : ℝ)) / x = x ^ ((j : ℝ) / (r : ℝ)) / x ^ (1 : ℝ) by rw [Real.rpow_one],
    ← Real.rpow_sub hx]
  congr 1
  field_simp [hr_pos.ne']

/-- Derived thinness consequence of Remark 19: for `r ≥ 2`, any basis with second moment
`O(x log log (10x))` satisfies `|A(x)| ≤ (r^2 C)^{1/(2r)} x^{1/r} (log log (10rx))^{1/(2r)}`. -/
theorem thinness_from_loglog_moment {r : ℕ} (hr : 2 ≤ r) (A : Set ℕ) (C : ℝ) (hC : 0 < C)
    (hpos : ∀ a ∈ A, 0 < a)
    (hmom : ∀ x : ℝ, 2 ≤ x →
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountSet r A n : ℝ) ^ 2) ≤ C * x * logLog10 x)
    (x : ℝ) (hx : 1 ≤ x) :
    letI := Classical.decPred (· ∈ A)
    (((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ) ≤
      ((r : ℝ) ^ 2 * C) ^ ((1 : ℝ) / (2 * (r : ℝ))) *
        x ^ ((1 : ℝ) / (r : ℝ)) *
        (logLog10 ((r : ℝ) * x)) ^ ((1 : ℝ) / (2 * (r : ℝ))) := by
  classical
  let Ax : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A)
  have hfl_ge : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrx_ge2 : 2 ≤ r * ⌊x⌋₊ := by nlinarith
  have hcs := cauchy_schwarz_thinness (show 1 ≤ r by omega) hfl_ge Ax (Finset.filter_subset _ _)
  have hrep_le (n : ℕ) :
      repCount r (Ax.image (fun a : ℕ => (a : ℤ))) (n : ℤ) ≤ repCountSet r A n := by
    unfold repCount repCountSet
    let P1 := Fintype.piFinset (fun _ : Fin r => Ax.image (fun a : ℕ => (a : ℤ)))
    let P2 := Fintype.piFinset (fun _ : Fin r => (Finset.Icc 1 n).filter (· ∈ A))
    refine Finset.card_le_card_of_injOn (fun f i => (f i).toNat) ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, P1, P2, Fintype.mem_piFinset] at hf ⊢
      have hcoord (i : Fin r) : ∃ a ∈ Ax, (a : ℤ) = f i := Finset.mem_image.mp (hf.1 i)
      have hnat_sum : (∑ i : Fin r, (f i).toNat) = n := by
        have hcast : ((∑ i : Fin r, (f i).toNat : ℕ) : ℤ) = (n : ℤ) := by
          rw [Nat.cast_sum, ← hf.2]
          refine Finset.sum_congr rfl fun i _ => ?_
          obtain ⟨a, _, ha⟩ := hcoord i
          rw [← ha]; simp
        exact_mod_cast hcast
      refine ⟨fun i => ?_, hnat_sum⟩
      obtain ⟨a, ha, hfa⟩ := hcoord i
      have haA : a ∈ A := (Finset.mem_filter.mp ha).2
      have hpos_a : 1 ≤ a := hpos a haA
      have hto : (f i).toNat = a := by rw [← hfa]; simp
      have hle_n : a ≤ n := by
        rw [← hnat_sum, ← hto]
        exact Finset.single_le_sum (f := fun j : Fin r => (f j).toNat)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [hto]
      exact ⟨Finset.mem_Icc.mpr ⟨hpos_a, hle_n⟩, haA⟩
    · intro f₁ hf₁ f₂ hf₂ heq
      funext i
      have hf1i : f₁ i ∈ Ax.image (fun a : ℕ => (a : ℤ)) :=
        Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf₁).1 i
      have hf2i : f₂ i ∈ Ax.image (fun a : ℕ => (a : ℤ)) :=
        Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf₂).1 i
      obtain ⟨a₁, _, h₁⟩ := Finset.mem_image.mp hf1i
      obtain ⟨a₂, _, h₂⟩ := Finset.mem_image.mp hf2i
      have h := congrFun heq i
      dsimp only at h
      rw [← h₁, ← h₂] at h ⊢
      simp at h
      exact_mod_cast h
  have hsum_le :
      (∑ n ∈ Finset.Icc 1 (r * ⌊x⌋₊),
        (repCount r (Ax.image (fun a : ℕ => (a : ℤ))) (n : ℤ) : ℝ) ^ 2) ≤
      C * ((r : ℝ) * x) * logLog10 ((r : ℝ) * x) := by
    have h1 : (∑ n ∈ Finset.Icc 1 (r * ⌊x⌋₊),
        (repCount r (Ax.image (fun a : ℕ => (a : ℤ))) (n : ℤ) : ℝ) ^ 2) ≤
        ∑ n ∈ Finset.Icc 1 (r * ⌊x⌋₊), (repCountSet r A n : ℝ) ^ 2 :=
      Finset.sum_le_sum fun n _ =>
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hrep_le n)) 2
    refine h1.trans ?_
    have hrfl_le : ((r * ⌊x⌋₊ : ℕ) : ℝ) ≤ (r : ℝ) * x := by
      push_cast; exact mul_le_mul_of_nonneg_left hfl_le (by positivity)
    have hfl_eq : ⌊((r * ⌊x⌋₊ : ℕ) : ℝ)⌋₊ = r * ⌊x⌋₊ := Nat.floor_natCast _
    have hm := hmom ((r * ⌊x⌋₊ : ℕ) : ℝ) (by exact_mod_cast hrx_ge2)
    rw [hfl_eq] at hm
    refine hm.trans ?_
    have h1le : (1 : ℝ) ≤ ((r * ⌊x⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ r * ⌊x⌋₊ by omega)
    have hlog_le := logLog10_mono h1le hrfl_le
    have hlog_nn := (logLog10_pos h1le).le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hrfl_le hC.le) hlog_le hlog_nn (by positivity)
  have h2r_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  have hpow : (Ax.card : ℝ) ^ (2 * r) ≤
      ((r : ℝ) ^ 2 * C) * x ^ 2 * logLog10 ((r : ℝ) * x) := by
    refine hcs.trans ?_
    calc ((r : ℝ) * (⌊x⌋₊ : ℝ)) * _
        ≤ ((r : ℝ) * x) * (C * ((r : ℝ) * x) * logLog10 ((r : ℝ) * x)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfl_le (by positivity)) hsum_le
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = ((r : ℝ) ^ 2 * C) * x ^ 2 * logLog10 ((r : ℝ) * x) := by ring
  have hroot := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (2 * (r : ℝ)))
  have hlog_pos : 0 < logLog10 ((r : ℝ) * x) := logLog10_pos (by nlinarith)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_ofNat,
    mul_one_div_cancel h2r_pos.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) hlog_pos.le,
    Real.mul_rpow (by positivity) (sq_nonneg x),
    ← Real.rpow_natCast x 2, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ x)] at hroot
  have hexp : (2 : ℝ) * (1 / (2 * (r : ℝ))) = 1 / (r : ℝ) := by
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    field_simp [hr_ne]
  simpa only [Nat.cast_ofNat, hexp] using hroot

end Erdos1192
