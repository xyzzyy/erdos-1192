import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false

namespace Erdos1192

noncomputable def logLog10 (x : ℝ) : ℝ := Real.log (Real.log (10 * x))

private lemma exp_one_bound : Real.exp 1 < 3 := by
  have h := Real.exp_bound' (x := 1) (by norm_num) le_rfl (n := 2) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma logLog10_pos {x : ℝ} (hx : 1 ≤ x) : 0 < logLog10 x := by
  apply Real.log_pos
  exact (Real.lt_log_iff_exp_lt (by linarith : 0 < 10 * x)).2 (by linarith [exp_one_bound])

lemma logLog10_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : logLog10 x ≤ logLog10 y :=
  Real.log_le_log (Real.log_pos (by linarith : 1 < 10 * x))
    (Real.log_le_log (by linarith) (by linarith))

private def ValidChain (r : ℕ) (ps : List ℕ) : Prop :=
  ∀ k (hk : k < ps.length),
    Nat.Prime (ps.get ⟨k, hk⟩) ∧
    r < ps.get ⟨k, hk⟩ ∧
    ps.get ⟨k, hk⟩ ≤ 2 * ((2 * r + 2) * (ps.take k).prod)

private lemma extendChain {r p : ℕ} {ps : List ℕ} (h : ValidChain r ps)
    (hp : Nat.Prime p) (hrp : r < p) (hu : p ≤ 2 * ((2 * r + 2) * ps.prod)) :
    ValidChain r (ps ++ [p]) := by
  intro k hk
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hl : k < ps.length
  · simpa only [List.get_eq_getElem, List.getElem_append_left hl,
      List.take_append_of_le_length hl.le] using h k hl
  · have e : k = ps.length := by omega
    subst k
    simpa [List.get_eq_getElem, List.getElem_append_right,
      List.take_append_of_le_length] using And.intro hp (And.intro hrp hu)

-- A maximal product with the growth invariant needs at most one more prime.
private lemma chainPrefix (r : ℕ) (hr : 2 ≤ r) (X : ℝ)
    (hX : ((2 * r + 2 : ℕ) : ℝ) < X) :
    ∃ ps : List ℕ, ∃ Q : ℕ, ValidChain r ps ∧ Q = (2 * r + 2) * ps.prod ∧
      2 * r + 2 ≤ Q ∧ (Q : ℝ) < X ∧ X ≤ (Q : ℝ) ^ 2 ∧
      (2 : ℝ) ^ ps.length ≤ Real.log (Q / 2 : ℝ) := by
  classical
  let P := fun Q : ℕ => ∃ ps : List ℕ, ValidChain r ps ∧ Q = (2 * r + 2) * ps.prod ∧
    2 * r + 2 ≤ Q ∧ (Q : ℝ) < X ∧ (2 : ℝ) ^ ps.length ≤ Real.log (Q / 2 : ℝ)
  have start : P (2 * r + 2) := by
    refine ⟨[], by simp [ValidChain], by simp, le_rfl, hX, ?_⟩
    have h : (6 : ℝ) ≤ ((2 * r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 6 ≤ 2*r+2 by omega)
    rw [List.length_nil, pow_zero]
    exact ((Real.lt_log_iff_exp_lt (by linarith : 0 < ((2*r+2 : ℕ) : ℝ) / 2)).2
      (by linarith [exp_one_bound])).le
  let Q := Nat.findGreatest P ⌊X⌋₊
  have hQ : P Q := Nat.findGreatest_spec (Nat.le_floor hX.le) start
  obtain ⟨ps, hv, eq, lo, hi, growth⟩ := hQ
  refine ⟨ps, Q, hv, eq, lo, hi, ?_, growth⟩
  by_contra! short
  obtain ⟨p, hp, hlow, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (Q / 2) (by omega)
  have hqp : (Q : ℝ) < 2 * p := by exact_mod_cast (show Q < 2*p by omega)
  have hpos : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hnext : ((Q*p : ℕ) : ℝ) < X := by
    rw [Nat.cast_mul]
    exact lt_of_le_of_lt (by rw [sq]; gcongr; exact_mod_cast (show p ≤ Q by omega)) short
  apply Nat.findGreatest_is_greatest (P := P) (n := ⌊X⌋₊)
    (show Q < Q*p from lt_mul_of_one_lt_right (by omega) hp.one_lt) (Nat.le_floor hnext.le)
  refine ⟨ps ++ [p], extendChain hv hp (by omega) (by omega),
    by simp [eq, mul_assoc], lo.trans (Nat.le_mul_of_pos_right _ hp.pos), hnext, ?_⟩
  rw [List.length_append, List.length_singleton, pow_succ, Nat.cast_mul]
  calc
    _ ≤ Real.log ((Q : ℝ) / 2) * 2 := by gcongr
    _ = Real.log (((Q : ℝ) / 2) ^ 2) := by rw [Real.log_pow]; norm_num; ring
    _ ≤ _ := Real.log_le_log (by positivity) (by nlinarith)

private lemma lastPrime {r Q : ℕ} (hr : 2 ≤ r) (lo : 2 * r + 2 ≤ Q)
    {X : ℝ} (hi : (Q : ℝ) < X) (short : X ≤ (Q : ℝ) ^ 2) :
    ∃ p : ℕ, Nat.Prime p ∧ r < p ∧ p ≤ 2 * Q ∧ X ≤ (Q : ℝ) * p ∧
      (Q : ℝ) * p ≤ (2 * r + 2 : ℝ) * X := by
  let y := X / Q
  have hq : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hy : 1 < y := (one_lt_div hq).2 hi
  have hyq : y ≤ Q := (div_le_iff₀ hq).2 (by rwa [← sq])
  let n := max r ⌊y⌋₊
  have hn : r ≤ n := le_max_left _ _
  have hf : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hfq : ⌊y⌋₊ ≤ Q := by exact_mod_cast hf.trans hyq
  have hnq : n ≤ Q := max_le (by omega) hfq
  obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  refine ⟨p, hp, by omega, by omega, ?_, ?_⟩
  · rw [mul_comm]
    apply (div_le_iff₀ hq).1
    exact (Nat.lt_floor_add_one y).le.trans (by
      have : ⌊y⌋₊ ≤ n := le_max_right _ _
      exact_mod_cast (show ⌊y⌋₊ + 1 ≤ p by omega))
  · have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hn' : (n : ℝ) ≤ r * y := by
      unfold n
      rw [Nat.cast_max]
      exact max_le (by nlinarith) (by nlinarith)
    have hp' : (p : ℝ) ≤ 2 * n := by exact_mod_cast hu
    calc
      _ ≤ (Q : ℝ) * ((2 * r + 2 : ℝ) * y) := by
        apply mul_le_mul_of_nonneg_left _ hq.le
        nlinarith
      _ = _ := by unfold y; field_simp

theorem exists_prime_chain (r : ℕ) (hr : 2 ≤ r) :
    ∃ C_chain : ℝ, 0 < C_chain ∧
      ∀ m : ℕ, 2 ≤ m →
        ∃ ps : List ℕ,
          (∀ k (hk : k < ps.length),
            Nat.Prime (ps.get ⟨k, hk⟩) ∧
            r < ps.get ⟨k, hk⟩ ∧
            ps.get ⟨k, hk⟩ ≤ 2 * ((2 * r + 2) * (ps.take k).prod)) ∧
          m ≤ ((2 * r + 2) * ps.prod) ^ r ∧
          ((2 * r + 2) * ps.prod) ^ r ≤ (2 * r + 2) ^ r * m ∧
          (((2 * r + 2) * ps.prod : ℕ) : ℝ) ≤ (2 * r + 2 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ∧
          (1 + ps.length : ℝ) ≤ C_chain * logLog10 (m : ℝ) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ := logLog10_pos (x := 1) le_rfl
  refine ⟨2 / logLog10 1 + 1 / Real.log 2, by positivity, ?_⟩
  intro m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  let X := (m : ℝ) ^ ((1 : ℝ) / r)
  have hx : X ^ r = m := by
    unfold X
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  have hx1 : 1 ≤ X := Real.one_le_rpow hm' (by positivity)
  have hxm : X ≤ m := by
    calc
      X ≤ X ^ r := le_self_pow₀ hx1 (by omega)
      _ = _ := hx
  have hc : 2 ≤ 2 / logLog10 1 * logLog10 m := by
    calc
      _ = 2 / logLog10 1 * logLog10 1 := (div_mul_cancel₀ _ h₁.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (logLog10_mono le_rfl hm') (by positivity)
  suffices ∃ ps : List ℕ, ValidChain r ps ∧
      X ≤ (((2 * r + 2) * ps.prod : ℕ) : ℝ) ∧
      (((2 * r + 2) * ps.prod : ℕ) : ℝ) ≤ (2 * r + 2 : ℝ) * X ∧
      (1 + ps.length : ℝ) ≤ 2 + 1 / Real.log 2 * logLog10 m by
    obtain ⟨ps, hv, hl, hu, hs⟩ := this
    refine ⟨ps, hv, ?_, ?_, hu, by rw [add_mul]; linarith⟩
    · have h := pow_le_pow_left₀ (by linarith : 0 ≤ X) hl r
      rw [hx] at h
      exact_mod_cast h
    · have h := pow_le_pow_left₀ (by positivity) hu r
      rw [mul_pow, hx] at h
      exact_mod_cast h
  by_cases h : X ≤ ((2 * r + 2 : ℕ) : ℝ)
  · refine ⟨[], by simp [ValidChain], by simpa using h, ?_, ?_⟩
    · simp only [List.prod_nil, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      exact le_mul_of_one_le_right (by positivity) hx1
    · simp only [List.length_nil, Nat.cast_zero]
      have := logLog10_pos hm'
      linarith [show 0 < 1 / Real.log 2 * logLog10 m by positivity]
  obtain ⟨ps, Q, hv, eq, lo, hi, short, growth⟩ := chainPrefix r hr X (lt_of_not_ge h)
  obtain ⟨p, hp, hl, hu, lower, upper⟩ := lastPrime hr lo hi short
  refine ⟨ps ++ [p], extendChain hv hp hl (by rwa [← eq]), ?_, ?_, ?_⟩
  · simpa only [List.prod_append, List.prod_singleton, ← mul_assoc, ← eq, Nat.cast_mul] using lower
  · simpa only [List.prod_append, List.prod_singleton, ← mul_assoc, ← eq, Nat.cast_mul] using upper
  · have hq : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
    have hg := Real.log_le_log (by positivity) (growth.trans
      (Real.log_le_log (by positivity) (by linarith : (Q : ℝ) / 2 ≤ 10 * m)))
    rw [Real.log_pow] at hg
    have hs : (ps.length : ℝ) ≤ logLog10 m / Real.log 2 := (le_div_iff₀ h₂).2 hg
    rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
      one_div, inv_mul_eq_div]
    linarith

end Erdos1192
