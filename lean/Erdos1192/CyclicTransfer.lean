import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Erdos1192.Energy
import Erdos1192.DigitTiling

/-!
# Cyclic Transfer: Product Group to `ℤ / mℤ`

This file formalizes Section 5 of the paper:
- Base-`N` encoding `encode : (Fin r → ZMod N) → ℤ`.
- Signed-carry energy bound: `energy j (F.image encode) ≤ (2*j - 1)^(r - 1) * energy j F`.
- Mod-`m` reduction bound: `energy j (S.image (↑ : ℤ → ZMod m)) ≤ (1 + 2*j*p^r) * energy j S`.
- Construction of the cyclic basis `B_m ⊆ ZMod m` and its canonical integer representatives
  `C_m ⊆ [0, m - 1] ∩ ℤ` for every `m ≥ 2`, with exact cyclic coverage and energy bounds
  `E_j(C_m) ≤ V_j * m^(j/r)` (`1 ≤ j < r`) and `E_r(C_m) ≤ V_r * m * log m`.
-/

open scoped BigOperators
open Finset

namespace Erdos1192

/-- Base-`N` integer encoding of a vector `z : Fin r → ZMod N`. -/
def encode {N r : ℕ} (z : Fin r → ZMod N) : ℤ :=
  ∑ i : Fin r, ((z i).val : ℤ) * (N : ℤ) ^ i.val

lemma encode_nonneg {N r : ℕ} (z : Fin r → ZMod N) : 0 ≤ encode z := by
  unfold encode
  apply Finset.sum_nonneg
  intro i _
  positivity

lemma encode_lt {N r : ℕ} (hN : 0 < N) (z : Fin r → ZMod N) :
    encode z < (N : ℤ) ^ r := by
  haveI : NeZero N := ⟨hN.ne'⟩
  induction r with
  | zero =>
    simp [encode]
  | succ r ih =>
    unfold encode
    rw [Fin.sum_univ_castSucc]
    have hprev : encode (fun i : Fin r => z i.castSucc) < (N : ℤ) ^ r :=
      ih (fun i => z i.castSucc)
    unfold encode at hprev
    have hlast : ((z (Fin.last r)).val : ℤ) ≤ (N : ℤ) - 1 := by
      have := ZMod.val_lt (z (Fin.last r))
      omega
    have hNr_pos : (0 : ℤ) ≤ (N : ℤ) ^ r := by positivity
    have hmul : ((z (Fin.last r)).val : ℤ) * (N : ℤ) ^ r ≤ ((N : ℤ) - 1) * (N : ℤ) ^ r :=
      mul_le_mul_of_nonneg_right hlast hNr_pos
    simp only [Fin.coe_castSucc, Fin.val_last] at hprev ⊢
    calc (∑ i : Fin r, ((z i.castSucc).val : ℤ) * (N : ℤ) ^ i.val) +
          ((z (Fin.last r)).val : ℤ) * (N : ℤ) ^ r
        < (N : ℤ) ^ r + ((N : ℤ) - 1) * (N : ℤ) ^ r := by linarith
      _ = (N : ℤ) ^ (r + 1) := by rw [pow_succ]; ring

/-- Base-`N` decoding of a natural number `b < N ^ r`. -/
def decode {N r : ℕ} (b : ℕ) : Fin r → ZMod N :=
  fun i => (((b / N ^ i.val) % N : ℕ) : ZMod N)

lemma encode_decode {N r : ℕ} (hN : 0 < N) {b : ℕ} (hb : b < N ^ r) :
    encode (decode (N := N) (r := r) b) = (b : ℤ) := by
  haveI : NeZero N := ⟨hN.ne'⟩
  -- Prove the natural-number version by induction on r.
  suffices hnat : ∀ (r b : ℕ), b < N ^ r →
      ∑ i : Fin r, ((b / N ^ i.val) % N) * N ^ i.val = b by
    unfold encode decode
    have hval : ∀ i : Fin r, ((((b / N ^ i.val) % N : ℕ) : ZMod N)).val = (b / N ^ i.val) % N := by
      intro i
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hN)]
    simp_rw [hval]
    exact_mod_cast hnat r b hb
  intro r
  induction r with
  | zero =>
    intro b hb
    simp only [pow_zero] at hb
    simp [show b = 0 by omega]
  | succ r ih =>
    intro b hb
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    have hrem : b % N ^ r < N ^ r := Nat.mod_lt b (pow_pos hN r)
    have hdiv_lt : b / N ^ r < N := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hN r), ← pow_succ']
      exact hb
    have hmod_eq : ∀ i : Fin r, (b / N ^ i.val) % N = ((b % N ^ r) / N ^ i.val) % N := by
      intro i
      have hi : i.val + 1 ≤ r := i.isLt
      have hsplit : b = b % N ^ r + N ^ r * (b / N ^ r) := (Nat.mod_add_div b (N ^ r)).symm
      have hpow : N ^ r = N ^ i.val * (N * N ^ (r - i.val - 1)) := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      have hdiv_eq : b / N ^ i.val = (b % N ^ r) / N ^ i.val + N * (N ^ (r - i.val - 1) * (b / N ^ r)) := by
        calc b / N ^ i.val
            = (b % N ^ r + N ^ i.val * (N * (N ^ (r - i.val - 1) * (b / N ^ r)))) / N ^ i.val := by
              congr 1
              calc b = b % N ^ r + N ^ r * (b / N ^ r) := hsplit
                _ = b % N ^ r + N ^ i.val * (N * (N ^ (r - i.val - 1) * (b / N ^ r))) := by
                  rw [hpow]; ring
          _ = (b % N ^ r) / N ^ i.val + N * (N ^ (r - i.val - 1) * (b / N ^ r)) :=
              Nat.add_mul_div_left _ _ (pow_pos hN i.val)
      rw [hdiv_eq, Nat.add_mul_mod_self_left]
    simp_rw [hmod_eq]
    rw [ih (b % N ^ r) hrem, Nat.mod_eq_of_lt hdiv_lt, mul_comm (b / N ^ r), Nat.mod_add_div]

lemma encode_injective {N r : ℕ} (hN : 0 < N) :
    Function.Injective (encode (N := N) (r := r)) := by
  haveI : NeZero N := ⟨hN.ne'⟩
  -- Prove by induction on r.
  induction r with
  | zero =>
    intro z₁ z₂ _; funext i; exact Fin.elim0 i
  | succ r ih =>
    intro z₁ z₂ hEq
    -- Split off coordinate 0 using Fin.sum_univ_succ.
    unfold encode at hEq
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hEq
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', ← mul_assoc] at hEq
    -- Reduce modulo N to get z₁ 0 = z₂ 0.
    have h0_mod : ((z₁ 0).val : ℤ) % (N : ℤ) = ((z₂ 0).val : ℤ) % (N : ℤ) := by
      have h1 : (∑ i : Fin r, ((z₁ i.succ).val : ℤ) * (N : ℤ) * (N : ℤ) ^ i.val) =
          (N : ℤ) * (∑ i : Fin r, ((z₁ i.succ).val : ℤ) * (N : ℤ) ^ i.val) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      have h2 : (∑ i : Fin r, ((z₂ i.succ).val : ℤ) * (N : ℤ) * (N : ℤ) ^ i.val) =
          (N : ℤ) * (∑ i : Fin r, ((z₂ i.succ).val : ℤ) * (N : ℤ) ^ i.val) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [h1, h2] at hEq
      have := congr_arg (fun x : ℤ => x % (N : ℤ)) hEq
      simpa [Int.add_mul_emod_self_left] using this
    have h0_val : (z₁ 0).val = (z₂ 0).val := by
      have hlt1 : (z₁ 0).val < N := ZMod.val_lt (z₁ 0)
      have hlt2 : (z₂ 0).val < N := ZMod.val_lt (z₂ 0)
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt1),
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt2)] at h0_mod
      exact_mod_cast h0_mod
    have h0 : z₁ 0 = z₂ 0 := ZMod.val_injective N h0_val
    -- Cancel coordinate 0 and divide by N to apply IH.
    have htail : encode (fun i : Fin r => z₁ i.succ) = encode (fun i : Fin r => z₂ i.succ) := by
      unfold encode
      have hN_ne : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
      apply mul_left_cancel₀ hN_ne
      rw [Finset.mul_sum, Finset.mul_sum]
      have h1 : ∑ i : Fin r, (N : ℤ) * (((z₁ i.succ).val : ℤ) * (N : ℤ) ^ i.val) =
          ∑ i : Fin r, ((z₁ i.succ).val : ℤ) * (N : ℤ) * (N : ℤ) ^ i.val := by
        apply Finset.sum_congr rfl; intro i _; ring
      have h2 : ∑ i : Fin r, (N : ℤ) * (((z₂ i.succ).val : ℤ) * (N : ℤ) ^ i.val) =
          ∑ i : Fin r, ((z₂ i.succ).val : ℤ) * (N : ℤ) * (N : ℤ) ^ i.val := by
        apply Finset.sum_congr rfl; intro i _; ring
      rw [h1, h2]
      linarith [congr_arg (fun x : ℕ => (x : ℤ)) h0_val]
    have hsucc := ih htail
    funext i
    refine Fin.cases h0 (fun j => congr_fun hsucc j) i

/-- Helper: construct bounded signed carries for a base-`N` sum difference equal to 0. -/
private lemma exists_signed_carries {N r j : ℕ} (hN : 0 < N) (hj : 1 ≤ j)
    (Δ : Fin r → ℤ)
    (hΔ_sum : ∑ i : Fin r, Δ i * (N : ℤ) ^ i.val = 0)
    (hΔ_abs : ∀ i : Fin r, |Δ i| ≤ (j : ℤ) * ((N : ℤ) - 1)) :
    ∀ m : ℕ, m ≤ r →
      ∃ H : ℤ,
        (∑ i : Fin r, if i.val < m then Δ i * (N : ℤ) ^ i.val else 0) = (N : ℤ) ^ m * H ∧
        |H| ≤ (j : ℤ) - 1 := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨0, ?_, by simp; omega⟩
    simp
  | succ m ih =>
    intro hmr
    obtain ⟨Hprev, hprev_eq, hprev_abs⟩ := ih (by omega)
    have hsplit_sum :
        (∑ i : Fin r, if i.val < m + 1 then Δ i * (N : ℤ) ^ i.val else 0) =
        (N : ℤ) ^ m * (Hprev + Δ ⟨m, hmr⟩) := by
      have h1 : (∑ i : Fin r, if i.val < m + 1 then Δ i * (N : ℤ) ^ i.val else 0) =
          (∑ i : Fin r, if i.val < m then Δ i * (N : ℤ) ^ i.val else 0) +
            Δ ⟨m, hmr⟩ * (N : ℤ) ^ m := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, hmr⟩ : Fin r)),
            ← Finset.add_sum_erase (f := fun i : Fin r =>
              if i.val < m then Δ i * (N : ℤ) ^ i.val else 0) _ (Finset.mem_univ ⟨m, hmr⟩)]
        simp only [lt_add_iff_pos_right, zero_lt_one, ite_true, lt_self_iff_false, ite_false,
          zero_add]
        have heq_erase :
            ∑ x ∈ Finset.univ.erase (⟨m, hmr⟩ : Fin r),
              (if x.val < m + 1 then Δ x * (N : ℤ) ^ x.val else 0) =
            ∑ x ∈ Finset.univ.erase (⟨m, hmr⟩ : Fin r),
              (if x.val < m then Δ x * (N : ℤ) ^ x.val else 0) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hne : x.val ≠ m := fun h => (Finset.ne_of_mem_erase hx) (Fin.ext h)
          by_cases hlt : x.val < m
          · have hlt1 : x.val < m + 1 := by omega
            simp [hlt, hlt1]
          · have hlt1 : ¬ x.val < m + 1 := by omega
            simp [hlt, hlt1]
        rw [heq_erase]
        ring
      rw [h1, hprev_eq]
      ring
    have hdvd_next : (N : ℤ) ^ (m + 1) ∣
        (∑ i : Fin r, if i.val < m + 1 then Δ i * (N : ℤ) ^ i.val else 0) := by
      have htail : (∑ i : Fin r, if i.val < m + 1 then Δ i * (N : ℤ) ^ i.val else 0) +
          (∑ i : Fin r, if m + 1 ≤ i.val then Δ i * (N : ℤ) ^ i.val else 0) = 0 := by
        rw [← Finset.sum_add_distrib]
        have : ∀ i : Fin r,
            (if i.val < m + 1 then Δ i * (N : ℤ) ^ i.val else 0) +
            (if m + 1 ≤ i.val then Δ i * (N : ℤ) ^ i.val else 0) =
            Δ i * (N : ℤ) ^ i.val := by
          intro i
          by_cases h : i.val < m + 1
          · have h2 : ¬ m + 1 ≤ i.val := by omega
            simp [h, h2]
          · have h2 : m + 1 ≤ i.val := by omega
            simp [h, h2]
        simp_rw [this]
        exact hΔ_sum
      have heq_neg :
          (∑ i : Fin r, if i.val < m + 1 then Δ i * (N : ℤ) ^ i.val else 0) =
          -(∑ i : Fin r, if m + 1 ≤ i.val then Δ i * (N : ℤ) ^ i.val else 0) := by
        linarith
      rw [heq_neg]
      apply dvd_neg.mpr
      apply Finset.dvd_sum
      intro i _
      split_ifs with hi
      · exact dvd_mul_of_dvd_right (pow_dvd_pow (N : ℤ) hi) _
      · exact dvd_zero _
    rw [hsplit_sum, pow_succ] at hdvd_next
    have hNm_ne : (N : ℤ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast hN.ne')
    have hdvd_N : (N : ℤ) ∣ (Hprev + Δ ⟨m, hmr⟩) :=
      (mul_dvd_mul_iff_left hNm_ne).mp hdvd_next
    obtain ⟨Hnext, hHnext⟩ := hdvd_N
    refine ⟨Hnext, ?_, ?_⟩
    · rw [hsplit_sum, hHnext, pow_succ]; ring
    · have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
      have habs_mul : (N : ℤ) * |Hnext| ≤ (j : ℤ) * (N : ℤ) - 1 := by
        calc (N : ℤ) * |Hnext|
            = |(N : ℤ) * Hnext| := by rw [abs_mul, abs_of_pos hNpos]
          _ = |Hprev + Δ ⟨m, hmr⟩| := by rw [← hHnext]
          _ ≤ |Hprev| + |Δ ⟨m, hmr⟩| := abs_add_le _ _
          _ ≤ ((j : ℤ) - 1) + (j : ℤ) * ((N : ℤ) - 1) := add_le_add hprev_abs (hΔ_abs _)
          _ = (j : ℤ) * (N : ℤ) - 1 := by ring
      by_contra hgt
      push_neg at hgt
      have hge : (j : ℤ) ≤ |Hnext| := by omega
      have : (N : ℤ) * (j : ℤ) ≤ (N : ℤ) * |Hnext| :=
        mul_le_mul_of_nonneg_left hge hNpos.le
      linarith

/-- Signed-carry energy bound: `energy j (F.image encode) ≤ (2*j - 1)^(r - 1) * energy j F`. -/
lemma energy_encode_le {N r j : ℕ} (hN : 0 < N) (hr : 1 ≤ r) (hj : 1 ≤ j)
    (F : Finset (Fin r → ZMod N)) :
    energy j (F.image encode) ≤ (2 * j - 1) ^ (r - 1) * energy j F := by
  classical
  haveI : NeZero N := ⟨hN.ne'⟩
  rw [energy_eq_card_pairs]
  -- Pull back pairs of tuples in F.image encode to pairs of tuples in F using encode_injective.
  let targetPairs := (Fintype.piFinset (fun _ : Fin j => F) ×ˢ
      Fintype.piFinset (fun _ : Fin j => F)).filter
    (fun pair => (∑ b : Fin j, encode (pair.1 b)) = (∑ b : Fin j, encode (pair.2 b)))
  have hcard_eq :
      ((Fintype.piFinset (fun _ : Fin j => F.image encode) ×ˢ
        Fintype.piFinset (fun _ : Fin j => F.image encode)).filter
        (fun pair => (∑ b : Fin j, pair.1 b) = (∑ b : Fin j, pair.2 b))).card =
      targetPairs.card := by
    symm
    refine Finset.card_bij
      (fun pair _ => (fun b => encode (pair.1 b), fun b => encode (pair.2 b))) ?_ ?_ ?_
    · intro ⟨f, g⟩ hmem
      simp only [targetPairs, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hmem ⊢
      exact ⟨⟨fun b => Finset.mem_image_of_mem encode (hmem.1.1 b),
              fun b => Finset.mem_image_of_mem encode (hmem.1.2 b)⟩, hmem.2⟩
    · intro ⟨f₁, g₁⟩ _ ⟨f₂, g₂⟩ _ hEq
      simp only [Prod.mk.injEq] at hEq
      exact Prod.ext
        (funext fun b => encode_injective hN (congr_fun hEq.1 b))
        (funext fun b => encode_injective hN (congr_fun hEq.2 b))
    · intro ⟨f, g⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_image] at hmem
      choose f' hf' using hmem.1.1
      choose g' hg' using hmem.1.2
      refine ⟨(f', g'), ?_, Prod.ext (funext fun b => (hf' b).2) (funext fun b => (hg' b).2)⟩
      simp only [targetPairs, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
      refine ⟨⟨fun b => (hf' b).1, fun b => (hg' b).1⟩, ?_⟩
      simpa only [fun b => (hf' b).2, fun b => (hg' b).2] using hmem.2
  rw [hcard_eq]
  -- Define the set of allowed signed-carry shift vectors in (Fin r → ZMod N).
  let carryRange : Finset ℤ := Finset.Icc (-((j : ℤ) - 1)) ((j : ℤ) - 1)
  have hcarryRange_card : carryRange.card = 2 * j - 1 := by
    rw [Int.card_Icc]
    omega
  let shiftOfCarry : (Fin (r - 1) → ℤ) → (Fin r → ZMod N) := fun h i =>
    if hi : i.val = 0 then 0 else (-(h ⟨i.val - 1, by omega⟩) : ZMod N)
  let carryTuples : Finset (Fin (r - 1) → ℤ) := Fintype.piFinset (fun _ : Fin (r - 1) => carryRange)
  -- Every pair (f, g) ∈ targetPairs has (∑ b, f b) - (∑ b, g b) = shiftOfCarry h for some h ∈ carryTuples.
  have hcover : targetPairs ⊆
      carryTuples.biUnion (fun h =>
        (Fintype.piFinset (fun _ : Fin j => F) ×ˢ Fintype.piFinset (fun _ : Fin j => F)).filter
          (fun pair => (∑ b : Fin j, pair.1 b) - (∑ b : Fin j, pair.2 b) = shiftOfCarry h)) := by
    intro ⟨f, g⟩ hmem
    simp only [targetPairs, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hmem
    let Δ : Fin r → ℤ := fun i =>
      (∑ b : Fin j, ((f b i).val : ℤ)) - (∑ b : Fin j, ((g b i).val : ℤ))
    have hΔ_sum : ∑ i : Fin r, Δ i * (N : ℤ) ^ i.val = 0 := by
      have h1 : ∑ i : Fin r, Δ i * (N : ℤ) ^ i.val =
          (∑ b : Fin j, encode (f b)) - (∑ b : Fin j, encode (g b)) := by
        simp only [Δ, encode, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
        congr 1
        · exact Finset.sum_comm
        · exact Finset.sum_comm
      rw [h1, hmem.2, sub_self]
    have hΔ_abs : ∀ i : Fin r, |Δ i| ≤ (j : ℤ) * ((N : ℤ) - 1) := by
      intro i
      have hf_lo : (0 : ℤ) ≤ ∑ b : Fin j, ((f b i).val : ℤ) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have hf_hi : ∑ b : Fin j, ((f b i).val : ℤ) ≤ (j : ℤ) * ((N : ℤ) - 1) := by
        calc ∑ b : Fin j, ((f b i).val : ℤ)
            ≤ ∑ _b : Fin j, ((N : ℤ) - 1) := by
              apply Finset.sum_le_sum; intro b _
              have := ZMod.val_lt (f b i); omega
          _ = (j : ℤ) * ((N : ℤ) - 1) := by simp
      have hg_lo : (0 : ℤ) ≤ ∑ b : Fin j, ((g b i).val : ℤ) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have hg_hi : ∑ b : Fin j, ((g b i).val : ℤ) ≤ (j : ℤ) * ((N : ℤ) - 1) := by
        calc ∑ b : Fin j, ((g b i).val : ℤ)
            ≤ ∑ _b : Fin j, ((N : ℤ) - 1) := by
              apply Finset.sum_le_sum; intro b _
              have := ZMod.val_lt (g b i); omega
          _ = (j : ℤ) * ((N : ℤ) - 1) := by simp
      rw [abs_le]
      simp only [Δ]
      constructor <;> linarith
    -- Construct signed carries H : ∀ m ≤ r, ℤ via exists_signed_carries.
    have hcarries := exists_signed_carries hN hj Δ hΔ_sum hΔ_abs
    choose H hH_eq hH_abs using hcarries
    -- Define the carry tuple h : Fin (r - 1) → ℤ by h m = H (m.val + 1).
    let hvec : Fin (r - 1) → ℤ := fun m => H (m.val + 1) (by omega)
    refine Finset.mem_biUnion.mpr ⟨hvec, ?_, ?_⟩
    · simp only [carryTuples, Fintype.mem_piFinset, carryRange, Finset.mem_Icc, hvec]
      intro m
      exact abs_le.mp (hH_abs (m.val + 1) (by omega))
    · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
      refine ⟨hmem.1, ?_⟩
      funext i
      -- Show (∑ b, f b i) - (∑ b, g b i) = shiftOfCarry hvec i in ZMod N.
      have hcoord_diff : (∑ b : Fin j, f b) i - (∑ b : Fin j, g b) i = (Δ i : ZMod N) := by
        simp only [Finset.sum_apply, Δ, Int.cast_sub, Int.cast_sum, Int.cast_natCast,
          ZMod.natCast_zmod_val]
      change (∑ b : Fin j, f b) i - (∑ b : Fin j, g b) i = shiftOfCarry hvec i
      rw [hcoord_diff]
      -- From hH_eq (i.val + 1) and hH_eq i.val, Δ i = N * H (i + 1) - H i.
      have hrel : Δ i = (N : ℤ) * H (i.val + 1) (by omega) - H i.val (by omega) := by
        have h1 := hH_eq (i.val + 1) (by omega)
        have h0 := hH_eq i.val (by omega)
        have hdiff_sum :
            (∑ x : Fin r, if x.val < i.val + 1 then Δ x * (N : ℤ) ^ x.val else 0) -
            (∑ x : Fin r, if x.val < i.val then Δ x * (N : ℤ) ^ x.val else 0) =
            Δ i * (N : ℤ) ^ i.val := by
          rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hzero : ∑ x ∈ Finset.univ.erase i,
              ((if x.val < i.val + 1 then Δ x * (N : ℤ) ^ x.val else 0) -
               (if x.val < i.val then Δ x * (N : ℤ) ^ x.val else 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro x hx
            have hne : x.val ≠ i.val := fun h => (Finset.ne_of_mem_erase hx) (Fin.ext h)
            by_cases hlt : x.val < i.val
            · have hlt1 : x.val < i.val + 1 := by omega
              simp [hlt, hlt1]
            · have hlt1 : ¬ x.val < i.val + 1 := by omega
              simp [hlt, hlt1]
          rw [hzero, add_zero]
          simp
        rw [h1, h0] at hdiff_sum
        have hpow : ∀ a b : ℤ, (N : ℤ) ^ (i.val + 1) * a - (N : ℤ) ^ i.val * b =
            ((N : ℤ) * a - b) * (N : ℤ) ^ i.val := fun a b => by rw [pow_succ]; ring
        rw [hpow] at hdiff_sum
        exact mul_right_cancel₀ (pow_ne_zero i.val (by exact_mod_cast hN.ne')) hdiff_sum.symm
      rw [hrel, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_sub]
      simp only [shiftOfCarry]
      split_ifs with hi0
      · have hH0 : H i.val (by omega) = 0 := by
          have h0 := hH_eq 0 (Nat.zero_le r)
          simp only [not_lt_zero', ite_false, Finset.sum_const_zero, pow_zero, one_mul] at h0
          have hH_arg : ∀ (m₁ m₂ : ℕ) (h₁ : m₁ ≤ r) (h₂ : m₂ ≤ r), m₁ = m₂ → H m₁ h₁ = H m₂ h₂ := by
            rintro m _ h₁ h₂ rfl; rfl
          rw [hH_arg i.val 0 (by omega) (Nat.zero_le r) hi0]
          exact h0.symm
        rw [hH0, Int.cast_zero, neg_zero]
      · simp only [hvec, Int.cast_neg]
        have hH_arg : ∀ (m₁ m₂ : ℕ) (h₁ : m₁ ≤ r) (h₂ : m₂ ≤ r), m₁ = m₂ → H m₁ h₁ = H m₂ h₂ := by
          rintro m _ h₁ h₂ rfl; rfl
        rw [hH_arg i.val (i.val - 1 + 1) (by omega) (by omega) (by omega)]
  -- Apply union bound + card_pairs_shift_le.
  calc targetPairs.card
      ≤ (carryTuples.biUnion (fun h =>
          (Fintype.piFinset (fun _ : Fin j => F) ×ˢ Fintype.piFinset (fun _ : Fin j => F)).filter
            (fun pair => (∑ b : Fin j, pair.1 b) - (∑ b : Fin j, pair.2 b) = shiftOfCarry h))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ h ∈ carryTuples,
          ((Fintype.piFinset (fun _ : Fin j => F) ×ˢ Fintype.piFinset (fun _ : Fin j => F)).filter
            (fun pair => (∑ b : Fin j, pair.1 b) - (∑ b : Fin j, pair.2 b) = shiftOfCarry h)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _h ∈ carryTuples, energy j F :=
        Finset.sum_le_sum (fun h _ => card_pairs_shift_le j F (shiftOfCarry h))
    _ = carryTuples.card * energy j F := by rw [Finset.sum_const, smul_eq_mul]
    _ = (2 * j - 1) ^ (r - 1) * energy j F := by
        simp only [carryTuples, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin,
          hcarryRange_card]

/-- Reduction modulo `m` energy bound: if `S ⊆ [0, N^r - 1] ∩ ℤ` and `N^r < p^r * m`, then
`energy j (S.image (↑ : ℤ → ZMod m)) ≤ (1 + 2 * j * p^r) * energy j S`. -/
lemma energy_mod_le {N r p m j : ℕ} (hm : 1 ≤ m) (hNr : N ^ r < p ^ r * m)
    (S : Finset ℤ) (hS : ∀ x ∈ S, 0 ≤ x ∧ x < (N : ℤ) ^ r) :
    energy j (S.image (fun x : ℤ => (x : ZMod m))) ≤ (1 + 2 * j * p ^ r) * energy j S := by
  classical
  let B : Finset (ZMod m) := S.image (fun x : ℤ => (x : ZMod m))
  -- Choose a section `lift : ZMod m → ℤ` picking one representative in S for each y ∈ B.
  have hlift_ex : ∀ y : ZMod m, y ∈ B → ∃ x ∈ S, (x : ZMod m) = y := by
    intro y hy
    exact Finset.mem_image.mp hy
  let lift : ZMod m → ℤ := fun y =>
    if hy : y ∈ B then (hlift_ex y hy).choose else 0
  have hlift_mem : ∀ y ∈ B, lift y ∈ S := fun y hy => by
    simp only [lift, hy, dite_true]; exact (hlift_ex y hy).choose_spec.1
  have hlift_cast : ∀ y ∈ B, (lift y : ZMod m) = y := fun y hy => by
    simp only [lift, hy, dite_true]; exact (hlift_ex y hy).choose_spec.2
  -- Map pairs in B^j × B^j to pairs in S^j × S^j via lift.
  rw [energy_eq_card_pairs]
  let bpairs := (Fintype.piFinset (fun _ : Fin j => B) ×ˢ Fintype.piFinset (fun _ : Fin j => B)).filter
    (fun pair => (∑ b : Fin j, pair.1 b) = (∑ b : Fin j, pair.2 b))
  let qRange : Finset ℤ := Finset.Icc (-((j * p ^ r : ℕ) : ℤ)) ((j * p ^ r : ℕ) : ℤ)
  have hqRange_card : qRange.card = 1 + 2 * j * p ^ r := by
    rw [Int.card_Icc]
    have h1 : (((j * p ^ r : ℕ) : ℤ) + 1 - -((j * p ^ r : ℕ) : ℤ)) = ((1 + 2 * j * p ^ r : ℕ) : ℤ) := by
      push_cast; ring
    rw [h1, Int.toNat_natCast]
  let spairs := qRange.biUnion (fun q =>
    (Fintype.piFinset (fun _ : Fin j => S) ×ˢ Fintype.piFinset (fun _ : Fin j => S)).filter
      (fun pair => (∑ b : Fin j, pair.1 b) - (∑ b : Fin j, pair.2 b) = q * (m : ℤ)))
  let liftPair : ((Fin j → ZMod m) × (Fin j → ZMod m)) → ((Fin j → ℤ) × (Fin j → ℤ)) :=
    fun ⟨f, g⟩ => (fun b => lift (f b), fun b => lift (g b))
  have hcard_le : bpairs.card ≤ spairs.card := by
    refine Finset.card_le_card_of_injOn liftPair ?_ ?_
    · intro ⟨f, g⟩ hmem
      simp only [bpairs, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hmem
      -- The integer sum difference is divisible by m.
      have hdvd : (m : ℤ) ∣ ((∑ b : Fin j, lift (f b)) - (∑ b : Fin j, lift (g b))) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [Int.cast_sub, Int.cast_sum]
        have hf_c : ∀ b : Fin j, (lift (f b) : ZMod m) = f b := fun b => hlift_cast _ (hmem.1.1 b)
        have hg_c : ∀ b : Fin j, (lift (g b) : ZMod m) = g b := fun b => hlift_cast _ (hmem.1.2 b)
        simp_rw [hf_c, hg_c]
        exact sub_eq_zero.mpr hmem.2
      obtain ⟨q, hq⟩ := hdvd
      have hq_mul : (∑ b : Fin j, lift (f b)) - (∑ b : Fin j, lift (g b)) = q * (m : ℤ) := by
        linarith
      -- Bound |q| ≤ j * p^r.
      have hq_mem : q ∈ qRange := by
        simp only [qRange, Finset.mem_Icc]
        rw [← abs_le]
        have hf_lo : (0 : ℤ) ≤ ∑ b : Fin j, lift (f b) :=
          Finset.sum_nonneg (fun b _ => (hS _ (hlift_mem _ (hmem.1.1 b))).1)
        have hf_hi : ∑ b : Fin j, lift (f b) ≤ (j : ℤ) * (N : ℤ) ^ r := by
          calc ∑ b : Fin j, lift (f b)
              ≤ ∑ _b : Fin j, (N : ℤ) ^ r := Finset.sum_le_sum
                (fun b _ => (hS _ (hlift_mem _ (hmem.1.1 b))).2.le)
            _ = (j : ℤ) * (N : ℤ) ^ r := by simp
        have hg_lo : (0 : ℤ) ≤ ∑ b : Fin j, lift (g b) :=
          Finset.sum_nonneg (fun b _ => (hS _ (hlift_mem _ (hmem.1.2 b))).1)
        have hg_hi : ∑ b : Fin j, lift (g b) ≤ (j : ℤ) * (N : ℤ) ^ r := by
          calc ∑ b : Fin j, lift (g b)
              ≤ ∑ _b : Fin j, (N : ℤ) ^ r := Finset.sum_le_sum
                (fun b _ => (hS _ (hlift_mem _ (hmem.1.2 b))).2.le)
            _ = (j : ℤ) * (N : ℤ) ^ r := by simp
        have hdiff_abs : |q * (m : ℤ)| ≤ (j : ℤ) * (N : ℤ) ^ r := by
          rw [← hq_mul, abs_le]
          constructor <;> linarith
        have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (show 0 < m by omega)
        have hNr_z : (N : ℤ) ^ r ≤ (p : ℤ) ^ r * (m : ℤ) := by exact_mod_cast hNr.le
        have hmul : |q| * (m : ℤ) ≤ ((j * p ^ r : ℕ) : ℤ) * (m : ℤ) := by
          calc |q| * (m : ℤ)
              = |q * (m : ℤ)| := by rw [abs_mul, abs_of_pos hm_pos]
            _ ≤ (j : ℤ) * (N : ℤ) ^ r := hdiff_abs
            _ ≤ (j : ℤ) * ((p : ℤ) ^ r * (m : ℤ)) :=
                mul_le_mul_of_nonneg_left hNr_z (by positivity)
            _ = ((j * p ^ r : ℕ) : ℤ) * (m : ℤ) := by push_cast; ring
        exact le_of_mul_le_mul_right hmul hm_pos
      simp only [spairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
        Fintype.mem_piFinset, liftPair]
      exact ⟨q, hq_mem, ⟨fun b => hlift_mem _ (hmem.1.1 b), fun b => hlift_mem _ (hmem.1.2 b)⟩,
        hq_mul⟩
    · intro ⟨f₁, g₁⟩ h₁ ⟨f₂, g₂⟩ h₂ hEq
      simp only [Finset.mem_coe, bpairs, Finset.mem_filter, Finset.mem_product,
        Fintype.mem_piFinset] at h₁ h₂
      rcases h₁ with ⟨⟨hf₁, hg₁⟩, _⟩
      rcases h₂ with ⟨⟨hf₂, hg₂⟩, _⟩
      simp only [liftPair, Prod.mk.injEq] at hEq
      apply Prod.ext
      · funext b
        dsimp only
        rw [← hlift_cast (f₁ b) (hf₁ b), ← hlift_cast (f₂ b) (hf₂ b), congr_fun hEq.1 b]
      · funext b
        dsimp only
        rw [← hlift_cast (g₁ b) (hg₁ b), ← hlift_cast (g₂ b) (hg₂ b), congr_fun hEq.2 b]
  calc bpairs.card
      ≤ spairs.card := hcard_le
    _ ≤ ∑ q ∈ qRange,
          ((Fintype.piFinset (fun _ : Fin j => S) ×ˢ Fintype.piFinset (fun _ : Fin j => S)).filter
            (fun pair => (∑ b : Fin j, pair.1 b) - (∑ b : Fin j, pair.2 b) = q * (m : ℤ))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ qRange, energy j S :=
        Finset.sum_le_sum (fun q _ => card_pairs_shift_le j S (q * (m : ℤ)))
    _ = qRange.card * energy j S := by rw [Finset.sum_const, smul_eq_mul]
    _ = (1 + 2 * j * p ^ r) * energy j S := by rw [hqRange_card]

/-! ### Depth selection and the cyclic basis `B_m` -/

private lemma exists_depthOfMod (p r m : ℕ) (hp : 2 ≤ p) (hr : 1 ≤ r) :
    ∃ k : ℕ, 1 ≤ k ∧ m ≤ (p ^ k) ^ r := by
  refine ⟨max 1 m, le_max_left _ _, ?_⟩
  have hle_two : ∀ n : ℕ, n ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      rw [pow_succ]; omega
  have h1 : m ≤ p ^ max 1 m := by
    calc m ≤ max 1 m := le_max_right 1 m
      _ ≤ 2 ^ max 1 m := hle_two _
      _ ≤ p ^ max 1 m := Nat.pow_le_pow_left hp _
  calc m ≤ p ^ max 1 m := h1
    _ = (p ^ max 1 m) ^ 1 := (pow_one _).symm
    _ ≤ (p ^ max 1 m) ^ r := Nat.pow_le_pow_right (pow_pos (by omega) _) hr

/-- Least depth `k ≥ 1` such that `m ≤ (p ^ k) ^ r`. -/
noncomputable def depthOfMod (p r m : ℕ) (hp : 2 ≤ p) (hr : 1 ≤ r) : ℕ :=
  Nat.find (exists_depthOfMod p r m hp hr)

lemma depthOfMod_ge_one (p r m : ℕ) (hp : 2 ≤ p) (hr : 1 ≤ r) :
    1 ≤ depthOfMod p r m hp hr :=
  (Nat.find_spec (exists_depthOfMod p r m hp hr)).1

lemma mod_le_pow_depthOfMod (p r m : ℕ) (hp : 2 ≤ p) (hr : 1 ≤ r) :
    m ≤ (p ^ depthOfMod p r m hp hr) ^ r :=
  (Nat.find_spec (exists_depthOfMod p r m hp hr)).2

lemma pow_depthOfMod_lt (p r m : ℕ) (hp : 2 ≤ p) (hr : 1 ≤ r) (hm : 2 ≤ m) :
    (p ^ depthOfMod p r m hp hr) ^ r < p ^ r * m := by
  set k := depthOfMod p r m hp hr
  have hk1 : 1 ≤ k := depthOfMod_ge_one p r m hp hr
  by_cases hkeq : k = 1
  · rw [hkeq, pow_one]
    have hpr_pos : 0 < p ^ r := pow_pos (by omega) r
    nlinarith
  · have hmin := Nat.find_min (exists_depthOfMod p r m hp hr) (show k - 1 < k by omega)
    push_neg at hmin
    have hlt : (p ^ (k - 1)) ^ r < m := hmin (by omega)
    have hpow : (p ^ k) ^ r = p ^ r * (p ^ (k - 1)) ^ r := by
      rw [← mul_pow, mul_comm p, ← pow_succ, Nat.sub_add_cancel hk1]
    rw [hpow]
    exact Nat.mul_lt_mul_of_pos_left hlt (pow_pos (by omega) r)

lemma depthOfMod_le_log (p r m : ℕ) (hp : 2 ≤ p) (hr : 1 ≤ r) (hm : 2 ≤ m) :
    (depthOfMod p r m hp hr : ℝ) ≤ 1 + Real.log (m : ℝ) / ((r : ℝ) * Real.log (p : ℝ)) := by
  set k := depthOfMod p r m hp hr
  have hk1 : 1 ≤ k := depthOfMod_ge_one p r m hp hr
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  by_cases hkeq : k = 1
  · rw [hkeq]
    push_cast
    have : 0 ≤ Real.log (m : ℝ) / ((r : ℝ) * Real.log (p : ℝ)) := by positivity
    linarith
  · have hmin := Nat.find_min (exists_depthOfMod p r m hp hr) (show k - 1 < k by omega)
    push_neg at hmin
    have hlt : (p ^ (k - 1)) ^ r < m := hmin (by omega)
    have hlt_r : ((p : ℝ) ^ (k - 1)) ^ r < (m : ℝ) := by exact_mod_cast hlt
    have hpow_pos : 0 < ((p : ℝ) ^ (k - 1)) ^ r := by positivity
    have hlog := Real.log_lt_log hpow_pos hlt_r
    rw [Real.log_pow, Real.log_pow] at hlog
    have hmul : ((k - 1 : ℕ) : ℝ) * ((r : ℝ) * Real.log (p : ℝ)) < Real.log (m : ℝ) := by
      linarith
    have hdiv : ((k - 1 : ℕ) : ℝ) < Real.log (m : ℝ) / ((r : ℝ) * Real.log (p : ℝ)) :=
      (lt_div_iff₀ (mul_pos hr_pos hlogp_pos)).mpr hmul
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    linarith

/-- The cyclic basis `B_m ⊆ ZMod m` built from a digit table `ω`. -/
def cyclicBasis (p k r m : ℕ) (hp : 0 < p) (hr : 0 < r) (ω : DigitTable p k r) :
    Finset (ZMod m) :=
  Finset.univ.biUnion fun ic : Fin r × Fin r =>
    ((digitGraphRot hp hr ω ic.1).image
      (fun z => encode z - (ic.2.val : ℤ) * ((p ^ k : ℕ) : ℤ) ^ (ic.1.val + 1))).image
      (fun x : ℤ => (x : ZMod m))

/-- Exact cyclic coverage: every `b < m` is congruent mod `m` to a sum of `r` elements of
`cyclicBasis p k r m` (and in fact their canonical representatives in `[0, m - 1]` sum to
`b + q * m` with `0 ≤ q < r`). -/
theorem cyclicBasis_coverage {p k r m : ℕ} (hp : 0 < p) (hr : 0 < r) (hm : 1 ≤ m)
    (hNm : m ≤ (p ^ k) ^ r) (ω : DigitTable p k r) (b : ℕ) (hb : b < m) :
    ∃ c : Fin r → ℕ,
      (∀ i : Fin r, c i < m) ∧
      (∀ i : Fin r, ((c i : ℤ) : ZMod m) ∈ cyclicBasis p k r m hp hr ω) ∧
      ∃ q : ℕ, q < r ∧ (∑ i : Fin r, c i) = b + q * m := by
  haveI : NeZero m := ⟨by omega⟩
  have hNpos : 0 < p ^ k := pow_pos hp k
  haveI : NeZero (p ^ k) := ⟨hNpos.ne'⟩
  -- Write b = encode z for z = decode b.
  let z : ProdGroup p k r := decode (N := p ^ k) (r := r) b
  have hzb : encode z = (b : ℤ) := encode_decode hNpos (lt_of_lt_of_le hb hNm)
  -- Use exact_tiling to get t : Fin r → Fin (p ^ k) whose rotated points sum to z.
  obtain ⟨t, ht⟩ := (exact_tiling hp hr ω).2 z
  let pt : Fin r → ProdGroup p k r := fun i => rotEquiv hr i (pointOfParam hp ω (t i))
  have hpt_mem : ∀ i : Fin r, pt i ∈ digitGraphRot hp hr ω i := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ (t i)))
  -- In each coordinate a : Fin r, the ordinary sum ∑ i, (pt i a).val = (z a).val + carry a * N.
  have hcarry_ex : ∀ a : Fin r, ∃ carry : ℕ, carry < r ∧
      (∑ i : Fin r, (pt i a).val) = (z a).val + carry * (p ^ k) := by
    intro a
    have ha_zmod : ((∑ i : Fin r, (pt i a).val : ℕ) : ZMod (p ^ k)) = ((z a).val : ZMod (p ^ k)) := by
      push_cast
      simp_rw [ZMod.natCast_zmod_val]
      simpa [Finset.sum_apply, pt] using congr_fun ht a
    have hmod : (∑ i : Fin r, (pt i a).val) % (p ^ k) = (z a).val := by
      have h1 := congr_arg ZMod.val ha_zmod
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt (z a))] at h1
      exact h1
    refine ⟨(∑ i : Fin r, (pt i a).val) / (p ^ k), ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hNpos]
      calc ∑ i : Fin r, (pt i a).val
          ≤ ∑ _i : Fin r, (p ^ k - 1) := by
            apply Finset.sum_le_sum; intro i _
            have := ZMod.val_lt (pt i a); omega
        _ = r * (p ^ k - 1) := by simp
        _ < r * (p ^ k) := by
            have : p ^ k - 1 < p ^ k := by omega
            exact Nat.mul_lt_mul_of_pos_left this hr
    · rw [← hmod, mul_comm, Nat.mod_add_div]
  choose carry hcarry_lt hcarry_eq using hcarry_ex
  -- Integer equality: ∑ i, (encode (pt i) - carry i * N^(i+1)) = b.
  let x : Fin r → ℤ := fun i => encode (pt i) - (carry i : ℤ) * ((p ^ k : ℕ) : ℤ) ^ (i.val + 1)
  have hx_sum : ∑ i : Fin r, x i = (b : ℤ) := by
    rw [← hzb]
    simp only [x, Finset.sum_sub_distrib, encode]
    rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul]
    have hca : (∑ i : Fin r, ((pt i a).val : ℤ)) =
        ((z a).val : ℤ) + (carry a : ℤ) * ((p ^ k : ℕ) : ℤ) := by
      exact_mod_cast hcarry_eq a
    rw [hca, pow_succ]
    ring
  -- Reduce each x i modulo m to get c i ∈ [0, m - 1].
  let c : Fin r → ℕ := fun i => ((x i : ZMod m)).val
  refine ⟨c, fun i => ZMod.val_lt _, ?_, ?_⟩
  · intro i
    have hcast : ((c i : ℤ) : ZMod m) = (x i : ZMod m) := by
      simp only [c, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hcast]
    refine Finset.mem_biUnion.mpr ⟨(i, ⟨carry i, hcarry_lt i⟩), Finset.mem_univ _, ?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (hpt_mem i))
  · -- Sum of c i equals b + q * m for some q < r.
    have hsum_zmod : ((∑ i : Fin r, c i : ℕ) : ZMod m) = (b : ZMod m) := by
      push_cast
      have h1 : ∀ i : Fin r, ((c i : ℕ) : ZMod m) = (x i : ZMod m) := fun i => by
        simp only [c, ZMod.natCast_zmod_val]
      simp_rw [h1]
      rw [← Int.cast_sum, hx_sum, Int.cast_natCast]
    have hmod : (∑ i : Fin r, c i) % m = b := by
      have h1 := congr_arg ZMod.val hsum_zmod
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hb] at h1
      exact h1
    refine ⟨(∑ i : Fin r, c i) / m, ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega)]
      calc ∑ i : Fin r, c i
          ≤ ∑ _i : Fin r, (m - 1) := by
            apply Finset.sum_le_sum; intro i _
            have hlt : c i < m := ZMod.val_lt ((x i : ZMod m))
            omega
        _ = r * (m - 1) := by simp
        _ < r * m := Nat.mul_lt_mul_of_pos_left (by omega) hr
    · rw [← hmod, mul_comm, Nat.mod_add_div]

/-- Constant `W_j` from (5) in the paper. -/
noncomputable def WConst (p r j : ℕ) : ℝ :=
  2 * (r : ℝ) * (r : ℝ) ^ (4 * j) * ((2 * j - 1 : ℕ) : ℝ) ^ (r - 1) *
    ((1 + 2 * j * p ^ r : ℕ) : ℝ)

/-- Constant `V_j` from the cyclic basis theorem in the paper. -/
noncomputable def VConst (p r j : ℕ) : ℝ :=
  if j < r then
    WConst p r j * (j.factorial : ℝ) * (p : ℝ) ^ j *
      (1 + (p : ℝ) ^ (r - 1) / ((p : ℝ) ^ (r - j) - 1))
  else
    WConst p r r * (r.factorial : ℝ) * (p : ℝ) ^ r *
      ((1 + (p : ℝ) ^ (r - 1)) / Real.log 2 + (p : ℝ) ^ (r - 1) / ((r : ℝ) * Real.log (p : ℝ)))

lemma VConst_pos {p r j : ℕ} (hp : Nat.Prime p) (_hpr : r < p) (hr : 2 ≤ r)
    (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    0 < VConst p r j := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hW_pos : ∀ t : ℕ, 1 ≤ t → 0 < WConst p r t := by
    intro t ht
    unfold WConst
    have h2t : (0 : ℝ) < ((2 * t - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * t - 1 by omega)
    have h12 : (0 : ℝ) < ((1 + 2 * t * p ^ r : ℕ) : ℝ) := by positivity
    positivity
  unfold VConst
  split_ifs with hlt
  · have hden : 0 < (p : ℝ) ^ (r - j) - 1 := by
      have : (1 : ℝ) < (p : ℝ) ^ (r - j) := one_lt_pow₀ hp1 (by omega)
      linarith
    have hW := hW_pos j hj1
    have hfac : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hbr : 0 < 1 + (p : ℝ) ^ (r - 1) / ((p : ℝ) ^ (r - j) - 1) := by positivity
    positivity
  · have hW := hW_pos r (by omega)
    have hfac : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have hbr : 0 < (1 + (p : ℝ) ^ (r - 1)) / Real.log 2 +
        (p : ℝ) ^ (r - 1) / ((r : ℝ) * Real.log (p : ℝ)) := by positivity
    positivity

/-- Energy bound (5) for `cyclicBasis` from a good digit table `ω`. -/
theorem energy_cyclicBasis_le_W_mul_H {p k r m j : ℕ} (hp : Nat.Prime p) (hr : 2 ≤ r)
    (hm : 2 ≤ m) (hNr : (p ^ k) ^ r < p ^ r * m) (hj1 : 1 ≤ j)
    (ω : DigitTable p k r)
    (hω : (energy j (digitGraph hp.pos ω) : ℝ) ≤ 2 * (r : ℝ) * HBound p k r j) :
    (energy j (cyclicBasis p k r m hp.pos (by omega) ω) : ℝ) ≤
      WConst p r j * HBound p k r j := by
  have hm_pos : 0 < m := by omega
  haveI : NeZero m := ⟨hm_pos.ne'⟩
  have hr_pos : 0 < r := by omega
  -- Apply the L^(2j) union inequality on ZMod m to the r^2 pieces of cyclicBasis.
  let piece : Fin r × Fin r → Finset (ZMod m) := fun ic =>
    ((digitGraphRot hp.pos hr_pos ω ic.1).image
      (fun z => encode z - (ic.2.val : ℤ) * ((p ^ k : ℕ) : ℤ) ^ (ic.1.val + 1))).image
      (fun x : ℤ => (x : ZMod m))
  have hunion : (energy j (cyclicBasis p k r m hp.pos hr_pos ω) : ℝ) ^ ((1 : ℝ) / (2 * j)) ≤
      ∑ ic : Fin r × Fin r, (energy j (piece ic) : ℝ) ^ ((1 : ℝ) / (2 * j)) :=
    energy_biUnion_rpow_le_zmod hj1 Finset.univ piece
  -- Bound the energy of each piece.
  let M_piece : ℝ :=
    ((1 + 2 * j * p ^ r : ℕ) : ℝ) * ((2 * j - 1 : ℕ) : ℝ) ^ (r - 1) *
      (2 * (r : ℝ) * HBound p k r j)
  have hpiece_le : ∀ ic : Fin r × Fin r, (energy j (piece ic) : ℝ) ≤ M_piece := by
    intro ⟨i, c⟩
    -- Shift by + c * N^(i+1) in ZMod m does not change energy!
    let shiftZ : ℤ := (c.val : ℤ) * ((p ^ k : ℕ) : ℤ) ^ (i.val + 1)
    let S : Finset ℤ := (digitGraphRot hp.pos hr_pos ω i).image encode
    have hpiece_shift : piece (i, c) =
        (S.image (fun x : ℤ => (x : ZMod m))).image (fun y => y + (-(shiftZ : ZMod m))) := by
      ext y
      simp only [piece, S, shiftZ, Finset.mem_image]
      constructor
      · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨(encode z : ZMod m), ⟨encode z, ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
        push_cast; ring
      · rintro ⟨w, ⟨x, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
        refine ⟨encode z - (c.val : ℤ) * ((p ^ k : ℕ) : ℤ) ^ (i.val + 1), ⟨z, hz, rfl⟩, ?_⟩
        push_cast; ring
    have he1 : energy j (piece (i, c)) = energy j (S.image (fun x : ℤ => (x : ZMod m))) := by
      rw [hpiece_shift]
      exact energy_translate j _ _
    have hS_range : ∀ x ∈ S, 0 ≤ x ∧ x < ((p ^ k : ℕ) : ℤ) ^ r := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
      exact ⟨encode_nonneg z, encode_lt (pow_pos hp.pos k) z⟩
    have he2 : energy j (S.image (fun x : ℤ => (x : ZMod m))) ≤
        (1 + 2 * j * p ^ r) * energy j S :=
      energy_mod_le (by omega) hNr S hS_range
    have he3 : energy j S ≤ (2 * j - 1) ^ (r - 1) * energy j (digitGraphRot hp.pos hr_pos ω i) :=
      energy_encode_le (pow_pos hp.pos k) (by omega) hj1 _
    have he4 : energy j (digitGraphRot hp.pos hr_pos ω i) = energy j (digitGraph hp.pos ω) :=
      energy_digitGraphRot hp.pos hr_pos ω i j
    have hcomb_nat : energy j (piece (i, c)) ≤
        (1 + 2 * j * p ^ r) * ((2 * j - 1) ^ (r - 1) * energy j (digitGraph hp.pos ω)) := by
      rw [he1]
      exact he2.trans (Nat.mul_le_mul_left _ (he3.trans (by rw [he4])))
    have hcomb_r : (energy j (piece (i, c)) : ℝ) ≤
        ((1 + 2 * j * p ^ r : ℕ) : ℝ) * ((2 * j - 1 : ℕ) : ℝ) ^ (r - 1) *
          (energy j (digitGraph hp.pos ω) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hcomb_nat
      push_cast at this ⊢
      linarith
    have hcoeff_nn : 0 ≤ ((1 + 2 * j * p ^ r : ℕ) : ℝ) * ((2 * j - 1 : ℕ) : ℝ) ^ (r - 1) := by
      positivity
    exact hcomb_r.trans (mul_le_mul_of_nonneg_left hω hcoeff_nn)
  -- Raise both sides of hunion to the (2j)-th power.
  have hM_nn : 0 ≤ M_piece := by
    have h0 : (0 : ℝ) ≤ (energy j (piece (⟨0, hr_pos⟩, ⟨0, hr_pos⟩)) : ℝ) := by positivity
    exact h0.trans (hpiece_le _)
  have h2j_pos : (0 : ℝ) < 2 * (j : ℝ) := by exact_mod_cast (show 0 < 2 * j by omega)
  have hsum_le : (energy j (cyclicBasis p k r m hp.pos hr_pos ω) : ℝ) ^ ((1 : ℝ) / (2 * j)) ≤
      ((r : ℝ) ^ 2) * M_piece ^ ((1 : ℝ) / (2 * j)) := by
    calc (energy j (cyclicBasis p k r m hp.pos hr_pos ω) : ℝ) ^ ((1 : ℝ) / (2 * j))
        ≤ ∑ ic : Fin r × Fin r, (energy j (piece ic) : ℝ) ^ ((1 : ℝ) / (2 * j)) := hunion
      _ ≤ ∑ _ic : Fin r × Fin r, M_piece ^ ((1 : ℝ) / (2 * j)) :=
          Finset.sum_le_sum (fun ic _ => Real.rpow_le_rpow (by positivity) (hpiece_le ic)
            (by positivity))
      _ = ((r : ℝ) ^ 2) * M_piece ^ ((1 : ℝ) / (2 * j)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hpow_le := Real.rpow_le_rpow (by positivity) hsum_le h2j_pos.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2j_pos.ne', Real.rpow_one] at hpow_le
  rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hM_nn, one_div_mul_cancel h2j_pos.ne', Real.rpow_one] at hpow_le
  have hr2_pow : ((r : ℝ) ^ 2) ^ (2 * (j : ℝ)) = (r : ℝ) ^ (4 * j) := by
    rw [show (2 * (j : ℝ)) = ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, ← pow_mul]
    congr 1; ring
  rw [hr2_pow] at hpow_le
  calc (energy j (cyclicBasis p k r m hp.pos hr_pos ω) : ℝ)
      ≤ (r : ℝ) ^ (4 * j) * M_piece := hpow_le
    _ = WConst p r j * HBound p k r j := by
        unfold WConst M_piece; ring

/-- Master cyclic basis existence theorem for every modulus `m ≥ 2`.
Returns a finite set `C ⊆ [0, m - 1] ∩ ℤ` with exact cyclic coverage (carry `0 ≤ q < r`)
and sharp energy bounds for all `1 ≤ j ≤ r`. -/
theorem exists_cyclic_basis_reps {p r m : ℕ} (hp : Nat.Prime p) (hpr : r < p)
    (hr : 2 ≤ r) (hm : 2 ≤ m) :
    ∃ C : Finset ℕ,
      (∀ c ∈ C, c < m) ∧
      (∀ b : ℕ, b < m → ∃ c : Fin r → ℕ, (∀ i, c i ∈ C) ∧
        ∃ q : ℕ, q < r ∧ (∑ i : Fin r, c i) = b + q * m) ∧
      (∀ j : ℕ, 1 ≤ j → j < r →
        (energy j (C.image (fun c : ℕ => (c : ℤ))) : ℝ) ≤
          VConst p r j * (m : ℝ) ^ ((j : ℝ) / (r : ℝ))) ∧
      ((energy r (C.image (fun c : ℕ => (c : ℤ))) : ℝ) ≤
        VConst p r r * (m : ℝ) * Real.log (m : ℝ)) := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hr1 : 1 ≤ r := by omega
  let k := depthOfMod p r m hp2 hr1
  have hk1 : 1 ≤ k := depthOfMod_ge_one p r m hp2 hr1
  have hNm : m ≤ (p ^ k) ^ r := mod_le_pow_depthOfMod p r m hp2 hr1
  have hNr : (p ^ k) ^ r < p ^ r * m := pow_depthOfMod_lt p r m hp2 hr1 hm
  obtain ⟨ω, hω⟩ := exists_good_digit_table hp hpr hr hk1
  let B : Finset (ZMod m) := cyclicBasis p k r m hp.pos (by omega) ω
  let C : Finset ℕ := B.image ZMod.val
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨y, _, rfl⟩
    exact ZMod.val_lt y
  · intro b hb
    obtain ⟨c, hc_lt, hc_mem, q, hq_lt, hq_eq⟩ :=
      cyclicBasis_coverage hp.pos (by omega) (by omega) hNm ω b hb
    refine ⟨c, ?_, q, hq_lt, hq_eq⟩
    intro i
    refine Finset.mem_image.mpr ⟨((c i : ℤ) : ZMod m), hc_mem i, ?_⟩
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (hc_lt i)]
  · -- Energy bound for 1 ≤ j < r.
    intro j hj1 hjr
    -- First, energy j (C.image Int.ofNat) ≤ energy j B.
    have hle_B : energy j (C.image (fun c : ℕ => (c : ℤ))) ≤ energy j B := by
      rw [energy_eq_card_pairs, energy_eq_card_pairs]
      let f : ((Fin j → ℤ) × (Fin j → ℤ)) → ((Fin j → ZMod m) × (Fin j → ZMod m)) :=
        fun ⟨u, v⟩ => (fun b => (u b : ZMod m), fun b => (v b : ZMod m))
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro ⟨u, v⟩ hmem
        simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hmem ⊢
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro b
          rcases Finset.mem_image.mp (hmem.1.1 b) with ⟨c, hc, heq⟩
          rw [← heq]
          rcases Finset.mem_image.mp hc with ⟨y, hy, rfl⟩
          simpa [ZMod.natCast_zmod_val] using hy
        · intro b
          rcases Finset.mem_image.mp (hmem.1.2 b) with ⟨c, hc, heq⟩
          rw [← heq]
          rcases Finset.mem_image.mp hc with ⟨y, hy, rfl⟩
          simpa [ZMod.natCast_zmod_val] using hy
        · dsimp only [f]
          rw [← Int.cast_sum, ← Int.cast_sum, hmem.2]
      · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Fintype.mem_piFinset] at h₁ h₂
        simp only [f, Prod.mk.injEq] at hEq
        have hinj_on : ∀ x₁ ∈ C.image (fun c : ℕ => (c : ℤ)),
            ∀ x₂ ∈ C.image (fun c : ℕ => (c : ℤ)), (x₁ : ZMod m) = (x₂ : ZMod m) → x₁ = x₂ := by
          intro x₁ hx₁ x₂ hx₂ hx
          rcases Finset.mem_image.mp hx₁ with ⟨c₁, hc₁, rfl⟩
          rcases Finset.mem_image.mp hx₂ with ⟨c₂, hc₂, rfl⟩
          rcases Finset.mem_image.mp hc₁ with ⟨y₁, _, rfl⟩
          rcases Finset.mem_image.mp hc₂ with ⟨y₂, _, rfl⟩
          simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hx
          rw [hx]
        exact Prod.ext
          (funext fun b => hinj_on _ (h₁.1.1 b) _ (h₂.1.1 b) (congr_fun hEq.1 b))
          (funext fun b => hinj_on _ (h₁.1.2 b) _ (h₂.1.2 b) (congr_fun hEq.2 b))
    have hB := energy_cyclicBasis_le_W_mul_H hp hr hm hNr hj1 ω (hω j hj1 hjr.le)
    -- Bound (p^k)^j ≤ p^j * m^(j/r) from (p^k)^r < p^r * m.
    have hN_pow : (((p ^ k : ℕ) : ℝ) ^ j) ≤ (p : ℝ) ^ j * (m : ℝ) ^ ((j : ℝ) / (r : ℝ)) := by
      have h1 : ((p ^ k : ℕ) : ℝ) ^ r ≤ ((p : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (r : ℝ))) ^ r := by
        have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
        rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul (by positivity),
            one_div_mul_cancel hr_ne, Real.rpow_one]
        exact_mod_cast hNr.le
      have hN_le : ((p ^ k : ℕ) : ℝ) ≤ (p : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
        le_of_pow_le_pow_left₀ (by omega) (by positivity) h1
      calc ((p ^ k : ℕ) : ℝ) ^ j
          ≤ ((p : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (r : ℝ))) ^ j := pow_le_pow_left₀ (by positivity) hN_le j
        _ = (p : ℝ) ^ j * ((m : ℝ) ^ ((1 : ℝ) / (r : ℝ))) ^ j := mul_pow _ _ j
        _ = (p : ℝ) ^ j * (m : ℝ) ^ ((j : ℝ) / (r : ℝ)) := by
            rw [← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
    have hle_B_r : (energy j (C.image (fun c : ℕ => (c : ℤ))) : ℝ) ≤ (energy j B : ℝ) := by
      exact_mod_cast hle_B
    refine hle_B_r.trans (hB.trans ?_)
    unfold HBound VConst
    simp only [hjr, ite_true]
    have hW_nn : 0 ≤ WConst p r j := by
      unfold WConst; positivity
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hden_pos : 0 < (p : ℝ) ^ (r - j) - 1 := by
      have : (1 : ℝ) < (p : ℝ) ^ (r - j) := one_lt_pow₀ hp1 (by omega)
      linarith
    have hfac_nn : 0 ≤ WConst p r j * (j.factorial : ℝ) *
        (1 + (p : ℝ) ^ (r - 1) / ((p : ℝ) ^ (r - j) - 1)) := by positivity
    calc WConst p r j *
          ((j.factorial : ℝ) * (1 + (p : ℝ) ^ (r - 1) / ((p : ℝ) ^ (r - j) - 1)) *
            ((p ^ k : ℕ) : ℝ) ^ j)
        = (WConst p r j * (j.factorial : ℝ) * (1 + (p : ℝ) ^ (r - 1) / ((p : ℝ) ^ (r - j) - 1))) *
            ((p ^ k : ℕ) : ℝ) ^ j := by ring
      _ ≤ (WConst p r j * (j.factorial : ℝ) * (1 + (p : ℝ) ^ (r - 1) / ((p : ℝ) ^ (r - j) - 1))) *
            ((p : ℝ) ^ j * (m : ℝ) ^ ((j : ℝ) / (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hN_pow hfac_nn
      _ = _ := by ring
  · -- Energy bound for j = r.
    have hle_B : energy r (C.image (fun c : ℕ => (c : ℤ))) ≤ energy r B := by
      rw [energy_eq_card_pairs, energy_eq_card_pairs]
      let f : ((Fin r → ℤ) × (Fin r → ℤ)) → ((Fin r → ZMod m) × (Fin r → ZMod m)) :=
        fun ⟨u, v⟩ => (fun b => (u b : ZMod m), fun b => (v b : ZMod m))
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro ⟨u, v⟩ hmem
        simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hmem ⊢
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro b
          rcases Finset.mem_image.mp (hmem.1.1 b) with ⟨c, hc, heq⟩
          rw [← heq]
          rcases Finset.mem_image.mp hc with ⟨y, hy, rfl⟩
          simpa [ZMod.natCast_zmod_val] using hy
        · intro b
          rcases Finset.mem_image.mp (hmem.1.2 b) with ⟨c, hc, heq⟩
          rw [← heq]
          rcases Finset.mem_image.mp hc with ⟨y, hy, rfl⟩
          simpa [ZMod.natCast_zmod_val] using hy
        · dsimp only [f]
          rw [← Int.cast_sum, ← Int.cast_sum, hmem.2]
      · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Fintype.mem_piFinset] at h₁ h₂
        simp only [f, Prod.mk.injEq] at hEq
        have hinj_on : ∀ x₁ ∈ C.image (fun c : ℕ => (c : ℤ)),
            ∀ x₂ ∈ C.image (fun c : ℕ => (c : ℤ)), (x₁ : ZMod m) = (x₂ : ZMod m) → x₁ = x₂ := by
          intro x₁ hx₁ x₂ hx₂ hx
          rcases Finset.mem_image.mp hx₁ with ⟨c₁, hc₁, rfl⟩
          rcases Finset.mem_image.mp hx₂ with ⟨c₂, hc₂, rfl⟩
          rcases Finset.mem_image.mp hc₁ with ⟨y₁, _, rfl⟩
          rcases Finset.mem_image.mp hc₂ with ⟨y₂, _, rfl⟩
          simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hx
          rw [hx]
        exact Prod.ext
          (funext fun b => hinj_on _ (h₁.1.1 b) _ (h₂.1.1 b) (congr_fun hEq.1 b))
          (funext fun b => hinj_on _ (h₁.1.2 b) _ (h₂.1.2 b) (congr_fun hEq.2 b))
    have hB := energy_cyclicBasis_le_W_mul_H hp hr hm hNr (by omega) ω (hω r (by omega) le_rfl)
    have hle_B_r : (energy r (C.image (fun c : ℕ => (c : ℤ))) : ℝ) ≤ (energy r B : ℝ) := by
      exact_mod_cast hle_B
    refine hle_B_r.trans (hB.trans ?_)
    unfold HBound VConst
    simp only [lt_irrefl, ite_false]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le : Real.log 2 ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hm)
    have hk_log : (k : ℝ) ≤ 1 + Real.log (m : ℝ) / ((r : ℝ) * Real.log (p : ℝ)) :=
      depthOfMod_le_log p r m hp2 hr1 hm
    have h1pk : 1 + (p : ℝ) ^ (r - 1) * (k : ℝ) ≤
        ((1 + (p : ℝ) ^ (r - 1)) / Real.log 2 + (p : ℝ) ^ (r - 1) / ((r : ℝ) * Real.log (p : ℝ))) *
          Real.log (m : ℝ) := by
      have h1 : 1 + (p : ℝ) ^ (r - 1) * (k : ℝ) ≤
          (1 + (p : ℝ) ^ (r - 1)) +
            (p : ℝ) ^ (r - 1) * (Real.log (m : ℝ) / ((r : ℝ) * Real.log (p : ℝ))) := by
        have hpr_nn : 0 ≤ (p : ℝ) ^ (r - 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hk_log hpr_nn]
      have h2 : 1 + (p : ℝ) ^ (r - 1) ≤ (1 + (p : ℝ) ^ (r - 1)) / Real.log 2 * Real.log (m : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
        exact mul_le_mul_of_nonneg_left hlog2_le (by positivity)
      have h3 : (p : ℝ) ^ (r - 1) * (Real.log (m : ℝ) / ((r : ℝ) * Real.log (p : ℝ))) =
          (p : ℝ) ^ (r - 1) / ((r : ℝ) * Real.log (p : ℝ)) * Real.log (m : ℝ) := by ring
      linarith
    have hNr_r : ((p ^ k : ℕ) : ℝ) ^ r ≤ (p : ℝ) ^ r * (m : ℝ) := by exact_mod_cast hNr.le
    have hW_nn : 0 ≤ WConst p r r := by unfold WConst; positivity
    have hfac_nn : 0 ≤ WConst p r r * (r.factorial : ℝ) := by positivity
    calc WConst p r r * ((r.factorial : ℝ) * (1 + (p : ℝ) ^ (r - 1) * (k : ℝ)) * ((p ^ k : ℕ) : ℝ) ^ r)
        = (WConst p r r * (r.factorial : ℝ)) *
            ((1 + (p : ℝ) ^ (r - 1) * (k : ℝ)) * ((p ^ k : ℕ) : ℝ) ^ r) := by ring
      _ ≤ (WConst p r r * (r.factorial : ℝ)) *
            ((((1 + (p : ℝ) ^ (r - 1)) / Real.log 2 +
              (p : ℝ) ^ (r - 1) / ((r : ℝ) * Real.log (p : ℝ))) * Real.log (m : ℝ)) *
              ((p : ℝ) ^ r * (m : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hfac_nn
          exact mul_le_mul h1pk hNr_r (by positivity) (by positivity)
      _ = _ := by ring

/-! ### Standalone cyclic basis theorem (Theorem 2 in the paper) -/

/-- The `i`-th color `B^{(i)} ⊆ ZMod m` of the cyclic basis `cyclicBasis`. -/
def cyclicBasisColor (p k r m : ℕ) (hp : 0 < p) (hr : 0 < r) (ω : DigitTable p k r) (i : Fin r) :
    Finset (ZMod m) :=
  Finset.univ.biUnion fun c : Fin r =>
    ((digitGraphRot hp hr ω i).image
      (fun z => encode z - (c.val : ℤ) * ((p ^ k : ℕ) : ℤ) ^ (i.val + 1))).image
      (fun x : ℤ => (x : ZMod m))

lemma cyclicBasis_eq_biUnion_colors (p k r m : ℕ) (hp : 0 < p) (hr : 0 < r)
    (ω : DigitTable p k r) :
    cyclicBasis p k r m hp hr ω = Finset.univ.biUnion (cyclicBasisColor p k r m hp hr ω) := by
  ext y
  simp only [cyclicBasis, cyclicBasisColor, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Prod.exists]

/-- Mixed `r`-color coverage in `ZMod m`: `B^{(0)} + ⋯ + B^{(r-1)} = ZMod m`. -/
lemma cyclicBasisColor_coverage {p k r m : ℕ} (hp : 0 < p) (hr : 0 < r) (hm : 1 ≤ m)
    (hNm : m ≤ (p ^ k) ^ r) (ω : DigitTable p k r) (t : ZMod m) :
    ∃ b : Fin r → ZMod m,
      (∀ i : Fin r, b i ∈ cyclicBasisColor p k r m hp hr ω i) ∧
      (∑ i : Fin r, b i) = t := by
  haveI : NeZero m := ⟨by omega⟩
  have hNpos : 0 < p ^ k := pow_pos hp k
  haveI : NeZero (p ^ k) := ⟨hNpos.ne'⟩
  let bnat : ℕ := t.val
  have hbnat : bnat < m := ZMod.val_lt t
  let z : ProdGroup p k r := decode (N := p ^ k) (r := r) bnat
  have hzb : encode z = (bnat : ℤ) := encode_decode hNpos (lt_of_lt_of_le hbnat hNm)
  obtain ⟨u, hu⟩ := (exact_tiling hp hr ω).2 z
  let pt : Fin r → ProdGroup p k r := fun i => rotEquiv hr i (pointOfParam hp ω (u i))
  have hpt_mem : ∀ i : Fin r, pt i ∈ digitGraphRot hp hr ω i := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ (u i)))
  have hcarry_ex : ∀ a : Fin r, ∃ carry : ℕ, carry < r ∧
      (∑ i : Fin r, (pt i a).val) = (z a).val + carry * (p ^ k) := by
    intro a
    have ha_zmod : ((∑ i : Fin r, (pt i a).val : ℕ) : ZMod (p ^ k)) = ((z a).val : ZMod (p ^ k)) := by
      push_cast
      simp_rw [ZMod.natCast_zmod_val]
      simpa [Finset.sum_apply, pt] using congr_fun hu a
    have hmod : (∑ i : Fin r, (pt i a).val) % (p ^ k) = (z a).val := by
      have h1 := congr_arg ZMod.val ha_zmod
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt (z a))] at h1
      exact h1
    refine ⟨(∑ i : Fin r, (pt i a).val) / (p ^ k), ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hNpos]
      calc ∑ i : Fin r, (pt i a).val
          ≤ ∑ _i : Fin r, (p ^ k - 1) := by
            apply Finset.sum_le_sum; intro i _
            have := ZMod.val_lt (pt i a); omega
        _ = r * (p ^ k - 1) := by simp
        _ < r * (p ^ k) := by
            have : p ^ k - 1 < p ^ k := by omega
            exact Nat.mul_lt_mul_of_pos_left this hr
    · rw [← hmod, mul_comm, Nat.mod_add_div]
  choose carry hcarry_lt hcarry_eq using hcarry_ex
  let x : Fin r → ℤ := fun i => encode (pt i) - (carry i : ℤ) * ((p ^ k : ℕ) : ℤ) ^ (i.val + 1)
  have hx_sum : ∑ i : Fin r, x i = (bnat : ℤ) := by
    rw [← hzb]
    simp only [x, Finset.sum_sub_distrib, encode]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul]
    have hca : (∑ i : Fin r, ((pt i a).val : ℤ)) =
        ((z a).val : ℤ) + (carry a : ℤ) * ((p ^ k : ℕ) : ℤ) := by
      exact_mod_cast hcarry_eq a
    rw [hca, pow_succ]; ring
  refine ⟨fun i => (x i : ZMod m), ?_, ?_⟩
  · intro i
    refine Finset.mem_biUnion.mpr ⟨⟨carry i, hcarry_lt i⟩, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (hpt_mem i))
  · rw [← Int.cast_sum, hx_sum, Int.cast_natCast]
    exact ZMod.natCast_zmod_val t

/-- **Theorem 2 (Cyclic basis with logarithmic $r$-fold energy).**
For every $r \ge 2$ there is $C'_r > 0$ such that for every $m \ge 2$ there is a set
$B = \bigcup_{i < r} B^{(i)} \subseteq \mathbb{Z}/m\mathbb{Z}$ with
$B^{(0)} + \dots + B^{(r-1)} = \mathbb{Z}/m\mathbb{Z}$, $|B| \le C'_r m^{1/r}$,
$E_j^{\mathbb{Z}/m\mathbb{Z}}(B) \le C'_r m^{j/r}$ for $1 \le j < r$, and
$E_r^{\mathbb{Z}/m\mathbb{Z}}(B) \le C'_r m \log m$. -/
theorem cyclic_theorem {r : ℕ} (hr : 2 ≤ r) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ m : ℕ, 2 ≤ m →
        ∃ (B_col : Fin r → Finset (ZMod m)) (B : Finset (ZMod m)),
          B = Finset.univ.biUnion B_col ∧
          (∀ t : ZMod m, ∃ b : Fin r → ZMod m, (∀ i, b i ∈ B_col i) ∧ (∑ i, b i) = t) ∧
          (B.card : ℝ) ≤ C' * (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ∧
          (∀ j : ℕ, 1 ≤ j → j < r → (energy j B : ℝ) ≤ C' * (m : ℝ) ^ ((j : ℝ) / (r : ℝ))) ∧
          (energy r B : ℝ) ≤ C' * (m : ℝ) * Real.log (m : ℝ) := by
  obtain ⟨p, hpr_le, hp⟩ := Nat.exists_infinite_primes (r + 1)
  have hpr : r < p := by omega
  have hp2 : 2 ≤ p := hp.two_le
  have hr1 : 1 ≤ r := by omega
  let C' : ℝ := ∑ j ∈ Finset.Icc 1 r, VConst p r j
  have hV_le : ∀ j, 1 ≤ j → j ≤ r → VConst p r j ≤ C' := fun j hj1 hjr =>
    Finset.single_le_sum (fun i hi => (VConst_pos hp hpr hr (Finset.mem_Icc.mp hi).1
      (Finset.mem_Icc.mp hi).2).le) (Finset.mem_Icc.mpr ⟨hj1, hjr⟩)
  have hC'_pos : 0 < C' :=
    lt_of_lt_of_le (VConst_pos hp hpr hr le_rfl hr1) (hV_le 1 le_rfl hr1)
  refine ⟨C', hC'_pos, ?_⟩
  intro m hm
  haveI : NeZero m := ⟨by omega⟩
  set k := depthOfMod p r m hp2 hr1
  have hk1 : 1 ≤ k := depthOfMod_ge_one p r m hp2 hr1
  have hNm : m ≤ (p ^ k) ^ r := mod_le_pow_depthOfMod p r m hp2 hr1
  have hNr : (p ^ k) ^ r < p ^ r * m := pow_depthOfMod_lt p r m hp2 hr1 hm
  obtain ⟨ω, hω⟩ := exists_good_digit_table hp hpr hr hk1
  let B_col : Fin r → Finset (ZMod m) := cyclicBasisColor p k r m hp.pos (by omega) ω
  let B : Finset (ZMod m) := cyclicBasis p k r m hp.pos (by omega) ω
  have hB_ej : ∀ j : ℕ, 1 ≤ j → j < r →
      (energy j B : ℝ) ≤ VConst p r j * (m : ℝ) ^ ((j : ℝ) / (r : ℝ)) := by
    intro j hj1 hjr
    have hB := energy_cyclicBasis_le_W_mul_H hp hr hm hNr hj1 ω (hω j hj1 hjr.le)
    have hN_pow : (((p ^ k : ℕ) : ℝ) ^ j) ≤ (p : ℝ) ^ j * (m : ℝ) ^ ((j : ℝ) / (r : ℝ)) := by
      have h1 : ((p ^ k : ℕ) : ℝ) ^ r ≤ ((p : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (r : ℝ))) ^ r := by
        have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
        rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul (by positivity),
            one_div_mul_cancel hr_ne, Real.rpow_one]
        exact_mod_cast hNr.le
      have hN_le : ((p ^ k : ℕ) : ℝ) ≤ (p : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
        le_of_pow_le_pow_left₀ (by omega) (by positivity) h1
      calc ((p ^ k : ℕ) : ℝ) ^ j
          ≤ ((p : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (r : ℝ))) ^ j := pow_le_pow_left₀ (by positivity) hN_le j
        _ = (p : ℝ) ^ j * ((m : ℝ) ^ ((1 : ℝ) / (r : ℝ))) ^ j := mul_pow _ _ j
        _ = (p : ℝ) ^ j * (m : ℝ) ^ ((j : ℝ) / (r : ℝ)) := by
            rw [← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
    refine hB.trans ?_
    unfold HBound VConst
    simp only [hjr, ite_true]
    have hW_nn : 0 ≤ WConst p r j := by unfold WConst; positivity
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hden_pos : 0 < (p : ℝ) ^ (r - j) - 1 := by
      have : (1 : ℝ) < (p : ℝ) ^ (r - j) := one_lt_pow₀ hp1 (by omega)
      linarith
    have hfac_nn : 0 ≤ WConst p r j * (j.factorial : ℝ) *
        (1 + (p : ℝ) ^ (r - 1) / ((p : ℝ) ^ (r - j) - 1)) := by positivity
    calc WConst p r j *
          ((j.factorial : ℝ) * (1 + (p : ℝ) ^ (r - 1) / ((p : ℝ) ^ (r - j) - 1)) *
            ((p ^ k : ℕ) : ℝ) ^ j)
        = (WConst p r j * (j.factorial : ℝ) * (1 + (p : ℝ) ^ (r - 1) / ((p : ℝ) ^ (r - j) - 1))) *
            ((p ^ k : ℕ) : ℝ) ^ j := by ring
      _ ≤ (WConst p r j * (j.factorial : ℝ) * (1 + (p : ℝ) ^ (r - 1) / ((p : ℝ) ^ (r - j) - 1))) *
            ((p : ℝ) ^ j * (m : ℝ) ^ ((j : ℝ) / (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hN_pow hfac_nn
      _ = _ := by ring
  refine ⟨B_col, B, cyclicBasis_eq_biUnion_colors p k r m hp.pos (by omega) ω,
    cyclicBasisColor_coverage hp.pos (by omega) (by omega) hNm ω, ?_, ?_, ?_⟩
  · rw [← energy_one B]
    simpa only [Nat.cast_one] using (hB_ej 1 le_rfl (by omega)).trans
      (mul_le_mul_of_nonneg_right (hV_le 1 le_rfl hr1) (by positivity))
  · intro j hj1 hjr
    exact (hB_ej j hj1 hjr).trans (mul_le_mul_of_nonneg_right (hV_le j hj1 hjr.le) (by positivity))
  · have hB := energy_cyclicBasis_le_W_mul_H hp hr hm hNr (by omega) ω (hω r (by omega) le_rfl)
    have hBr : (energy r B : ℝ) ≤ VConst p r r * (m : ℝ) * Real.log (m : ℝ) := by
      refine hB.trans ?_
      unfold HBound VConst
      simp only [lt_irrefl, ite_false]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_le : Real.log 2 ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hm)
      have hk_log : (k : ℝ) ≤ 1 + Real.log (m : ℝ) / ((r : ℝ) * Real.log (p : ℝ)) :=
        depthOfMod_le_log p r m hp2 hr1 hm
      have h1pk : 1 + (p : ℝ) ^ (r - 1) * (k : ℝ) ≤
          ((1 + (p : ℝ) ^ (r - 1)) / Real.log 2 + (p : ℝ) ^ (r - 1) / ((r : ℝ) * Real.log (p : ℝ))) *
            Real.log (m : ℝ) := by
        have h1 : 1 + (p : ℝ) ^ (r - 1) * (k : ℝ) ≤
            (1 + (p : ℝ) ^ (r - 1)) +
              (p : ℝ) ^ (r - 1) * (Real.log (m : ℝ) / ((r : ℝ) * Real.log (p : ℝ))) := by
          have hpr_nn : 0 ≤ (p : ℝ) ^ (r - 1) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hk_log hpr_nn]
        have h2 : 1 + (p : ℝ) ^ (r - 1) ≤ (1 + (p : ℝ) ^ (r - 1)) / Real.log 2 * Real.log (m : ℝ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
          exact mul_le_mul_of_nonneg_left hlog2_le (by positivity)
        have h3 : (p : ℝ) ^ (r - 1) * (Real.log (m : ℝ) / ((r : ℝ) * Real.log (p : ℝ))) =
            (p : ℝ) ^ (r - 1) / ((r : ℝ) * Real.log (p : ℝ)) * Real.log (m : ℝ) := by ring
        linarith
      have hNr_r : ((p ^ k : ℕ) : ℝ) ^ r ≤ (p : ℝ) ^ r * (m : ℝ) := by exact_mod_cast hNr.le
      have hW_nn : 0 ≤ WConst p r r := by unfold WConst; positivity
      have hfac_nn : 0 ≤ WConst p r r * (r.factorial : ℝ) := by positivity
      calc WConst p r r * ((r.factorial : ℝ) * (1 + (p : ℝ) ^ (r - 1) * (k : ℝ)) * ((p ^ k : ℕ) : ℝ) ^ r)
          = (WConst p r r * (r.factorial : ℝ)) *
              ((1 + (p : ℝ) ^ (r - 1) * (k : ℝ)) * ((p ^ k : ℕ) : ℝ) ^ r) := by ring
        _ ≤ (WConst p r r * (r.factorial : ℝ)) *
              ((((1 + (p : ℝ) ^ (r - 1)) / Real.log 2 +
                (p : ℝ) ^ (r - 1) / ((r : ℝ) * Real.log (p : ℝ))) * Real.log (m : ℝ)) *
                ((p : ℝ) ^ r * (m : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ hfac_nn
            exact mul_le_mul h1pk hNr_r (by positivity) (by positivity)
        _ = _ := by ring
    have hVr := hV_le r hr1 le_rfl
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    calc (energy r B : ℝ)
        ≤ VConst p r r * (m : ℝ) * Real.log (m : ℝ) := hBr
      _ = VConst p r r * ((m : ℝ) * Real.log (m : ℝ)) := by ring
      _ ≤ C' * ((m : ℝ) * Real.log (m : ℝ)) := mul_le_mul_of_nonneg_right hVr (by positivity)
      _ = C' * (m : ℝ) * Real.log (m : ℝ) := by ring

end Erdos1192
