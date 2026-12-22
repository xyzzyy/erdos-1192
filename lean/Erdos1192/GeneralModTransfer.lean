import Erdos1192.MainTheorem

open scoped BigOperators
open Finset

namespace Erdos1192

theorem energy_mod_le_general {M m j : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m)
    (S : Finset ℤ) (hS : ∀ x ∈ S, 0 ≤ x ∧ x < (M : ℤ)) :
    energy j (S.image (fun x : ℤ => (x : ZMod m))) ≤ (2 * (j * (M - 1) / m) + 1) * energy j S := by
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
  let qRange : Finset ℤ := Finset.Icc (-((j * (M - 1) / m : ℕ) : ℤ)) ((j * (M - 1) / m : ℕ) : ℤ)
  have hqRange_card : qRange.card = 2 * (j * (M - 1) / m) + 1 := by
    rw [Int.card_Icc]
    have h1 : (((j * (M - 1) / m : ℕ) : ℤ) + 1 - -((j * (M - 1) / m : ℕ) : ℤ)) = ((2 * (j * (M - 1) / m) + 1 : ℕ) : ℤ) := by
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
      have hq_mem : q ∈ qRange := by
        simp only [qRange, Finset.mem_Icc]
        rw [← abs_le]
        have hf_lo : (0 : ℤ) ≤ ∑ b : Fin j, lift (f b) :=
          Finset.sum_nonneg (fun b _ => (hS _ (hlift_mem _ (hmem.1.1 b))).1)
        have hf_hi : ∑ b : Fin j, lift (f b) ≤ (j : ℤ) * ((M - 1 : ℕ) : ℤ) := by
          calc ∑ b : Fin j, lift (f b)
              ≤ ∑ _b : Fin j, ((M - 1 : ℕ) : ℤ) := Finset.sum_le_sum
                (fun b _ => by have := (hS _ (hlift_mem _ (hmem.1.1 b))).2; omega)
            _ = (j : ℤ) * ((M - 1 : ℕ) : ℤ) := by simp
        have hg_lo : (0 : ℤ) ≤ ∑ b : Fin j, lift (g b) :=
          Finset.sum_nonneg (fun b _ => (hS _ (hlift_mem _ (hmem.1.2 b))).1)
        have hg_hi : ∑ b : Fin j, lift (g b) ≤ (j : ℤ) * ((M - 1 : ℕ) : ℤ) := by
          calc ∑ b : Fin j, lift (g b)
              ≤ ∑ _b : Fin j, ((M - 1 : ℕ) : ℤ) := Finset.sum_le_sum
                (fun b _ => by have := (hS _ (hlift_mem _ (hmem.1.2 b))).2; omega)
            _ = (j : ℤ) * ((M - 1 : ℕ) : ℤ) := by simp
        have hdiff_abs : |q * (m : ℤ)| ≤ (j : ℤ) * ((M - 1 : ℕ) : ℤ) := by
          rw [← hq_mul, abs_le]
          constructor <;> linarith
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg m)] at hdiff_abs
        rw [← Int.natCast_natAbs]
        apply Int.ofNat_le.mpr
        apply (Nat.le_div_iff_mul_le hm).mpr
        rw [← Int.ofNat_le, Nat.cast_mul, Int.natCast_natAbs, Nat.cast_mul]
        exact hdiff_abs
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
    _ = (2 * (j * (M - 1) / m) + 1) * energy j S := by rw [hqRange_card]


theorem cyclic_transfer_from_tiling {r m N : ℕ} (hr : 2 ≤ r) (hm : 2 ≤ m)
    (hN : 1 ≤ N) (hmN : m ≤ N ^ r)
    (A : Fin r → Finset (Fin r → ZMod N))
    (hcard : ∀ i : Fin r, (A i).card = N)
    (hcov : ∀ y : Fin r → ZMod N,
      ∃ f : Fin r → (Fin r → ZMod N), (∀ i, f i ∈ A i) ∧ (∑ i : Fin r, f i) = y) :
    ∃ (B_col : Fin r → Finset (ZMod m)) (B : Finset (ZMod m)) (C_m : Finset ℕ),
      B = Finset.univ.biUnion B_col ∧
      (∀ t : ZMod m, ∃ b : Fin r → ZMod m, (∀ i, b i ∈ B_col i) ∧ (∑ i : Fin r, b i) = t) ∧
      B.card ≤ r ^ 2 * N ∧
      C_m ⊆ Finset.range m ∧
      C_m.card = B.card ∧
      (∀ t : ZMod m, ∃ c : Fin r → ℕ, (∀ i, c i ∈ C_m) ∧ ((∑ i : Fin r, c i : ℕ) : ZMod m) = t) ∧
      (∀ j : ℕ, 1 ≤ j →
        (energy j B : ℝ) ≤
          ((r ^ 2 : ℕ) : ℝ) ^ (2 * j) *
          ((2 * (j * (N ^ r - 1) / m) + 1 : ℕ) : ℝ) *
          (((2 * j - 1) ^ (r - 1) : ℕ) : ℝ) *
          ((Finset.univ.sup (fun i : Fin r => energy j (A i)) : ℕ) : ℝ)) ∧
      (∀ j : ℕ, 1 ≤ j →
        energy j (C_m.image (fun c : ℕ => (c : ℤ))) ≤ energy j B) := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero N := ⟨by omega⟩
  let piece : Fin r × Fin r → Finset (ZMod m) := fun ic =>
    ((A ic.1).image encode).image
      (fun z => ((z - (ic.2.val : ℤ) * (N : ℤ) ^ (ic.1.val + 1) : ℤ) : ZMod m))
  let col := fun i : Fin r => univ.biUnion (fun c => piece (i,c))
  let B := univ.biUnion piece
  let C := B.image ZMod.val
  have heq : B = univ.biUnion col := by
    ext y
    simp [B, col, Prod.exists]
  have hcover : ∀ t : ZMod m, ∃ b : Fin r → ZMod m,
      (∀ i, b i ∈ col i) ∧ (∑ i, b i) = t := by
    intro t
    let bnat : ℕ := t.val
    have hbnat : bnat < m := ZMod.val_lt t
    let z : Fin r → ZMod N := decode (N := N) (r := r) bnat
    have hzb : encode z = (bnat : ℤ) := encode_decode hN (lt_of_lt_of_le hbnat hmN)
    obtain ⟨pt, hpt_mem, hu⟩ := hcov z
    have hcarry_ex : ∀ a : Fin r, ∃ carry : ℕ, carry < r ∧
        (∑ i : Fin r, (pt i a).val) = (z a).val + carry * N := by
      intro a
      have ha_zmod : ((∑ i : Fin r, (pt i a).val : ℕ) : ZMod N) = ((z a).val : ZMod N) := by
        push_cast
        simp_rw [ZMod.natCast_zmod_val]
        simpa [Finset.sum_apply] using congr_fun hu a
      have hmod : (∑ i : Fin r, (pt i a).val) % N = (z a).val := by
        have h1 := congr_arg ZMod.val ha_zmod
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt (z a))] at h1
        exact h1
      refine ⟨(∑ i : Fin r, (pt i a).val) / N, ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hN]
        calc ∑ i : Fin r, (pt i a).val
            ≤ ∑ _i : Fin r, (N - 1) := by
              apply Finset.sum_le_sum; intro i _
              have := ZMod.val_lt (pt i a); omega
          _ = r * (N - 1) := by simp
          _ < r * N := by
              have : N - 1 < N := by omega
              exact Nat.mul_lt_mul_of_pos_left this (by omega)
      · rw [← hmod, mul_comm, Nat.mod_add_div]
    choose carry hcarry_lt hcarry_eq using hcarry_ex
    let x : Fin r → ℤ := fun i => encode (pt i) - (carry i : ℤ) * ((N : ℕ) : ℤ) ^ (i.val + 1)
    have hx_sum : ∑ i : Fin r, x i = (bnat : ℤ) := by
      rw [← hzb]
      simp only [x, Finset.sum_sub_distrib, encode]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_mul]
      have hca : (∑ i : Fin r, ((pt i a).val : ℤ)) =
          ((z a).val : ℤ) + (carry a : ℤ) * ((N : ℕ) : ℤ) := by
        exact_mod_cast hcarry_eq a
      rw [hca, pow_succ]; ring
    refine ⟨fun i => (x i : ZMod m), ?_, ?_⟩
    · intro i
      refine Finset.mem_biUnion.mpr ⟨⟨carry i, hcarry_lt i⟩, Finset.mem_univ _, ?_⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem encode (hpt_mem i))
    · rw [← Int.cast_sum, hx_sum, Int.cast_natCast]
      exact ZMod.natCast_zmod_val t
  refine ⟨col, B, C, heq, hcover, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc B.card
      _ ≤ ∑ ic : Fin r × Fin r, (piece ic).card := card_biUnion_le
      _ ≤ ∑ _ic : Fin r × Fin r, N := sum_le_sum fun ic _ =>
        card_image_le.trans (card_image_le.trans (hcard ic.1).le)
      _ = r ^ 2 * N := by simp [sq]
  · intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (ZMod.val_lt y)
  · exact card_image_of_injective B (fun a b h => by
      simpa using congrArg (fun n : ℕ => (n : ZMod m)) h)
  · intro t
    obtain ⟨b, hb, ht⟩ := hcover t
    refine ⟨fun i => (b i).val, fun i => mem_image_of_mem _ ?_, ?_⟩
    · rw [heq]
      exact mem_biUnion.mpr ⟨i, mem_univ _, hb i⟩
    · simpa using ht
  · intro j hj1
    let K := 2 * (j * (N ^ r - 1) / m) + 1
    let D := (2 * j - 1) ^ (r - 1)
    let U := univ.sup (fun i : Fin r => energy j (A i))
    let M_piece : ℝ := (K : ℝ) * D * U
    have hpiece_le : ∀ ic : Fin r × Fin r, (energy j (piece ic) : ℝ) ≤ M_piece := by
      intro ⟨i,c⟩
      let S := (A i).image encode
      let z := (c.val : ℤ) * (N : ℤ) ^ (i.val + 1)
      have hs : piece (i,c) =
          (S.image (fun x : ℤ => (x : ZMod m))).image (fun y => y + (-(z : ZMod m))) := by
        simp [piece, S, z, image_image, Function.comp_def, sub_eq_add_neg]
      rw [hs, energy_translate]
      have hmod : energy j (S.image (fun x : ℤ => (x : ZMod m))) ≤ K * energy j S := by
        apply energy_mod_le_general (M := N ^ r) (by omega : 1 ≤ N ^ r) (by omega)
        intro x hx
        obtain ⟨v, _, rfl⟩ := mem_image.mp hx
        exact ⟨encode_nonneg v, by simpa using encode_lt hN v⟩
      have henc : energy j S ≤ D * U :=
        (energy_encode_le hN (by omega) hj1 (A i)).trans
          (Nat.mul_le_mul_left D (le_sup (f := fun k => energy j (A k)) (mem_univ i)))
      unfold M_piece
      rw [mul_assoc]
      exact_mod_cast hmod.trans (Nat.mul_le_mul_left K henc)
    have hunion := energy_biUnion_rpow_le_zmod hj1 univ piece
    have hM_nn : 0 ≤ M_piece := by unfold M_piece; positivity
    have h2j_pos : (0 : ℝ) < 2 * (j : ℝ) := by exact_mod_cast (show 0 < 2 * j by omega)
    have hsum_le : (energy j B : ℝ) ^ ((1 : ℝ) / (2 * j)) ≤
        ((r : ℝ) ^ 2) * M_piece ^ ((1 : ℝ) / (2 * j)) := by
      calc (energy j B : ℝ) ^ ((1 : ℝ) / (2 * j))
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
    rw [show 2 * (j : ℝ) = ((2 * j : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast] at hpow_le
    simpa only [M_piece, K, D, U, Nat.cast_pow, mul_assoc] using hpow_le
  · intro j _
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

private lemma general_dyadic_bound {r j T J : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j)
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

private theorem integer_transfer_nat {r : ℕ} (hr : 2 ≤ r)
    (L : ℝ → ℝ) (hL_pos : ∀ x : ℝ, 2 ≤ x → 0 < L x)
    (hL_mono : ∀ x y : ℝ, 2 ≤ x → x ≤ y → L x ≤ L y)
    (C' : ℝ) (hC' : 0 < C')
    (hcyc : ∀ m : ℕ, 2 ≤ m →
      ∃ C_m : Finset ℕ,
        C_m ⊆ Finset.range m ∧
        (∀ t : ZMod m, ∃ f : Fin r → ℕ, (∀ i, f i ∈ C_m) ∧ ((∑ i : Fin r, f i : ℕ) : ZMod m) = t) ∧
        (C_m.card : ℝ) ≤ C' * (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ∧
        (energy r (C_m.image (fun c : ℕ => (c : ℤ))) : ℝ) ≤ C' * (m : ℝ) * L (m : ℝ)) :
    ∃ (A : Set ℕ) (N₀ : ℕ) (C : ℝ),
      0 < C ∧
      (∀ a ∈ A, 0 < a) ∧
      (∀ n : ℕ, N₀ ≤ n →
        ∃ f : Fin r → ℕ, (∀ i, f i ∈ A) ∧ Function.Injective f ∧ (∑ i : Fin r, f i) = n) ∧
      (∀ x : ℕ, 2 ≤ x →
        (∑ n ∈ Finset.Icc 1 x, ((repCountSet r A n : ℝ) ^ 2)) ≤ C * (x : ℝ) * L (x : ℝ)) ∧
      (∀ x : ℕ, 1 ≤ x →
        letI := Classical.decPred (· ∈ A)
        (((Finset.Icc 1 x).filter (· ∈ A)).card : ℝ) ≤ C * (x : ℝ) ^ ((1 : ℝ) / (r : ℝ))) := by
  classical
  have hscale : ∀ a : ℕ, 1 ≤ a →
      ∃ C : Finset ℕ,
        (∀ c ∈ C, c < 2 ^ a) ∧
        (∀ b : ℕ, b < 2 ^ a → ∃ c : Fin r → ℕ, (∀ i, c i ∈ C) ∧
          ∃ q : ℕ, q < r ∧ (∑ i : Fin r, c i) = b + q * 2 ^ a) ∧
        ((C.card : ℝ) ≤ C' * ((2 ^ a : ℕ) : ℝ) ^ ((1 : ℝ) / (r : ℝ))) ∧
        ((energy r (C.image (fun c : ℕ => (c : ℤ))) : ℝ) ≤
          C' * ((2 ^ a : ℕ) : ℝ) * L ((2 ^ a : ℕ) : ℝ)) := by
    intro a ha
    have hm : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    obtain ⟨D, hD, hcov, hd, he⟩ := hcyc _ hm
    haveI : NeZero (2 ^ a) := ⟨by omega⟩
    have hlt : ∀ c ∈ D, c < 2 ^ a := fun _ hc => mem_range.mp (hD hc)
    refine ⟨D, hlt, ?_, hd, he⟩
    intro b hb
    obtain ⟨c, hc, hs⟩ := hcov b
    have hmod := congrArg ZMod.val hs
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hb] at hmod
    refine ⟨c, hc, (∑ i, c i) / 2 ^ a, ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega)]
      calc ∑ i, c i
        _ ≤ ∑ _i : Fin r, (2 ^ a - 1) := sum_le_sum fun i _ => by
          have := hlt _ (hc i)
          omega
        _ = r * (2 ^ a - 1) := by simp
        _ < r * 2 ^ a := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    · rw [← hmod, mul_comm, Nat.mod_add_div]
  let C_scale : ℕ → Finset ℕ := fun a =>
    if ha : 1 ≤ a then (hscale a ha).choose else ∅
  have hC_lt : ∀ a, 1 ≤ a → ∀ c ∈ C_scale a, c < 2 ^ a := fun a ha => by
    simp only [C_scale, ha, dite_true]; exact (hscale a ha).choose_spec.1
  have hC_cov : ∀ a, 1 ≤ a → ∀ b < 2 ^ a, ∃ c : Fin r → ℕ, (∀ i, c i ∈ C_scale a) ∧
      ∃ q : ℕ, q < r ∧ (∑ i : Fin r, c i) = b + q * 2 ^ a := fun a ha => by
    simp only [C_scale, ha, dite_true]; exact (hscale a ha).choose_spec.2.1
  have hC_card : ∀ a, 1 ≤ a →
      ((C_scale a).card : ℝ) ≤ C' * ((2 ^ a : ℕ) : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := fun a ha => by
    simp only [C_scale, ha, dite_true]; exact (hscale a ha).choose_spec.2.2.1
  have hC_er : ∀ a, 1 ≤ a →
      (energy r ((C_scale a).image (fun c : ℕ => (c : ℤ))) : ℝ) ≤
        C' * ((2 ^ a : ℕ) : ℝ) * L ((2 ^ a : ℕ) : ℝ) := fun a ha => by
    simp only [C_scale, ha, dite_true]; exact (hscale a ha).choose_spec.2.2.2
  -- Define S₀, H, T and the dyadic union A.
  let S₀ : ℕ := r * (r + 1) / 2
  let H : ℕ := S₀ + r
  let T : ℕ := 2 * H
  have hS₀_ge : r ≤ S₀ := by
    have : 2 * r ≤ r * (r + 1) := by nlinarith
    omega
  have hH_pos : 1 ≤ H := by omega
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
  -- Choose the constant C.
  let q : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (2 * (r : ℝ)))
  let C_er : ℝ := C' * ((T : ℝ) / (1 - q⁻¹)) ^ (2 * r)
  let C_e1 : ℝ := C' * ((T : ℝ) / (1 - q⁻¹)) ^ 2
  let C : ℝ := max 1 (max C_er C_e1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_ge_1 : 1 ≤ C := le_max_left _ _
  have hC_ge_er : C_er ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_ge_e1 : C_e1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A, 2 * H, C, hC_pos, ?_, ?_, ?_, ?_⟩
  · -- (1) Positivity: every element of A is positive.
    intro n hn
    rcases hn with ⟨a, _, hn'⟩
    have h1 := hA_scale_ge a n hn'
    have h2 : 0 < 2 ^ a := pow_pos (by omega) a
    omega
  · -- (2) Asymptotic basis of order r with distinct summands for all n ≥ 2 * H.
    intro n hn
    let a := Nat.log 2 (n / H)
    have hdiv_ge2 : 2 ≤ n / H := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      linarith
    have ha1 : 1 ≤ a := by
      have h1 : 2 ^ 1 ≤ n / H := by simpa using hdiv_ge2
      exact Nat.le_log_of_pow_le (by omega) h1
    have hpow_le : 2 ^ a ≤ n / H := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : n / H < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by omega) (n / H)
    let m := 2 ^ a
    have hm_pos : 0 < m := pow_pos (by omega) a
    have hn_lo : H * m ≤ n := by
      calc H * m = m * H := mul_comm H m
        _ ≤ (n / H) * H := Nat.mul_le_mul_right H hpow_le
        _ ≤ n := Nat.div_mul_le_self n H
    have hn_hi : n < 2 * H * m := by
      have h1 : n / H + 1 ≤ 2 * m := by
        have : 2 ^ (a + 1) = 2 * m := by rw [pow_succ]; ring
        omega
      have h2 : n < (n / H + 1) * H := by
        have := Nat.lt_mul_div_succ n (show 0 < H by omega)
        linarith [mul_comm H (n / H + 1)]
      calc n < (n / H + 1) * H := h2
        _ ≤ (2 * m) * H := Nat.mul_le_mul_right H h1
        _ = 2 * H * m := by ring
    let t := n / m
    let b := n % m
    have ht_lo : H ≤ t := (Nat.le_div_iff_mul_le hm_pos).mpr hn_lo
    have ht_hi : t ≤ 2 * H - 1 := by
      have : t < 2 * H := (Nat.div_lt_iff_lt_mul hm_pos).mpr hn_hi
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
  · -- Use monotonicity at the largest cutoff in the geometric sum.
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
    have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
    have hlogx_pos := hL_pos x hx'
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hdyad := general_dyadic_bound hr (by omega : 1 ≤ r) C_scale
      (C' * L (x : ℝ)) (by positivity)
      (fun a ha => by
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have haJ : a ≤ J := (Finset.mem_Icc.mp ha).2
        have h2a_le : ((2 ^ a : ℕ) : ℝ) ≤ (x : ℝ) := by
          exact_mod_cast (Nat.pow_le_pow_right (by omega) haJ).trans
            (Nat.pow_log_le_self 2 (by omega))
        have h2a : 2 ≤ 2 ^ a := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha1
        have hlog_le := hL_mono ((2 ^ a : ℕ) : ℝ) x (by exact_mod_cast h2a) h2a_le
        rw [div_self hr_ne, Real.rpow_one]
        have h1 := hC_er a ha1
        have h2 : C' * ((2 ^ a : ℕ) : ℝ) * L ((2 ^ a : ℕ) : ℝ) ≤
            C' * ((2 ^ a : ℕ) : ℝ) * L (x : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
        linarith)
      AxZ hAxZ_sub
    rw [div_self hr_ne, Real.rpow_one] at hdyad
    have h2J_le : ((2 ^ J : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hsum_r : (∑ n ∈ Finset.Icc 1 x, ((repCountSet r A n : ℝ) ^ 2)) ≤ (energy r AxZ : ℝ) := by
      exact_mod_cast hsum_le_energy
    have hCer_nn : 0 ≤ C_er := mul_nonneg hC'.le (Even.pow_nonneg ⟨r, by ring⟩ _)
    calc (∑ n ∈ Finset.Icc 1 x, ((repCountSet r A n : ℝ) ^ 2))
        ≤ (energy r AxZ : ℝ) := hsum_r
      _ ≤ C' * L (x : ℝ) * ((T : ℝ) / (1 - q⁻¹)) ^ (2 * r) * ((2 ^ J : ℕ) : ℝ) := hdyad
      _ = C_er * L (x : ℝ) * ((2 ^ J : ℕ) : ℝ) := by unfold C_er q; ring
      _ ≤ C_er * L (x : ℝ) * (x : ℝ) := mul_le_mul_of_nonneg_left h2J_le (by positivity)
      _ ≤ C * (x : ℝ) * L (x : ℝ) := by
          have hxlog_nn : 0 ≤ (x : ℝ) * L (x : ℝ) := by positivity
          calc C_er * L (x : ℝ) * (x : ℝ)
              = C_er * ((x : ℝ) * L (x : ℝ)) := by ring
            _ ≤ C * ((x : ℝ) * L (x : ℝ)) := mul_le_mul_of_nonneg_right hC_ge_er hxlog_nn
            _ = C * (x : ℝ) * L (x : ℝ) := by ring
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
      have hdyad := general_dyadic_bound hr le_rfl C_scale C' hC'.le
        (fun a ha => by
          rw [energy_one, card_image_of_injective _ (fun _ _ h => by exact_mod_cast h)]
          simpa using hC_card a (mem_Icc.mp ha).1)
        AxZ hAxZ_sub
      have h2J_le : ((2 ^ J : ℕ) : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ (x : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
          (by positivity)
      have hcard_r : (Ax.card : ℝ) = (energy 1 AxZ : ℝ) := by exact_mod_cast hcard_eq_energy
      have hCe1_nn : 0 ≤ C_e1 := mul_nonneg hC'.le (sq_nonneg _)
      calc (Ax.card : ℝ)
          = (energy 1 AxZ : ℝ) := hcard_r
        _ ≤ C_e1 * ((2 ^ J : ℕ) : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
            simpa [C_e1, q] using hdyad
        _ ≤ C_e1 * (x : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
            mul_le_mul_of_nonneg_left h2J_le hCe1_nn
        _ ≤ C * (x : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
            mul_le_mul_of_nonneg_right hC_ge_e1 (by positivity)

theorem integer_basis_from_cyclic_family {r : ℕ} (hr : 2 ≤ r)
    (L : ℝ → ℝ) (hL_pos : ∀ x : ℝ, 2 ≤ x → 0 < L x)
    (hL_mono : ∀ x y : ℝ, 2 ≤ x → x ≤ y → L x ≤ L y)
    (C' : ℝ) (hC' : 0 < C')
    (hcyc : ∀ m : ℕ, 2 ≤ m →
      ∃ C_m : Finset ℕ,
        C_m ⊆ Finset.range m ∧
        (∀ t : ZMod m, ∃ f : Fin r → ℕ, (∀ i, f i ∈ C_m) ∧ ((∑ i : Fin r, f i : ℕ) : ZMod m) = t) ∧
        (C_m.card : ℝ) ≤ C' * (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ∧
        (energy r (C_m.image (fun c : ℕ => (c : ℤ))) : ℝ) ≤ C' * (m : ℝ) * L (m : ℝ)) :
    ∃ (A : Set ℕ) (C : ℝ) (N₀ : ℕ),
      0 < C ∧
      (∀ a ∈ A, 0 < a) ∧
      (∀ n ≥ N₀, ∃ f : Fin r → ℕ, (∀ i, f i ∈ A) ∧ Function.Injective f ∧ (∑ i, f i) = n) ∧
      (∀ x : ℝ, 2 ≤ x →
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountSet r A n : ℝ) ^ 2) ≤ C * x * L x) ∧
      (∀ x : ℝ, 1 ≤ x →
        letI := Classical.decPred (· ∈ A)
        (((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ) ≤ C * x ^ ((1 : ℝ) / (r : ℝ))) := by
  classical
  obtain ⟨A, N₀, C, hC, hpos, hcov, hmom, hdens⟩ :=
    integer_transfer_nat hr L hL_pos hL_mono C' hC' hcyc
  refine ⟨A, C, N₀, hC, hpos, hcov, ?_, ?_⟩
  · intro x hx
    have hfl_ge : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have h2 : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hfl_ge
    have hlog_le := hL_mono _ _ h2 hfl_le
    have hlog_nn := (hL_pos _ h2).le
    calc (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountSet r A n : ℝ) ^ 2)
        ≤ C * (⌊x⌋₊ : ℝ) * L (⌊x⌋₊ : ℝ) := hmom ⌊x⌋₊ hfl_ge
      _ ≤ C * x * L x := by
          have h1 : C * (⌊x⌋₊ : ℝ) ≤ C * x := mul_le_mul_of_nonneg_left hfl_le hC.le
          exact mul_le_mul h1 hlog_le hlog_nn (by positivity)
  · intro x hx
    have hfl_ge : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hrpow_le : (⌊x⌋₊ : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ x ^ ((1 : ℝ) / (r : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hfl_le (by positivity)
    exact (hdens ⌊x⌋₊ hfl_ge).trans (mul_le_mul_of_nonneg_left hrpow_le hC.le)


noncomputable def repCountDistinctSet (r : ℕ) (A : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact (((Fintype.piFinset (fun _ : Fin r => (Icc 1 n).filter (· ∈ A))).filter
    (fun f : Fin r → ℕ => (∑ i, f i) = n)).filter Function.Injective).card

lemma repCountDistinctSet_le (r : ℕ) (A : Set ℕ) (n : ℕ) :
    repCountDistinctSet r A n ≤ repCountSet r A n := by
  classical
  unfold repCountDistinctSet repCountSet
  exact card_filter_le _ _

noncomputable def repCountUnorderedSet (r : ℕ) (A : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact (((Fintype.piFinset (fun _ : Fin r => (Icc 1 n).filter (· ∈ A))).filter
    (fun f : Fin r → ℕ => (∑ i, f i) = n)).filter Monotone).card

lemma repCountUnorderedSet_le (r : ℕ) (A : Set ℕ) (n : ℕ) :
    repCountUnorderedSet r A n ≤ repCountSet r A n := by
  classical
  unfold repCountUnorderedSet repCountSet
  exact card_filter_le _ _

theorem basis_second_moment_lower_bound {r : ℕ} (A : Set ℕ) (N₀ : ℕ)
    (h : ∀ n ≥ N₀, 1 ≤ repCountSet r A n) (x : ℕ) (hx : N₀ ≤ x) :
    (x : ℝ) - N₀ ≤ ∑ n ∈ Icc 1 x, (repCountSet r A n : ℝ) ^ 2 := by
  calc (x : ℝ) - N₀
    _ = ∑ _n ∈ Ioc N₀ x, (1 : ℝ) := by simp [Nat.card_Ioc, Nat.cast_sub hx]
    _ ≤ ∑ n ∈ Ioc N₀ x, (repCountSet r A n : ℝ) ^ 2 := by
      apply sum_le_sum
      intro n hn
      exact one_le_pow₀ (by exact_mod_cast h n (mem_Ioc.mp hn).1.le)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun n hn =>
      mem_Icc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega, (mem_Ioc.mp hn).2⟩)
        (fun _ _ _ => sq_nonneg _)

theorem thin_basis_suborder_card {r : ℕ} (A : Set ℕ) (C : ℝ)
    (hpos : ∀ a ∈ A, 0 < a)
    (hdens : ∀ x : ℝ, 1 ≤ x →
      letI := Classical.decPred (· ∈ A)
      (((Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ) ≤ C * x ^ ((1 : ℝ) / r))
    (j : ℕ) (_hj : 1 ≤ j) (_hjr : j < r) (x : ℝ) (hx : 1 ≤ x) :
    letI := Classical.propDecidable
    (((Icc 1 ⌊x⌋₊).filter (fun n => ∃ f : Fin j → ℕ,
      (∀ i, f i ∈ A) ∧ ∑ i, f i = n)).card : ℝ) ≤ (C * x ^ ((1 : ℝ) / r)) ^ j := by
  classical
  let D := (Icc 1 ⌊x⌋₊).filter (· ∈ A)
  let P := Fintype.piFinset (fun _ : Fin j => D)
  have hP : P.card = D.card ^ j := by simp [P, Fintype.card_piFinset]
  refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg D.card) (hdens x hx) j)
  rw [← Nat.cast_pow, ← hP, Nat.cast_le]
  refine le_trans (card_le_card ?_) (card_image_le (f := fun f : Fin j → ℕ => ∑ i, f i) (s := P))
  intro n hn
  obtain ⟨hn', f, hf, rfl⟩ := mem_filter.mp hn
  refine mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr (fun i => ?_), rfl⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos _ (hf i),
    (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (mem_Icc.mp hn').2⟩, hf i⟩

private lemma sum_sq_transfer {ι α β : Type} (I : Finset ι) (J : Finset ℕ)
    (F : ι → Finset α) (G : ℕ → Finset β) (t : ι → ℕ) (g : ι → α → β)
    (hm : ∀ i ∈ I, ∀ f ∈ F i, t i ∈ J ∧ g i f ∈ G (t i))
    (hi : ∀ i ∈ I, ∀ f ∈ F i, ∀ k ∈ I, ∀ u ∈ F k,
      t i = t k → g i f = g k u → i = k ∧ f = u) :
    ∑ i ∈ I, (F i).card ^ 2 ≤ ∑ n ∈ J, (G n).card ^ 2 := by
  classical
  let S := I.sigma (fun i => F i ×ˢ F i)
  let T := J.sigma (fun n => G n ×ˢ G n)
  suffices S.card ≤ T.card by simpa [S, T, card_sigma, sq] using this
  refine card_le_card_of_injOn
    (fun p : Σ _ : ι, α × α => (⟨t p.1, g p.1 p.2.1, g p.1 p.2.2⟩ : Σ _ : ℕ, β × β)) ?_ ?_
  · rintro ⟨i,f,u⟩ hp
    simp only [S, T, mem_sigma, mem_product] at hp ⊢
    exact ⟨(hm i hp.1 f hp.2.1).1, (hm i hp.1 f hp.2.1).2, (hm i hp.1 u hp.2.2).2⟩
  · rintro ⟨i,f,u⟩ hp ⟨k,v,w⟩ hq he
    simp only [mem_coe, S, mem_sigma, mem_product] at hp hq
    have ht : t i = t k := congrArg Sigma.fst he
    have hg : (g i f, g i u) = (g k v, g k w) :=
      congrArg (fun p : Σ _ : ℕ, β × β => p.2) he
    obtain ⟨rfl,rfl⟩ := hi i hp.1 f hp.2.1 k hq.1 v hq.2.1 ht (congrArg Prod.fst hg)
    obtain ⟨_,rfl⟩ := hi i hp.1 u hp.2.2 i hq.1 w hq.2.2 rfl (congrArg Prod.snd hg)
    rfl

private lemma card_cover_sq {ι α : Type} [DecidableEq α] (I : Finset ι)
    (F : ι → Finset α) (S : Finset α) (h : S ⊆ I.biUnion F) :
    S.card ^ 2 ≤ I.card * ∑ i ∈ I, (F i).card ^ 2 := by
  have hle := (card_le_card h).trans card_biUnion_le
  refine (Nat.pow_le_pow_left hle 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℕ)) (fun i => (F i).card)

private noncomputable def natReps (r : ℕ) (A : Set ℕ) (n : ℕ) :=
  letI := Classical.decPred (· ∈ A)
  (Fintype.piFinset (fun _ : Fin r => (Icc 0 n).filter (· ∈ A))).filter
    (fun f : Fin r → ℕ => (∑ i, f i) = n)

/-- Ordered representations with zero permitted as a summand. -/
noncomputable def repCountNatSet (r : ℕ) (A : Set ℕ) (n : ℕ) :=
  (natReps r A n).card

private lemma mem_natReps {r n : ℕ} {A : Set ℕ} {f : Fin r → ℕ} :
    f ∈ natReps r A n ↔ (∀ i, f i ∈ A) ∧ (∑ i, f i) = n := by
  simp only [natReps, mem_filter, Fintype.mem_piFinset, mem_Icc]
  constructor
  · exact fun h => ⟨fun i => (h.1 i).2, h.2⟩
  · rintro ⟨h,rfl⟩
    exact ⟨fun i => ⟨⟨Nat.zero_le _, single_le_sum (f := f)
      (fun _ _ => Nat.zero_le _) (mem_univ i)⟩, h i⟩, rfl⟩

private lemma natReps_pos {r n : ℕ} {A : Set ℕ} (ha : ∀ a ∈ A, 0 < a) :
    (natReps r A n).card = repCountSet r A n := by
  unfold repCountSet
  congr 1
  ext f
  simp only [natReps, mem_filter, Fintype.mem_piFinset, mem_Icc]
  exact and_congr_left fun _ => forall_congr' fun i =>
    ⟨fun h => ⟨⟨ha _ h.2, h.1.2⟩, h.2⟩, fun h => ⟨⟨Nat.zero_le _, h.1.2⟩, h.2⟩⟩

private noncomputable def cut (A : Set ℕ) (x : ℕ) :=
  letI := Classical.decPred (· ∈ A)
  (Icc 1 x).filter (· ∈ A)

-- For a sum just above X, some coordinate b is at least 2K. Replace b by
-- each y in the smaller cutoff. The new sum and y determine b, so pairs
-- with the same b inject into pairs counted by the moment up to X.
private lemma boundary_count {r X K n : ℕ} {A : Set ℕ}
    (ha : ∀ a ∈ A, 0 < a) (hX : 2 * r * K ≤ X) (hn : X < n) (hn' : n ≤ X + K) :
    (natReps r A n).card ^ 2 * (cut A K).card ≤
      r ^ 2 * (cut A n).card * ∑ t ∈ Icc 1 X, (repCountSet r A t) ^ 2 := by
  classical
  let D := cut A n
  let Y := cut A K
  let F := fun i : Fin r => fun b : ℕ =>
    (natReps r A n).filter (fun f => f i = b ∧ 2 * K ≤ b)
  have hsub : natReps r A n ⊆ (univ ×ˢ D).biUnion (fun p => F p.1 p.2) := by
    intro f hf
    obtain ⟨h,hs⟩ := mem_natReps.mp hf
    have hex : ∃ i, 2 * K ≤ f i := by
      by_contra! hlt
      have hle := sum_le_sum (s := univ) (fun i _ => (hlt i).le)
      rw [hs, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
      nlinarith
    obtain ⟨i,hi⟩ := hex
    refine mem_biUnion.mpr ⟨(i,f i), mem_product.mpr ⟨mem_univ _, ?_⟩,
      mem_filter.mpr ⟨hf, rfl, hi⟩⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha _ (h i), hs ▸
      single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)⟩, h i⟩
  have hpiece (i : Fin r) :
      (∑ b ∈ D, (F i b).card ^ 2) * Y.card ≤
        ∑ t ∈ Icc 1 X, (repCountSet r A t) ^ 2 := by
    let g := fun p : ℕ × ℕ => fun f : Fin r → ℕ => Function.update f i p.2
    have hh := sum_sq_transfer (D ×ˢ Y) (Icc 1 X) (fun p => F i p.1) (natReps r A)
      (fun p => n - p.1 + p.2) g
    have ht := hh (by
      rintro ⟨b,y⟩ hp f hf
      obtain ⟨hb,hy⟩ := mem_product.mp hp
      obtain ⟨hf',he,hl⟩ := mem_filter.mp hf
      obtain ⟨hm,hs⟩ := mem_natReps.mp hf'
      simp only [D, Y, cut, mem_filter, mem_Icc] at hb hy
      dsimp only at *
      refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_natReps.mpr ⟨?_, ?_⟩⟩
      · intro k
        by_cases hk : k = i
        · simpa [g, hk] using hy.2
        · simpa [g, hk] using hm k
      · rw [← sum_erase_add _ _ (mem_univ i)] at hs ⊢
        have heq : ∑ k ∈ univ.erase i, g (b,y) f k = ∑ k ∈ univ.erase i, f k :=
          sum_congr rfl (fun k hk => by simp [g, ne_of_mem_erase hk])
        rw [heq, show g (b,y) f i = y by simp [g]]
        omega) (by
      rintro ⟨b,y⟩ hp f hf ⟨c,z⟩ hq u hu ht he
      have hb := (mem_Icc.mp (mem_filter.mp (mem_product.mp hp).1).1).2
      have hc := (mem_Icc.mp (mem_filter.mp (mem_product.mp hq).1).1).2
      have hy : y = z := by simpa [g] using congrFun he i
      dsimp only at hb hc ht
      have hbc : b = c := by omega
      refine ⟨Prod.ext hbc hy, funext fun k => ?_⟩
      by_cases hk : k = i
      · subst k
        exact (mem_filter.mp hf).2.1.trans (hbc.trans (mem_filter.mp hu).2.1.symm)
      · simpa [g, hk] using congrFun he k)
    simpa only [sum_product, sum_const, smul_eq_mul, ← sum_mul, natReps_pos ha,
      mul_comm Y.card] using ht
  have h := Nat.mul_le_mul_right Y.card (card_cover_sq _ _ _ hsub)
  rw [card_product, card_univ, Fintype.card_fin, sum_product, mul_assoc, sum_mul] at h
  refine h.trans ((Nat.mul_le_mul_left _ (sum_le_sum (fun i _ => hpiece i))).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  unfold D
  ring

-- Add bounded coordinate shifts to put each tuple in A. The shifted sums
-- can exceed X by at most r * a. Apply boundary_count to these extra sums.
private lemma enlarge_moment {r X K a : ℕ} {A B : Set ℕ}
    (ha : ∀ x ∈ A, 0 < x) (hr : 2 ≤ r) (hk : r * a ≤ K)
    (hX : 2 * r * K ≤ X)
    (hb : ∀ b ∈ B, ∃ d ≤ a, b + d ∈ A) :
    (∑ n ∈ Icc 0 X, repCountNatSet r B n ^ 2) * (cut A K).card ≤
      ((a + 1) ^ r) ^ 2 * (1 + r * a * r ^ 2) * (cut A (X + r * a)).card *
        ∑ t ∈ Icc 1 X, repCountSet r A t ^ 2 := by
  classical
  let P := Fintype.piFinset (fun _ : Fin r => range (a + 1))
  let E := ∑ t ∈ Icc 1 X, repCountSet r A t ^ 2
  let D := (cut A (X + r * a)).card
  let Y := (cut A K).card
  have hmono : ∀ t ≤ X + r * a, (cut A t).card ≤ D := by
    intro t ht
    apply card_le_card
    intro z hz
    simp only [cut, mem_filter, mem_Icc] at hz ⊢
    exact ⟨⟨hz.1.1, hz.1.2.trans ht⟩, hz.2⟩
  have hYX : K ≤ X := by nlinarith
  have hY : Y ≤ D := hmono K (by omega)
  have htotal : (∑ t ∈ Icc 1 (X + r * a), repCountSet r A t ^ 2) * Y ≤
      (1 + r * a * r ^ 2) * D * E := by
    have hu : Icc 1 (X + r * a) = Icc 1 X ∪ Ioc X (X + r * a) := by
      ext t
      simp only [mem_Icc, mem_union, mem_Ioc]
      omega
    rw [hu, sum_union (disjoint_left.mpr (fun _ h1 h2 =>
      not_le_of_gt (mem_Ioc.mp h2).1 (mem_Icc.mp h1).2)), add_mul]
    have hbnd : (∑ t ∈ Ioc X (X + r * a), repCountSet r A t ^ 2) * Y ≤
        r * a * (r ^ 2 * D * E) := by
      rw [sum_mul]
      calc _
        _ ≤ ∑ _t ∈ Ioc X (X + r * a), r ^ 2 * D * E := by
          apply sum_le_sum
          intro t ht
          obtain ⟨hl,hu'⟩ := mem_Ioc.mp ht
          rw [← natReps_pos ha]
          exact (boundary_count ha hX hl (by omega)).trans
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hmono _ hu')))
        _ = _ := by simp [Nat.card_Ioc]
    refine (Nat.add_le_add (Nat.mul_le_mul_left E hY) hbnd).trans_eq ?_
    ring
  let F := fun n : ℕ => fun d : Fin r → ℕ =>
    (natReps r B n).filter (fun f => ∀ i, f i + d i ∈ A)
  have hsub (n : ℕ) : natReps r B n ⊆ P.biUnion (F n) := by
    intro f hf
    choose d hd hm using fun i => hb (f i) ((mem_natReps.mp hf).1 i)
    exact mem_biUnion.mpr ⟨d, Fintype.mem_piFinset.mpr (fun i =>
      mem_range.mpr (Nat.lt_succ_of_le (hd i))), mem_filter.mpr ⟨hf,hm⟩⟩
  have hpiece (d : Fin r → ℕ) (hd : d ∈ P) :
      (∑ n ∈ Icc 0 X, (F n d).card ^ 2) * Y ≤ (1 + r * a * r ^ 2) * D * E := by
    have h := sum_sq_transfer (Icc 0 X) (Icc 1 (X + r * a)) (fun n => F n d) (natReps r A)
      (fun n => n + ∑ i, d i) (fun _ f i => f i + d i) (by
        intro n hn f hf
        obtain ⟨hf',hm⟩ := mem_filter.mp hf
        have hs : ∑ i, (f i + d i) = n + ∑ i, d i := by
          rw [sum_add_distrib, (mem_natReps.mp hf').2]
        refine ⟨mem_Icc.mpr ⟨?_, Nat.add_le_add (mem_Icc.mp hn).2 ?_⟩, mem_natReps.mpr ⟨hm,hs⟩⟩
        · change 1 ≤ n + ∑ i, d i
          rw [← hs]
          let i : Fin r := ⟨0, by omega⟩
          exact (ha _ (hm i)).trans_le (single_le_sum (f := fun j => f j + d j)
            (fun _ _ => Nat.zero_le _) (mem_univ i))
        · simpa using sum_le_sum (s := univ) (fun i _ =>
            Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hd i)))) (by
        intro n _ f _ k _ u _ he hg
        exact ⟨Nat.add_right_cancel he, funext fun i => Nat.add_right_cancel (congrFun hg i)⟩)
    simp only [natReps_pos ha] at h
    exact (Nat.mul_le_mul_right _ h).trans htotal
  have h := sum_le_sum (s := Icc 0 X) (fun n _ => card_cover_sq P (F n) _ (hsub n))
  rw [← mul_sum, sum_comm] at h
  refine (Nat.mul_le_mul_right Y h).trans ?_
  rw [mul_assoc, sum_mul]
  refine (Nat.mul_le_mul_left _ (sum_le_sum hpiece)).trans_eq ?_
  rw [sum_const, smul_eq_mul, show P.card = (a + 1) ^ r by simp [P, Fintype.card_piFinset]]
  unfold D E
  ring

private lemma cut_lower {r N K : ℕ} {A : Set ℕ} (ha : ∀ x ∈ A, 0 < x)
    (hc : ∀ n ≥ N, ∃ f : Fin r → ℕ, (∀ i, f i ∈ A) ∧ Function.Injective f ∧ ∑ i, f i = n)
    (hK : 2 * N ≤ K) : K ≤ 2 * (cut A K).card ^ r := by
  classical
  let P := Fintype.piFinset (fun _ : Fin r => cut A K)
  have h : Icc N K ⊆ P.image (fun f => ∑ i, f i) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    obtain ⟨f,hf,_,hs⟩ := hc _ hl
    refine mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr (fun i => ?_), hs⟩
    rw [← hs] at hu
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha _ (hf i),
      (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hu⟩, hf i⟩
  have hle := (card_le_card h).trans card_image_le
  simp only [Nat.card_Icc, P, Fintype.card_piFinset, prod_const, card_univ,
    Fintype.card_fin] at hle
  omega

-- Coverage gives a lower bound at K. Thinness gives the upper bound at X + r*a.
private lemma cut_ratio {r N K X a : ℕ} {A : Set ℕ} {C : ℝ} (hr : 2 ≤ r)
    (ha : ∀ x ∈ A, 0 < x) (hC : 0 < C)
    (hc : ∀ n ≥ N, ∃ f : Fin r → ℕ, (∀ i, f i ∈ A) ∧ Function.Injective f ∧ ∑ i, f i = n)
    (hd : ∀ x : ℝ, 1 ≤ x → ((cut A ⌊x⌋₊).card : ℝ) ≤ C * x ^ ((1 : ℝ) / r))
    (hK : 2 * N ≤ K) (hk : r * a ≤ K) (hX : 2 ≤ X) (hmax : X < 2 * r * (K + 1))
    (h1 : 1 ≤ K) :
    ((cut A (X + r * a)).card : ℝ) ≤ C * (10 * r) * (cut A K).card := by
  have hlo := cut_lower ha hc hK
  have hle : X + r * a ≤ (10 * r) * (cut A K).card ^ r := by
    have h : X + r * a ≤ 5 * r * K := by nlinarith
    exact h.trans (by nlinarith [Nat.mul_le_mul_left (5 * r) hlo])
  have hpow : X + r * a ≤ (10 * r * (cut A K).card) ^ r := by
    rw [mul_pow]
    exact hle.trans (Nat.mul_le_mul_right _ (by
      simpa using Nat.pow_le_pow_right (show 0 < 10 * r by omega) (show 1 ≤ r by omega)))
  have hreal := hd ((X + r * a : ℕ) : ℝ) (by exact_mod_cast (show 1 ≤ X + r * a by omega))
  rw [Nat.floor_natCast] at hreal
  refine hreal.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  apply le_of_pow_le_pow_left₀ (show r ≠ 0 by omega) (by positivity)
  rw [← Real.rpow_natCast (_ ^ (_ : ℝ)), ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hr', Real.rpow_one]
  exact_mod_cast hpow

theorem all_nat_basis_variant {r : ℕ} (hr : 2 ≤ r) (A : Set ℕ) (N₀ : ℕ)
    (L : ℝ → ℝ) (hL_pos : ∀ x : ℝ, 2 ≤ x → 0 < L x)
    (hL_mono : ∀ x y : ℝ, 2 ≤ x → x ≤ y → L x ≤ L y)
    (C : ℝ) (hC : 0 < C) (ha : ∀ a ∈ A, 0 < a)
    (hc : ∀ n ≥ N₀, ∃ f : Fin r → ℕ, (∀ i, f i ∈ A) ∧ Function.Injective f ∧ ∑ i, f i = n)
    (hm : ∀ x : ℝ, 2 ≤ x →
      (∑ n ∈ Icc 1 ⌊x⌋₊, (repCountSet r A n : ℝ) ^ 2) ≤ C * x * L x)
    (hd : ∀ x : ℝ, 1 ≤ x →
      letI := Classical.decPred (· ∈ A)
      (((Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ) ≤ C * x ^ ((1 : ℝ) / r)) :
    let B := A ∪ {0} ∪ {n : ℕ | 1 ≤ n ∧ n ≤ N₀}
    ∃ C' : ℝ, 0 < C' ∧
      (∀ n : ℕ, ∃ f : Fin r → ℕ, (∀ i, f i ∈ B) ∧ ∑ i, f i = n) ∧
      (∀ x : ℝ, 2 ≤ x →
        (∑ n ∈ Icc 0 ⌊x⌋₊, (repCountNatSet r B n : ℝ) ^ 2) ≤ C' * x * L x) ∧
      (∀ x : ℝ, 1 ≤ x →
        letI := Classical.decPred (· ∈ B)
        (((Icc 0 ⌊x⌋₊).filter (· ∈ B)).card : ℝ) ≤ C' * x ^ ((1 : ℝ) / r)) := by
  classical
  intro B
  let i : Fin r := ⟨0, by omega⟩
  have hB (b : ℕ) : b ∈ B ↔ b ∈ A ∨ b ≤ N₀ := by
    simp only [B, Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
    by_cases h : b ∈ A
    · simp [h]
    · simp only [h, false_or]; omega
  have hex : ∃ a ∈ A, N₀ ≤ a := by
    obtain ⟨f,hf,_,hs⟩ := hc (r * N₀ + N₀ + 1) (by omega)
    by_contra! h
    have hle := sum_le_sum (s := univ) (fun j _ => (h _ (hf j)).le)
    rw [hs, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  obtain ⟨a,haA,haN⟩ := hex
  have hb : ∀ b ∈ B, ∃ d ≤ a, b + d ∈ A := by
    intro b h
    rcases (hB b).mp h with h | h
    · exact ⟨0, Nat.zero_le _, by simpa⟩
    · exact ⟨a - b, Nat.sub_le _ _, by rwa [Nat.add_sub_of_le (h.trans haN)]⟩
  let Q := 2 * N₀ + r * a + 1
  let Z := 2 * r * Q
  let S := ∑ n ∈ Icc 0 Z, (repCountNatSet r B n : ℝ) ^ 2
  let W := ((a + 1) ^ r) ^ 2 * (1 + r * a * r ^ 2)
  let U : ℝ := W * (C * (10 * r)) * C
  let V : ℝ := C + (N₀ + 1 : ℕ)
  let R := max V (max (S / L 2) U)
  have hV : V ≤ R := le_max_left _ _
  refine ⟨R, lt_of_lt_of_le (by unfold V; positivity) hV, ?_, ?_, ?_⟩
  · intro n
    by_cases hn : N₀ ≤ n
    · obtain ⟨f,hf,_,hs⟩ := hc n hn
      exact ⟨f, fun j => (hB _).mpr (.inl (hf j)), hs⟩
    · refine ⟨fun j => if j = i then n else 0, fun j => (hB _).mpr (.inr ?_), by simp⟩
      dsimp only
      split <;> omega
  · intro x hx
    have hx0 : 0 < x := by linarith
    have hL := hL_pos x hx
    let X := ⌊x⌋₊
    by_cases hz : X ≤ Z
    · have hl := hL_pos 2 le_rfl
      have hS : 0 ≤ S := by unfold S; positivity
      have hSR : S / L 2 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
      calc _
        _ ≤ S := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hz)
            (fun _ _ _ => sq_nonneg _)
        _ = S / L 2 * 1 * L 2 := by rw [mul_one, div_mul_cancel₀ _ hl.ne']
        _ ≤ R * x * L x := mul_le_mul
            (mul_le_mul hSR (by linarith) zero_le_one
              (le_trans (by positivity) hSR)) (hL_mono _ _ le_rfl hx) hl.le
                (mul_nonneg (le_trans (by positivity) hSR) hx0.le)
    let K := X / (2 * r)
    have hQ : Q ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [mul_comm]; exact (lt_of_not_ge hz).le)
    have hk : r * a ≤ K := by omega
    have hN : 2 * N₀ ≤ K := by omega
    have h1 : 1 ≤ K := by omega
    have hX : 2 ≤ X := Nat.le_floor (by exact_mod_cast hx)
    have hmin : 2 * r * K ≤ X := Nat.mul_div_le X _
    have hmax : X < 2 * r * (K + 1) := Nat.lt_mul_div_succ X (by omega)
    have hrat := cut_ratio hr ha hC hc hd hN hk hX hmax h1
    have hy : 0 < (cut A K).card := by
      have hl := cut_lower ha hc hN
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, zero_pow (by omega : r ≠ 0)] at hl
      omega
    have hnat := enlarge_moment ha hr hk hmin hb
    have hreal : (∑ n ∈ Icc 0 X, (repCountNatSet r B n : ℝ) ^ 2) * (cut A K).card ≤
        (W : ℝ) * (cut A (X + r * a)).card *
          ∑ t ∈ Icc 1 X, (repCountSet r A t : ℝ) ^ 2 := by
      unfold W
      exact_mod_cast hnat
    have hU : U ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (cut A K).card by exact_mod_cast hy)
    refine hreal.trans ?_
    calc _
      _ ≤ (W : ℝ) * (C * (10 * r) * (cut A K).card) * (C * x * L x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrat (by positivity)) (hm x hx)
          (by positivity) (by positivity)
      _ = U * x * L x * (cut A K).card := by unfold U; ring
      _ ≤ _ := by gcongr
  · intro x hx
    letI := Classical.decPred (· ∈ B)
    have hsub : (Icc 0 ⌊x⌋₊).filter (· ∈ B) ⊆ cut A ⌊x⌋₊ ∪ range (N₀ + 1) := by
      intro b h
      obtain ⟨hu,hm'⟩ := mem_filter.mp h
      rcases (hB b).mp hm' with h' | h'
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha _ h', (mem_Icc.mp hu).2⟩, h'⟩)
      · exact mem_union_right _ (mem_range.mpr (by omega))
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range] at hle
    have hp : 1 ≤ x ^ ((1 : ℝ) / r) := Real.one_le_rpow hx (by positivity)
    refine (Nat.cast_le (α := ℝ)).mpr hle |>.trans ?_
    rw [Nat.cast_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hV (by positivity))
    unfold V
    rw [add_mul]
    exact add_le_add (hd x hx) (le_mul_of_one_le_right (by positivity) hp)

end Erdos1192
