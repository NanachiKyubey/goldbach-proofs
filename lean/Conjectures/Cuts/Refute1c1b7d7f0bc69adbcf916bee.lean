import Mathlib

open Real Finset
open scoped Nat.Prime

namespace RefuteShortWindow

/-! ## Combinatorics of the Goldbach representation count -/

def gbRep (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card

def gbPairs (V : Finset ℕ) : Finset (ℕ × ℕ) :=
  V.biUnion fun m =>
    ((Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).image
      (fun p => (p, m - p))

lemma inj_pair (m : ℕ) : Function.Injective (fun p : ℕ => (p, m - p)) :=
  fun a b h => (Prod.mk.inj h).1

lemma card_gbPairs (V : Finset ℕ) : (gbPairs V).card = ∑ m ∈ V, gbRep m := by
  rw [gbPairs, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.card_image_of_injective _ (inj_pair m)]
    rfl
  · intro m hm m' hm' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_image] at hx hx'
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨p', hp', heq⟩ := hx'
    rw [Finset.mem_filter, Finset.mem_range] at hp hp'
    obtain ⟨hpm, -, -⟩ := hp
    obtain ⟨hpm', -, -⟩ := hp'
    have h1 : p = p' := (Prod.mk.inj heq).1.symm
    have h2 : m - p = m' - p' := (Prod.mk.inj heq).2.symm
    have h3 : m = p + (m - p) := by omega
    have h4 : m' = p' + (m' - p') := by omega
    exact hne (by omega)

lemma gbPairs_subset (V : Finset ℕ) (K : ℕ) (hV : ∀ m ∈ V, m ≤ K) :
    gbPairs V ⊆ Nat.primesLE K ×ˢ Nat.primesLE K := by
  intro x hx
  rw [gbPairs, Finset.mem_biUnion] at hx
  obtain ⟨m, hm, hx⟩ := hx
  rw [Finset.mem_image] at hx
  obtain ⟨p, hp, heq⟩ := hx
  rw [Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨hpm, hpr, hpr2⟩ := hp
  have hK : m ≤ K := hV m hm
  have hx1 : x.1 = p := by simpa using (congrArg Prod.fst heq).symm
  have hx2 : x.2 = m - p := by simpa using (congrArg Prod.snd heq).symm
  rw [Finset.mem_product, hx1, hx2, Nat.mem_primesLE, Nat.mem_primesLE]
  refine ⟨⟨by omega, hpr⟩, ⟨by omega, hpr2⟩⟩

lemma sum_gbRep_le (V : Finset ℕ) (K : ℕ) (hV : ∀ m ∈ V, m ≤ K) :
    (∑ m ∈ V, gbRep m) ≤ (Nat.primeCounting K) ^ 2 := by
  calc ∑ m ∈ V, gbRep m = (gbPairs V).card := (card_gbPairs V).symm
    _ ≤ (Nat.primesLE K ×ˢ Nat.primesLE K).card := Finset.card_le_card (gbPairs_subset V K hV)
    _ = (Nat.primeCounting K) ^ 2 := by
        rw [Finset.card_product, Nat.primesLE_card_eq_primeCounting, sq]

lemma card_gbPairs_ge (V : Finset ℕ) (K : ℕ)
    (hV : ∀ p q, p ≤ K → q ≤ K → Nat.Prime p → Nat.Prime q → p ≠ 2 → q ≠ 2 → p + q ∈ V) :
    ((Nat.primesLE K).filter (· ≠ 2)).card ^ 2 ≤ ∑ m ∈ V, gbRep m := by
  have hsub : (Nat.primesLE K).filter (· ≠ 2) ×ˢ (Nat.primesLE K).filter (· ≠ 2) ⊆ gbPairs V := by
    intro x hx
    rw [Finset.mem_product, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_filter,
      Nat.mem_primesLE] at hx
    rcases x with ⟨p, q⟩
    obtain ⟨⟨hp1, hne1⟩, ⟨hp2, hne2⟩⟩ := hx
    have hm : p + q ∈ V := hV p q hp1.1 hp2.1 hp1.2 hp2.2 hne1 hne2
    rw [gbPairs, Finset.mem_biUnion]
    refine ⟨p + q, hm, ?_⟩
    rw [Finset.mem_image]
    refine ⟨p, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, hp1.2, ?_⟩
      have hq : p + q - p = q := by omega
      rw [hq]; exact hp2.2
    · have hq : p + q - p = q := by omega
      rw [hq]
  calc ((Nat.primesLE K).filter (· ≠ 2)).card ^ 2
      = ((Nat.primesLE K).filter (· ≠ 2) ×ˢ (Nat.primesLE K).filter (· ≠ 2)).card := by
        rw [Finset.card_product, sq]
    _ ≤ (gbPairs V).card := Finset.card_le_card hsub
    _ = ∑ m ∈ V, gbRep m := card_gbPairs V

/-! ## The windows -/

def W (N : ℕ) : Finset ℕ := (Finset.Icc 0 N).filter (fun m => 4 ≤ m ∧ Even m)

def Bset (M : ℕ) : Finset ℕ := (Finset.Icc 0 M).filter (fun m => 4 ≤ m ∧ Even m)

lemma Bset_subset_W {M N : ℕ} (h : M ≤ N) : Bset M ⊆ W N := by
  intro x hx
  simp only [Bset, W, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
  exact ⟨⟨hx.1.1, hx.1.2.trans h⟩, hx.2⟩

lemma card_Bset_ge {M : ℕ} (hM : 4 ≤ M) : M / 2 - 1 ≤ (Bset M).card := by
  have hsub : (Finset.Icc 0 (M / 2 - 2)).image (fun j => 2 * j + 4) ⊆ Bset M := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [Finset.mem_Icc] at hj
    simp only [Bset, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
    exact ⟨j + 2, by ring⟩
  have hinj0 : ∀ a b : ℕ, 2 * a + 4 = 2 * b + 4 → a = b := by intro a b h; omega
  have hinj : Function.Injective (fun j : ℕ => 2 * j + 4) := hinj0
  calc M / 2 - 1 = (Finset.Icc 0 (M / 2 - 2)).card := by rw [Nat.card_Icc]; omega
    _ = ((Finset.Icc 0 (M / 2 - 2)).image (fun j => 2 * j + 4)).card := by
        rw [Finset.card_image_of_injective _ hinj]
    _ ≤ (Bset M).card := Finset.card_le_card hsub

lemma card_Bset_le (M : ℕ) : (Bset M).card ≤ M + 1 := by
  calc (Bset M).card ≤ (Finset.Icc 0 M).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = M + 1 := by rw [Nat.card_Icc]; omega

lemma card_W_le (N : ℕ) : (W N).card ≤ N + 1 := by
  calc (W N).card ≤ (Finset.Icc 0 N).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = N + 1 := by rw [Nat.card_Icc]; omega

lemma card_W_pos {N : ℕ} (hN : 4 ≤ N) : 0 < (W N).card := by
  refine Finset.card_pos.mpr ⟨4, ?_⟩
  simp only [W, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by omega, hN⟩, le_rfl, ⟨2, by ring⟩⟩

/-! ## Variance lower bound -/

lemma variance_bound (Wv B : Finset ℕ) (f : ℕ → ℝ) (hB : B ⊆ Wv)
    (hBpos : 0 < (B.card : ℝ)) :
    ((∑ m ∈ B, f m) - (B.card : ℝ) * ((∑ x ∈ Wv, f x) / (Wv.card : ℝ))) ^ 2 / (B.card : ℝ) ≤
      ∑ m ∈ Wv, (f m - (∑ x ∈ Wv, f x) / (Wv.card : ℝ)) ^ 2 := by
  set μ : ℝ := (∑ x ∈ Wv, f x) / (Wv.card : ℝ)
  have h1 : ∑ m ∈ B, (f m - μ) ^ 2 ≤ ∑ m ∈ Wv, (f m - μ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hB (fun i _ _ => sq_nonneg _)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq B (fun m => f m - μ) (fun _ => (1 : ℝ))
  have h3 : ∑ m ∈ B, (f m - μ) * 1 = ∑ m ∈ B, f m - (B.card : ℝ) * μ := by
    simp only [mul_one, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have h4 : ∑ _m ∈ B, (1 : ℝ) ^ 2 = (B.card : ℝ) := by simp
  rw [h3, h4] at h2
  have h5 : ((∑ m ∈ B, f m) - (B.card : ℝ) * μ) ^ 2 / (B.card : ℝ) ≤
      ∑ m ∈ B, (f m - μ) ^ 2 := by
    rw [div_le_iff₀ hBpos]
    linarith
  exact h5.trans h1

/-! ## Logarithm bounds -/

lemma log_le_four_sqrt_sqrt {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ 4 * Real.sqrt (Real.sqrt u) := by
  have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    have := Real.log_sqrt (by linarith : 0 ≤ u)
    linarith
  have h2 : Real.log (Real.sqrt u) ≤ Real.sqrt u := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < u))
    linarith
  have h3 : Real.log (Real.sqrt u) = 2 * Real.log (Real.sqrt (Real.sqrt u)) := by
    have := Real.log_sqrt (Real.sqrt_nonneg u)
    linarith
  have h4 : Real.log (Real.sqrt (Real.sqrt u)) ≤ Real.sqrt (Real.sqrt u) := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith : 0 < u)))
    linarith
  linarith


/-! ## The main lower bound: the empirical variance over `[0,N]` is a positive fraction -/

set_option maxHeartbeats 2000000 in
lemma main_lower (N : ℕ) (hN : 2 ^ 48 ≤ N) :
    (1 : ℝ) / 2 ^ 45 * ((W N).card : ℝ) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) ^ 2 ≤
      ∑ m ∈ W N, ((gbRep m : ℝ) -
        (∑ x ∈ W N, (gbRep x : ℝ)) / ((W N).card : ℝ)) ^ 2 := by
  have hu48 : (281474976710656 : ℝ) ≤ (N : ℝ) := by
    have h1 : ((2 ^ 48 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    have h2 : ((2 ^ 48 : ℕ) : ℝ) = (281474976710656 : ℝ) := by norm_num
    linarith
  have hu1 : 1 < (N : ℝ) := by linarith
  have hu0 : 0 ≤ (N : ℝ) := by linarith
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hu1
  have hLne : Real.log (N : ℝ) ≠ 0 := ne_of_gt hLpos
  have hL33 : 33 ≤ Real.log (N : ℝ) := by
    have h48 : (2 : ℝ) ^ 48 ≤ (N : ℝ) := by
      have : (2 : ℝ) ^ 48 = (281474976710656 : ℝ) := by norm_num
      linarith
    have h : Real.log ((2 : ℝ) ^ 48) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) h48
    rw [Real.log_pow] at h
    push_cast at h
    have h2 : (0.6931 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith
  have hsq1 : (16777216 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hu0]
    have : (16777216 : ℝ) ^ 2 = (281474976710656 : ℝ) := by norm_num
    linarith
  have hsq2 : (4096 : ℝ) ≤ Real.sqrt (Real.sqrt (N : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]
    have : (4096 : ℝ) ^ 2 = (16777216 : ℝ) := by norm_num
    linarith
  have hsq3 : Real.sqrt (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) / 4096 := by
    have h : Real.sqrt (N : ℝ) = Real.sqrt (Real.sqrt (N : ℝ)) ^ 2 :=
      (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
    nlinarith
  have hsq4 : Real.sqrt (N : ℝ) ≤ (N : ℝ) / 16777216 := by
    have h : (N : ℝ) = Real.sqrt (N : ℝ) ^ 2 := (Real.sq_sqrt hu0).symm
    nlinarith
  have hL4 : Real.log (N : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (N : ℝ)) :=
    log_le_four_sqrt_sqrt hu1.le
  have hLsq : Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) / 1024 := by linarith
  have hL34 : Real.log (N : ℝ) ≤ (N : ℝ) / 17179869184 := by
    have h : Real.sqrt (Real.sqrt (N : ℝ)) ≤ (N : ℝ) / 68719476736 := by
      have h2 : Real.sqrt (N : ℝ) / 4096 ≤ ((N : ℝ) / 16777216) / 4096 :=
        div_le_div_of_nonneg_right hsq4 (by norm_num)
      have h3 : ((N : ℝ) / 16777216) / 4096 = (N : ℝ) / 68719476736 := by ring
      linarith
    linarith
  -- the half window
  have hK4 : 4 ≤ N / 2 := by omega
  have hKle : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.div_le_self N 2)
  have hKge : (N : ℝ) / 4 ≤ ((N / 2 : ℕ) : ℝ) := by
    have h : N ≤ 2 * (N / 2) + 1 := by omega
    have h' : ((N : ℕ) : ℝ) ≤ ((2 * (N / 2) + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h
    have h'' : ((2 * (N / 2) + 1 : ℕ) : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + 1 := by
      push_cast; ring
    linarith
  have hlogK : Real.log ((N / 2 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) hKle
  have hlogKpos : 0 < Real.log ((N / 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N / 2 by omega))
  have hcheb : ((N / 2 : ℕ) : ℝ) * Real.log 2 / Real.log ((N / 2 : ℕ) : ℝ) ≤
      (Nat.primeCounting (N / 2) : ℝ) := Chebyshev.pi_ge_of_four_le hK4
  have hpi : (0.1725 : ℝ) * (N : ℝ) / Real.log (N : ℝ) ≤
      (Nat.primeCounting (N / 2) : ℝ) := by
    have hlog2 : (0.6931 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hA : (0.1725 : ℝ) * (N : ℝ) ≤ ((N / 2 : ℕ) : ℝ) * 0.6931 := by linarith
    have hB : ((N / 2 : ℕ) : ℝ) * 0.6931 ≤ ((N / 2 : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    have h1 : (0.1725 : ℝ) * (N : ℝ) ≤ ((N / 2 : ℕ) : ℝ) * Real.log 2 := le_trans hA hB
    have h2 : (0.1725 : ℝ) * (N : ℝ) / Real.log (N : ℝ) ≤
        ((N / 2 : ℕ) : ℝ) * Real.log 2 / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hLpos)
    calc (0.1725 : ℝ) * (N : ℝ) / Real.log (N : ℝ)
        ≤ ((N / 2 : ℕ) : ℝ) * Real.log 2 / Real.log (N : ℝ) := h2
      _ ≤ ((N / 2 : ℕ) : ℝ) * Real.log 2 / Real.log ((N / 2 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogKpos hlogK
      _ ≤ (Nat.primeCounting (N / 2) : ℝ) := hcheb
  have hpi1mul : (0.15 : ℝ) * (N : ℝ) ≤
      ((Nat.primeCounting (N / 2) : ℝ) - 1) * Real.log (N : ℝ) := by
    have hkey : Real.log (N : ℝ) ≤ 0.0225 * (N : ℝ) := by linarith
    have hpi' : (0.1725 : ℝ) * (N : ℝ) ≤
        (Nat.primeCounting (N / 2) : ℝ) * Real.log (N : ℝ) := by
      rw [div_le_iff₀ hLpos] at hpi; exact hpi
    rw [sub_mul, one_mul]
    linarith
  have hpi1 : (0.15 : ℝ) * (N : ℝ) / Real.log (N : ℝ) ≤
      (Nat.primeCounting (N / 2) : ℝ) - 1 := by
    rw [div_le_iff₀ hLpos]
    exact hpi1mul
  -- the small part of the window
  have hM4 : 4 ≤ N / 1048576 := by omega
  have hMle : ((N / 1048576 : ℕ) : ℝ) ≤ (N : ℝ) / 1048576 := by
    have h : 1048576 * (N / 1048576) ≤ N := by omega
    have h' : ((1048576 * (N / 1048576) : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h
    have h'' : ((1048576 * (N / 1048576) : ℕ) : ℝ) = (1048576 : ℝ) * ((N / 1048576 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hMge : (N : ℝ) / 2097152 ≤ ((N / 1048576 : ℕ) : ℝ) := by
    have h : N < 1048576 * (N / 1048576 + 1) := by omega
    have h' : ((N : ℕ) : ℝ) < ((1048576 * (N / 1048576 + 1) : ℕ) : ℝ) := by exact_mod_cast h
    have h'' : ((1048576 * (N / 1048576 + 1) : ℕ) : ℝ) =
        (1048576 : ℝ) * (((N / 1048576 : ℕ) : ℝ) + 1) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linarith
  have hM1 : 1 < ((N / 1048576 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < N / 1048576 by omega)
  have hpiM : (Nat.primeCounting (N / 1048576) : ℝ) ≤
      7 * (N : ℝ) / (1048576 * Real.log (N : ℝ)) := by
    have h1 := Chebyshev.pi_le_log4_mul_div (x := ((N / 1048576 : ℕ) : ℝ)) hM1
    rw [Nat.floor_natCast] at h1
    have hlog4 : Real.log 4 ≤ 1.4 := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [h4, Real.log_pow]; push_cast; ring
      linarith [Real.log_two_lt_d9]
    have hlog2M : Real.log (2097152 : ℝ) = 21 * Real.log 2 := by
      have : (2097152 : ℝ) = 2 ^ 21 := by norm_num
      rw [this, Real.log_pow]; push_cast; ring
    have hlogM : Real.log (N : ℝ) - 21 * Real.log 2 ≤
        Real.log ((N / 1048576 : ℕ) : ℝ) := by
      have h : Real.log ((N : ℝ) / 2097152) ≤ Real.log ((N / 1048576 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) hMge
      rw [Real.log_div (by positivity) (by positivity)] at h
      rw [hlog2M] at h
      linarith
    have hlogsqrtM : Real.log (N : ℝ) / 4 ≤
        Real.log (Real.sqrt ((N / 1048576 : ℕ) : ℝ)) := by
      have hs : Real.log (Real.sqrt ((N / 1048576 : ℕ) : ℝ)) =
          Real.log ((N / 1048576 : ℕ) : ℝ) / 2 :=
        Real.log_sqrt (by positivity)
      have h21 : 21 * Real.log 2 ≤ Real.log (N : ℝ) / 2 := by
        have : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
        linarith
      linarith
    have hsqrtM : Real.sqrt ((N / 1048576 : ℕ) : ℝ) ≤
        (N : ℝ) / (1048576 * Real.log (N : ℝ)) := by
      have hs : Real.sqrt ((N / 1048576 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) / 1024 := by
        calc Real.sqrt ((N / 1048576 : ℕ) : ℝ) ≤ Real.sqrt ((N : ℝ) / 1048576) :=
              Real.sqrt_le_sqrt hMle
          _ = Real.sqrt (N : ℝ) / Real.sqrt (1048576 : ℝ) := by
              rw [Real.sqrt_div (by norm_num)]
          _ = Real.sqrt (N : ℝ) / 1024 := by
              have hsq : Real.sqrt (1048576 : ℝ) = 1024 := by
                have : (1048576 : ℝ) = 1024 ^ 2 := by norm_num
                rw [this, Real.sqrt_sq (by norm_num)]
              rw [hsq]
      have key : Real.log (N : ℝ) * Real.sqrt (N : ℝ) ≤ (N : ℝ) / 1024 := by
        have h1 : Real.log (N : ℝ) * Real.sqrt (N : ℝ) ≤
            (Real.sqrt (N : ℝ) / 1024) * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_right hLsq (Real.sqrt_nonneg _)
        have hmul : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hu0
        linarith
      calc Real.sqrt ((N / 1048576 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) / 1024 := hs
        _ ≤ (N : ℝ) / (1048576 * Real.log (N : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]
            have hstep : Real.sqrt (N : ℝ) / 1024 * ((1048576 : ℝ) * Real.log (N : ℝ)) =
                1024 * (Real.log (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
            rw [hstep]
            linarith
    have ha : Real.log 4 * ((N / 1048576 : ℕ) : ℝ) ≤ 1.4 * ((N : ℝ) / 1048576) :=
      mul_le_mul hlog4 hMle (by positivity) (by positivity)
    have hd : Real.log 4 * ((N / 1048576 : ℕ) : ℝ) /
        Real.log (Real.sqrt ((N / 1048576 : ℕ) : ℝ)) ≤
        1.4 * ((N : ℝ) / 1048576) / (Real.log (N : ℝ) / 4) := by
      calc Real.log 4 * ((N / 1048576 : ℕ) : ℝ) /
            Real.log (Real.sqrt ((N / 1048576 : ℕ) : ℝ))
          ≤ Real.log 4 * ((N / 1048576 : ℕ) : ℝ) / (Real.log (N : ℝ) / 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlogsqrtM
        _ ≤ 1.4 * ((N : ℝ) / 1048576) / (Real.log (N : ℝ) / 4) :=
            div_le_div_of_nonneg_right ha (by positivity)
    calc (Nat.primeCounting (N / 1048576) : ℝ)
        ≤ Real.log 4 * ((N / 1048576 : ℕ) : ℝ) /
            Real.log (Real.sqrt ((N / 1048576 : ℕ) : ℝ)) +
            Real.sqrt ((N / 1048576 : ℕ) : ℝ) := h1
      _ ≤ 1.4 * ((N : ℝ) / 1048576) / (Real.log (N : ℝ) / 4) +
            (N : ℝ) / (1048576 * Real.log (N : ℝ)) := add_le_add hd hsqrtM
      _ ≤ 7 * (N : ℝ) / (1048576 * Real.log (N : ℝ)) := by
          have heq : 1.4 * ((N : ℝ) / 1048576) / (Real.log (N : ℝ) / 4) =
              5.6 * (N : ℝ) / (1048576 * Real.log (N : ℝ)) := by field_simp <;> ring
          have hA : 5.6 * (N : ℝ) / (1048576 * Real.log (N : ℝ)) ≤
              6 * (N : ℝ) / (1048576 * Real.log (N : ℝ)) :=
            div_le_div_of_nonneg_right
              (by linarith : (5.6 : ℝ) * (N : ℝ) ≤ 6 * (N : ℝ)) (by positivity)
          calc 1.4 * ((N : ℝ) / 1048576) / (Real.log (N : ℝ) / 4) +
                (N : ℝ) / (1048576 * Real.log (N : ℝ))
              = 5.6 * (N : ℝ) / (1048576 * Real.log (N : ℝ)) +
                (N : ℝ) / (1048576 * Real.log (N : ℝ)) := by rw [heq]
            _ ≤ 6 * (N : ℝ) / (1048576 * Real.log (N : ℝ)) +
                (N : ℝ) / (1048576 * Real.log (N : ℝ)) := add_le_add_left hA _
            _ = 7 * (N : ℝ) / (1048576 * Real.log (N : ℝ)) := by ring
  -- sums over the windows
  have hSge : (0.15 * (N : ℝ) / Real.log (N : ℝ)) ^ 2 ≤ ∑ m ∈ W N, (gbRep m : ℝ) := by
    have hcard : ((Nat.primesLE (N / 2)).filter (· ≠ 2)).card ^ 2 ≤ ∑ m ∈ W N, gbRep m := by
      apply card_gbPairs_ge
      intro p q hp hq hpr hqr hne1 hne2
      simp only [W, Finset.mem_filter, Finset.mem_Icc]
      have hp3 : 3 ≤ p := by have := Nat.Prime.two_le hpr; omega
      have hq3 : 3 ≤ q := by have := Nat.Prime.two_le hqr; omega
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      have hoddp : Odd p := Nat.Prime.odd_of_ne_two hpr hne1
      have hoddq : Odd q := Nat.Prime.odd_of_ne_two hqr hne2
      refine ⟨(p + q) / 2, ?_⟩
      obtain ⟨a, ha⟩ := hoddp
      obtain ⟨b, hb⟩ := hoddq
      omega
    have hpi_le : Nat.primeCounting (N / 2) ≤
        ((Nat.primesLE (N / 2)).filter (· ≠ 2)).card + 1 := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      have hsub : Nat.primesLE (N / 2) ⊆
          insert 2 ((Nat.primesLE (N / 2)).filter (· ≠ 2)) := by
        intro x hx
        rw [Finset.mem_insert]
        by_cases h : x = 2
        · exact Or.inl h
        · right; rw [Finset.mem_filter]; exact ⟨hx, h⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp)] at this
      omega
    have hcast : (Nat.primeCounting (N / 2) : ℝ) ≤
        (((Nat.primesLE (N / 2)).filter (· ≠ 2)).card : ℝ) + 1 := by
      exact_mod_cast hpi_le
    have hx : (0.15 : ℝ) * (N : ℝ) / Real.log (N : ℝ) ≤
        (((Nat.primesLE (N / 2)).filter (· ≠ 2)).card : ℝ) := by linarith
    have hcardR : (((Nat.primesLE (N / 2)).filter (· ≠ 2)).card : ℝ) ^ 2 ≤
        ∑ m ∈ W N, (gbRep m : ℝ) := by
      exact_mod_cast hcard
    exact (pow_le_pow_left₀ (by positivity) hx 2).trans hcardR
  have hSB : ∑ m ∈ Bset (N / 1048576), (gbRep m : ℝ) ≤
      49 * (N : ℝ) ^ 2 / (1099511627776 * Real.log (N : ℝ) ^ 2) := by
    have h1 : ∑ m ∈ Bset (N / 1048576), gbRep m ≤ (Nat.primeCounting (N / 1048576)) ^ 2 :=
      sum_gbRep_le (Bset (N / 1048576)) (N / 1048576) (fun m hm => by
        simp only [Bset, Finset.mem_filter, Finset.mem_Icc] at hm; omega)
    calc ∑ m ∈ Bset (N / 1048576), (gbRep m : ℝ)
        = ((∑ m ∈ Bset (N / 1048576), gbRep m : ℕ) : ℝ) := by rw [Nat.cast_sum]
      _ ≤ (Nat.primeCounting (N / 1048576) : ℝ) ^ 2 := by exact_mod_cast h1
      _ ≤ (7 * (N : ℝ) / (1048576 * Real.log (N : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hpiM 2
      _ = 49 * (N : ℝ) ^ 2 / (1099511627776 * Real.log (N : ℝ) ^ 2) := by ring
  -- cardinality bounds
  have hBcard_ge : (N : ℝ) / 8388608 ≤ ((Bset (N / 1048576)).card : ℝ) := by
    have h := card_Bset_ge hM4
    have h1 : (((N / 1048576) / 2 - 1 : ℕ) : ℝ) ≤ ((Bset (N / 1048576)).card : ℝ) :=
      Nat.cast_le.mpr h
    have h2 : ((N / 1048576 : ℕ) : ℝ) / 2 - 2 ≤ (((N / 1048576) / 2 - 1 : ℕ) : ℝ) := by
      have hle : ((N / 1048576 : ℕ) : ℝ) ≤ 2 * (((N / 1048576) / 2 : ℕ) : ℝ) + 1 := by
        have h : N / 1048576 ≤ 2 * ((N / 1048576) / 2) + 1 := by omega
        have h' : ((N / 1048576 : ℕ) : ℝ) ≤ ((2 * ((N / 1048576) / 2) + 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr h
        have h'' : ((2 * ((N / 1048576) / 2) + 1 : ℕ) : ℝ) =
            2 * (((N / 1048576) / 2 : ℕ) : ℝ) + 1 := by push_cast; ring
        linarith
      have hsub : (((N / 1048576) / 2 - 1 : ℕ) : ℝ) = (((N / 1048576) / 2 : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hsub]
      linarith
    linarith
  have hBcard_le : ((Bset (N / 1048576)).card : ℝ) ≤ (N : ℝ) / 524288 := by
    have h := card_Bset_le (N / 1048576)
    have h1 : ((Bset (N / 1048576)).card : ℝ) ≤
        (((N / 1048576 : ℕ) + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h
    have h2 : (((N / 1048576 : ℕ) + 1 : ℕ) : ℝ) = ((N / 1048576 : ℕ) : ℝ) + 1 := by
      push_cast; ring
    linarith
  have hk_le : ((W N).card : ℝ) ≤ 2 * (N : ℝ) := by
    have h := card_W_le N
    have h1 : ((W N).card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h
    have h2 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    linarith
  have hk_pos : 0 < ((W N).card : ℝ) := by
    exact_mod_cast card_W_pos (by omega : 4 ≤ N)
  have hBpos : 0 < ((Bset (N / 1048576)).card : ℝ) := by linarith
  -- the mean over the whole window
  have hmu : 0.01125 * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤
      (∑ x ∈ W N, (gbRep x : ℝ)) / ((W N).card : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    calc 0.01125 * (N : ℝ) / Real.log (N : ℝ) ^ 2 * ((W N).card : ℝ)
        ≤ 0.01125 * (N : ℝ) / Real.log (N : ℝ) ^ 2 * (2 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hk_le (by positivity)
      _ = (0.15 * (N : ℝ) / Real.log (N : ℝ)) ^ 2 := by ring
      _ ≤ ∑ x ∈ W N, (gbRep x : ℝ) := hSge
  have hD : (N : ℝ) ^ 2 / (2147483648 * Real.log (N : ℝ) ^ 2) ≤
      ((Bset (N / 1048576)).card : ℝ) *
          ((∑ x ∈ W N, (gbRep x : ℝ)) / ((W N).card : ℝ)) -
        ∑ m ∈ Bset (N / 1048576), (gbRep m : ℝ) := by
    have hprod : (N : ℝ) / 8388608 * (0.01125 * (N : ℝ) / Real.log (N : ℝ) ^ 2) ≤
        ((Bset (N / 1048576)).card : ℝ) *
          ((∑ x ∈ W N, (gbRep x : ℝ)) / ((W N).card : ℝ)) :=
      mul_le_mul hBcard_ge hmu (by positivity) (by positivity)
    have hconst : (1 : ℝ) / 2147483648 ≤ 0.01125 / 8388608 - 49 / 1099511627776 := by norm_num
    have hid : (N : ℝ) / 8388608 * (0.01125 * (N : ℝ) / Real.log (N : ℝ) ^ 2) -
        49 * (N : ℝ) ^ 2 / (1099511627776 * Real.log (N : ℝ) ^ 2) =
        (N : ℝ) ^ 2 / Real.log (N : ℝ) ^ 2 *
          (0.01125 / 8388608 - 49 / 1099511627776) := by
      field_simp <;> ring
    have hmul : (N : ℝ) ^ 2 / (2147483648 * Real.log (N : ℝ) ^ 2) ≤
        (N : ℝ) ^ 2 / Real.log (N : ℝ) ^ 2 *
          (0.01125 / 8388608 - 49 / 1099511627776) := by
      have hnn : 0 ≤ (N : ℝ) ^ 2 / Real.log (N : ℝ) ^ 2 := by positivity
      have hrew : (N : ℝ) ^ 2 / (2147483648 * Real.log (N : ℝ) ^ 2) =
          (N : ℝ) ^ 2 / Real.log (N : ℝ) ^ 2 * (1 / 2147483648) := by field_simp <;> ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hconst hnn
    linarith
  -- assemble
  have hvar := variance_bound (W N) (Bset (N / 1048576)) (fun m => (gbRep m : ℝ))
    (Bset_subset_W (by omega)) hBpos
  have hsqD : ((N : ℝ) ^ 2 / (2147483648 * Real.log (N : ℝ) ^ 2)) ^ 2 ≤
      (((Bset (N / 1048576)).card : ℝ) *
          ((∑ x ∈ W N, (gbRep x : ℝ)) / ((W N).card : ℝ)) -
        ∑ m ∈ Bset (N / 1048576), (gbRep m : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hD 2
  have hdiv : ((N : ℝ) ^ 2 / (2147483648 * Real.log (N : ℝ) ^ 2)) ^ 2 / ((N : ℝ) / 524288) ≤
      ((N : ℝ) ^ 2 / (2147483648 * Real.log (N : ℝ) ^ 2)) ^ 2 /
        ((Bset (N / 1048576)).card : ℝ) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hBpos hBcard_le
  have heq : ((N : ℝ) ^ 2 / (2147483648 * Real.log (N : ℝ) ^ 2)) ^ 2 / ((N : ℝ) / 524288) =
      (N : ℝ) ^ 3 / (8796093022208 * Real.log (N : ℝ) ^ 4) := by
    field_simp <;> ring
  have hLHS : (N : ℝ) ^ 3 / (8796093022208 * Real.log (N : ℝ) ^ 4) ≤
      ∑ m ∈ W N, ((gbRep m : ℝ) -
        (∑ x ∈ W N, (gbRep x : ℝ)) / ((W N).card : ℝ)) ^ 2 := by
    have hsq' : (((Bset (N / 1048576)).card : ℝ) *
          ((∑ x ∈ W N, (gbRep x : ℝ)) / ((W N).card : ℝ)) -
        ∑ m ∈ Bset (N / 1048576), (gbRep m : ℝ)) ^ 2 =
      ((∑ m ∈ Bset (N / 1048576), (gbRep m : ℝ)) -
        ((Bset (N / 1048576)).card : ℝ) *
          ((∑ x ∈ W N, (gbRep x : ℝ)) / ((W N).card : ℝ))) ^ 2 := by ring
    have hstep : ((N : ℝ) ^ 2 / (2147483648 * Real.log (N : ℝ) ^ 2)) ^ 2 /
        ((Bset (N / 1048576)).card : ℝ) ≤
        (((Bset (N / 1048576)).card : ℝ) *
            ((∑ x ∈ W N, (gbRep x : ℝ)) / ((W N).card : ℝ)) -
          ∑ m ∈ Bset (N / 1048576), (gbRep m : ℝ)) ^ 2 /
          ((Bset (N / 1048576)).card : ℝ) :=
      div_le_div_of_nonneg_right hsqD (le_of_lt hBpos)
    calc (N : ℝ) ^ 3 / (8796093022208 * Real.log (N : ℝ) ^ 4)
        = ((N : ℝ) ^ 2 / (2147483648 * Real.log (N : ℝ) ^ 2)) ^ 2 /
            ((N : ℝ) / 524288) := heq.symm
      _ ≤ ((N : ℝ) ^ 2 / (2147483648 * Real.log (N : ℝ) ^ 2)) ^ 2 /
            ((Bset (N / 1048576)).card : ℝ) := hdiv
      _ ≤ (((Bset (N / 1048576)).card : ℝ) *
              ((∑ x ∈ W N, (gbRep x : ℝ)) / ((W N).card : ℝ)) -
            ∑ m ∈ Bset (N / 1048576), (gbRep m : ℝ)) ^ 2 /
          ((Bset (N / 1048576)).card : ℝ) := hstep
      _ ≤ ∑ m ∈ W N, ((gbRep m : ℝ) -
            (∑ x ∈ W N, (gbRep x : ℝ)) / ((W N).card : ℝ)) ^ 2 := by
          rw [hsq']
          exact hvar
  have hRHS' : (1 : ℝ) / 35184372088832 * ((W N).card : ℝ) *
      ((N : ℝ) / Real.log (N : ℝ) ^ 2) ^ 2 ≤
      (N : ℝ) ^ 3 / (8796093022208 * Real.log (N : ℝ) ^ 4) := by
    have h1 : (1 : ℝ) / 35184372088832 * ((W N).card : ℝ) *
        ((N : ℝ) / Real.log (N : ℝ) ^ 2) ^ 2 ≤
        (1 : ℝ) / 35184372088832 * (2 * (N : ℝ)) *
          ((N : ℝ) / Real.log (N : ℝ) ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk_le (by norm_num)) (sq_nonneg _)
    have h2 : (1 : ℝ) / 35184372088832 * (2 * (N : ℝ)) *
        ((N : ℝ) / Real.log (N : ℝ) ^ 2) ^ 2 =
        (N : ℝ) ^ 3 / (17592186044416 * Real.log (N : ℝ) ^ 4) := by field_simp <;> ring
    have h3 : (N : ℝ) ^ 3 / (17592186044416 * Real.log (N : ℝ) ^ 4) ≤
        (N : ℝ) ^ 3 / (8796093022208 * Real.log (N : ℝ) ^ 4) := by
      have hnn : 0 ≤ (N : ℝ) ^ 3 / Real.log (N : ℝ) ^ 4 := by positivity
      have e1 : (N : ℝ) ^ 3 / (17592186044416 * Real.log (N : ℝ) ^ 4) =
          (N : ℝ) ^ 3 / Real.log (N : ℝ) ^ 4 / 17592186044416 := by ring
      have e2 : (N : ℝ) ^ 3 / (8796093022208 * Real.log (N : ℝ) ^ 4) =
          (N : ℝ) ^ 3 / Real.log (N : ℝ) ^ 4 / 8796093022208 := by ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_left hnn (by norm_num) (by norm_num)
    linarith
  have hRHS : (1 : ℝ) / 2 ^ 45 * ((W N).card : ℝ) *
      ((N : ℝ) / Real.log (N : ℝ) ^ 2) ^ 2 ≤
      (N : ℝ) ^ 3 / (8796093022208 * Real.log (N : ℝ) ^ 4) := by
    have : (1 : ℝ) / 2 ^ 45 = (1 : ℝ) / 35184372088832 := by norm_num
    rw [this]
    exact hRHS'
  exact hRHS.trans hLHS


/-! ## From `main_lower` to the negation of the site statement -/

lemma main_lower_real (N : ℕ) (hN : (2 : ℝ) ^ 48 ≤ (N : ℝ)) :
    (1 : ℝ) / 2 ^ 45 * ((W N).card : ℝ) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) ^ 2 ≤
      ∑ m ∈ W N, ((gbRep m : ℝ) -
        (∑ x ∈ W N, (gbRep x : ℝ)) / ((W N).card : ℝ)) ^ 2 := by
  apply main_lower N
  have h1 : ((2 ^ 48 : ℕ) : ℝ) ≤ (N : ℝ) := by
    have h2 : ((2 ^ 48 : ℕ) : ℝ) = (2 : ℝ) ^ 48 := by norm_num
    linarith
  exact_mod_cast h1

theorem final_negation
    (hmain : ∀ (N : ℕ), (2 : ℝ) ^ 48 ≤ (N : ℝ) →
      (1 : ℝ) / 2 ^ 45 * ((W N).card : ℝ) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) ^ 2 ≤
        ∑ m ∈ W N, ((gbRep m : ℝ) -
          (∑ x ∈ W N, (gbRep x : ℝ)) / ((W N).card : ℝ)) ^ 2) :
    ¬ (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ Finset.Icc (x3 - x4) x3 | (4 : ℕ) ≤ x5 ∧ Even x5};     have x4 : ℕ → ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x4 - x5)}.card;     have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => ∑ x7 ∈ x3 x5 x6, (↑(x4 x7) : ℝ);     have x6 : ℕ → ℝ := fun (x6 : ℕ) => (↑x6 : ℝ) / Real.log (↑x6 : ℝ) ^ (2 : ℕ);     ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ ∃ (x8 : ℕ), ∀ (x9 x10 : ℕ), x8 ≤ x9 → x10 ≤ x9 → (↑x9 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x10 : ℝ) → ∑ x14 ∈ x3 x9 x10, ((↑(x4 x14) : ℝ) - x5 x9 x10 / (↑(x3 x9 x10).card : ℝ)) ^ (2 : ℕ) ≤ (↑(x3 x9 x10).card : ℝ) * x6 x9 ^ (2 : ℕ) * (↑x10 : ℝ) ^ (-x7)) := by
  intro h
  have h1 := h (1 / 100) (by norm_num)
  dsimp only at h1
  obtain ⟨δ, hδ0, hδ1, x8, h8⟩ := h1
  -- a large N dominating 2^48, x8 and 2^(46/δ)
  obtain ⟨N, hN⟩ :=
    exists_nat_gt (max ((2 : ℝ) ^ 48) (max (x8 : ℝ) ((2 : ℝ) ^ (((46 : ℕ) : ℝ) / δ))))
  have hN48 : (2 : ℝ) ^ 48 ≤ (N : ℝ) := (le_max_left _ _).trans hN.le
  have hNx8 : (x8 : ℝ) ≤ (N : ℝ) := (le_max_of_le_right (le_max_left _ _)).trans hN.le
  have hN46 : (2 : ℝ) ^ (((46 : ℕ) : ℝ) / δ) ≤ (N : ℝ) :=
    (le_max_of_le_right (le_max_right _ _)).trans hN.le
  have hx8N : x8 ≤ N := by exact_mod_cast hNx8
  have hN1 : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by norm_num) hN48
  have hN4 : 4 ≤ N := by
    exact_mod_cast (le_trans (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 48) hN48)
  -- 2^46 ≤ N^δ
  have h46 : (2 : ℝ) ^ 46 ≤ (N : ℝ) ^ δ := by
    have hstep : ((2 : ℝ) ^ (((46 : ℕ) : ℝ) / δ)) ^ δ ≤ (N : ℝ) ^ δ :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hN46 hδ0.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      div_mul_cancel₀ ((46 : ℕ) : ℝ) hδ0.ne', Real.rpow_natCast] at hstep
    exact hstep
  -- the window condition holds at x9 = x10 = N
  have hNpow : (N : ℝ) ^ ((7 / 120 : ℝ) + 1 / 100) < (N : ℝ) := by
    have h' := Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num : (7 / 120 : ℝ) + 1 / 100 < 1)
    rwa [Real.rpow_one] at h'
  have hw := h8 N N hx8N le_rfl hNpow
  simp only [Nat.sub_self] at hw
  have hw' : ∑ m ∈ W N, ((gbRep m : ℝ) - (∑ x ∈ W N, (gbRep x : ℝ)) / ((W N).card : ℝ)) ^ 2 ≤
      ((W N).card : ℝ) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) ^ 2 * (N : ℝ) ^ (-δ) := hw
  -- combine with the analytic core
  have hcard : 0 < ((W N).card : ℝ) := by exact_mod_cast card_W_pos hN4
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hE : 0 < (N : ℝ) / Real.log (N : ℝ) ^ 2 := div_pos (by linarith) (sq_pos_of_pos hlog)
  have hpos : 0 < ((W N).card : ℝ) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) ^ 2 :=
    mul_pos hcard (sq_pos_of_pos hE)
  have hle : (1 : ℝ) / 2 ^ 45 * ((W N).card : ℝ) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) ^ 2 ≤
      ((W N).card : ℝ) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) ^ 2 * (N : ℝ) ^ (-δ) :=
    le_trans (hmain N hN48) hw'
  have hle' : ((1 : ℝ) / 2 ^ 45) * (((W N).card : ℝ) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) ^ 2) ≤
      (N : ℝ) ^ (-δ) * (((W N).card : ℝ) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) ^ 2) := by
    have h1' : ((1 : ℝ) / 2 ^ 45) * (((W N).card : ℝ) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) ^ 2) =
        (1 : ℝ) / 2 ^ 45 * ((W N).card : ℝ) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) ^ 2 := by ring
    have h2' : (N : ℝ) ^ (-δ) * (((W N).card : ℝ) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) ^ 2) =
        ((W N).card : ℝ) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) ^ 2 * (N : ℝ) ^ (-δ) := by ring
    rw [h1', h2']
    exact hle
  have hdiv : (1 : ℝ) / 2 ^ 45 ≤ (N : ℝ) ^ (-δ) := le_of_mul_le_mul_right hle' hpos
  have hdiv' : ((2 : ℝ) ^ 45)⁻¹ ≤ ((N : ℝ) ^ δ)⁻¹ := by
    calc ((2 : ℝ) ^ 45)⁻¹ = (1 : ℝ) / (2 : ℝ) ^ 45 := (one_div _).symm
      _ ≤ (N : ℝ) ^ (-δ) := hdiv
      _ = ((N : ℝ) ^ δ)⁻¹ := Real.rpow_neg (by linarith) δ
  have hNδ : (N : ℝ) ^ δ ≤ (2 : ℝ) ^ 45 :=
    (inv_le_inv₀ (by positivity) (Real.rpow_pos_of_pos (by linarith) δ)).mp hdiv'
  -- contradiction
  have hcontra : (2 : ℝ) ^ 46 ≤ (2 : ℝ) ^ 45 := h46.trans hNδ
  have htwo : (2 : ℝ) ^ 46 = 2 * (2 : ℝ) ^ 45 := by
    rw [show (46 : ℕ) = 45 + 1 from rfl, pow_succ, mul_comm]
  have hpos45 : 0 < (2 : ℝ) ^ 45 := by positivity
  linarith

/-- The site lemma `L-goldbach-cut-6434c172f9619743cbbcc84d` is false: this is its negation. -/
theorem not_short_window_power_exceptions :
    ¬ (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ Finset.Icc (x3 - x4) x3 | (4 : ℕ) ≤ x5 ∧ Even x5};     have x4 : ℕ → ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x4 - x5)}.card;     have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => ∑ x7 ∈ x3 x5 x6, (↑(x4 x7) : ℝ);     have x6 : ℕ → ℝ := fun (x6 : ℕ) => (↑x6 : ℝ) / Real.log (↑x6 : ℝ) ^ (2 : ℕ);     ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ ∃ (x8 : ℕ), ∀ (x9 x10 : ℕ), x8 ≤ x9 → x10 ≤ x9 → (↑x9 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x10 : ℝ) → ∑ x14 ∈ x3 x9 x10, ((↑(x4 x14) : ℝ) - x5 x9 x10 / (↑(x3 x9 x10).card : ℝ)) ^ (2 : ℕ) ≤ (↑(x3 x9 x10).card : ℝ) * x6 x9 ^ (2 : ℕ) * (↑x10 : ℝ) ^ (-x7)) :=
  final_negation main_lower_real

end RefuteShortWindow

open RefuteShortWindow in
theorem Conjectures.Cuts.Refute1c1b7d7f0bc69adbcf916bee : ¬ (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ Finset.Icc (x3 - x4) x3 | (4 : ℕ) ≤ x5 ∧ Even x5};     have x4 : ℕ → ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x4 - x5)}.card;     have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => ∑ x7 ∈ x3 x5 x6, (↑(x4 x7) : ℝ);     have x6 : ℕ → ℝ := fun (x6 : ℕ) => (↑x6 : ℝ) / Real.log (↑x6 : ℝ) ^ (2 : ℕ);     ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ ∃ (x8 : ℕ), ∀ (x9 x10 : ℕ), x8 ≤ x9 → x10 ≤ x9 → (↑x9 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x10 : ℝ) → ∑ x14 ∈ x3 x9 x10, ((↑(x4 x14) : ℝ) - x5 x9 x10 / (↑(x3 x9 x10).card : ℝ)) ^ (2 : ℕ) ≤ (↑(x3 x9 x10).card : ℝ) * x6 x9 ^ (2 : ℕ) * (↑x10 : ℝ) ^ (-x7)) := by
  first
  | exact RefuteShortWindow.main_lower_real
  | exact RefuteShortWindow.main_lower
  | exact RefuteShortWindow.not_short_window_power_exceptions
  | exact RefuteShortWindow.final_negation
  | exact RefuteShortWindow.log_le_four_sqrt_sqrt
  | exact RefuteShortWindow.variance_bound
  | exact RefuteShortWindow.card_W_pos
  | exact RefuteShortWindow.card_W_le
  | exact RefuteShortWindow.card_Bset_le
  | exact RefuteShortWindow.card_Bset_ge
  | exact RefuteShortWindow.Bset_subset_W
  | exact RefuteShortWindow.card_gbPairs_ge
