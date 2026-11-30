import Mathlib

open scoped BigOperators
open Nat

namespace RefuteA73

def r (n : ℕ) : ℕ := {p ∈ Finset.range (n + (1 : ℕ)) | Nat.Prime p ∧ Nat.Prime (n - p)}.card

def W (X : ℕ) : Finset ℕ := {n ∈ Finset.Icc (X - X) X | (4 : ℕ) ≤ n ∧ Even n}

noncomputable def x6 (X : ℕ) : ℝ := (X : ℝ) / Real.log (X : ℝ) ^ (2 : ℕ)

noncomputable def energy (X : ℕ) : ℝ :=
  ∑ n ∈ W X, ((r n : ℝ) - (∑ m ∈ W X, (r m : ℝ)) / ((W X).card : ℝ)) ^ (2 : ℕ)

def Wbot (T : ℕ) : Finset ℕ := {n ∈ Finset.Icc 0 (2 * T - 1) | (4 : ℕ) ≤ n ∧ Even n}

def Wtop (T N : ℕ) : Finset ℕ := {n ∈ Finset.Icc (2 * T) (2 * N) | (4 : ℕ) ≤ n ∧ Even n}

lemma even_Icc_eq_image (a b : ℕ) :
    {n ∈ Finset.Icc (2 * a) (2 * b) | Even n} = (Finset.Icc a b).image (fun k => 2 * k) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Nat.even_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, he⟩
    exact ⟨n / 2, ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, by omega⟩

lemma card_image_two (a b : ℕ) (h : a ≤ b) :
    ((Finset.Icc a b).image (fun k => 2 * k)).card = b - a + 1 := by
  rw [Finset.card_image_of_injective _ (fun x y hxy => by omega), Nat.card_Icc]
  omega

lemma card_wtop (T N : ℕ) (hT : 2 ≤ T) (hTN : T ≤ N) : (Wtop T N).card = N - T + 1 := by
  have h : Wtop T N = {n ∈ Finset.Icc (2 * T) (2 * N) | Even n} := by
    ext n
    simp only [Wtop, Finset.mem_filter, Finset.mem_Icc, Nat.even_iff]
    omega
  rw [h, even_Icc_eq_image, card_image_two T N hTN]

lemma card_wbot (T : ℕ) (hT : 3 ≤ T) : (Wbot T).card = T - 2 := by
  have h : Wbot T = {n ∈ Finset.Icc (2 * 2) (2 * (T - 1)) | Even n} := by
    ext n
    simp only [Wbot, Finset.mem_filter, Finset.mem_Icc, Nat.even_iff]
    omega
  rw [h, even_Icc_eq_image, card_image_two 2 (T - 1) (by omega)]
  omega

lemma card_w (N : ℕ) (hN : 2 ≤ N) : (W (2 * N)).card = N - 1 := by
  have h : W (2 * N) = {n ∈ Finset.Icc (2 * 2) (2 * N) | Even n} := by
    ext n
    simp only [W, Finset.mem_filter, Finset.mem_Icc, Nat.even_iff]
    simp only [Nat.sub_self, zero_le, true_and]
    omega
  rw [h, even_Icc_eq_image, card_image_two 2 N hN]
  omega

lemma w_union (T : ℕ) : W (200 * T) = Wbot T ∪ Wtop T (100 * T) := by
  ext n
  simp only [W, Wbot, Wtop, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Nat.even_iff]
  simp only [Nat.sub_self, zero_le, true_and]
  omega

lemma w_disjoint (T : ℕ) : Disjoint (Wbot T) (Wtop T (100 * T)) := by
  rw [Finset.disjoint_left]
  intro n hn1 hn2
  simp only [Wbot, Wtop, Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
  omega

def Sig (s : Finset ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  s.sigma (fun n => (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p)))

lemma card_sig (s : Finset ℕ) : (Sig s).card = ∑ n ∈ s, r n := by
  rw [Sig, Finset.card_sigma]
  rfl

lemma pairs_le_sig_wtop (T N : ℕ) (hT : 4 ≤ T) :
    ((Nat.primesLE N ×ˢ Nat.primesLE N).filter (fun pq => T < pq.1 ∧ T < pq.2)).card ≤
      (Sig (Wtop T N)).card := by
  refine Finset.card_le_card_of_injOn (fun pq => ⟨pq.1 + pq.2, pq.1⟩)
    (fun pq hpq => ?_) (fun a ha b hb hab => ?_)
  · have hpq' := Finset.mem_filter.mp hpq
    have hp := (Finset.mem_product.mp hpq'.1).1
    have hq := (Finset.mem_product.mp hpq'.1).2
    have hpT : T < pq.1 := hpq'.2.1
    have hqT : T < pq.2 := hpq'.2.2
    have hpP : Nat.Prime pq.1 := (Nat.mem_primesLE.mp hp).2
    have hqP : Nat.Prime pq.2 := (Nat.mem_primesLE.mp hq).2
    have hpN : pq.1 ≤ N := (Nat.mem_primesLE.mp hp).1
    have hqN : pq.2 ≤ N := (Nat.mem_primesLE.mp hq).1
    have hodd1 : Odd pq.1 := hpP.odd_of_ne_two (by omega)
    have hodd2 : Odd pq.2 := hqP.odd_of_ne_two (by omega)
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · simp only [Wtop, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, by omega, hodd1.add_odd hodd2⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, hpP, ?_⟩
      rw [Nat.add_sub_cancel_left]
      exact hqP
  · simp only [Sigma.mk.injEq] at hab
    have h21 : a.1 = b.1 := heq_iff_eq.mp hab.2
    have : a.2 = b.2 := by omega
    exact Prod.ext h21 this

lemma sum_wtop_ge (T N : ℕ) (hT : 4 ≤ T) (hTN : T ≤ N) :
    ((Nat.primeCounting N : ℝ) - (Nat.primeCounting T : ℝ)) ^ 2 ≤
      ∑ n ∈ Wtop T N, (r n : ℝ) := by
  have hcard : ((Nat.primesLE N ×ˢ Nat.primesLE N).filter (fun pq => T < pq.1 ∧ T < pq.2)).card =
      (Nat.primeCounting N - Nat.primeCounting T) * (Nat.primeCounting N - Nat.primeCounting T) := by
    have hsplit : (Nat.primesLE N).filter (fun p => T < p) = Nat.primesLE N \ Nat.primesLE T := by
      rw [Finset.sdiff_eq_filter]
      refine Finset.filter_congr (fun p hp => ?_)
      have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
      rw [Nat.mem_primesLE]
      constructor
      · intro hT h
        have := h.1
        omega
      · intro h
        have : ¬ (p ≤ T) := fun hle => h ⟨hle, hpr⟩
        omega
    have hsub : Nat.primesLE T ⊆ Nat.primesLE N := Nat.primesLE_mono hTN
    have h1 : ((Nat.primesLE N).filter (fun p => T < p)).card =
        Nat.primeCounting N - Nat.primeCounting T := by
      rw [hsplit, Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
        Nat.primesLE_card_eq_primeCounting]
    have hprod : (Nat.primesLE N ×ˢ Nat.primesLE N).filter (fun pq => T < pq.1 ∧ T < pq.2) =
        (Nat.primesLE N).filter (fun p => T < p) ×ˢ (Nat.primesLE N).filter (fun p => T < p) := by
      ext ⟨p, q⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨hp, hq⟩, h1, h2⟩
        exact ⟨⟨hp, h1⟩, ⟨hq, h2⟩⟩
      · rintro ⟨⟨hp, h1⟩, ⟨hq, h2⟩⟩
        exact ⟨⟨hp, hq⟩, h1, h2⟩
    rw [hprod, Finset.card_product, h1]
  have hle := pairs_le_sig_wtop T N hT
  rw [hcard] at hle
  rw [card_sig] at hle
  have hmono : Nat.primeCounting T ≤ Nat.primeCounting N := Nat.monotone_primeCounting hTN
  have hle' : ((Nat.primeCounting N - Nat.primeCounting T : ℕ) : ℝ) *
      ((Nat.primeCounting N - Nat.primeCounting T : ℕ) : ℝ) ≤ ∑ n ∈ Wtop T N, (r n : ℝ) := by
    exact_mod_cast hle
  rw [Nat.cast_sub hmono] at hle'
  rw [sq]
  exact hle'

lemma sum_wbot_le (T : ℕ) (hT : 1 ≤ T) :
    ∑ n ∈ Wbot T, (r n : ℝ) ≤ ((Nat.primeCounting (2 * T) : ℝ)) ^ 2 := by
  have h1 : (Sig (Wbot T)).card ≤ (Nat.primesLE (2 * T) ×ˢ Nat.primesLE (2 * T)).card := by
    refine Finset.card_le_card_of_injOn (fun x => (x.2, x.1 - x.2))
      (fun x hx => ?_) (fun a ha b hb hab => ?_)
    · have hx' := Finset.mem_sigma.mp hx
      have hn' := Finset.mem_filter.mp hx'.1
      have hnIcc : x.1 ≤ 2 * T - 1 := (Finset.mem_Icc.mp hn'.1).2
      have hp' := Finset.mem_filter.mp hx'.2
      have hpP : Nat.Prime x.2 := hp'.2.1
      have hqP : Nat.Prime (x.1 - x.2) := hp'.2.2
      have hple : x.2 ≤ x.1 := by
        have := Finset.mem_range.mp hp'.1
        omega
      have hmem : (x.2, x.1 - x.2) ∈ Nat.primesLE (2 * T) ×ˢ Nat.primesLE (2 * T) := by
        refine Finset.mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hpP⟩,
          Nat.mem_primesLE.mpr ⟨by omega, hqP⟩⟩
      exact hmem
    · have ha' := Finset.mem_sigma.mp ha
      have hb' := Finset.mem_sigma.mp hb
      have hple_a : a.2 ≤ a.1 := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp ha'.2).1
        omega
      have hple_b : b.2 ≤ b.1 := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hb'.2).1
        omega
      simp only [Prod.mk.injEq] at hab
      have : a.1 = b.1 := by omega
      exact Sigma.ext this (heq_of_eq hab.1)
  rw [card_sig] at h1
  have h2 : (Nat.primesLE (2 * T) ×ˢ Nat.primesLE (2 * T)).card =
      Nat.primeCounting (2 * T) * Nat.primeCounting (2 * T) := by
    rw [Finset.card_product, Nat.primesLE_card_eq_primeCounting]
  rw [h2] at h1
  have h4 : (∑ n ∈ Wbot T, r n : ℝ) ≤ ((Nat.primeCounting (2 * T) : ℝ)) ^ 2 := by
    have h5 : ((∑ n ∈ Wbot T, r n : ℕ) : ℝ) ≤
        ((Nat.primeCounting (2 * T) * Nat.primeCounting (2 * T) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h5
    linarith
  exact h4

lemma energy_ge_of_subset {s t : Finset ℕ} (ht : t ⊆ s) (htc : 0 < t.card)
    (f : ℕ → ℝ) :
    (t.card : ℝ) * ((∑ n ∈ t, f n) / (t.card : ℝ) - (∑ n ∈ s, f n) / (s.card : ℝ)) ^ 2 ≤
      ∑ n ∈ s, (f n - (∑ m ∈ s, f m) / (s.card : ℝ)) ^ 2 := by
  set m : ℝ := (∑ n ∈ s, f n) / (s.card : ℝ)
  have h1 : ∑ n ∈ t, (f n - m) ^ 2 ≤ ∑ n ∈ s, (f n - m) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg ht (fun n _ _ => sq_nonneg _)
  have h2 : (∑ n ∈ t, (f n - m)) ^ 2 ≤ (∑ n ∈ t, (f n - m) ^ 2) * (t.card : ℝ) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq t (fun n => f n - m) (fun _ => (1 : ℝ))
    simpa using this
  have h3 : ∑ n ∈ t, (f n - m) = (∑ n ∈ t, f n) - m * (t.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hpos : (0 : ℝ) < (t.card : ℝ) := by exact_mod_cast htc
  have h4 : (∑ n ∈ t, f n) - m * (t.card : ℝ) =
      (t.card : ℝ) * ((∑ n ∈ t, f n) / (t.card : ℝ) - m) := by
    field_simp
  have h5 : (t.card : ℝ) ^ 2 * ((∑ n ∈ t, f n) / (t.card : ℝ) - m) ^ 2 ≤
      (∑ n ∈ s, (f n - m) ^ 2) * (t.card : ℝ) := by
    calc (t.card : ℝ) ^ 2 * ((∑ n ∈ t, f n) / (t.card : ℝ) - m) ^ 2
        = ((∑ n ∈ t, f n) - m * (t.card : ℝ)) ^ 2 := by rw [h4]; ring
      _ ≤ (∑ n ∈ t, (f n - m) ^ 2) * (t.card : ℝ) := by rw [← h3]; exact h2
      _ ≤ (∑ n ∈ s, (f n - m) ^ 2) * (t.card : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hpos.le
  have h6 : (t.card : ℝ) * ((t.card : ℝ) * ((∑ n ∈ t, f n) / (t.card : ℝ) - m) ^ 2) ≤
      (t.card : ℝ) * (∑ n ∈ s, (f n - m) ^ 2) := by
    have : (t.card : ℝ) * ((t.card : ℝ) * ((∑ n ∈ t, f n) / (t.card : ℝ) - m) ^ 2) =
        (t.card : ℝ) ^ 2 * ((∑ n ∈ t, f n) / (t.card : ℝ) - m) ^ 2 := by ring
    rw [this, mul_comm (t.card : ℝ) (∑ n ∈ s, (f n - m) ^ 2)]
    exact h5
  have h7 := le_of_mul_le_mul_left h6 hpos
  linarith

lemma log_ten_ge : (2 : ℝ) ≤ Real.log 10 := by
  have h1 : (8 : ℝ) ≤ 10 := by norm_num
  have h2 : Real.log (8 : ℝ) ≤ Real.log 10 := Real.log_le_log (by norm_num) h1
  have h3 : (8 : ℝ) = 2 ^ 3 := by norm_num
  rw [h3, Real.log_pow] at h2
  push_cast at h2
  have h4 := Real.log_two_gt_d9
  linarith

lemma log_two_hundred_le : Real.log 200 ≤ 6 := by
  have h1 : (200 : ℝ) ≤ 2 ^ 8 := by norm_num
  have h2 : Real.log (200 : ℝ) ≤ Real.log (2 ^ 8 : ℝ) := Real.log_le_log (by norm_num) h1
  rw [Real.log_pow] at h2
  push_cast at h2
  have h4 := Real.log_two_lt_d9
  linarith

lemma energy_floor : ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
    (1 / 10 ^ 7 : ℝ) * ((W (200 * T)).card : ℝ) * (x6 (200 * T)) ^ 2 ≤ energy (200 * T) := by
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := 1 / 10) (by norm_num))
  refine ⟨max (10 ^ 30) (⌈x₀⌉₊ + 1), fun T hT => ?_⟩
  have hT1 : 10 ^ 30 ≤ T := le_of_max_le_left hT
  have hT2 : ⌈x₀⌉₊ + 1 ≤ T := le_of_max_le_right hT
  have hT4 : 4 ≤ T := by omega
  have hT20 : 20 ≤ T := by omega
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTpos
  have hTge : (10 : ℝ) ^ 30 ≤ (T : ℝ) := by exact_mod_cast hT1
  have hlogT : (60 : ℝ) ≤ Real.log (T : ℝ) := by
    have h1 : Real.log ((10 : ℝ) ^ 30) ≤ Real.log (T : ℝ) := Real.log_le_log (by positivity) hTge
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 := log_ten_ge
    linarith
  have hlogTpos : 0 < Real.log (T : ℝ) := by linarith
  set L : ℝ := Real.log ((200 * T : ℕ) : ℝ) with hL
  have hlogX : L ≤ Real.log (T : ℝ) + 6 := by
    rw [hL]
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity)]
    have h := log_two_hundred_le
    linarith
  have hlogXge : Real.log (T : ℝ) ≤ L := by
    rw [hL]
    push_cast
    exact Real.log_le_log (by positivity) (by linarith)
  have hlogXpos : 0 < L := by linarith
  have hLne : L ≠ 0 := ne_of_gt hlogXpos
  have hratio : (9 / 10 : ℝ) * L ≤ Real.log (T : ℝ) := by linarith
  have hlog2T : (9 / 10 : ℝ) * L ≤ Real.log ((2 * T : ℕ) : ℝ) := by
    have h : Real.log (T : ℝ) ≤ Real.log ((2 * T : ℕ) : ℝ) := by
      push_cast
      exact Real.log_le_log (by positivity) (by linarith)
    linarith
  have hlog100T : Real.log ((100 * T : ℕ) : ℝ) ≤ L := by
    rw [hL]
    push_cast
    exact Real.log_le_log (by positivity) (by linarith)
  have hlog100Tpos : 0 < Real.log ((100 * T : ℕ) : ℝ) := by
    push_cast
    exact Real.log_pos (by linarith)
  have hpi_upper : ∀ n : ℕ, 2 ≤ n → ⌈x₀⌉₊ ≤ n →
      (Nat.primeCounting n : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
    intro n hn2 hn
    have h1 : x₀ ≤ (n : ℝ) := le_trans (Nat.le_ceil x₀) (by exact_mod_cast hn)
    have h2 := hx₀ (n : ℝ) h1
    rw [Nat.floor_natCast] at h2
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h3 : Real.log 4 + 1 / 10 ≤ 3 / 2 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [this, Real.log_pow]
        push_cast
        ring
      have h5 := Real.log_two_lt_d9
      linarith
    have h6 : (Real.log 4 + 1 / 10) * (n : ℝ) / Real.log (n : ℝ) ≤
        (3 / 2 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hlog.le
      nlinarith
    linarith
  have hpiN : (69 : ℝ) * ((T : ℝ) / L) ≤ (Nat.primeCounting (100 * T) : ℝ) := by
    have h4 : 4 ≤ 100 * T := by omega
    have hpos100 : (0 : ℝ) ≤ ((100 * T : ℕ) : ℝ) := by positivity
    calc (69 : ℝ) * ((T : ℝ) / L)
        = ((100 * T : ℕ) : ℝ) * (69 / 100) / L := by push_cast; ring
      _ ≤ ((100 * T : ℕ) : ℝ) * (69 / 100) / Real.log ((100 * T : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlog100Tpos hlog100T
      _ ≤ ((100 * T : ℕ) : ℝ) * Real.log 2 / Real.log ((100 * T : ℕ) : ℝ) := by
          apply div_le_div_of_nonneg_right _ hlog100Tpos.le
          nlinarith [Real.log_two_gt_d9]
      _ ≤ (Nat.primeCounting (100 * T) : ℝ) := Chebyshev.pi_ge_of_four_le h4
  have hpiT : (Nat.primeCounting T : ℝ) ≤ (5 / 3 : ℝ) * ((T : ℝ) / L) := by
    calc (Nat.primeCounting T : ℝ) ≤ (3 / 2 : ℝ) * (T : ℝ) / Real.log (T : ℝ) :=
          hpi_upper T (by omega) (by omega)
      _ ≤ (3 / 2 : ℝ) * (T : ℝ) / ((9 / 10) * L) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hratio
      _ = (5 / 3 : ℝ) * ((T : ℝ) / L) := by ring
  have hpi2T : (Nat.primeCounting (2 * T) : ℝ) ≤ (10 / 3 : ℝ) * ((T : ℝ) / L) := by
    calc (Nat.primeCounting (2 * T) : ℝ) ≤
          (3 / 2 : ℝ) * ((2 * T : ℕ) : ℝ) / Real.log ((2 * T : ℕ) : ℝ) :=
          hpi_upper (2 * T) (by omega) (by omega)
      _ ≤ (3 / 2 : ℝ) * ((2 * T : ℕ) : ℝ) / ((9 / 10) * L) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hlog2T
      _ = (10 / 3 : ℝ) * ((T : ℝ) / L) := by push_cast; ring
  have hcardtop : (Wtop T (100 * T)).card = 100 * T - T + 1 :=
    card_wtop T (100 * T) (by omega) (by omega)
  have hcardbot : (Wbot T).card = T - 2 := card_wbot T (by omega)
  have hcardw : (W (200 * T)).card = 100 * T - 1 := by
    have h : 200 * T = 2 * (100 * T) := by omega
    rw [h, card_w (100 * T) (by omega)]
  have hsub : Wtop T (100 * T) ⊆ W (200 * T) := by
    rw [w_union T]
    exact Finset.subset_union_right
  have hmonoπ : (Nat.primeCounting T : ℝ) ≤ (Nat.primeCounting (100 * T) : ℝ) := by
    exact_mod_cast Nat.monotone_primeCounting (by omega)
  have hSt := sum_wtop_ge T (100 * T) (by omega) (by omega)
  have hSb := sum_wbot_le T (by omega)
  have hSt' : (40804 / 9 : ℝ) * (T : ℝ) ^ 2 / L ^ 2 ≤
      ∑ n ∈ Wtop T (100 * T), (r n : ℝ) := by
    calc (40804 / 9 : ℝ) * (T : ℝ) ^ 2 / L ^ 2
        = ((202 / 3 : ℝ) * ((T : ℝ) / L)) ^ 2 := by ring
      _ ≤ ((Nat.primeCounting (100 * T) : ℝ) - (Nat.primeCounting T : ℝ)) ^ 2 := by
          apply sq_le_sq'
          · linarith [hpiN, hpiT, hmonoπ]
          · linarith [hpiN, hpiT]
      _ ≤ ∑ n ∈ Wtop T (100 * T), (r n : ℝ) := hSt
  have hSb' : ∑ n ∈ Wbot T, (r n : ℝ) ≤ (100 / 9 : ℝ) * (T : ℝ) ^ 2 / L ^ 2 := by
    have hπ2Tnonneg : (0 : ℝ) ≤ (Nat.primeCounting (2 * T) : ℝ) := Nat.cast_nonneg _
    calc ∑ n ∈ Wbot T, (r n : ℝ) ≤ ((Nat.primeCounting (2 * T) : ℝ)) ^ 2 := hSb
      _ ≤ ((10 / 3 : ℝ) * ((T : ℝ) / L)) ^ 2 := by
          apply sq_le_sq' <;> linarith [hpi2T, hπ2Tnonneg]
      _ = (100 / 9 : ℝ) * (T : ℝ) ^ 2 / L ^ 2 := by ring
  have hct_nat : (Wtop T (100 * T)).card ≤ 100 * T := by rw [hcardtop]; omega
  have hct_ge_nat : 99 * T ≤ (Wtop T (100 * T)).card := by rw [hcardtop]; omega
  have hcb_ge_nat : 9 * T ≤ 10 * (Wbot T).card := by rw [hcardbot]; omega
  have hcW_le_nat : (W (200 * T)).card ≤ 100 * T := by rw [hcardw]; omega
  have hct_pos_nat : 0 < (Wtop T (100 * T)).card := by rw [hcardtop]; omega
  have hcb_pos_nat : 0 < (Wbot T).card := by rw [hcardbot]; omega
  have hcW_pos_nat : 0 < (W (200 * T)).card := by rw [hcardw]; omega
  have hct : ((Wtop T (100 * T)).card : ℝ) ≤ 100 * (T : ℝ) := by exact_mod_cast hct_nat
  have hct_ge : (99 : ℝ) * (T : ℝ) ≤ ((Wtop T (100 * T)).card : ℝ) := by
    exact_mod_cast hct_ge_nat
  have hcb_ge : (9 / 10 : ℝ) * (T : ℝ) ≤ ((Wbot T).card : ℝ) := by
    have h : (9 : ℝ) * (T : ℝ) ≤ 10 * ((Wbot T).card : ℝ) := by exact_mod_cast hcb_ge_nat
    linarith
  have hcW_le : ((W (200 * T)).card : ℝ) ≤ 100 * (T : ℝ) := by exact_mod_cast hcW_le_nat
  have hct_pos : (0 : ℝ) < ((Wtop T (100 * T)).card : ℝ) := by exact_mod_cast hct_pos_nat
  have hcb_pos : (0 : ℝ) < ((Wbot T).card : ℝ) := by exact_mod_cast hcb_pos_nat
  have hcW_pos : (0 : ℝ) < ((W (200 * T)).card : ℝ) := by exact_mod_cast hcW_pos_nat
  have hSt_nonneg : 0 ≤ ∑ n ∈ Wtop T (100 * T), (r n : ℝ) := by
    have : (0 : ℝ) ≤ (40804 / 9 : ℝ) * (T : ℝ) ^ 2 / L ^ 2 := by positivity
    linarith [hSt']
  have hmt : (40804 / 900 : ℝ) * ((T : ℝ) / L ^ 2) ≤
      (∑ n ∈ Wtop T (100 * T), (r n : ℝ)) / ((Wtop T (100 * T)).card : ℝ) := by
    calc (40804 / 900 : ℝ) * ((T : ℝ) / L ^ 2)
        = ((40804 / 9 : ℝ) * (T : ℝ) ^ 2 / L ^ 2) / (100 * (T : ℝ)) := by
          field_simp
          ring
      _ ≤ (∑ n ∈ Wtop T (100 * T), (r n : ℝ)) / (100 * (T : ℝ)) :=
          div_le_div_of_nonneg_right hSt' (by positivity)
      _ ≤ (∑ n ∈ Wtop T (100 * T), (r n : ℝ)) / ((Wtop T (100 * T)).card : ℝ) :=
          div_le_div_of_nonneg_left hSt_nonneg hct_pos hct
  have hmb : (∑ n ∈ Wbot T, (r n : ℝ)) / ((Wbot T).card : ℝ) ≤
      (1000 / 81 : ℝ) * ((T : ℝ) / L ^ 2) := by
    calc (∑ n ∈ Wbot T, (r n : ℝ)) / ((Wbot T).card : ℝ)
        ≤ ((100 / 9 : ℝ) * (T : ℝ) ^ 2 / L ^ 2) / ((Wbot T).card : ℝ) :=
          div_le_div_of_nonneg_right hSb' hcb_pos.le
      _ ≤ ((100 / 9 : ℝ) * (T : ℝ) ^ 2 / L ^ 2) / ((9 / 10) * (T : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hcb_ge
      _ = (1000 / 81 : ℝ) * ((T : ℝ) / L ^ 2) := by field_simp; ring
  have hTL2 : (0 : ℝ) ≤ (T : ℝ) / L ^ 2 := by positivity
  have hdiffm : (23 : ℝ) * ((T : ℝ) / L ^ 2) ≤
      (∑ n ∈ Wtop T (100 * T), (r n : ℝ)) / ((Wtop T (100 * T)).card : ℝ) -
        (∑ n ∈ Wbot T, (r n : ℝ)) / ((Wbot T).card : ℝ) := by
    linarith [hmt, hmb]
  have hS : (∑ n ∈ W (200 * T), (r n : ℝ)) =
      (∑ n ∈ Wtop T (100 * T), (r n : ℝ)) + (∑ n ∈ Wbot T, (r n : ℝ)) := by
    rw [w_union T, Finset.sum_union (w_disjoint T)]
    ring
  have hcW : ((W (200 * T)).card : ℝ) =
      ((Wtop T (100 * T)).card : ℝ) + ((Wbot T).card : ℝ) := by
    rw [w_union T, Finset.card_union_of_disjoint (w_disjoint T)]
    push_cast
    ring
  have hrel : (∑ n ∈ Wtop T (100 * T), (r n : ℝ)) / ((Wtop T (100 * T)).card : ℝ) -
      (∑ n ∈ W (200 * T), (r n : ℝ)) / ((W (200 * T)).card : ℝ) =
      (((Wbot T).card : ℝ) / ((W (200 * T)).card : ℝ)) *
        ((∑ n ∈ Wtop T (100 * T), (r n : ℝ)) / ((Wtop T (100 * T)).card : ℝ) -
          (∑ n ∈ Wbot T, (r n : ℝ)) / ((Wbot T).card : ℝ)) := by
    rw [hS, hcW]
    have h1 : ((Wtop T (100 * T)).card : ℝ) ≠ 0 := ne_of_gt hct_pos
    have h2 : ((W (200 * T)).card : ℝ) ≠ 0 := ne_of_gt hcW_pos
    have h3 : ((Wbot T).card : ℝ) ≠ 0 := ne_of_gt hcb_pos
    field_simp
    ring
  have hratio2 : (9 / 1000 : ℝ) ≤ ((Wbot T).card : ℝ) / ((W (200 * T)).card : ℝ) := by
    calc (9 / 1000 : ℝ) = ((9 / 10 : ℝ) * (T : ℝ)) / (100 * (T : ℝ)) := by
          field_simp
          ring
      _ ≤ ((Wbot T).card : ℝ) / (100 * (T : ℝ)) :=
          div_le_div_of_nonneg_right hcb_ge (by positivity)
      _ ≤ ((Wbot T).card : ℝ) / ((W (200 * T)).card : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hcW_pos hcW_le
  have hmtm : (1 / 5 : ℝ) * ((T : ℝ) / L ^ 2) ≤
      (∑ n ∈ Wtop T (100 * T), (r n : ℝ)) / ((Wtop T (100 * T)).card : ℝ) -
        (∑ n ∈ W (200 * T), (r n : ℝ)) / ((W (200 * T)).card : ℝ) := by
    rw [hrel]
    have hpos : 0 ≤ (∑ n ∈ Wtop T (100 * T), (r n : ℝ)) / ((Wtop T (100 * T)).card : ℝ) -
        (∑ n ∈ Wbot T, (r n : ℝ)) / ((Wbot T).card : ℝ) := by linarith [hdiffm]
    have hmul := mul_le_mul hratio2 hdiffm (by positivity) (by positivity)
    linarith
  have henergy : ((Wtop T (100 * T)).card : ℝ) *
      ((∑ n ∈ Wtop T (100 * T), (r n : ℝ)) / ((Wtop T (100 * T)).card : ℝ) -
        (∑ n ∈ W (200 * T), (r n : ℝ)) / ((W (200 * T)).card : ℝ)) ^ 2 ≤ energy (200 * T) :=
    energy_ge_of_subset hsub hct_pos_nat (fun n => (r n : ℝ))
  have hlow : (99 / 25 : ℝ) * ((T : ℝ) ^ 3 / (L ^ 2) ^ 2) ≤ energy (200 * T) := by
    have hsq : ((1 / 5 : ℝ) * ((T : ℝ) / L ^ 2)) ^ 2 ≤
        ((∑ n ∈ Wtop T (100 * T), (r n : ℝ)) / ((Wtop T (100 * T)).card : ℝ) -
          (∑ n ∈ W (200 * T), (r n : ℝ)) / ((W (200 * T)).card : ℝ)) ^ 2 := by
      apply sq_le_sq'
      · linarith [hmtm]
      · exact hmtm
    calc (99 / 25 : ℝ) * ((T : ℝ) ^ 3 / (L ^ 2) ^ 2)
        = ((99 : ℝ) * (T : ℝ)) * ((1 / 5 : ℝ) * ((T : ℝ) / L ^ 2)) ^ 2 := by
          field_simp
          ring
      _ ≤ ((Wtop T (100 * T)).card : ℝ) *
          ((∑ n ∈ Wtop T (100 * T), (r n : ℝ)) / ((Wtop T (100 * T)).card : ℝ) -
            (∑ n ∈ W (200 * T), (r n : ℝ)) / ((W (200 * T)).card : ℝ)) ^ 2 :=
          mul_le_mul hct_ge hsq (by positivity) (by positivity)
      _ ≤ energy (200 * T) := henergy
  have hx6 : (x6 (200 * T)) ^ 2 = (4 * 10 ^ 4 : ℝ) * (T : ℝ) ^ 2 / (L ^ 2) ^ 2 := by
    simp only [x6]
    rw [hL]
    push_cast
    field_simp
    ring
  have hRHS : (1 / 10 ^ 7 : ℝ) * ((W (200 * T)).card : ℝ) * (x6 (200 * T)) ^ 2 ≤
      (2 / 5 : ℝ) * ((T : ℝ) ^ 3 / (L ^ 2) ^ 2) := by
    rw [hx6]
    calc (1 / 10 ^ 7 : ℝ) * ((W (200 * T)).card : ℝ) *
          ((4 * 10 ^ 4 : ℝ) * (T : ℝ) ^ 2 / (L ^ 2) ^ 2)
        ≤ (1 / 10 ^ 7 : ℝ) * (100 * (T : ℝ)) *
          ((4 * 10 ^ 4 : ℝ) * (T : ℝ) ^ 2 / (L ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcW_le (by norm_num)) (by positivity)
      _ = (2 / 5 : ℝ) * ((T : ℝ) ^ 3 / (L ^ 2) ^ 2) := by field_simp; ring
  have hAtom : (0 : ℝ) ≤ (T : ℝ) ^ 3 / (L ^ 2) ^ 2 := by positivity
  calc (1 / 10 ^ 7 : ℝ) * ((W (200 * T)).card : ℝ) * (x6 (200 * T)) ^ 2
      ≤ (2 / 5 : ℝ) * ((T : ℝ) ^ 3 / (L ^ 2) ^ 2) := hRHS
    _ ≤ (99 / 25 : ℝ) * ((T : ℝ) ^ 3 / (L ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) hAtom
    _ ≤ energy (200 * T) := hlow

end RefuteA73

set_option maxRecDepth 200000 in
theorem refutation_main : ¬ (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ Finset.Icc (x3 - x4) x3 | (4 : ℕ) ≤ x5 ∧ Even x5};     have x4 : ℕ → ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x4 - x5)}.card;     have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => ∑ x7 ∈ x3 x5 x6, (↑(x4 x7) : ℝ);     have x6 : ℕ → ℝ := fun (x6 : ℕ) => (↑x6 : ℝ) / Real.log (↑x6 : ℝ) ^ (2 : ℕ);     ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ ∃ (x8 : ℕ), ∀ (x9 x10 : ℕ), x8 ≤ x9 → x10 ≤ x9 → (↑x9 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x10 : ℝ) → (↑x9 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x10 : ℝ) → ∑ x15 ∈ x3 x9 x10, ((↑(x4 x15) : ℝ) - x5 x9 x10 / (↑(x3 x9 x10).card : ℝ)) ^ (2 : ℕ) ≤ (↑(x3 x9 x10).card : ℝ) * x6 x9 ^ (2 : ℕ) * (↑x10 : ℝ) ^ (-x7)) := by
  intro h
  have h1 := h (1 / 120) (by norm_num)
  dsimp only at h1
  obtain ⟨δ, hδ0, hδ1, x8, h⟩ := h1
  obtain ⟨T₀, hfloor⟩ := RefuteA73.energy_floor
  obtain ⟨n, hn⟩ := exists_nat_ge ((2 * 10 ^ 7 : ℝ) ^ (1 / δ))
  set T : ℕ := max (max T₀ (x8 + 1)) n + 1
  have hTT0 : T₀ ≤ T := by omega
  have hTx8 : x8 ≤ 200 * T := by omega
  have hTn : n ≤ T := by omega
  have hXge : ((2 * 10 ^ 7 : ℝ) ^ (1 / δ)) ≤ ((200 * T : ℕ) : ℝ) := by
    have h2 : (n : ℝ) ≤ ((200 * T : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 200 * T)
    linarith
  have hpow : (2 * 10 ^ 7 : ℝ) ≤ ((200 * T : ℕ) : ℝ) ^ δ := by
    have h2 : ((2 * 10 ^ 7 : ℝ) ^ (1 / δ)) ^ δ ≤ ((200 * T : ℕ) : ℝ) ^ δ :=
      Real.rpow_le_rpow (by positivity) hXge (by linarith)
    have h3 : ((2 * 10 ^ 7 : ℝ) ^ (1 / δ)) ^ δ = (2 * 10 ^ 7 : ℝ) ^ ((1 / δ) * δ) :=
      (Real.rpow_mul (by positivity) (1 / δ) δ).symm
    rw [h3] at h2
    have h4 : (1 / δ) * δ = 1 := by
      have hne : δ ≠ 0 := ne_of_gt hδ0
      field_simp
    rw [h4, Real.rpow_one] at h2
    exact h2
  have hpowneg : ((200 * T : ℕ) : ℝ) ^ (-δ) ≤ 1 / (2 * 10 ^ 7) := by
    rw [Real.rpow_neg (by positivity)]
    have h4 : (1 : ℝ) / (2 * 10 ^ 7) = ((2 * 10 ^ 7 : ℝ))⁻¹ := by ring
    rw [h4]
    exact inv_anti₀ (by norm_num) hpow
  have he : (7 / 120 : ℝ) + 1 / 120 = 1 / 15 := by norm_num
  have hcond1 : ((200 * T : ℕ) : ℝ) ^ ((7 / 120 : ℝ) + 1 / 120) < ((200 * T : ℕ) : ℝ) := by
    rw [he]
    have h2 := Real.rpow_lt_rpow_of_exponent_lt
      (by exact_mod_cast (by omega : 1 < 200 * T) : (1 : ℝ) < ((200 * T : ℕ) : ℝ))
      (by norm_num : (1 / 15 : ℝ) < 1)
    rwa [Real.rpow_one] at h2
  have hcond2 : ((200 * T : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ ((200 * T : ℕ) : ℝ) := by
    have h2 := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (by omega : 1 ≤ 200 * T) : (1 : ℝ) ≤ ((200 * T : ℕ) : ℝ))
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at h2
  have hX := h (200 * T) (200 * T) hTx8 (le_refl _) hcond1 hcond2
  have hX' : RefuteA73.energy (200 * T) ≤ ((RefuteA73.W (200 * T)).card : ℝ) *
      (RefuteA73.x6 (200 * T)) ^ 2 * ((200 * T : ℕ) : ℝ) ^ (-δ) := by
    simpa only [RefuteA73.energy, RefuteA73.W, RefuteA73.r, RefuteA73.x6] using hX
  have hfloorX := hfloor T hTT0
  have hcardpos : (0 : ℝ) < ((RefuteA73.W (200 * T)).card : ℝ) := by
    have h3 : 0 < (RefuteA73.W (200 * T)).card := by
      rw [show 200 * T = 2 * (100 * T) by omega, RefuteA73.card_w (100 * T) (by omega)]
      omega
    exact_mod_cast h3
  have hx6pos : 0 < RefuteA73.x6 (200 * T) := by
    simp only [RefuteA73.x6]
    have h3 : 0 < Real.log ((200 * T : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < 200 * T))
    positivity
  have hCM : 0 < ((RefuteA73.W (200 * T)).card : ℝ) * (RefuteA73.x6 (200 * T)) ^ 2 :=
    mul_pos hcardpos (sq_pos_of_pos hx6pos)
  have hA : ((RefuteA73.W (200 * T)).card : ℝ) * (RefuteA73.x6 (200 * T)) ^ 2 *
      ((200 * T : ℕ) : ℝ) ^ (-δ) ≤
      ((RefuteA73.W (200 * T)).card : ℝ) * (RefuteA73.x6 (200 * T)) ^ 2 * (1 / (2 * 10 ^ 7)) :=
    mul_le_mul_of_nonneg_left hpowneg hCM.le
  have hB : ((RefuteA73.W (200 * T)).card : ℝ) * (RefuteA73.x6 (200 * T)) ^ 2 * (1 / (2 * 10 ^ 7)) <
      (1 / 10 ^ 7 : ℝ) * ((RefuteA73.W (200 * T)).card : ℝ) * (RefuteA73.x6 (200 * T)) ^ 2 := by
    calc ((RefuteA73.W (200 * T)).card : ℝ) * (RefuteA73.x6 (200 * T)) ^ 2 * (1 / (2 * 10 ^ 7))
        = (((RefuteA73.W (200 * T)).card : ℝ) * (RefuteA73.x6 (200 * T)) ^ 2) * (1 / (2 * 10 ^ 7)) := by
          ring
      _ < (((RefuteA73.W (200 * T)).card : ℝ) * (RefuteA73.x6 (200 * T)) ^ 2) * (1 / 10 ^ 7) :=
          mul_lt_mul_of_pos_left (by norm_num) hCM
      _ = (1 / 10 ^ 7 : ℝ) * ((RefuteA73.W (200 * T)).card : ℝ) * (RefuteA73.x6 (200 * T)) ^ 2 := by
          ring
  have hstep1 : RefuteA73.energy (200 * T) ≤
      ((RefuteA73.W (200 * T)).card : ℝ) * (RefuteA73.x6 (200 * T)) ^ 2 * (1 / (2 * 10 ^ 7)) :=
    le_trans hX' hA
  have hstep2 : RefuteA73.energy (200 * T) <
      (1 / 10 ^ 7 : ℝ) * ((RefuteA73.W (200 * T)).card : ℝ) * (RefuteA73.x6 (200 * T)) ^ 2 :=
    lt_of_le_of_lt hstep1 hB
  have hstep3 : RefuteA73.energy (200 * T) < RefuteA73.energy (200 * T) :=
    lt_of_lt_of_le hstep2 hfloorX
  exact lt_irrefl _ hstep3

open RefuteA73 in
theorem Conjectures.Cuts.Refute8ced0508ff4948de16ac564b : ¬ (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ Finset.Icc (x3 - x4) x3 | (4 : ℕ) ≤ x5 ∧ Even x5};     have x4 : ℕ → ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x4 - x5)}.card;     have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => ∑ x7 ∈ x3 x5 x6, (↑(x4 x7) : ℝ);     have x6 : ℕ → ℝ := fun (x6 : ℕ) => (↑x6 : ℝ) / Real.log (↑x6 : ℝ) ^ (2 : ℕ);     ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ ∃ (x8 : ℕ), ∀ (x9 x10 : ℕ), x8 ≤ x9 → x10 ≤ x9 → (↑x9 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x10 : ℝ) → (↑x9 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x10 : ℝ) → ∑ x15 ∈ x3 x9 x10, ((↑(x4 x15) : ℝ) - x5 x9 x10 / (↑(x3 x9 x10).card : ℝ)) ^ (2 : ℕ) ≤ (↑(x3 x9 x10).card : ℝ) * x6 x9 ^ (2 : ℕ) * (↑x10 : ℝ) ^ (-x7)) := by
  first
  | exact refutation_main
