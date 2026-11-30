import Mathlib

open Finset Filter
open scoped BigOperators Topology

private def goldCount (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card

private noncomputable def mainScale (N : ℕ) : ℝ :=
  (N : ℝ) / Real.log (N : ℝ) ^ 2

private def pi6 (a n : ℕ) : ℕ :=
  ((Finset.Ioc 0 n).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD 6])).card

private lemma totient_6 : Nat.totient 6 = 2 := by
  decide

private lemma card_Ioc_eq_sub_pi6 {a l u : ℕ} (ha_lt : a < 6) (hlu : l ≤ u) :
    (((Finset.Ioc l u).filter (fun p : ℕ => p.Prime ∧ HMod.hMod p (6 : ℕ) = a)).card : ℝ) =
      (pi6 a u : ℝ) - (pi6 a l : ℝ) := by
  have hfilt :
      (Finset.Ioc l u).filter (fun p : ℕ => p.Prime ∧ HMod.hMod p (6 : ℕ) = a) =
        (Finset.Ioc l u).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD 6]) := by
    ext p
    simp [Nat.ModEq, Nat.mod_eq_of_lt ha_lt]
  rw [hfilt]
  have hdisj : Disjoint (Finset.Ioc 0 l) (Finset.Ioc l u) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_Ioc] at hp1 hp2
    omega
  have hunion : Finset.Ioc 0 l ∪ Finset.Ioc l u = Finset.Ioc 0 u := by
    ext p
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  have hcard :
      ((Finset.Ioc 0 l).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD 6])).card +
        ((Finset.Ioc l u).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD 6])).card =
        ((Finset.Ioc 0 u).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD 6])).card := by
    rw [← Finset.card_union_of_disjoint
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        ← Finset.filter_union, hunion]
  have hcard_real :
      (pi6 a l : ℝ) +
        (((Finset.Ioc l u).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD 6])).card : ℝ) =
        (pi6 a u : ℝ) := by
    unfold pi6
    exact_mod_cast hcard
  linarith

private lemma approx_mod6 (a : ℕ) (ha : a.Coprime 6) (δ : ℝ) (hδ : 0 < δ) :
    ∃ X₁ : ℕ, ∀ N : ℕ, X₁ ≤ N →
      ∀ t : ℕ, N ≤ 300 * t → t ≤ 2 * N →
        |(pi6 a t : ℝ) - (t : ℝ) / (2 * Real.log (N : ℝ))| ≤
          δ * ((N : ℝ) / Real.log (N : ℝ)) := by
  have h_lim : Filter.Tendsto
      (fun x : ℝ => (pi6 a ⌊x⌋₊ : ℝ) * Real.log x / x)
      Filter.atTop (nhds ((2 : ℝ)⁻¹)) := by
    have h0 : Filter.Tendsto
        (fun x : ℝ => (pi6 a ⌊x⌋₊ : ℝ) * Real.log x / x)
        Filter.atTop (nhds ((Nat.totient 6 : ℝ)⁻¹)) :=
      Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 6) ha
    simpa [totient_6] using h0
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp h_lim (δ / 8) (by positivity)
  refine ⟨max 90000 (max (Nat.ceil (300 * R)) (Nat.ceil (Real.exp (8 * Real.log 300 / δ)))), ?_⟩
  intro N hN t h300t ht2N
  have hN9 : 90000 ≤ N := le_trans (le_max_left _ _) hN
  have hN_R : Nat.ceil (300 * R) ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_exp : Nat.ceil (Real.exp (8 * Real.log 300 / δ)) ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have ht300 : 300 ≤ t := by omega
  have hN9_real : (90000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN9
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht_le : (t : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast ht2N
  have hN_le_300t : (N : ℝ) ≤ 300 * (t : ℝ) := by exact_mod_cast h300t
  have hlog300_pos : 0 < Real.log 300 := Real.log_pos (by norm_num)
  have hlog90000 : Real.log (90000 : ℝ) = 2 * Real.log 300 := by
    have hsq : (90000 : ℝ) = (300 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hsq, Real.log_pow]
    norm_num
  have hlogN_ge : 2 * Real.log 300 ≤ Real.log (N : ℝ) := by
    rw [← hlog90000]
    exact Real.log_le_log (by norm_num) hN9_real
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlogt_ge : Real.log (N : ℝ) - Real.log 300 ≤ Real.log (t : ℝ) := by
    have hdiv : (N : ℝ) / 300 ≤ (t : ℝ) := by linarith
    have h := Real.log_le_log (by linarith : (0 : ℝ) < (N : ℝ) / 300) hdiv
    rwa [Real.log_div (ne_of_gt hN_pos) (by norm_num)] at h
  have hlogt_half : Real.log (N : ℝ) / 2 ≤ Real.log (t : ℝ) := by linarith
  have hlogt_pos : 0 < Real.log (t : ℝ) := by linarith
  have hlogt_le : Real.log (t : ℝ) ≤ Real.log (N : ℝ) + Real.log 300 := by
    have h1 := Real.log_le_log ht_pos ht_le
    rw [Real.log_mul (by norm_num) (ne_of_gt hN_pos)] at h1
    have h2 : Real.log 2 ≤ Real.log 300 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have h_log_diff : |Real.log (N : ℝ) - Real.log (t : ℝ)| ≤ Real.log 300 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have ht_ge_R : R ≤ (t : ℝ) := by
    have hR' : 300 * R ≤ (N : ℝ) := le_trans (Nat.le_ceil (300 * R)) (by exact_mod_cast hN_R)
    linarith
  have h_dist := hR (t : ℝ) ht_ge_R
  rw [Real.dist_eq, Nat.floor_natCast] at h_dist
  have hN_ge_exp : Real.exp (8 * Real.log 300 / δ) ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hN_exp)
  have hlog_ge_div : 8 * Real.log 300 / δ ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos (8 * Real.log 300 / δ)) hN_ge_exp
    rwa [Real.log_exp] at h
  have hlog300_le : 8 * Real.log 300 ≤ δ * Real.log (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlog_ge_div (le_of_lt hδ)
    have hmul : δ * (8 * Real.log 300 / δ) = 8 * Real.log 300 := by
      field_simp
    rwa [hmul] at h
  have h_eq1 :
      (pi6 a t : ℝ) - (t : ℝ) / (2 * Real.log (t : ℝ)) =
        ((t : ℝ) / Real.log (t : ℝ)) *
          ((pi6 a t : ℝ) * Real.log (t : ℝ) / (t : ℝ) - (2 : ℝ)⁻¹) := by
    field_simp
  have h_ratio : (t : ℝ) / Real.log (t : ℝ) ≤ 4 * ((N : ℝ) / Real.log (N : ℝ)) := by
    apply le_of_mul_le_mul_right _ (mul_pos hlogt_pos hlogN_pos)
    have hL :
        (t : ℝ) / Real.log (t : ℝ) * (Real.log (t : ℝ) * Real.log (N : ℝ)) =
          (t : ℝ) * Real.log (N : ℝ) := by
      field_simp
    have hR' :
        4 * ((N : ℝ) / Real.log (N : ℝ)) * (Real.log (t : ℝ) * Real.log (N : ℝ)) =
          4 * (N : ℝ) * Real.log (t : ℝ) := by
      field_simp
    rw [hL, hR']
    calc (t : ℝ) * Real.log (N : ℝ)
        ≤ (2 * (N : ℝ)) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right ht_le (le_of_lt hlogN_pos)
      _ = (4 * (N : ℝ)) * (Real.log (N : ℝ) / 2) := by ring
      _ ≤ (4 * (N : ℝ)) * Real.log (t : ℝ) :=
          mul_le_mul_of_nonneg_left hlogt_half (by positivity)
  have h_term1 :
      |(pi6 a t : ℝ) - (t : ℝ) / (2 * Real.log (t : ℝ))| ≤
        (δ / 2) * ((N : ℝ) / Real.log (N : ℝ)) := by
    rw [h_eq1, abs_mul, abs_of_pos (div_pos ht_pos hlogt_pos)]
    calc ((t : ℝ) / Real.log (t : ℝ)) *
            |(pi6 a t : ℝ) * Real.log (t : ℝ) / (t : ℝ) - (2 : ℝ)⁻¹|
        ≤ ((t : ℝ) / Real.log (t : ℝ)) * (δ / 8) :=
          mul_le_mul_of_nonneg_left (le_of_lt h_dist) (le_of_lt (div_pos ht_pos hlogt_pos))
      _ ≤ (4 * ((N : ℝ) / Real.log (N : ℝ))) * (δ / 8) :=
          mul_le_mul_of_nonneg_right h_ratio (by positivity)
      _ = (δ / 2) * ((N : ℝ) / Real.log (N : ℝ)) := by ring
  have h_eq2 :
      (t : ℝ) / (2 * Real.log (t : ℝ)) - (t : ℝ) / (2 * Real.log (N : ℝ)) =
        ((t : ℝ) / (2 * Real.log (t : ℝ) * Real.log (N : ℝ))) *
          (Real.log (N : ℝ) - Real.log (t : ℝ)) := by
    field_simp
  have h_term2 :
      |(t : ℝ) / (2 * Real.log (t : ℝ)) - (t : ℝ) / (2 * Real.log (N : ℝ))| ≤
        (δ / 2) * ((N : ℝ) / Real.log (N : ℝ)) := by
    rw [h_eq2, abs_mul, abs_of_pos (by positivity)]
    have h_step1 :
        ((t : ℝ) / (2 * Real.log (t : ℝ) * Real.log (N : ℝ))) *
            |Real.log (N : ℝ) - Real.log (t : ℝ)| ≤
          ((t : ℝ) / (2 * Real.log (t : ℝ) * Real.log (N : ℝ))) * Real.log 300 :=
      mul_le_mul_of_nonneg_left h_log_diff (by positivity)
    refine le_trans h_step1 ?_
    apply le_of_mul_le_mul_right _
      (show (0 : ℝ) < 2 * Real.log (t : ℝ) * Real.log (N : ℝ) by positivity)
    have hL :
        ((t : ℝ) / (2 * Real.log (t : ℝ) * Real.log (N : ℝ))) * Real.log 300 *
            (2 * Real.log (t : ℝ) * Real.log (N : ℝ)) =
          (t : ℝ) * Real.log 300 := by
      field_simp
    have hR' :
        (δ / 2) * ((N : ℝ) / Real.log (N : ℝ)) * (2 * Real.log (t : ℝ) * Real.log (N : ℝ)) =
          δ * (N : ℝ) * Real.log (t : ℝ) := by
      field_simp
    rw [hL, hR']
    calc (t : ℝ) * Real.log 300
        ≤ (2 * (N : ℝ)) * Real.log 300 :=
          mul_le_mul_of_nonneg_right ht_le (le_of_lt hlog300_pos)
      _ = (1 / 4 : ℝ) * (N : ℝ) * (8 * Real.log 300) := by ring
      _ ≤ (1 / 4 : ℝ) * (N : ℝ) * (δ * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog300_le (by positivity)
      _ = (1 / 2 : ℝ) * δ * (N : ℝ) * (Real.log (N : ℝ) / 2) := by ring
      _ ≤ (1 / 2 : ℝ) * δ * (N : ℝ) * Real.log (t : ℝ) :=
          mul_le_mul_of_nonneg_left hlogt_half (by positivity)
      _ ≤ δ * (N : ℝ) * Real.log (t : ℝ) := by
          have : 0 ≤ δ * (N : ℝ) * Real.log (t : ℝ) := by positivity
          linarith
  have h_split :
      (pi6 a t : ℝ) - (t : ℝ) / (2 * Real.log (N : ℝ)) =
        ((pi6 a t : ℝ) - (t : ℝ) / (2 * Real.log (t : ℝ))) +
          ((t : ℝ) / (2 * Real.log (t : ℝ)) - (t : ℝ) / (2 * Real.log (N : ℝ))) := by
    ring
  rw [h_split]
  calc |((pi6 a t : ℝ) - (t : ℝ) / (2 * Real.log (t : ℝ))) +
          ((t : ℝ) / (2 * Real.log (t : ℝ)) - (t : ℝ) / (2 * Real.log (N : ℝ)))|
      ≤ |(pi6 a t : ℝ) - (t : ℝ) / (2 * Real.log (t : ℝ))| +
          |(t : ℝ) / (2 * Real.log (t : ℝ)) - (t : ℝ) / (2 * Real.log (N : ℝ))| :=
        abs_add_le _ _
    _ ≤ (δ / 2) * ((N : ℝ) / Real.log (N : ℝ)) + (δ / 2) * ((N : ℝ) / Real.log (N : ℝ)) := add_le_add h_term1 h_term2
    _ = δ * ((N : ℝ) / Real.log (N : ℝ)) := by ring

private def blockSet (c a b w : ℕ) : Finset ℕ :=
  (Finset.Ioc (a * w) (b * w)).filter (fun p => p.Prime ∧ HMod.hMod p (6 : ℕ) = c)

private lemma blockSet_upper {c a b w : ℕ} {δ : ℝ}
    (hc_lt : c < 6) (hab : a ≤ b) (hb : b ≤ 260) (hw : 1 ≤ w) (hδ : 0 < δ)
    (happ : ∀ t : ℕ, 256 * w ≤ 300 * t → t ≤ 2 * (256 * w) →
      |(pi6 c t : ℝ) - (t : ℝ) / (2 * Real.log ((256 * w : ℕ) : ℝ))| ≤
        δ * (((256 * w : ℕ) : ℝ) / Real.log ((256 * w : ℕ) : ℝ))) :
    ((blockSet c a b w).card : ℝ) ≤
      (((b - a : ℕ) : ℝ) / 512 + 2 * δ) *
        (((256 * w : ℕ) : ℝ) / Real.log ((256 * w : ℕ) : ℝ)) := by
  set N : ℕ := 256 * w
  have hlog_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hscale_nn : 0 ≤ (N : ℝ) / Real.log (N : ℝ) := by positivity
  by_cases hb0 : b = 0
  · have ha0 : a = 0 := by omega
    subst hb0; subst ha0
    simp only [blockSet, Nat.zero_mul, Finset.Ioc_self, Finset.filter_empty,
      Finset.card_empty, Nat.cast_zero, Nat.sub_self, zero_div, zero_add]
    positivity
  · have hb1 : 1 ≤ b := by omega
    have hbw1 : N ≤ 300 * (b * w) := by dsimp [N]; nlinarith
    have hbw2 : b * w ≤ 2 * N := by dsimp [N]; nlinarith
    have hu := (abs_le.mp (happ (b * w) hbw1 hbw2)).2
    have hbw_eq : ((b * w : ℕ) : ℝ) / (2 * Real.log (N : ℝ)) =
        ((b : ℝ) / 512) * ((N : ℝ) / Real.log (N : ℝ)) := by
      dsimp [N]; push_cast; ring
    by_cases ha0 : a = 0
    · subst ha0
      have hcard : ((blockSet c 0 b w).card : ℝ) = (pi6 c (b * w) : ℝ) := by
        have h := card_Ioc_eq_sub_pi6 (a := c) (l := 0) (u := b * w) hc_lt (Nat.zero_le _)
        have hp0 : pi6 c 0 = 0 := by simp [pi6]
        unfold blockSet
        simpa [hp0] using h
      rw [hcard]
      have : δ * ((N : ℝ) / Real.log (N : ℝ)) ≤ 2 * δ * ((N : ℝ) / Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hscale_nn
      simp only [Nat.sub_zero]
      linarith
    · have ha1 : 1 ≤ a := by omega
      have haw1 : N ≤ 300 * (a * w) := by dsimp [N]; nlinarith
      have haw2 : a * w ≤ 2 * N := by dsimp [N]; nlinarith
      have hl := (abs_le.mp (happ (a * w) haw1 haw2)).1
      have haw_eq : ((a * w : ℕ) : ℝ) / (2 * Real.log (N : ℝ)) =
          ((a : ℝ) / 512) * ((N : ℝ) / Real.log (N : ℝ)) := by
        dsimp [N]; push_cast; ring
      have hcard := card_Ioc_eq_sub_pi6 (a := c) (l := a * w) (u := b * w) hc_lt
        (Nat.mul_le_mul_right w hab)
      change ((blockSet c a b w).card : ℝ) = _ at hcard
      have hsub_cast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
      rw [hcard, hsub_cast]
      have hdiff : ((b : ℝ) / 512) * ((N : ℝ) / Real.log (N : ℝ)) -
          ((a : ℝ) / 512) * ((N : ℝ) / Real.log (N : ℝ)) =
          (((b : ℝ) - (a : ℝ)) / 512) * ((N : ℝ) / Real.log (N : ℝ)) := by ring
      linarith

private lemma blockSet_lower {c a w : ℕ} {δ : ℝ}
    (hc_lt : c < 6) (ha1 : 1 ≤ a) (ha2 : a + 1 ≤ 260) (hw : 1 ≤ w) (_hδ : 0 < δ)
    (happ : ∀ t : ℕ, 256 * w ≤ 300 * t → t ≤ 2 * (256 * w) →
      |(pi6 c t : ℝ) - (t : ℝ) / (2 * Real.log ((256 * w : ℕ) : ℝ))| ≤
        δ * (((256 * w : ℕ) : ℝ) / Real.log ((256 * w : ℕ) : ℝ))) :
    ((1 / 512 - 2 * δ) *
      (((256 * w : ℕ) : ℝ) / Real.log ((256 * w : ℕ) : ℝ))) ≤
      ((blockSet c a (a + 1) w).card : ℝ) := by
  set N : ℕ := 256 * w
  have haw1 : N ≤ 300 * (a * w) := by dsimp [N]; nlinarith
  have haw2 : a * w ≤ 2 * N := by dsimp [N]; nlinarith
  have hbw1 : N ≤ 300 * ((a + 1) * w) := by dsimp [N]; nlinarith
  have hbw2 : (a + 1) * w ≤ 2 * N := by dsimp [N]; nlinarith
  have hu := (abs_le.mp (happ ((a + 1) * w) hbw1 hbw2)).1
  have hl := (abs_le.mp (happ (a * w) haw1 haw2)).2
  have hcard := card_Ioc_eq_sub_pi6 (a := c) (l := a * w) (u := (a + 1) * w) hc_lt
    (Nat.mul_le_mul_right w (Nat.le_succ a))
  change ((blockSet c a (a + 1) w).card : ℝ) = _ at hcard
  have hdiff : (((a + 1) * w : ℕ) : ℝ) / (2 * Real.log (N : ℝ)) -
      ((a * w : ℕ) : ℝ) / (2 * Real.log (N : ℝ)) =
      (1 / 512 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) := by
    dsimp [N]; push_cast; ring
  linarith

private lemma prime_gt3_mod6 {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    HMod.hMod p (6 : ℕ) = 1 ∨ HMod.hMod p (6 : ℕ) = 5 := by
  have h2 : ¬ 2 ∣ p := fun hd => by rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3d : ¬ 3 ∣ p := fun hd => by rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  rw [Nat.dvd_iff_mod_eq_zero] at h2 h3d
  omega

private def targetU (w : ℕ) : Finset ℕ :=
  Finset.Icc (256 * w + 1) (260 * w)

private def modSet (w c : ℕ) : Finset ℕ :=
  (targetU w).filter (fun n => HMod.hMod n (6 : ℕ) = c)

private lemma upper_mod2_sum {w : ℕ} (hw : 4 ≤ w)
    (happ1 : ∀ t : ℕ, 256 * w ≤ 300 * t → t ≤ 2 * (256 * w) →
      |(pi6 1 t : ℝ) - (t : ℝ) / (2 * Real.log ((256 * w : ℕ) : ℝ))| ≤
        (1 / 1000000 : ℝ) * (((256 * w : ℕ) : ℝ) / Real.log ((256 * w : ℕ) : ℝ))) :
    (∑ n ∈ modSet w 2, (goldCount n : ℝ)) ≤
      (1310 / 262144 : ℝ) * ((256 * w : ℝ) * mainScale (256 * w)) + 4 * (w : ℝ) := by
  set N : ℕ := 256 * w
  let smallPairs : Finset (ℕ × ℕ) :=
    (modSet w 2).biUnion (fun n => ({3, n - 3} : Finset ℕ).image (fun p => (n, p)))
  let mainPairs : Finset (ℕ × ℕ) :=
    (Finset.range 260).biUnion (fun r =>
      (blockSet 1 r (r + 1) w).biUnion (fun p =>
        (blockSet 1 (255 - r) (260 - r) w).image (fun q => (p + q, p))))
  have hsigma : ∑ n ∈ modSet w 2, goldCount n =
      ((modSet w 2).sigma (fun n =>
        (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime))).card := by
    rw [Finset.card_sigma]
    rfl
  have hinj :
      ((modSet w 2).sigma (fun n =>
        (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime))).card ≤
        (smallPairs ∪ mainPairs).card := by
    refine Finset.card_le_card_of_injOn (fun x => (x.1, x.2)) ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hx) with ⟨hnM, hpF⟩
      rcases Finset.mem_filter.mp hnM with ⟨hnU, hn6⟩
      rcases Finset.mem_Icc.mp hnU with ⟨hn_lo, hn_hi⟩
      rcases Finset.mem_filter.mp hpF with ⟨hp_rg, hp_pr, hq_pr⟩
      set n : ℕ := x.1
      set p : ℕ := x.2
      set q : ℕ := n - p
      have hp_le : p ≤ n := by have := Finset.mem_range.mp hp_rg; omega
      have hpq : p + q = n := by omega
      by_cases hsmall : p ≤ 3 ∨ q ≤ 3
      · apply Finset.mem_coe.mpr (Finset.mem_union_left _ ?_)
        refine Finset.mem_biUnion.mpr ⟨n, hnM, ?_⟩
        have hp2 : p ≠ 2 := by
          intro hp2
          have hq_even : Even q := ⟨(n - 2) / 2, by omega⟩
          rcases hq_pr.eq_two_or_odd with hq2 | hq_odd
          · omega
          · rcases hq_even with ⟨m, hm⟩
            omega
        have hq2 : q ≠ 2 := by
          intro hq2
          have hp_even : Even p := ⟨(n - 2) / 2, by omega⟩
          rcases hp_pr.eq_two_or_odd with hp2' | hp_odd
          · omega
          · rcases hp_even with ⟨m, hm⟩
            omega
        have hp_ge2 := hp_pr.two_le
        have hq_ge2 := hq_pr.two_le
        have h3 : p = 3 ∨ p = n - 3 := by omega
        refine Finset.mem_image.mpr ⟨p, ?_, rfl⟩
        rcases h3 with hp3_eq | hpn3
        · rw [hp3_eq]; simp
        · rw [hpn3]; simp
      · have hp3 : 3 < p := by omega
        have hq3 : 3 < q := by omega
        have hp_mod := prime_gt3_mod6 hp_pr hp3
        have hq_mod := prime_gt3_mod6 hq_pr hq3
        have hp1 : HMod.hMod p (6 : ℕ) = 1 := by
          rcases hp_mod with h1 | h5 <;> rcases hq_mod with g1 | g5 <;> omega
        have hq1 : HMod.hMod q (6 : ℕ) = 1 := by
          rcases hp_mod with h1 | h5 <;> rcases hq_mod with g1 | g5 <;> omega
        let r : ℕ := (p - 1) / w
        have hr_lt : r < 260 := by
          dsimp [r]
          have : p - 1 < 260 * w := by omega
          exact Nat.div_lt_of_lt_mul (by linarith)
        have hp_lo : r * w < p := by
          dsimp [r]
          have h1 := Nat.div_mul_le_self (p - 1) w
          omega
        have hp_hi : p ≤ (r + 1) * w := by
          have h1 := Nat.div_add_mod (p - 1) w
          have h2 := Nat.mod_lt (p - 1) (by omega : 0 < w)
          have h4 : (r + 1) * w = w * ((p - 1) / w) + w := by dsimp [r]; ring
          omega
        have hq_lo : (255 - r) * w < q := by
          by_cases hr255 : r ≤ 255
          · have hsub : (255 - r) * w + (r + 1) * w = 256 * w := by
              rw [← Nat.add_mul]
              congr 1
              omega
            omega
          · have hzero : 255 - r = 0 := by omega
            rw [hzero, Nat.zero_mul]
            omega
        have hq_hi : q ≤ (260 - r) * w := by
          have : (260 - r) * w = 260 * w - r * w := Nat.sub_mul 260 r w
          omega
        apply Finset.mem_coe.mpr (Finset.mem_union_right _ ?_)
        refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨p,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_lo, hp_hi⟩, hp_pr, hp1⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨q,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_lo, hq_hi⟩, hq_pr, hq1⟩,
          Prod.ext hpq rfl⟩
    · intro u _ v _ huv
      cases u; cases v
      simp_all
  have hsmall_card : smallPairs.card ≤ 4 * w := by
    have hmod2_card : (modSet w 2).card ≤ 2 * w := by
      have hinj2 := Finset.card_le_card_of_injOn
        (f := fun n => (n - (256 * w + 1)) / 2)
        (s := modSet w 2)
        (t := Finset.range (2 * w))
        (by
          intro n hn
          rcases Finset.mem_filter.mp hn with ⟨hnI, hn6⟩
          rcases Finset.mem_Icc.mp hnI with ⟨h1, h2⟩
          refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
          dsimp only
          omega)
        (by
          intro a ha b hb hab
          rcases Finset.mem_filter.mp ha with ⟨haI, ha6⟩
          rcases Finset.mem_filter.mp hb with ⟨hbI, hb6⟩
          rcases Finset.mem_Icc.mp haI with ⟨ha1, _⟩
          rcases Finset.mem_Icc.mp hbI with ⟨hb1, _⟩
          dsimp only at hab
          omega)
      simpa using hinj2
    calc smallPairs.card
        ≤ ∑ n ∈ modSet w 2, (({3, n - 3} : Finset ℕ).image (fun p => (n, p))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _n ∈ modSet w 2, 2 := by
          refine Finset.sum_le_sum (fun n _ => ?_)
          exact Finset.card_image_le.trans (Finset.card_insert_le _ _)
      _ = 2 * (modSet w 2).card := by simp [mul_comm]
      _ ≤ 4 * w := by omega
  have hmain_card : (mainPairs.card : ℝ) ≤
      (1310 / 262144 : ℝ) * ((256 * w : ℝ) * mainScale (256 * w)) := by
    have hnat : mainPairs.card ≤ ∑ r ∈ Finset.range 260,
        (blockSet 1 r (r + 1) w).card * (blockSet 1 (255 - r) (260 - r) w).card := by
      calc mainPairs.card
          ≤ ∑ r ∈ Finset.range 260,
              ((blockSet 1 r (r + 1) w).biUnion (fun p =>
                (blockSet 1 (255 - r) (260 - r) w).image (fun q => (p + q, p)))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ r ∈ Finset.range 260, ∑ _p ∈ blockSet 1 r (r + 1) w,
              (blockSet 1 (255 - r) (260 - r) w).card := by
            refine Finset.sum_le_sum (fun r _ => ?_)
            exact Finset.card_biUnion_le.trans
              (Finset.sum_le_sum (fun _ _ => Finset.card_image_le))
        _ = _ := by simp [Finset.sum_const, smul_eq_mul]
    have hreal : (mainPairs.card : ℝ) ≤ ∑ r ∈ Finset.range 260,
        ((blockSet 1 r (r + 1) w).card : ℝ) *
          ((blockSet 1 (255 - r) (260 - r) w).card : ℝ) := by
      exact_mod_cast hnat
    let S : ℝ := ((256 * w : ℕ) : ℝ) / Real.log ((256 * w : ℕ) : ℝ)
    have hlog_pos : 0 < Real.log ((256 * w : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < 256 * w))
    have hS_nn : 0 ≤ S := by dsimp [S]; positivity
    have hterm : ∀ r ∈ Finset.range 260,
        ((blockSet 1 r (r + 1) w).card : ℝ) *
          ((blockSet 1 (255 - r) (260 - r) w).card : ℝ) ≤
          ((1 / 512 + 2 / 1000000 : ℝ) * S) * ((5 / 512 + 2 / 1000000 : ℝ) * S) := by
      intro r hr
      have hr_lt : r < 260 := Finset.mem_range.mp hr
      have hb1 := blockSet_upper (c := 1) (a := r) (b := r + 1) (w := w)
        (δ := 1 / 1000000) (by decide) (Nat.le_succ r) (by omega) (by omega)
        (by norm_num) happ1
      have hb2 := blockSet_upper (c := 1) (a := 255 - r) (b := 260 - r) (w := w)
        (δ := 1 / 1000000) (by decide) (by omega) (by omega) (by omega)
        (by norm_num) happ1
      have hdiff5 : ((260 - r - (255 - r) : ℕ) : ℝ) ≤ 5 := by
        exact_mod_cast (show 260 - r - (255 - r) ≤ 5 by omega)
      have hb1' : ((blockSet 1 r (r + 1) w).card : ℝ) ≤ (1 / 512 + 2 / 1000000 : ℝ) * S := by
        have hstep : (((r + 1 - r : ℕ) : ℝ) / 512 + 2 * (1 / 1000000 : ℝ)) * S ≤
            (1 / 512 + 2 / 1000000 : ℝ) * S := by
          have hr1 : ((r + 1 - r : ℕ) : ℝ) = 1 := by norm_num
          rw [hr1]
          exact mul_le_mul_of_nonneg_right (by norm_num) hS_nn
        exact hb1.trans hstep
      have hb2' : ((blockSet 1 (255 - r) (260 - r) w).card : ℝ) ≤
          (5 / 512 + 2 / 1000000 : ℝ) * S := by
        have hstep : (((260 - r - (255 - r) : ℕ) : ℝ) / 512 + 2 * (1 / 1000000 : ℝ)) * S ≤
            (5 / 512 + 2 / 1000000 : ℝ) * S :=
          mul_le_mul_of_nonneg_right (by linarith) hS_nn
        exact hb2.trans hstep
      exact mul_le_mul hb1' hb2' (Nat.cast_nonneg _) (by positivity)
    have hSS : S * S = (256 * w : ℝ) * mainScale (256 * w) := by
      dsimp [S, mainScale]
      push_cast
      ring
    have hnum : (260 : ℝ) * (1 / 512 + 2 / 1000000) * (5 / 512 + 2 / 1000000) ≤
        1310 / 262144 := by norm_num
    calc (mainPairs.card : ℝ)
        ≤ ∑ r ∈ Finset.range 260,
            ((blockSet 1 r (r + 1) w).card : ℝ) *
              ((blockSet 1 (255 - r) (260 - r) w).card : ℝ) := hreal
      _ ≤ ∑ _r ∈ Finset.range 260,
            ((1 / 512 + 2 / 1000000 : ℝ) * S) * ((5 / 512 + 2 / 1000000 : ℝ) * S) :=
          Finset.sum_le_sum hterm
      _ = (260 : ℝ) * (1 / 512 + 2 / 1000000) * (5 / 512 + 2 / 1000000) * (S * S) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (1310 / 262144 : ℝ) * (S * S) :=
          mul_le_mul_of_nonneg_right hnum (mul_self_nonneg S)
      _ = (1310 / 262144 : ℝ) * ((256 * w : ℝ) * mainScale (256 * w)) := by rw [hSS]
  have hunion_card : ((smallPairs ∪ mainPairs).card : ℝ) ≤
      (smallPairs.card : ℝ) + (mainPairs.card : ℝ) := by
    exact_mod_cast Finset.card_union_le smallPairs mainPairs
  have htot : (∑ n ∈ modSet w 2, (goldCount n : ℝ)) ≤
      (smallPairs.card : ℝ) + (mainPairs.card : ℝ) := by
    have hc : (∑ n ∈ modSet w 2, (goldCount n : ℝ)) =
        ((∑ n ∈ modSet w 2, goldCount n : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
    rw [hc, hsigma]
    exact (Nat.cast_le.mpr hinj).trans hunion_card
  have hsmR : (smallPairs.card : ℝ) ≤ 4 * (w : ℝ) := by exact_mod_cast hsmall_card
  linarith

private lemma lower_mod0_sum {w : ℕ} (hw : 4 ≤ w)
    (happ1 : ∀ t : ℕ, 256 * w ≤ 300 * t → t ≤ 2 * (256 * w) →
      |(pi6 1 t : ℝ) - (t : ℝ) / (2 * Real.log ((256 * w : ℕ) : ℝ))| ≤
        (1 / 1000000 : ℝ) * (((256 * w : ℕ) : ℝ) / Real.log ((256 * w : ℕ) : ℝ)))
    (happ5 : ∀ t : ℕ, 256 * w ≤ 300 * t → t ≤ 2 * (256 * w) →
      |(pi6 5 t : ℝ) - (t : ℝ) / (2 * Real.log ((256 * w : ℕ) : ℝ))| ≤
        (1 / 1000000 : ℝ) * (((256 * w : ℕ) : ℝ) / Real.log ((256 * w : ℕ) : ℝ))) :
    (1500 / 262144 : ℝ) * ((256 * w : ℝ) * mainScale (256 * w)) ≤
      ∑ n ∈ modSet w 0, (goldCount n : ℝ) := by
  obtain ⟨R, hR_eq⟩ : ∃ R : ℕ, R = 254 := ⟨254, rfl⟩
  obtain ⟨S3, hS3_eq⟩ : ∃ S3 : ℕ, S3 = 3 := ⟨3, rfl⟩
  let idxSet : Finset (ℕ × ℕ × Bool) :=
    Finset.Icc 1 R ×ˢ (Finset.range S3 ×ˢ ({false, true} : Finset Bool))
  let box : (ℕ × ℕ × Bool) → Finset (ℕ × ℕ) := fun z =>
    let r := z.1
    let s := z.2.1
    let c1 := if z.2.2 then 5 else 1
    let c2 := if z.2.2 then 1 else 5
    blockSet c1 r (r + 1) w ×ˢ blockSet c2 (256 + s - r) (257 + s - r) w
  let allBoxes : Finset (Σ _ : ℕ × ℕ × Bool, ℕ × ℕ) := idxSet.sigma box
  have hsigma : ∑ n ∈ modSet w 0, goldCount n =
      ((modSet w 0).sigma (fun n =>
        (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime))).card := by
    rw [Finset.card_sigma]
    rfl
  have hinj : allBoxes.card ≤
      ((modSet w 0).sigma (fun n =>
        (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime))).card := by
    refine Finset.card_le_card_of_injOn
      (fun x => (⟨x.2.1 + x.2.2, x.2.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hx) with ⟨hzI, hpqB⟩
      rcases Finset.mem_product.mp hzI with ⟨hrI, hsB⟩
      rcases Finset.mem_product.mp hsB with ⟨hsR, _hbU⟩
      rcases Finset.mem_Icc.mp hrI with ⟨hr1, hr254⟩
      have hs_lt : x.1.2.1 < 3 := by have := Finset.mem_range.mp hsR; omega
      rcases Finset.mem_product.mp hpqB with ⟨hpB, hqB⟩
      rcases Finset.mem_filter.mp hpB with ⟨hpI, hp_pr, hp_c⟩
      rcases Finset.mem_filter.mp hqB with ⟨hqI, hq_pr, hq_c⟩
      rcases Finset.mem_Ioc.mp hpI with ⟨hp_lo, hp_hi⟩
      rcases Finset.mem_Ioc.mp hqI with ⟨hq_lo, hq_hi⟩
      set r : ℕ := x.1.1
      set s : ℕ := x.1.2.1
      set p : ℕ := x.2.1
      set q : ℕ := x.2.2
      have hsum_lo : 256 * w + 1 ≤ p + q := by
        have h0 : 256 * w ≤ (256 + s) * w := Nat.mul_le_mul_right w (by omega)
        have h1 : (r + (256 + s - r)) * w = (256 + s) * w := by congr 1; omega
        have h2 : r * w + (256 + s - r) * w = (r + (256 + s - r)) * w := (Nat.add_mul _ _ _).symm
        omega
      have hsum_hi : p + q ≤ 260 * w := by
        have h1 : ((r + 1) + (257 + s - r)) * w = (258 + s) * w := by congr 1; omega
        have h2 : (r + 1) * w + (257 + s - r) * w = ((r + 1) + (257 + s - r)) * w :=
          (Nat.add_mul _ _ _).symm
        have h3 : (258 + s) * w ≤ 260 * w := Nat.mul_le_mul_right w (by omega)
        omega
      have hmod0 : HMod.hMod (p + q) (6 : ℕ) = 0 := by
        cases hbool : x.1.2.2 <;> simp [hbool] at hp_c hq_c <;> omega
      apply Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsum_lo, hsum_hi⟩, hmod0⟩
      · dsimp only
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_pr, ?_⟩
        simpa only [Nat.add_sub_cancel_left] using hq_pr
    · intro u hu v hv huv
      rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hu) with ⟨huI, hupq⟩
      rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hv) with ⟨hvI, hvpq⟩
      rcases Finset.mem_product.mp huI with ⟨hurI, husB⟩
      rcases Finset.mem_product.mp hvI with ⟨hvrI, hvsB⟩
      rcases Finset.mem_Icc.mp hurI with ⟨hur1, hur254⟩
      rcases Finset.mem_Icc.mp hvrI with ⟨hvr1, hvr254⟩
      rcases Finset.mem_product.mp hupq with ⟨hupB, huqB⟩
      rcases Finset.mem_product.mp hvpq with ⟨hvpB, hvqB⟩
      rcases Finset.mem_filter.mp hupB with ⟨hupI, _, hup_c⟩
      rcases Finset.mem_filter.mp huqB with ⟨huqI, _, huq_c⟩
      rcases Finset.mem_filter.mp hvpB with ⟨hvpI, _, hvp_c⟩
      rcases Finset.mem_filter.mp hvqB with ⟨hvqI, _, hvq_c⟩
      rcases Finset.mem_Ioc.mp hupI with ⟨hup_lo, hup_hi⟩
      rcases Finset.mem_Ioc.mp huqI with ⟨huq_lo, huq_hi⟩
      rcases Finset.mem_Ioc.mp hvpI with ⟨hvp_lo, hvp_hi⟩
      rcases Finset.mem_Ioc.mp hvqI with ⟨hvq_lo, hvq_hi⟩
      dsimp only at huv
      have hp_eq : u.2.1 = v.2.1 := congrArg Sigma.snd huv
      have hsum_eq : u.2.1 + u.2.2 = v.2.1 + v.2.2 := congrArg Sigma.fst huv
      have hq_eq : u.2.2 = v.2.2 := by omega
      have hr_eq : u.1.1 = v.1.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (u.1.1 + 1) * w ≤ v.1.1 * w := Nat.mul_le_mul_right w (by omega)
          omega
        · have : (v.1.1 + 1) * w ≤ u.1.1 * w := Nat.mul_le_mul_right w (by omega)
          omega
      have hs_eq : u.1.2.1 = v.1.2.1 := by
        have h257u : 257 + u.1.2.1 - u.1.1 = 256 + u.1.2.1 - u.1.1 + 1 := by omega
        have h257v : 257 + v.1.2.1 - v.1.1 = 256 + v.1.2.1 - v.1.1 + 1 := by omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (257 + u.1.2.1 - u.1.1) * w ≤ (256 + v.1.2.1 - v.1.1) * w :=
            Nat.mul_le_mul_right w (by omega)
          omega
        · have : (257 + v.1.2.1 - v.1.1) * w ≤ (256 + u.1.2.1 - u.1.1) * w :=
            Nat.mul_le_mul_right w (by omega)
          omega
      have hb_eq : u.1.2.2 = v.1.2.2 := by
        rw [hp_eq] at hup_c
        cases hu_b : u.1.2.2 <;> cases hv_b : v.1.2.2 <;>
          simp [hu_b, hv_b] at hup_c hvp_c ⊢ <;> omega
      rcases u with ⟨⟨ur, us, ub⟩, ⟨up, uq⟩⟩
      rcases v with ⟨⟨vr, vs, vb⟩, ⟨vp, vq⟩⟩
      simp_all
  let S : ℝ := ((256 * w : ℕ) : ℝ) / Real.log ((256 * w : ℕ) : ℝ)
  have hlog_pos : 0 < Real.log ((256 * w : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 256 * w))
  have hbox_lb : ∀ z ∈ idxSet,
      ((1 / 512 - 2 / 1000000 : ℝ) * S) ^ 2 ≤ ((box z).card : ℝ) := by
    intro z hz
    rcases Finset.mem_product.mp hz with ⟨hrI, hsB⟩
    rcases Finset.mem_product.mp hsB with ⟨hsR, _⟩
    rcases Finset.mem_Icc.mp hrI with ⟨hr1, hr254⟩
    have hs_lt : z.2.1 < 3 := by have := Finset.mem_range.mp hsR; omega
    have hcard_prod : ((box z).card : ℝ) =
        ((blockSet (if z.2.2 then 5 else 1) z.1 (z.1 + 1) w).card : ℝ) *
          ((blockSet (if z.2.2 then 1 else 5) (256 + z.2.1 - z.1)
            (257 + z.2.1 - z.1) w).card : ℝ) := by
      dsimp [box]
      rw [Finset.card_product, Nat.cast_mul]
    have h257 : 257 + z.2.1 - z.1 = (256 + z.2.1 - z.1) + 1 := by omega
    have hcoef : (1 / 512 - 2 / 1000000 : ℝ) * S =
        (1 / 512 - 2 * (1 / 1000000 : ℝ)) *
          (((256 * w : ℕ) : ℝ) / Real.log ((256 * w : ℕ) : ℝ)) := by
      dsimp [S]; ring
    rw [hcard_prod, h257, sq]
    cases z.2.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := blockSet_lower (c := 1) (a := z.1) (w := w) (δ := 1 / 1000000)
        (by decide) hr1 (by omega) (by omega) (by norm_num) happ1
      have h2 := blockSet_lower (c := 5) (a := 256 + z.2.1 - z.1) (w := w) (δ := 1 / 1000000)
        (by decide) (by omega) (by omega) (by omega) (by norm_num) happ5
      exact mul_le_mul (by rw [hcoef]; exact h1) (by rw [hcoef]; exact h2)
        (by positivity) (Nat.cast_nonneg _)
    · simp only [↓reduceIte]
      have h1 := blockSet_lower (c := 5) (a := z.1) (w := w) (δ := 1 / 1000000)
        (by decide) hr1 (by omega) (by omega) (by norm_num) happ5
      have h2 := blockSet_lower (c := 1) (a := 256 + z.2.1 - z.1) (w := w) (δ := 1 / 1000000)
        (by decide) (by omega) (by omega) (by omega) (by norm_num) happ1
      exact mul_le_mul (by rw [hcoef]; exact h1) (by rw [hcoef]; exact h2)
        (by positivity) (Nat.cast_nonneg _)
  have hidx_card : idxSet.card = 1524 := by
    dsimp [idxSet]
    rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Finset.card_range, hR_eq, hS3_eq]
    have hb : ({false, true} : Finset Bool).card = 2 := by decide
    rw [hb]
  have hall_card : (allBoxes.card : ℝ) = ∑ z ∈ idxSet, ((box z).card : ℝ) := by
    dsimp [allBoxes]
    rw [Finset.card_sigma, Nat.cast_sum]
  have hSS : S ^ 2 = (256 * w : ℝ) * mainScale (256 * w) := by
    dsimp [S, mainScale]
    push_cast
    ring
  have hnum : (1500 / 262144 : ℝ) ≤ 1524 * (1 / 512 - 2 / 1000000) ^ 2 := by norm_num
  have htot : (allBoxes.card : ℝ) ≤ ∑ n ∈ modSet w 0, (goldCount n : ℝ) := by
    have hc : (∑ n ∈ modSet w 0, (goldCount n : ℝ)) =
        ((∑ n ∈ modSet w 0, goldCount n : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
    rw [hc, hsigma]
    exact_mod_cast hinj
  calc (1500 / 262144 : ℝ) * ((256 * w : ℝ) * mainScale (256 * w))
      = (1500 / 262144 : ℝ) * S ^ 2 := by rw [hSS]
    _ ≤ (1524 * (1 / 512 - 2 / 1000000 : ℝ) ^ 2) * S ^ 2 :=
        mul_le_mul_of_nonneg_right hnum (sq_nonneg S)
    _ = (idxSet.card : ℝ) * ((1 / 512 - 2 / 1000000 : ℝ) * S) ^ 2 := by
        rw [hidx_card]; push_cast; ring
    _ = ∑ _z ∈ idxSet, ((1 / 512 - 2 / 1000000 : ℝ) * S) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ idxSet, ((box z).card : ℝ) := Finset.sum_le_sum hbox_lb
    _ = (allBoxes.card : ℝ) := hall_card.symm
    _ ≤ ∑ n ∈ modSet w 0, (goldCount n : ℝ) := htot

private lemma window_diff_bound {B K : ℕ} {M V : ℝ}
    (hB : HMod.hMod B (6 : ℕ) = 0) (hK : 1 ≤ K) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hvar :
      let E := (Finset.Icc (B + 1) (B + 24 * K)).filter Even
      let S := ∑ n ∈ E, (goldCount n : ℝ)
      ∑ n ∈ E, ((goldCount n : ℝ) - S / (E.card : ℝ)) ^ 2 ≤
        (E.card : ℝ) * M ^ 2 * V ^ 2) :
    (∑ n ∈ (Finset.Icc (B + 1) (B + 24 * K)).filter (fun n => HMod.hMod n (6 : ℕ) = 0),
        (goldCount n : ℝ)) -
      (∑ n ∈ (Finset.Icc (B + 1) (B + 24 * K)).filter (fun n => HMod.hMod n (6 : ℕ) = 2),
        (goldCount n : ℝ)) ≤
      12 * (K : ℝ) * M * V := by
  let E := (Finset.Icc (B + 1) (B + 24 * K)).filter Even
  let A0 := (Finset.Icc (B + 1) (B + 24 * K)).filter (fun n => HMod.hMod n (6 : ℕ) = 0)
  let A2 := (Finset.Icc (B + 1) (B + 24 * K)).filter (fun n => HMod.hMod n (6 : ℕ) = 2)
  have hE_eq : E = (Finset.range (12 * K)).image (fun m => B + 2 * m + 2) := by
    ext n
    simp only [E, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨t, rfl⟩⟩
      refine ⟨(2 * t - B - 2) / 2, by omega, by omega⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨B / 2 + m + 1, by omega⟩⟩
  have hA0_eq : A0 = (Finset.range (4 * K)).image (fun m => B + 6 * m + 6) := by
    ext n
    simp only [A0, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hn6⟩
      refine ⟨(n - B - 6) / 6, by omega, by omega⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hA2_eq : A2 = (Finset.range (4 * K)).image (fun m => B + 6 * m + 2) := by
    ext n
    simp only [A2, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hn6⟩
      refine ⟨(n - B - 2) / 6, by omega, by omega⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hE_card : E.card = 12 * K := by
    rw [hE_eq, Finset.card_image_of_injective _ (fun u v h => by omega),
      Finset.card_range]
  have hA0_card : A0.card = 4 * K := by
    rw [hA0_eq, Finset.card_image_of_injective _ (fun u v h => by omega),
      Finset.card_range]
  have hA2_card : A2.card = 4 * K := by
    rw [hA2_eq, Finset.card_image_of_injective _ (fun u v h => by omega),
      Finset.card_range]
  have hA0_sub : A0 ⊆ E := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hn6⟩
    exact Finset.mem_filter.mpr ⟨hnI, ⟨n / 2, by omega⟩⟩
  have hA2_sub : A2 ⊆ E := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hn6⟩
    exact Finset.mem_filter.mpr ⟨hnI, ⟨n / 2, by omega⟩⟩
  have hdisj : Disjoint A0 A2 := by
    rw [Finset.disjoint_left]
    intro n hn0 hn2
    have h0 := (Finset.mem_filter.mp hn0).2
    have h2 := (Finset.mem_filter.mp hn2).2
    omega
  let μ : ℝ := (∑ n ∈ E, (goldCount n : ℝ)) / (E.card : ℝ)
  let S0 : ℝ := ∑ n ∈ A0, (goldCount n : ℝ)
  let S2 : ℝ := ∑ n ∈ A2, (goldCount n : ℝ)
  have hcs0 : (S0 - (4 * K : ℝ) * μ) ^ 2 ≤
      (4 * K : ℝ) * ∑ n ∈ A0, ((goldCount n : ℝ) - μ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq A0 (fun _ => (1 : ℝ)) (fun n => (goldCount n : ℝ) - μ)
    have h1 : ∑ _n ∈ A0, (1 : ℝ) ^ 2 = (4 * K : ℝ) := by
      simp [hA0_card]
    have h2 : ∑ n ∈ A0, (1 : ℝ) * ((goldCount n : ℝ) - μ) = S0 - (4 * K : ℝ) * μ := by
      simp [S0, Finset.sum_sub_distrib, hA0_card]
    rw [h1, h2] at h
    exact h
  have hcs2 : ((4 * K : ℝ) * μ - S2) ^ 2 ≤
      (4 * K : ℝ) * ∑ n ∈ A2, ((goldCount n : ℝ) - μ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq A2 (fun _ => (1 : ℝ)) (fun n => μ - (goldCount n : ℝ))
    have h1 : ∑ _n ∈ A2, (1 : ℝ) ^ 2 = (4 * K : ℝ) := by
      simp [hA2_card]
    have h2 : ∑ n ∈ A2, (1 : ℝ) * (μ - (goldCount n : ℝ)) = (4 * K : ℝ) * μ - S2 := by
      simp [S2, Finset.sum_sub_distrib, hA2_card]
    have h3 : ∑ n ∈ A2, (μ - (goldCount n : ℝ)) ^ 2 = ∑ n ∈ A2, ((goldCount n : ℝ) - μ) ^ 2 :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, h2, h3] at h
    exact h
  have hunion_sub : A0 ∪ A2 ⊆ E := Finset.union_subset hA0_sub hA2_sub
  have hsum_disj :
      (∑ n ∈ A0, ((goldCount n : ℝ) - μ) ^ 2) + (∑ n ∈ A2, ((goldCount n : ℝ) - μ) ^ 2) ≤
        ∑ n ∈ E, ((goldCount n : ℝ) - μ) ^ 2 := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hunion_sub (fun _ _ _ => sq_nonneg _)
  have hvar' : ∑ n ∈ E, ((goldCount n : ℝ) - μ) ^ 2 ≤ (12 * K : ℝ) * M ^ 2 * V ^ 2 := by
    have hcardR : (E.card : ℝ) = 12 * (K : ℝ) := by exact_mod_cast hE_card
    calc ∑ n ∈ E, ((goldCount n : ℝ) - μ) ^ 2
        ≤ (E.card : ℝ) * M ^ 2 * V ^ 2 := hvar
      _ = (12 * K : ℝ) * M ^ 2 * V ^ 2 := by rw [hcardR]
  have hsq_diff : (S0 - S2) ^ 2 ≤ (12 * (K : ℝ) * M * V) ^ 2 := by
    have htwo : (S0 - S2) ^ 2 ≤ 2 * (S0 - (4 * K : ℝ) * μ) ^ 2 + 2 * ((4 * K : ℝ) * μ - S2) ^ 2 := by
      nlinarith [sq_nonneg ((S0 - (4 * K : ℝ) * μ) - ((4 * K : ℝ) * μ - S2))]
    calc (S0 - S2) ^ 2
        ≤ 2 * ((4 * K : ℝ) * ∑ n ∈ A0, ((goldCount n : ℝ) - μ) ^ 2) +
            2 * ((4 * K : ℝ) * ∑ n ∈ A2, ((goldCount n : ℝ) - μ) ^ 2) := by
          linarith
      _ = (8 * K : ℝ) * ((∑ n ∈ A0, ((goldCount n : ℝ) - μ) ^ 2) +
            (∑ n ∈ A2, ((goldCount n : ℝ) - μ) ^ 2)) := by ring
      _ ≤ (8 * K : ℝ) * ∑ n ∈ E, ((goldCount n : ℝ) - μ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_disj (by positivity)
      _ ≤ (8 * K : ℝ) * ((12 * K : ℝ) * M ^ 2 * V ^ 2) :=
          mul_le_mul_of_nonneg_left hvar' (by positivity)
      _ = 96 * ((K : ℝ) * M * V) ^ 2 := by ring
      _ ≤ (12 * (K : ℝ) * M * V) ^ 2 := by nlinarith [sq_nonneg ((K : ℝ) * M * V)]
  have h_abs := abs_le_of_sq_le_sq' hsq_diff (by positivity)
  exact h_abs.2

private lemma partition_modSet (K c : ℕ) :
    ∑ j ∈ Finset.range (2 * K ^ 2),
      ∑ n ∈ (Finset.Icc (256 * (12 * K ^ 3) + j * (24 * K) + 1)
          (256 * (12 * K ^ 3) + (j + 1) * (24 * K))).filter (fun n => HMod.hMod n (6 : ℕ) = c),
        (goldCount n : ℝ) =
      ∑ n ∈ modSet (12 * K ^ 3) c, (goldCount n : ℝ) := by
  let piece : ℕ → Finset ℕ := fun j =>
    (Finset.Icc (256 * (12 * K ^ 3) + j * (24 * K) + 1)
      (256 * (12 * K ^ 3) + (j + 1) * (24 * K))).filter (fun n => HMod.hMod n (6 : ℕ) = c)
  have hpw : Set.PairwiseDisjoint (↑(Finset.range (2 * K ^ 2)) : Set ℕ) piece := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro n hni hnj
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hni).1 with ⟨hi1, hi2⟩
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hnj).1 with ⟨hj1, hj2⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (i + 1) * (24 * K) ≤ j * (24 * K) := Nat.mul_le_mul_right _ (by omega)
      omega
    · have : (j + 1) * (24 * K) ≤ i * (24 * K) := Nat.mul_le_mul_right _ (by omega)
      omega
  have hbi : (Finset.range (2 * K ^ 2)).biUnion piece = modSet (12 * K ^ 3) c := by
    ext n
    simp only [piece, modSet, targetU, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨j, hj, ⟨h1, h2⟩, hc_eq⟩
      have hmax : (j + 1) * (24 * K) ≤ 4 * (12 * K ^ 3) := by
        have hle : j + 1 ≤ 2 * K ^ 2 := by omega
        calc (j + 1) * (24 * K) ≤ (2 * K ^ 2) * (24 * K) := Nat.mul_le_mul_right _ hle
          _ = 4 * (12 * K ^ 3) := by ring
      exact ⟨⟨by omega, by omega⟩, hc_eq⟩
    · rintro ⟨⟨h1, h2⟩, hc_eq⟩
      by_cases hK0 : K = 0
      · subst hK0; omega
      · have h24K : 0 < 24 * K := by omega
        let j : ℕ := (n - (256 * (12 * K ^ 3) + 1)) / (24 * K)
        have hj_lt : j < 2 * K ^ 2 := by
          dsimp [j]
          apply Nat.div_lt_of_lt_mul
          have : 24 * K * (2 * K ^ 2) = 4 * (12 * K ^ 3) := by ring
          omega
        have hlo : 256 * (12 * K ^ 3) + j * (24 * K) + 1 ≤ n := by
          dsimp [j]
          have hd := Nat.div_mul_le_self (n - (256 * (12 * K ^ 3) + 1)) (24 * K)
          omega
        have hhi : n ≤ 256 * (12 * K ^ 3) + (j + 1) * (24 * K) := by
          have hd := Nat.div_add_mod (n - (256 * (12 * K ^ 3) + 1)) (24 * K)
          have hm := Nat.mod_lt (n - (256 * (12 * K ^ 3) + 1)) h24K
          have hstep : (j + 1) * (24 * K) =
              (24 * K) * ((n - (256 * (12 * K ^ 3) + 1)) / (24 * K)) + 24 * K := by
            dsimp [j]; ring
          omega
        exact ⟨j, hj_lt, ⟨hlo, hhi⟩, hc_eq⟩
  rw [← hbi, Finset.sum_biUnion hpw]

theorem Conjectures.Cuts.Refuteac612611962d8b5c1ddcf228 :
    ¬ (∀ (x1 : ℝ),
        (0 : ℝ) < x1 →
          have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ Finset.Icc (x3 - x4) x3 | Even x5};
          have x4 : ℕ → ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x4 - x5)}.card;
          have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => ∑ x7 ∈ x3 x5 x6, (↑(x4 x7) : ℝ);
          have x6 : ℕ → ℝ := fun (x6 : ℕ) => (↑x6 : ℝ) / Real.log (↑x6 : ℝ) ^ (2 : ℕ);
          ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ ∃ (x8 : ℕ), ∀ (x9 x10 : ℕ),
            x8 ≤ x9 → x10 ≤ x9 →
            (↑x9 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x10 : ℝ) →
            (↑x10 : ℝ) < (↑x9 : ℝ) ^ (1 / 2 : ℝ) →
            ∑ x15 ∈ x3 x9 x10, ((↑(x4 x15) : ℝ) - x5 x9 x10 / (↑(x3 x9 x10).card : ℝ)) ^ (2 : ℕ) ≤
              (↑(x3 x9 x10).card : ℝ) * x6 x9 ^ (2 : ℕ) * (↑x10 : ℝ) ^ (-x7)) := by
  intro hMain
  obtain ⟨d, hd_pos, _hd_lt1, X₀, hVar⟩ := hMain (33 / 120 : ℝ) (by norm_num)
  obtain ⟨X₁, happ1⟩ := approx_mod6
    1 (by decide) (1 / 1000000 : ℝ) (by norm_num)
  obtain ⟨X₅, happ5⟩ := approx_mod6
    5 (by decide) (1 / 1000000 : ℝ) (by norm_num)
  have htend_decay : Tendsto (fun K : ℕ => ((24 * K - 1 : ℕ) : ℝ) ^ (-(d / 2))) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-(d / 2))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < d / 2)
    have h2 : Tendsto (fun K : ℕ => ((24 * K - 1 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop.mpr (fun b => ?_)
      filter_upwards [eventually_ge_atTop (Nat.ceil b + 1)] with K hK
      have hb : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
      have hK' : ((Nat.ceil b : ℕ) : ℝ) ≤ ((24 * K - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show Nat.ceil b ≤ 24 * K - 1 by omega)
      linarith
    exact h1.comp h2
  have hev_decay := (tendsto_order.mp htend_decay).2 (1 / 1000000 : ℝ) (by norm_num)
  have htend_log : Tendsto (fun K : ℕ =>
      (Real.log ((3072 * K ^ 3 : ℕ) : ℝ)) ^ (2 : ℕ) / ((3072 * K ^ 3 : ℕ) : ℝ)) atTop (nhds 0) := by
    have hbase : Tendsto (fun x : ℝ => Real.log x ^ (2 : ℕ) / ((1 : ℝ) * x + 0)) atTop (nhds 0) :=
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have hnat : Tendsto (fun K : ℕ => ((3072 * K ^ 3 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop.mpr (fun b => ?_)
      filter_upwards [eventually_ge_atTop (Nat.ceil b + 1)] with K hK
      have hb : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
      have hK' : ((Nat.ceil b : ℕ) : ℝ) ≤ ((3072 * K ^ 3 : ℕ) : ℝ) := by
        have hK_cube : K ≤ K ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) K
        have : Nat.ceil b ≤ 3072 * K ^ 3 := by omega
        exact_mod_cast this
      linarith
    refine (hbase.comp hnat).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K _hK
    simp only [Function.comp_apply, one_mul, add_zero]
  have hev_log := (tendsto_order.mp htend_log).2 (1 / 1000 : ℝ) (by norm_num)
  have hcomb := (eventually_ge_atTop (max 10 (max X₀ (max X₁ X₅)))).and
    (hev_decay.and hev_log)
  obtain ⟨K, hKmax, hdecay, hlog_small⟩ := hcomb.exists
  have hK10 : 10 ≤ K := le_trans (le_max_left _ _) hKmax
  have hKX0 : X₀ ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hKmax)
  have hKX1 : X₁ ≤ K :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hKmax))
  have hKX5 : X₅ ≤ K :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hKmax))
  set w : ℕ := 12 * K ^ 3
  set N : ℕ := 256 * w
  set H : ℕ := 24 * K - 1
  have hK_cube : K ≤ K ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) K
  have hN_eq : N = 3072 * K ^ 3 := by dsimp [N, w]; ring
  have hw4 : 4 ≤ w := by dsimp [w]; omega
  have hN_pos : 0 < (N : ℝ) := by
    have : 0 < N := by rw [hN_eq]; omega
    exact_mod_cast this
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by rw [hN_eq]; omega : 1 < N))
  have hM_pos : 0 < mainScale N := by
    unfold mainScale
    exact div_pos hN_pos (sq_pos_of_pos hlogN_pos)
  have h1 := happ1 N (by rw [hN_eq]; omega)
  have h5 := happ5 N (by rw [hN_eq]; omega)
  have hlo0 := lower_mod0_sum hw4 h1 h5
  have hhi2 := upper_mod2_sum hw4 h1
  have h4w_le : 4 * (w : ℝ) ≤ (1 / 64000 : ℝ) *
      ((256 * w : ℝ) * mainScale N) := by
    have hls : (Real.log (N : ℝ)) ^ 2 / (N : ℝ) < 1 / 1000 := by
      simpa [hN_eq] using hlog_small
    have hmul1 : 1000 * (Real.log (N : ℝ)) ^ 2 < (N : ℝ) := by
      have := (div_lt_iff₀ hN_pos).mp hls
      linarith
    have h1000 : (1000 : ℝ) ≤ mainScale N := by
      unfold mainScale
      exact (le_div_iff₀ (sq_pos_of_pos hlogN_pos)).mpr hmul1.le
    have hNR : (256 * w : ℝ) = (N : ℝ) := by dsimp [N]; push_cast; ring
    have hwR : 4 * (w : ℝ) = (1 / 64 : ℝ) * (N : ℝ) := by dsimp [N]; push_cast; ring
    rw [hwR, hNR]
    nlinarith
  let V : ℝ := ((H : ℕ) : ℝ) ^ (-(d / 2))
  have hV_nn : 0 ≤ V := Real.rpow_nonneg (Nat.cast_nonneg H) _
  have hV_lt : V < 1 / 1000000 := by simpa [V, H] using hdecay
  have hwin : ∀ j ∈ Finset.range (2 * K ^ 2),
      (∑ n ∈ (Finset.Icc (256 * w + j * (24 * K) + 1)
          (256 * w + (j + 1) * (24 * K))).filter (fun n => HMod.hMod n (6 : ℕ) = 0),
        (goldCount n : ℝ)) -
      (∑ n ∈ (Finset.Icc (256 * w + j * (24 * K) + 1)
          (256 * w + (j + 1) * (24 * K))).filter (fun n => HMod.hMod n (6 : ℕ) = 2),
        (goldCount n : ℝ)) ≤
      (24 / 1000000 : ℝ) * (K : ℝ) *
        mainScale N := by
    intro j hj
    have hj_lt : j < 2 * K ^ 2 := Finset.mem_range.mp hj
    let B : ℕ := 256 * w + j * (24 * K)
    let X : ℕ := B + 24 * K
    have hX_eq : X = 256 * w + (j + 1) * (24 * K) := by dsimp [X, B]; ring
    have hXH_sub : X - H = B + 1 := by dsimp [X, H]; omega
    have hX_lo : N ≤ X := by dsimp [X, B, N]; omega
    have hX_hi : X ≤ 260 * w := by
      rw [hX_eq]
      have hmax : (j + 1) * (24 * K) ≤ 4 * w := by
        have hle : j + 1 ≤ 2 * K ^ 2 := by omega
        calc (j + 1) * (24 * K) ≤ (2 * K ^ 2) * (24 * K) := Nat.mul_le_mul_right _ hle
          _ = 4 * w := by dsimp [w]; ring
      omega
    have hXX0 : X₀ ≤ X := le_trans (by rw [hN_eq]; omega : X₀ ≤ N) hX_lo
    have hHX : H ≤ X := by dsimp [H, X, B, w]; omega
    have hH_third : (X : ℝ) ^ ((7 / 120 : ℝ) + 33 / 120) ≤ (H : ℝ) := by
      have hexp : (7 / 120 : ℝ) + 33 / 120 = 1 / 3 := by norm_num
      rw [hexp]
      by_contra hgt
      have hlt : (H : ℝ) < (X : ℝ) ^ (1 / 3 : ℝ) := lt_of_not_ge hgt
      have hp3 := pow_lt_pow_left₀ hlt (Nat.cast_nonneg H) (by decide : (3 : ℕ) ≠ 0)
      have hcube : ((X : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (X : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]
        norm_num
      rw [hcube] at hp3
      have h23 : 23 * K ≤ H := by dsimp [H]; omega
      have h23_3 : (23 * K) ^ 3 ≤ H ^ 3 := Nat.pow_le_pow_left h23 3
      have hX_le_H3 : X ≤ H ^ 3 := by
        have h260 : X ≤ 3120 * K ^ 3 := by
          have : 260 * w = 3120 * K ^ 3 := by dsimp [w]; ring
          omega
        nlinarith [h23_3, h260]
      have hcast : (X : ℝ) ≤ ((H : ℝ) ^ 3) := by exact_mod_cast hX_le_H3
      linarith
    have hH_half : (H : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      refine (Real.lt_sqrt (Nat.cast_nonneg H)).mpr ?_
      have hH2 : H ^ 2 < X := by
        have hHle : H ≤ 24 * K := by dsimp [H]; omega
        have hsq : H ^ 2 ≤ (24 * K) ^ 2 := Nat.pow_le_pow_left hHle 2
        have hN_le : 3072 * K ^ 3 ≤ X := by rw [← hN_eq]; exact hX_lo
        nlinarith
      exact_mod_cast hH2
    have hv := hVar X H hXX0 hHX hH_third hH_half
    dsimp only at hv
    rw [hXH_sub] at hv
    have hx6_le : (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤
        2 * mainScale N := by
      have hX2N : (X : ℝ) ≤ 2 * (N : ℝ) := by
        exact_mod_cast (show X ≤ 2 * N by dsimp [N]; omega)
      have hlog_le : Real.log (N : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log hN_pos (by exact_mod_cast hX_lo)
      have hsq_le : Real.log (N : ℝ) ^ 2 ≤ Real.log (X : ℝ) ^ 2 :=
        pow_le_pow_left₀ hlogN_pos.le hlog_le 2
      unfold mainScale
      calc (X : ℝ) / Real.log (X : ℝ) ^ 2
          ≤ (2 * (N : ℝ)) / Real.log (X : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hX2N (sq_nonneg _)
        _ ≤ (2 * (N : ℝ)) / Real.log (N : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlogN_pos) hsq_le
        _ = 2 * ((N : ℝ) / Real.log (N : ℝ) ^ 2) := by ring
    have hV_sq : (H : ℝ) ^ (-d) = V ^ 2 := by
      dsimp [V]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg H)]
      congr 1
      ring
    have hv' :
        (let E := (Finset.Icc (B + 1) (B + 24 * K)).filter Even
         let S := ∑ n ∈ E, (goldCount n : ℝ)
         ∑ n ∈ E, ((goldCount n : ℝ) -
            S / (E.card : ℝ)) ^ 2) ≤
        (((Finset.Icc (B + 1) (B + 24 * K)).filter Even).card : ℝ) *
          (2 * mainScale N) ^ 2 * V ^ 2 := by
      refine hv.trans ?_
      rw [hV_sq]
      have hsq_x6 : ((X : ℝ) / Real.log (X : ℝ) ^ 2) ^ 2 ≤
          (2 * mainScale N) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hx6_le 2
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_x6 (Nat.cast_nonneg _)) (sq_nonneg V)
    have hB6 : HMod.hMod B (6 : ℕ) = 0 := by
      have hB_mul : B = 6 * (512 * K ^ 3 + 4 * j * K) := by dsimp [B, w]; ring
      rw [hB_mul]
      omega
    have hw_diff := window_diff_bound
      hB6 (by omega : 1 ≤ K) (by positivity) hV_nn hv'
    rw [← hX_eq]
    calc _ ≤ 12 * (K : ℝ) *
            (2 * mainScale N) * V := hw_diff
      _ ≤ 12 * (K : ℝ) *
            (2 * mainScale N) *
            (1 / 1000000 : ℝ) :=
          mul_le_mul_of_nonneg_left hV_lt.le (by positivity)
      _ = (24 / 1000000 : ℝ) * (K : ℝ) *
            mainScale N := by ring
  have hsum_win :
      (∑ n ∈ modSet w 0,
        (goldCount n : ℝ)) -
      (∑ n ∈ modSet w 2,
        (goldCount n : ℝ)) ≤
      (48 / (3072 * 1000000) : ℝ) *
        ((256 * w : ℝ) * mainScale N) := by
    rw [← partition_modSet K 0,
        ← partition_modSet K 2,
        ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ _j ∈ Finset.range (2 * K ^ 2),
            ((24 / 1000000 : ℝ) * (K : ℝ) *
              mainScale N) :=
          Finset.sum_le_sum hwin
      _ = ((2 * K ^ 2 : ℕ) : ℝ) *
            ((24 / 1000000 : ℝ) * (K : ℝ) *
              mainScale N) := by simp
      _ = (48 / (3072 * 1000000) : ℝ) *
            ((256 * w : ℝ) * mainScale N) := by
          dsimp [w]
          push_cast
          ring
  have hNR_eq : ((256 * w : ℕ) : ℝ) = (256 * w : ℝ) := by push_cast; ring
  have hpos_prod : 0 < (256 * w : ℝ) *
      mainScale N := by
    have : (256 * w : ℝ) = (N : ℝ) := by dsimp [N]; push_cast; ring
    rw [this]
    exact mul_pos hN_pos hM_pos
  have hlo0' : (1500 / 262144 : ℝ) *
      ((256 * w : ℝ) * mainScale N) ≤
      ∑ n ∈ modSet w 0,
        (goldCount n : ℝ) := by
    simpa [N] using hlo0
  have hhi2' : (∑ n ∈ modSet w 2,
        (goldCount n : ℝ)) ≤
      (1310 / 262144 : ℝ) *
        ((256 * w : ℝ) * mainScale N) +
        4 * (w : ℝ) := by
    simpa [N] using hhi2
  nlinarith

