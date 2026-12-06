import Goldbach.DoubleSieveProfileMassSum

/-! # Double sieve · A1: `ds_rho_mass` (PLAN Lemma M2 (iii))

`Σ ρ ≤ (log x/120)(dsCont B - dsCont A)` with `A = ⌊x/4 - x/1024⌋`, `B = ⌈x/2 + x/1024⌉`
(telescoping); `(log x/120)(dsCont B - dsCont A) ≤ (B - A)(dsRMass + E/log x)` (window bound, the
Irwin–Hall density near the integer `300 - Σc`, the orbit count, the thin parts); finally
`B - A ≤ (129/128)(x/4) + 2`. -/

namespace Goldbach

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

namespace DsA1

lemma card_S5 : S5.card = 261 ^ 5 := by
  unfold S5; rw [Fintype.card_piFinset]; simp

/-- Weight of an ordered cell tuple without the Irwin–Hall factor. -/
def w5 (τ : DSTable) (c : Fin 5 → ℕ) : ℝ := (dsRNum τ (List.ofFn c) : ℝ) / 10000 / ∏ i, (c i : ℝ)

lemma cells_pos {c : Fin 5 → ℕ} (hc : c ∈ S5) (i : Fin 5) : (40 : ℝ) ≤ c i := by
  have := (mem_Icc.mp (mem_S5.mp hc i)).1
  exact_mod_cast this

lemma prod_ge {c : Fin 5 → ℕ} (hc : c ∈ S5) : (40 : ℝ) ^ 5 ≤ ∏ i, (c i : ℝ) := by
  rw [Fin.prod_univ_five]
  have h0 := cells_pos hc 0; have h1 := cells_pos hc 1; have h2 := cells_pos hc 2
  have h3 := cells_pos hc 3; have h4 := cells_pos hc 4
  calc (40 : ℝ) ^ 5 = 40 * 40 * 40 * 40 * 40 := by norm_num
    _ ≤ _ := by gcongr

lemma w5_nonneg (τ : DSTable) {c : Fin 5 → ℕ} (hc : c ∈ S5) : 0 ≤ w5 τ c := by
  unfold w5
  have : (0 : ℝ) ≤ dsRNum τ (List.ofFn c) := by exact_mod_cast DsM1.dsRNum_nonneg τ _
  have := prod_ge hc
  have : (0 : ℝ) < ∏ i, (c i : ℝ) := by linarith [show (0 : ℝ) < 40 ^ 5 by norm_num]
  positivity

lemma w5_le {τ : DSTable} (hτ : dsTableOK τ) {c : Fin 5 → ℕ} (hc : c ∈ S5) :
    w5 τ c ≤ 125 / 40 ^ 5 := by
  unfold w5
  have h1 : (dsRNum τ (List.ofFn c) : ℝ) ≤ 1250000 := by exact_mod_cast DsM1.dsRNum_le hτ _
  have h0 : (0 : ℝ) ≤ dsRNum τ (List.ofFn c) := by exact_mod_cast DsM1.dsRNum_nonneg τ _
  have hp := prod_ge hc
  have hp0 : (0 : ℝ) < 40 ^ 5 := by norm_num
  calc (dsRNum τ (List.ofFn c) : ℝ) / 10000 / ∏ i, (c i : ℝ) ≤ 125 / ∏ i, (c i : ℝ) := by
        gcongr
        linarith
    _ ≤ 125 / 40 ^ 5 := div_le_div_of_nonneg_left (by norm_num) hp0 hp

lemma Kc_eq {τ : DSTable} {X : ℕ} (hx : 1 < x X) {c : Fin 5 → ℕ} (hc : c ∈ S5) :
    Real.log (x X) / 120 * (Kc τ X c * (Real.log (x X) / 300) ^ 4) = 300 / 120 * w5 τ c := by
  have hl := Real.log_pos hx
  have h0 := cells_pos hc 0; have h1 := cells_pos hc 1; have h2 := cells_pos hc 2
  have h3 := cells_pos hc 3; have h4 := cells_pos hc 4
  unfold Kc w5
  rw [Fin.prod_univ_five, Fin.prod_univ_five]
  field_simp

lemma gL_ofFn (τ : DSTable) (c : Fin 5 → ℕ) :
    gL τ (List.ofFn c) = w5 τ c * dsIH5 (300 - ∑ i, c i) := by
  unfold gL w5
  rw [List.sum_ofFn, List.prod_ofFn]
  push_cast
  ring

/-- One ordered tuple: the Irwin–Hall density at `σ = 300 - Σc`. -/
lemma term_le {τ : DSTable} {c : Fin 5 → ℕ} (hc : c ∈ S5) {δ : ℝ} (u : ℝ)
    (hu : |u - (300 - ∑ i, (c i : ℝ))| ≤ δ) (dw : ℝ) :
    300 / 120 * w5 τ c * (Fk 4 u - Fk 4 (u - 1) + 2 * dw) ≤
      300 / 120 * (gL τ (List.ofFn c) + w5 τ c * (2 * δ + 2 * dw)) := by
  have hw := w5_nonneg τ hc
  by_cases h0 : dsRNum τ (List.ofFn c) = 0
  · have : w5 τ c = 0 := by unfold w5; rw [h0]; simp
    rw [this, gL_ofFn, this]; simp
  -- the five-prime shape
  have hcond : (List.ofFn c).sum < 300 ∧ 300 < (List.ofFn c).sum + 5 := by
    unfold dsRNum at h0
    dsimp only at h0
    have hs : ((List.ofFn c).insertionSort (· ≤ ·)).sum = (List.ofFn c).sum :=
      (List.perm_insertionSort _ _).sum_eq
    split_ifs at h0 with h
    · rw [hs] at h; exact ⟨h.2.1, h.2.2⟩
    · exact absurd rfl h0
  rw [List.sum_ofFn] at hcond
  have hσ1 : 1 ≤ 300 - ∑ i, c i := by omega
  have hσ4 : 300 - ∑ i, c i ≤ 4 := by omega
  have hcast : ((300 - ∑ i, c i : ℕ) : ℝ) = 300 - ∑ i, (c i : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hIH := IH_near hσ1 hσ4 u
  rw [hcast] at hIH
  rw [gL_ofFn]
  have : Fk 4 u - Fk 4 (u - 1) ≤ dsIH5 (300 - ∑ i, c i) + 2 * δ := by linarith
  have h2 := mul_le_mul_of_nonneg_left this hw
  have e1 : 300 / 120 * w5 τ c * (Fk 4 u - Fk 4 (u - 1) + 2 * dw) =
      300 / 120 * (w5 τ c * (Fk 4 u - Fk 4 (u - 1))) + 300 / 120 * (w5 τ c * (2 * dw)) := by ring
  have e2 : 300 / 120 * (w5 τ c * dsIH5 (300 - ∑ i, c i) + w5 τ c * (2 * δ + 2 * dw)) =
      300 / 120 * (w5 τ c * (dsIH5 (300 - ∑ i, c i) + 2 * δ)) + 300 / 120 * (w5 τ c * (2 * dw)) := by
    ring
  rw [e1, e2]
  linarith

lemma telescope (F : ℝ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, (F n - F ((n : ℝ) - 1)) = F b - F a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ioc_succ_top hab, ih]
    have : ((b + 1 : ℕ) : ℝ) - 1 = (b : ℝ) := by push_cast; ring
    rw [this]
    ring

/-- The core estimate. -/
lemma core_le {τ : DSTable} (hτ : dsTableOK τ) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR X)
    (hZx : zR X ≤ x X) (hlog : 2 / 15 * Real.log (x X) ≤ Real.log (zR X)) {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) (hA5 : x X ≤ 5 * A) (hAx : A ≤ x X) (hB3 : B ≤ 3 * A)
    (hratio : B ≤ A * Real.exp (Real.log (x X) / 300)) :
    Real.log (x X) / 120 * (dsCont τ X B - dsCont τ X A) ≤ (B - A) * (dsRMass τ +
      ((300 / 120) * 3600 * 261 ^ 5 * (125 / 40 ^ 5) + 128 * 4 * 261 * 3 / 120 * (15 / 2) ^ 5 +
        128 * 261 ^ 5 * 3300 / (120 * 300 ^ 4) * (15 / 2) ^ 5) / Real.log (x X)) := by
  have hl := Real.log_pos hx
  have lz := logZ_pos hZ
  have hB : 0 < B := hA.trans_le hAB
  set ℓ := Real.log (x X) with hℓ
  have hx0 : 0 < x X := by linarith
  -- the window bound
  set Q : ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d =>
    mainF τ X A B a b c d + thinOut X a b c d + thinIn X A B a b c d with hQ
  have gQ : Good4 (zR X) (x X) Q :=
    ((good4_mainF τ hZ A B).add (good4_thinOut hZ)).add (good4_thinIn hZ A B)
  have hcont : dsCont τ X B - dsCont τ X A ≤ (B - A) * N4 (zR X) (x X) Q := by
    rw [dsCont_eq, dsCont_eq, ← N4_sub (good4_inner hτ hZ hZx B) (good4_inner hτ hZ hZx A) hZx,
      ← N4_const_mul]
    exact N4_mono ((good4_inner hτ hZ hZx B).sub (good4_inner hτ hZ hZx A)) gQ.const_mul hZx
      fun a ha b hb c hc d hd => window_le_Q hτ hx hZ hZx hlog hA hAB ha hb hc hd
  have hNQ : N4 (zR X) (x X) Q = N4 (zR X) (x X) (mainF τ X A B) +
      N4 (zR X) (x X) (thinOut X) + N4 (zR X) (x X) (thinIn X A B) := by
    rw [hQ, N4_add ((good4_mainF τ hZ A B).add (good4_thinOut hZ)) (good4_thinIn hZ A B) hZx,
      N4_add (good4_mainF τ hZ A B) (good4_thinOut hZ) hZx]
  -- logarithmic sizes
  have hwA : wl X A ≤ 300 := by
    have := wl_mono hx hA hAx
    have hwx : wl X (x X) = 300 := by unfold wl; rw [← hℓ]; field_simp
    linarith
  have hδ : 300 - wl X A ≤ 1200 / ℓ := by
    have : 300 - wl X A = 300 * Real.log (x X / A) / ℓ := by
      unfold wl; rw [← hℓ, Real.log_div hx0.ne' hA.ne', ← hℓ]; field_simp
    rw [this]
    have hq : Real.log (x X / A) ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (div_pos hx0 hA)
      have : x X / A ≤ 5 := by rw [div_le_iff₀ hA]; linarith
      linarith
    rw [div_le_div_iff_of_pos_right hl]; linarith
  have hdw : wl X B - wl X A ≤ 600 / ℓ := by
    rw [← wl_div hB hA]
    unfold wl
    rw [← hℓ, div_le_div_iff_of_pos_right hl]
    have := Real.log_le_sub_one_of_pos (div_pos hB hA)
    have : B / A ≤ 3 := by rw [div_le_iff₀ hA]; linarith
    linarith
  have hdw0 : 0 ≤ wl X B - wl X A := sub_nonneg.mpr (wl_mono hx hA hAB)
  have hw4 : wl X (4 * B) - wl X A ≤ 3300 / ℓ := by
    rw [← wl_div (by linarith) hA]
    unfold wl
    rw [← hℓ, div_le_div_iff_of_pos_right hl]
    have := Real.log_le_sub_one_of_pos (div_pos (show 0 < 4 * B by linarith) hA)
    have : 4 * B / A ≤ 12 := by rw [div_le_iff₀ hA]; linarith
    linarith
  have hlz : ℓ ^ 4 / Real.log (zR X) ^ 5 ≤ (15 / 2) ^ 5 / ℓ := by
    rw [div_le_div_iff₀ (pow_pos lz 5) hl]
    have : (2 / 15 * ℓ) ^ 5 ≤ Real.log (zR X) ^ 5 := pow_le_pow_left₀ (by positivity) hlog 5
    nlinarith [pow_pos hl 5]
  -- the overshoot part
  have hmain : ℓ / 120 * N4 (zR X) (x X) (mainF τ X A B) ≤ dsRMass τ +
      (300 / 120) * 3600 * 261 ^ 5 * (125 / 40 ^ 5) / ℓ := by
    have h1 := N4_mainF_le (τ := τ) hx hZ hZx hA hAB hratio
    have h2 : ℓ / 120 * N4 (zR X) (x X) (mainF τ X A B) ≤ ∑ c ∈ S5, 300 / 120 * w5 τ c *
        (Fk 4 (wl X A - ∑ i, (c i : ℝ)) - Fk 4 (wl X A - ∑ i, (c i : ℝ) - 1) +
          2 * (wl X B - wl X A)) := by
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
      rw [mul_sum]
      refine sum_congr rfl fun c hc => ?_
      rw [← Kc_eq hx hc]
      ring
    have h3 : ∑ c ∈ S5, 300 / 120 * w5 τ c *
        (Fk 4 (wl X A - ∑ i, (c i : ℝ)) - Fk 4 (wl X A - ∑ i, (c i : ℝ) - 1) +
          2 * (wl X B - wl X A)) ≤ ∑ c ∈ S5, 300 / 120 * (gL τ (List.ofFn c) +
            w5 τ c * (2 * (300 - wl X A) + 2 * (wl X B - wl X A))) :=
      sum_le_sum fun c hc => term_le hc _ (le_of_eq (by
        rw [show wl X A - ∑ i, (c i : ℝ) - (300 - ∑ i, (c i : ℝ)) = -(300 - wl X A) by ring,
          abs_neg, abs_of_nonneg (by linarith)])) _
    have h4 : ∑ c ∈ S5, 300 / 120 * gL τ (List.ofFn c) ≤ dsRMass τ := by
      rw [← mul_sum, ← rmass_eq, List.sum_map_mul_left]
      exact mul_le_mul_of_nonneg_left (orbit_sum_le τ) (by norm_num)
    have h5 : ∑ c ∈ S5, 300 / 120 * (w5 τ c * (2 * (300 - wl X A) + 2 * (wl X B - wl X A))) ≤
        (300 / 120) * 3600 * 261 ^ 5 * (125 / 40 ^ 5) / ℓ := by
      have hk : 2 * (300 - wl X A) + 2 * (wl X B - wl X A) ≤ 3600 / ℓ := by
        have : 3600 / ℓ = 2 * (1200 / ℓ) + 2 * (600 / ℓ) := by ring
        linarith
      have hk0 : 0 ≤ 2 * (300 - wl X A) + 2 * (wl X B - wl X A) := by linarith
      calc _ ≤ ∑ _c ∈ S5, 300 / 120 * ((125 / 40 ^ 5) * (3600 / ℓ)) :=
            sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
              (mul_le_mul (w5_le hτ hc) hk hk0 (by norm_num)) (by norm_num)
        _ = _ := by rw [sum_const, card_S5, nsmul_eq_mul]; push_cast; ring
    calc ℓ / 120 * N4 (zR X) (x X) (mainF τ X A B) ≤ _ := h2.trans h3
      _ = ∑ c ∈ S5, 300 / 120 * gL τ (List.ofFn c) + ∑ c ∈ S5, 300 / 120 *
            (w5 τ c * (2 * (300 - wl X A) + 2 * (wl X B - wl X A))) := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun c _ => by ring
      _ ≤ _ := add_le_add h4 h5
  -- the thin parts
  have hout : ℓ / 120 * N4 (zR X) (x X) (thinOut X) ≤
      128 * 4 * 261 * 3 / 120 * (15 / 2) ^ 5 / ℓ := by
    have h1 := N4_thinOut_le hx hZ hZx hlog
    have hlog4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
    calc ℓ / 120 * N4 (zR X) (x X) (thinOut X)
        ≤ ℓ / 120 * (kap X * (4 * ((261 * Real.log 4) * ℓ ^ 3))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ℓ / 120 * (kap X * (4 * ((261 * 3) * ℓ ^ 3))) := by
          gcongr
          · exact kap_nonneg X hZ
      _ = 128 * 4 * 261 * 3 / 120 * (ℓ ^ 4 / Real.log (zR X) ^ 5) := by unfold kap; ring
      _ ≤ 128 * 4 * 261 * 3 / 120 * ((15 / 2) ^ 5 / ℓ) := by gcongr
      _ = _ := by ring
  have hin : ℓ / 120 * N4 (zR X) (x X) (thinIn X A B) ≤
      128 * 261 ^ 5 * 3300 / (120 * 300 ^ 4) * (15 / 2) ^ 5 / ℓ := by
    have h1 := N4_thinIn_le hx hZ hZx hA hAB
    calc ℓ / 120 * N4 (zR X) (x X) (thinIn X A B)
        ≤ ℓ / 120 * (kap X * (261 ^ 5 * ((ℓ / 300) ^ 4 * (wl X (4 * B) - wl X A)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ℓ / 120 * (kap X * (261 ^ 5 * ((ℓ / 300) ^ 4 * (3300 / ℓ)))) := by
          gcongr
          · exact kap_nonneg X hZ
      _ = 128 * 261 ^ 5 * 3300 / (120 * 300 ^ 4) * (ℓ ^ 4 / Real.log (zR X) ^ 5) := by
          unfold kap; field_simp
      _ ≤ 128 * 261 ^ 5 * 3300 / (120 * 300 ^ 4) * ((15 / 2) ^ 5 / ℓ) := by gcongr
      _ = _ := by ring
  have hBA : 0 ≤ B - A := sub_nonneg.mpr hAB
  calc ℓ / 120 * (dsCont τ X B - dsCont τ X A) ≤ ℓ / 120 * ((B - A) * N4 (zR X) (x X) Q) :=
        mul_le_mul_of_nonneg_left hcont (by positivity)
    _ = (B - A) * (ℓ / 120 * N4 (zR X) (x X) (mainF τ X A B) +
          ℓ / 120 * N4 (zR X) (x X) (thinOut X) + ℓ / 120 * N4 (zR X) (x X) (thinIn X A B)) := by
        rw [hNQ]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hBA
        have : ((300 / 120) * 3600 * 261 ^ 5 * (125 / 40 ^ 5) +
            128 * 4 * 261 * 3 / 120 * (15 / 2) ^ 5 +
            128 * 261 ^ 5 * 3300 / (120 * 300 ^ 4) * (15 / 2) ^ 5) / ℓ =
            (300 / 120) * 3600 * 261 ^ 5 * (125 / 40 ^ 5) / ℓ +
            128 * 4 * 261 * 3 / 120 * (15 / 2) ^ 5 / ℓ +
            128 * 261 ^ 5 * 3300 / (120 * 300 ^ 4) * (15 / 2) ^ 5 / ℓ := by ring
        rw [this]
        linarith

lemma rmass_nonneg (τ : DSTable) : 0 ≤ dsRMass τ := by
  unfold dsRMass
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hy
  have h1 : (0 : ℝ) ≤ dsRNum τ b := by exact_mod_cast DsM1.dsRNum_nonneg τ b
  have h2 := dsIH5_nonneg (300 - b.sum)
  have h3 : (0 : ℝ) ≤ dsSym b := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ b.prod := Nat.cast_nonneg _
  positivity

/-- `Σ ρ ≤ (log x/120)(dsCont B - dsCont A)`. -/
lemma rho_sum_le {τ : DSTable} (hτ : dsTableOK τ) {X : ℕ} (hX : 16 ≤ X) :
    ∑ n ∈ Finset.Icc 1 (Y X), dsRho τ X n ≤ Real.log (x X) / 120 *
      (dsCont τ X (⌈x X / 2 + x X / 1024⌉₊ : ℕ) - dsCont τ X (⌊x X / 4 - x X / 1024⌋₊ : ℕ)) := by
  obtain ⟨hZ, hZx, hx, -⟩ := zR_facts hX
  have hx16 : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  set a := ⌊x X / 4 - x X / 1024⌋₊ with ha
  set b := ⌈x X / 2 + x X / 1024⌉₊ with hb
  have hl : 0 ≤ Real.log (x X) / 120 := div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have haR : (a : ℝ) ≤ x X / 4 - x X / 1024 := Nat.floor_le (by linarith)
  have hbR : x X / 2 + x X / 1024 ≤ b := Nat.le_ceil _
  have hbR' : (b : ℝ) < x X / 2 + x X / 1024 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hab : a ≤ b := by
    have : (a : ℝ) ≤ b := by linarith
    exact_mod_cast this
  have hsub : Finset.Ioc a b ⊆ Finset.Icc 1 (Y X) := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
    refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
    have : (n : ℝ) ≤ 2 * x X := by
      have : (n : ℝ) ≤ b := by exact_mod_cast h2
      linarith
    unfold Y
    have : (n : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by push_cast; unfold x at this; linarith
    exact_mod_cast this
  have hpt : ∀ n ∈ Finset.Icc 1 (Y X), dsRho τ X n ≤ Real.log (x X) / 120 *
      (if n ∈ Finset.Ioc a b then dsCont τ X n - dsCont τ X ((n : ℝ) - 1) else 0) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hΔ : 0 ≤ dsCont τ X n - dsCont τ X ((n : ℝ) - 1) := by
      rw [dsCont_sub τ hτ hZ hZx]; exact (delta_bounds hτ hZ hZx hn1).1
    have w0 := DsM1.dsRw_nonneg X n
    have w1 := DsM1.dsRw_le_one X n
    unfold dsRho
    by_cases hw : dsRw X n = 0
    · rw [hw, mul_zero, zero_mul]
      split_ifs <;> positivity
    · obtain ⟨h1, h2⟩ := DsM1.dsRw_support (by omega) hw
      have hin : n ∈ Finset.Ioc a b := by
        refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
        · have : (a : ℝ) < n := by linarith
          exact_mod_cast this
        · have : (n : ℝ) ≤ b := by linarith
          exact_mod_cast this
      rw [if_pos hin]
      calc Real.log (x X) / 120 * dsRw X n * (dsCont τ X n - dsCont τ X ((n : ℝ) - 1))
          ≤ Real.log (x X) / 120 * 1 * (dsCont τ X n - dsCont τ X ((n : ℝ) - 1)) := by gcongr
        _ = _ := by ring
  calc ∑ n ∈ Finset.Icc 1 (Y X), dsRho τ X n ≤ ∑ n ∈ Finset.Icc 1 (Y X), Real.log (x X) / 120 *
        (if n ∈ Finset.Ioc a b then dsCont τ X n - dsCont τ X ((n : ℝ) - 1) else 0) := sum_le_sum hpt
    _ = Real.log (x X) / 120 * ∑ n ∈ Finset.Ioc a b, (dsCont τ X n - dsCont τ X ((n : ℝ) - 1)) := by
        rw [← mul_sum, sum_ite_mem, Finset.inter_eq_right.mpr hsub]
    _ = _ := by rw [telescope (dsCont τ X) hab]

end DsA1

end

end Goldbach

namespace Goldbach

open Finset DsA1

noncomputable section

/-- PLAN Lemma M2 (iii): total mass of the profile. -/
theorem ds_rho_mass_of : ds_rho_mass := by
  intro τ hτ η hη
  set E : ℝ := (300 / 120) * 3600 * 261 ^ 5 * (125 / 40 ^ 5) +
    128 * 4 * 261 * 3 / 120 * (15 / 2) ^ 5 + 128 * 261 ^ 5 * 3300 / (120 * 300 ^ 4) * (15 / 2) ^ 5
    with hEdef
  have hE : 0 < E := by rw [hEdef]; norm_num
  have hρ0 := rmass_nonneg τ
  set K1 : ℝ := 2 * (129 / 128) * E / η with hK1
  have hK1pos : 0 < K1 := by positivity
  set N0 : ℕ := ⌈Real.exp 600⌉₊
  set N1 : ℕ := ⌈Real.exp K1⌉₊
  set N2 : ℕ := ⌈16 * (dsRMass τ + E) / η⌉₊
  refine ⟨max 100 (max N0 (max N1 N2)), le_trans (by norm_num) (le_max_left _ _),
    fun X hX => ?_⟩
  have hX100 : 100 ≤ X := (le_max_left _ _).trans hX
  have hXN0 : N0 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXN1 : N1 ≤ X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hXN2 : N2 ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hX16 : 16 ≤ X := by omega
  obtain ⟨hZ, hZx, hx, hlog⟩ := zR_facts hX16
  have hx0 : 0 < x X := by linarith
  have hx100 : (100 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX100
  have hl := Real.log_pos hx
  set ℓ := Real.log (x X) with hℓ
  have hlogge : ∀ (K : ℝ) (N : ℕ), N = ⌈Real.exp K⌉₊ → N ≤ X → K ≤ ℓ := by
    intro K N hN hNX
    have : Real.exp K ≤ x X := by
      have h1 : Real.exp K ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
      have h2 : (N : ℝ) ≤ x X := by unfold x; exact_mod_cast hNX
      linarith
    have := Real.log_le_log (Real.exp_pos _) this
    rwa [Real.log_exp] at this
  have hℓ600 : 600 ≤ ℓ := hlogge 600 N0 rfl hXN0
  have hexp : 3 ≤ Real.exp (ℓ / 300) := by
    have := Real.add_one_le_exp (ℓ / 300)
    linarith
  have hℓK : K1 ≤ ℓ := hlogge K1 N1 rfl hXN1
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hxN2 : 16 * (dsRMass τ + E) / η ≤ x X := by
    have h1 : 16 * (dsRMass τ + E) / η ≤ (N2 : ℝ) := Nat.le_ceil _
    have h2 : (N2 : ℝ) ≤ x X := by unfold x; exact_mod_cast hXN2
    linarith
  -- the two ends
  set A : ℝ := ((⌊x X / 4 - x X / 1024⌋₊ : ℕ) : ℝ) with hA
  set B : ℝ := ((⌈x X / 2 + x X / 1024⌉₊ : ℕ) : ℝ) with hB
  have hA1 : x X / 4 - x X / 1024 - 1 < A := Nat.sub_one_lt_floor _
  have hA2 : A ≤ x X / 4 - x X / 1024 := Nat.floor_le (by linarith)
  have hB1 : x X / 2 + x X / 1024 ≤ B := Nat.le_ceil _
  have hB2 : B < x X / 2 + x X / 1024 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hApos : 0 < A := by linarith
  have hAB : A ≤ B := by linarith
  have hA5 : x X ≤ 5 * A := by linarith
  have hAx : A ≤ x X := by linarith
  have hB3 : B ≤ 3 * A := by linarith
  have hratio : B ≤ A * Real.exp (ℓ / 300) := by nlinarith
  have hcore := core_le hτ hx hZ hZx hlog hApos hAB hA5 hAx hB3 hratio
  rw [← hEdef] at hcore
  have hsum := rho_sum_le hτ hX16
  rw [← hA, ← hB] at hsum
  have hBA : B - A ≤ 129 / 128 * (x X / 4) + 2 := by linarith
  have hEl : E / ℓ ≤ η / (2 * (129 / 128)) := by
    rw [div_le_div_iff₀ hl (by positivity)]
    have : E * (2 * (129 / 128)) = K1 * η := by rw [hK1]; field_simp
    nlinarith
  have hEl1 : E / ℓ ≤ E := div_le_self hE.le hℓ1
  have hEl0 : 0 ≤ E / ℓ := by positivity
  have h2 : 2 * (dsRMass τ + E / ℓ) ≤ η / 2 * (x X / 4) := by
    have : 16 * (dsRMass τ + E) ≤ η * x X := by
      rw [div_le_iff₀ hη] at hxN2; linarith
    have e : η / 2 * (x X / 4) = (η * x X) / 8 := by ring
    rw [e]
    calc 2 * (dsRMass τ + E / ℓ) ≤ 2 * (dsRMass τ + E) := by
          have := hEl1; nlinarith
      _ = 16 * (dsRMass τ + E) / 8 := by ring
      _ ≤ η * x X / 8 := div_le_div_of_nonneg_right this (by norm_num)
  calc ∑ n ∈ Icc 1 (Y X), dsRho τ X n ≤ ℓ / 120 * (dsCont τ X B - dsCont τ X A) := hsum
    _ ≤ (B - A) * (dsRMass τ + E / ℓ) := hcore
    _ ≤ (129 / 128 * (x X / 4) + 2) * (dsRMass τ + E / ℓ) :=
        mul_le_mul_of_nonneg_right hBA (by positivity)
    _ = 129 / 128 * dsRMass τ * (x X / 4) + 129 / 128 * (x X / 4) * (E / ℓ) +
          2 * (dsRMass τ + E / ℓ) := by ring
    _ ≤ 129 / 128 * dsRMass τ * (x X / 4) + 129 / 128 * (x X / 4) * (η / (2 * (129 / 128))) +
          η / 2 * (x X / 4) := by gcongr
    _ = (129 / 128 * dsRMass τ + η) * (x X / 4) := by field_simp; ring

end

end Goldbach
