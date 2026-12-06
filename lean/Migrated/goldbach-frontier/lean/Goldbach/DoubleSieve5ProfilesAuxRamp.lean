import Goldbach.DoubleSieve5Defs

/-! The fixed trapezoids and the integer interval charged in the model comparison. -/

namespace Goldbach.DS5Plan

open Finset

noncomputable section

theorem epsShoulder_pos {X : ℕ} (hX : 0 < X) : 0 < epsShoulder X := by
  unfold epsShoulder x
  positivity

theorem ramp_nonneg (lo hi w u : ℝ) : 0 ≤ ramp lo hi w u := le_max_left _ _

theorem ramp_le_one (lo hi w u : ℝ) : ramp lo hi w u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem ramp_eq_zero_of_le {lo hi w u : ℝ} (hw : 0 < w) (hu : u ≤ lo - w) :
    ramp lo hi w u = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le))

theorem ramp_eq_zero_of_ge {lo hi w u : ℝ} (hw : 0 < w) (hu : hi + w ≤ u) :
    ramp lo hi w u = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le))

theorem ramp_eq_one {lo hi w u : ℝ} (hw : 0 < w) (hlo : lo ≤ u) (hhi : u ≤ hi) :
    ramp lo hi w u = 1 := by
  have h₁ : 1 ≤ (u - lo + w) / w := (le_div_iff₀ hw).mpr (by linarith)
  have h₂ : 1 ≤ (hi + w - u) / w := (le_div_iff₀ hw).mpr (by linarith)
  simp [ramp, min_eq_left (le_min h₁ h₂)]

private theorem ramp_of_le {lo hi w u : ℝ} (hw : 0 < w) (hu : u ≤ hi) :
    ramp lo hi w u = max 0 (min 1 ((u - lo + w) / w)) := by
  have h : min 1 ((u - lo + w) / w) ≤ (hi + w - u) / w :=
    (min_le_left _ _).trans ((le_div_iff₀ hw).mpr (by linarith))
  simp only [ramp, ← min_assoc, min_eq_left h]

private theorem ramp_of_ge {lo hi w u : ℝ} (hw : 0 < w) (hu : lo ≤ u) :
    ramp lo hi w u = max 0 (min 1 ((hi + w - u) / w)) := by
  have h : min 1 ((hi + w - u) / w) ≤ (u - lo + w) / w :=
    (min_le_left _ _).trans ((le_div_iff₀ hw).mpr (by linarith))
  unfold ramp
  rw [min_comm ((u - lo + w) / w), ← min_assoc, min_eq_left h]

theorem ramp_monoOn {lo hi w : ℝ} (hw : 0 < w) :
    MonotoneOn (ramp lo hi w) (Set.Iic hi) := by
  intro u hu v hv huv
  rw [ramp_of_le hw hu, ramp_of_le hw hv]
  gcongr

theorem ramp_antitoneOn {lo hi w : ℝ} (hw : 0 < w) :
    AntitoneOn (ramp lo hi w) (Set.Ici lo) := by
  intro u hu v hv huv
  rw [ramp_of_ge hw hv, ramp_of_ge hw hu]
  gcongr

theorem ramp_abs_sub_le {lo hi w : ℝ} (hw : 0 < w) (u v : ℝ) :
    |ramp lo hi w u - ramp lo hi w v| ≤ |u - v| / w := by
  have hstep (a b : ℝ) (hab : a ≤ b) : ramp lo hi w b ≤ ramp lo hi w a + (b - a) / w := by
    have hδ : 0 ≤ (b - a) / w := by positivity
    unfold ramp
    rw [← max_add_add_right, ← min_add_add_right, ← min_add_add_right]
    apply max_le_max (by linarith)
    apply min_le_min (by linarith)
    apply min_le_min
    · apply le_of_eq
      ring
    · rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hw.le
  have hback (a b : ℝ) (hab : a ≤ b) : ramp lo hi w a ≤ ramp lo hi w b + (b - a) / w := by
    have hδ : 0 ≤ (b - a) / w := by positivity
    unfold ramp
    rw [← max_add_add_right, ← min_add_add_right, ← min_add_add_right]
    apply max_le_max (by linarith)
    apply min_le_min (by linarith)
    apply min_le_min
    · rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hw.le
    · apply le_of_eq
      ring
  rcases le_total u v with h | h
  · rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr h), abs_le]
    constructor <;> linarith [hstep u v h, hback u v h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_le]
    constructor <;> linarith [hstep v u h, hback v u h]

theorem ramp_variation_le_two {lo hi w : ℝ} (hw : 0 < w) {a m b : ℕ}
    (ham : a ≤ m) (hmb : m ≤ b) (hlo : lo ≤ (m : ℝ)) (hhi : (m : ℝ) ≤ hi) :
    (∑ n ∈ Ico a b, |ramp lo hi w (n + 1 : ℕ) - ramp lo hi w n|) ≤ 2 := by
  let f (n : ℕ) := ramp lo hi w n
  change (∑ n ∈ Ico a b, |f (n + 1) - f n|) ≤ 2
  have htelescope (i j : ℕ) (hij : i ≤ j) :
      ∑ n ∈ Ico i j, (f (n + 1) - f n) = f j - f i := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih => rw [sum_Ico_succ_top hij, ih]; ring
  have hup : ∑ n ∈ Ico a m, |f (n + 1) - f n| = f m - f a := by
    rw [← htelescope a m ham]
    refine sum_congr rfl fun n hn => abs_of_nonneg (sub_nonneg.mpr ?_)
    have h₁ : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have h₂ : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Ico.mp hn).2
    exact ramp_monoOn hw (h₁.trans (h₂.trans hhi)) (h₂.trans hhi) h₁
  have hdown : ∑ n ∈ Ico m b, |f (n + 1) - f n| = f m - f b := by
    rw [← neg_sub (f b) (f m), ← htelescope m b hmb, ← sum_neg_distrib]
    refine sum_congr rfl fun n hn => abs_of_nonpos (sub_nonpos.mpr ?_)
    have h₁ : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Ico.mp hn).1
    have h₂ : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    exact ramp_antitoneOn hw (hlo.trans h₁) (hlo.trans (h₁.trans h₂)) h₂
  rw [← sum_Ico_consecutive _ ham hmb, hup, hdown]
  dsimp [f]
  linarith [ramp_nonneg lo hi w a, ramp_nonneg lo hi w b, ramp_le_one lo hi w m]

theorem rampLeft_eq_one {X n : ℕ} (hX : 0 < X) (hn : n ∈ dsIv false X) :
    rampLeft X n = 1 := by
  simp only [dsIv, dsLo, dsHi, Bool.false_eq_true, if_false, mem_Ioc] at hn
  have h₁ : X < n * 4 := by omega
  have h₂ : n * 2 ≤ X := by omega
  have h₁r : (X : ℝ) < (n : ℝ) * 4 := by exact_mod_cast h₁
  have h₂r : (n : ℝ) * 2 ≤ (X : ℝ) := by exact_mod_cast h₂
  exact ramp_eq_one (epsShoulder_pos hX) (by unfold x; linarith) (by unfold x; linarith)

theorem rampRight_eq_one {X n : ℕ} (hX : 0 < X) (hn : n ∈ rightExtended X) :
    rampRight X n = 1 := by
  obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hn
  exact ramp_eq_one (epsShoulder_pos hX) hlo.le hhi

theorem rampLeft_eq_zero_of_notMem {X n : ℕ} (hX : 0 < X) (hn : n ∉ leftExtended X) :
    rampLeft X n = 0 := by
  have hx : 0 < x X := Nat.cast_pos.mpr hX
  by_cases hlo : (n : ℝ) ≤ x X / 4 - epsShoulder X
  · exact ramp_eq_zero_of_le (epsShoulder_pos hX) hlo
  by_cases hhi : x X / 2 + epsShoulder X ≤ (n : ℝ)
  · exact ramp_eq_zero_of_ge (epsShoulder_pos hX) hhi
  exfalso
  have hpos : 0 < (n : ℝ) := by unfold epsShoulder at hlo; linarith [lt_of_not_ge hlo]
  have hY : (n : ℝ) ≤ (Y X : ℝ) := by
    unfold epsShoulder at hhi
    change (n : ℝ) ≤ ((2 * X : ℕ) : ℝ)
    push_cast
    change (n : ℝ) ≤ 2 * x X
    linarith [lt_of_not_ge hhi]
  refine hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hpos),
    by exact_mod_cast hY⟩, lt_of_not_ge hlo, (lt_of_not_ge hhi).le⟩)

/-- The full extended left interval, including both shoulders, has length `γ X / 4`. -/
theorem leftExtended_card_le (X : ℕ) :
    (leftExtended X).card ≤ gamma * (x X / 4) + 1 := by
  let a := x X / 4 - epsShoulder X
  let b := x X / 2 + epsShoulder X
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  have ha : 0 ≤ a := by unfold a epsShoulder; linarith
  have hab : a ≤ b := by unfold a b epsShoulder; linarith
  have hsub : leftExtended X ⊆ Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    intro n hn
    obtain ⟨hn, hna, hnb⟩ := mem_filter.mp hn
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    refine mem_Ioc.mpr ⟨lt_of_not_ge fun h => not_le_of_gt hna ((Nat.le_floor_iff' hn0).mp h),
      (Nat.le_floor_iff' hn0).mpr hnb⟩
  have hcast : ((leftExtended X).card : ℝ) ≤ ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) := by
    have h := card_le_card hsub
    rw [Nat.card_Ioc] at h
    exact_mod_cast h
  rw [Nat.cast_sub (Nat.floor_mono hab)] at hcast
  have hlen : b - a = gamma * (x X / 4) := by unfold a b gamma epsShoulder; ring
  linarith [Nat.floor_le (ha.trans hab), Nat.lt_floor_add_one a]

end

end Goldbach.DS5Plan
