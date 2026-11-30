import Mathlib
import Conjectures.Goldbach.PacketProgressionLeakage
import Conjectures.Goldbach.PacketLagEnergyIdentity
import Conjectures.Goldbach.PacketShortWheelError

noncomputable section

open MeasureTheory
open Conjectures.Goldbach.PacketProgressionLeakage_aux
open Conjectures.Goldbach.PacketShortWheelError_aux
open Conjectures.Goldbach.PacketShortWheelError_aux.GoldbachPacket

namespace Conjectures.Cuts.DivisorGridFourier

private def weight (d k : ℕ) : ℝ := if 0 < k ∧ d ∣ k then 1 else 0

private def grid (d h : ℕ) : ℝ := if d ∣ h then 1 else 0

private def lags (n : ℕ) := Finset.Icc ((length n)^2 + 1) n

private def gridSum (n d : ℕ) : ℝ :=
  ∑ h ∈ lags n, grid d h * ((n+1-h : ℕ) * cosineMoment n h)

private def corrSum (n d : ℕ) : ℝ :=
  ∑ h ∈ lags n, correlation n h (weight d) * cosineMoment n h

private theorem sum_multiples {A : Type*} [AddCommMonoid A] (d m : ℕ) (hd : 0 < d)
    (f : ℕ → A) :
    (∑ k ∈ Finset.range (m+1), if 0 < k ∧ d ∣ k then f k else 0) =
      ∑ j ∈ Finset.range (m/d), f (d*(j+1)) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun j _ => d*(j+1))
  · intro j hj
    have hj' : j+1 ≤ m/d := Finset.mem_range.mp hj
    have hle := (Nat.le_div_iff_mul_le hd).mp hj'
    have hkm : d*(j+1) ≤ m := by simpa only [Nat.mul_comm d] using hle
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkm),
      Nat.mul_pos hd (Nat.succ_pos j), dvd_mul_right d _⟩
  · intro i _ j _ hij
    exact Nat.succ.inj (Nat.mul_left_cancel hd hij)
  · intro k hk
    obtain ⟨hkm, hkpos, j, rfl⟩ := Finset.mem_filter.mp hk
    cases j with
    | zero => simp at hkpos
    | succ j =>
      refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
      apply (Nat.le_div_iff_mul_le hd).mpr
      simpa [Nat.mul_comm] using Nat.le_of_lt_succ (Finset.mem_range.mp hkm)
  · intro j _
    rfl

private theorem spectrum (n d : ℕ) (hd : 0 < d) (t : ℝ) :
    GoldbachBudget.spec n (weight d) t = Pf d (n/d) t := by
  unfold GoldbachBudget.spec
  calc
    _ = ∑ k ∈ Finset.range (n+1),
          if 0 < k ∧ d ∣ k then Ef ((k:ℝ)*t) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : 0 < k ∧ d ∣ k <;> simp [weight, hk, GoldbachBudget.phase, Ef]
    _ = ∑ j ∈ Finset.range (n/d), Ef (((d*(j+1):ℕ):ℝ)*t) :=
      sum_multiples d n hd (fun k => Ef ((k:ℝ)*t))
    _ = _ := by
      unfold Pf
      apply Finset.sum_congr rfl
      intro j _
      unfold Ef
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring

private theorem correlation_eq (n h d : ℕ) (hh : h ≤ n) (hd : 0 < d) :
    correlation n h (weight d) = if d ∣ h then (((n-h)/d : ℕ) : ℝ) else 0 := by
  unfold correlation
  rw [show n+1-h = (n-h)+1 by omega]
  by_cases hhg : d ∣ h
  · rw [ite_eq_left hhg]
    calc
      _ = ∑ k ∈ Finset.range ((n-h)+1), if 0 < k ∧ d ∣ k then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : 0 < k ∧ d ∣ k
        · have hk' : 0 < k+h ∧ d ∣ k+h := ⟨by omega, dvd_add hk.2 hhg⟩
          simp [weight, hk, hk']
        · simp [weight, hk]
      _ = _ := by rw [sum_multiples d (n-h) hd (fun _ => (1:ℝ))]; simp
  · rw [ite_eq_right hhg]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : 0 < k ∧ d ∣ k
    · have hk' : ¬ d ∣ k+h := fun hc => hhg ((Nat.dvd_add_right hk.2).mp hc)
      simp [weight, hk, hk']
    · simp [weight, hk]

/-- On a divisible lag the endpoint discrepancy is the remainder plus one. -/
private theorem rounding (n h d : ℕ) (hh : h ≤ n) (hd : 0 < d) :
    |grid d h * ((n+1-h:ℕ):ℝ) - d * correlation n h (weight d)| ≤ d := by
  rw [correlation_eq n h d hh hd]
  by_cases hg : d ∣ h
  · simp only [grid, hg, ↓reduceIte, one_mul]
    have he : Nat.mod (n-h) d + d * ((n-h)/d) = n-h := Nat.mod_add_div _ _
    have hr : (Nat.mod (n-h) d : ℝ) + d * (((n-h)/d:ℕ):ℝ) = ((n-h:ℕ):ℝ) := by
      exact_mod_cast he
    have hlt : Nat.mod (n-h) d + 1 ≤ d := Nat.mod_lt _ hd
    have hlt' : (Nat.mod (n-h) d : ℝ) + 1 ≤ d := by exact_mod_cast hlt
    rw [show n+1-h = (n-h)+1 by omega, Nat.cast_add, Nat.cast_one]
    rw [show ((n-h:ℕ):ℝ) + 1 - d * (((n-h)/d:ℕ):ℝ) = (Nat.mod (n-h) d : ℝ) + 1 by linarith]
    exact (abs_of_nonneg (by positivity)).le.trans hlt'
  · simp [grid, hg]

private theorem rounding_sum (n d : ℕ) (hd : 0 < d) :
    |gridSum n d - d*corrSum n d| ≤ n * (d * cosineMoment n 0) := by
  have hm : 0 ≤ cosineMoment n 0 := (abs_nonneg _).trans (cosineMomentBound n 0)
  have hc : (lags n).card ≤ n := by
    rw [lags, Nat.card_Icc]
    omega
  unfold gridSum corrSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h ∈ lags n, (d:ℝ)*cosineMoment n 0 := by
      apply Finset.sum_le_sum
      intro h hh
      have hhn := (Finset.mem_Icc.mp hh).2
      rw [show grid d h * (((n+1-h:ℕ):ℝ) * cosineMoment n h) -
          d * (correlation n h (weight d) * cosineMoment n h) =
          (grid d h * ((n+1-h:ℕ):ℝ) - d * correlation n h (weight d)) * cosineMoment n h by ring,
        abs_mul]
      exact mul_le_mul (rounding n h d hhn hd) (cosineMomentBound n h) (abs_nonneg _)
        (Nat.cast_nonneg d)
    _ = ((lags n).card:ℝ) * (d * cosineMoment n 0) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

private def energy (n d : ℕ) : ℝ :=
  ∫ t in (0:ℝ)..1, (resonant n).indicator (fun u => ‖Pf d (n/d) u‖^2) t

private theorem energy_eq (n d : ℕ) (hd : 0 < d) :
    energy n d = shortPart n (weight d) + 2*corrSum n d := by
  have hi : (∫ t in (0:ℝ)..1, (resonant n).indicator
      (fun u => ‖GoldbachBudget.spec n (weight d) u‖^2) t) =
      shortPart n (weight d) + 2*corrSum n d :=
    Conjectures.Goldbach.PacketLagEnergyIdentity n (weight d)
  simpa only [energy, spectrum n d hd] using hi

private theorem energy_nonneg (n d : ℕ) : 0 ≤ energy n d :=
  intervalIntegral.integral_nonneg (by norm_num) fun t _ =>
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) t

/-- The resonant set is contained in the minor arcs, where progression leakage is small. -/
private theorem energy_le (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (hdQ : d ≤ Qf n) :
    energy n d ≤ 2*Real.pi*n/(Qf n) := by
  have hc : Continuous (fun t => packet (length n) t / (length n:ℝ)) := by
    unfold packet
    fun_prop
  have hm : MeasurableSet (resonant n) := (arcsf_measurable n).compl.inter
    (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)/2)) hc).measurableSet
  have hs : resonant n ⊆ (arcsf n)ᶜ := fun _ ht => ht.1
  have hi {s : Set ℝ} (h : MeasurableSet s) :
      IntervalIntegrable (s.indicator (fun t => ‖Pf d (n/d) t‖^2)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact ((Pf_cont d (n/d)).intervalIntegrable (μ := volume) 0 1).1.indicator h
  apply le_trans _ (main_bound n d (n/d) hn hd hdQ)
  apply intervalIntegral.integral_mono_on (by norm_num) (hi hm) (hi (arcsf_measurable n).compl)
  exact fun t _ => Set.indicator_le_indicator_of_subset hs (fun u => sq_nonneg _) t

private theorem eventually_energy (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ d, 0 < d → d ≤ 210 → energy n d ≤ η*n := by
  obtain ⟨K,hK⟩ := exists_nat_ge (2*Real.pi/η)
  refine ⟨2^(max 210 K), ?_⟩
  intro n hn d hd hcap
  have hnpos : 0 < n := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) _) hn
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (show 2^(max 210 K) ≤ n+2 by omega)
  have hQ : max 210 K ≤ Qf n := hlog.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hdQ := hcap.trans ((le_max_left 210 K).trans hQ)
  have hQpos : (0:ℝ) < Qf n := by exact_mod_cast hd.trans_le hdQ
  have hKQ : (K:ℝ) ≤ Qf n := by exact_mod_cast (le_max_right 210 K).trans hQ
  have hpi := (div_le_iff₀ hη).mp (hK.trans hKQ)
  apply (energy_le n d hnpos hd hdQ).trans
  apply (div_le_iff₀ hQpos).mpr
  calc
    _ ≤ ((Qf n:ℝ)*η)*n := mul_le_mul_of_nonneg_right hpi (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The triangular divisor-grid sum is sublinear uniformly for all needed denominators. -/
private theorem eventually_grid (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ d, 0 < d → d ≤ 210 → |gridSum n d| ≤ ε*n := by
  let η := ε/420
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨E,hE⟩ := eventually_energy η hη
  obtain ⟨S,hS⟩ := maskLogDecay 4 (η/288) (by positivity)
  obtain ⟨Z,hZ⟩ := maskLogDecay 0 η hη
  refine ⟨max 1 (max E (max S Z)), ?_⟩
  intro n hn d hd hcap
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hwt (k : ℕ) (_hk : k ≤ n) : |weight d k| ≤ 4*(1+Real.log (n:ℝ)) := by
    unfold weight
    split <;> norm_num <;> linarith
  have harea := hS n (by omega)
  rw [← zeroMoment] at harea
  have hshort : |shortPart n (weight d)| ≤ η*n := by
    apply (shortAtLogScale n hn1 _ hwt).trans
    have hb := mul_le_mul_of_nonneg_left harea hn0
    linarith only [hb]
  have henergy : |energy n d| ≤ η*n := by
    rw [abs_of_nonneg (energy_nonneg n d)]
    exact hE n (by omega) d hd hcap
  have hcorr : |corrSum n d| ≤ η*n := by
    have h := abs_sub (energy n d) (shortPart n (weight d))
    rw [show energy n d - shortPart n (weight d) = 2*corrSum n d by
      linarith only [energy_eq n d hd], abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    linarith only [h,hshort,henergy]
  have hzero : cosineMoment n 0 ≤ η := by
    simpa only [pow_zero, one_mul, ← zeroMoment] using hZ n (by omega)
  have hm : 0 ≤ cosineMoment n 0 := (abs_nonneg _).trans (cosineMomentBound n 0)
  have hdR : (d:ℝ) ≤ 210 := by exact_mod_cast hcap
  have hr : |gridSum n d - d*corrSum n d| ≤ 210*(η*n) := calc
    _ ≤ n * (d * cosineMoment n 0) := rounding_sum n d hd
    _ ≤ n * (210*η) := mul_le_mul_of_nonneg_left (mul_le_mul hdR hzero hm (by norm_num)) hn0
    _ = _ := by ring
  have hc : |(d:ℝ)*corrSum n d| ≤ 210*(η*n) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    exact mul_le_mul hdR hcorr (abs_nonneg _) (by norm_num)
  have ht := abs_add_le (gridSum n d - d*corrSum n d) (d*corrSum n d)
  rw [sub_add_cancel] at ht
  dsimp [η] at hr hc
  linarith only [ht,hr,hc]

private theorem wheel_difference :
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ d : ℕ, d = 2 ∨ d = 6 ∨ d = 10 ∨ d = 30 →
      ∑ h ∈ lags n, (7 * grid (7*d) h - grid d h) * (((n+1-h:ℕ):ℝ) * cosineMoment n h)
        ≤ (n:ℝ)/960 := by
  obtain ⟨N,hN⟩ := eventually_grid (1/7680) (by norm_num)
  refine ⟨N, ?_⟩
  intro n hn _ d hchoices
  have hd : 0 < d := by omega
  have hd30 : d ≤ 30 := by omega
  have hlarge := (abs_le.mp (hN n hn (7*d) (by omega) (by omega))).2
  have hsmall := (abs_le.mp (hN n hn d hd (by omega))).1
  calc
    _ = 7*gridSum n (7*d) - gridSum n d := by
      unfold gridSum
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ ≤ _ := by linarith only [hlarge,hsmall]

end Conjectures.Cuts.DivisorGridFourier

theorem Conjectures.Cuts.Taskfd5e9fa060c201ab25706482 : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ); have x2 : ℕ → Set ℝ := fun (x2 : ℕ) => {x3 : ℝ | ∃ (x4 : ℕ) (x5 : ℕ), (1 : ℕ) ≤ x4 ∧ x4 ≤ x1 x2 ∧ x5 ≤ x4 ∧ x5.Coprime x4 ∧ |x3 - ↑x5 / ↑x4| ≤ ↑(x1 x2) / (↑x4 * ↑x2)}; have x3 : ℕ → ℕ := fun (x3 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ)); have x4 : ℕ → ℝ → ℝ := fun (x4 : ℕ) (x5 : ℝ) => (∑ x6 ∈ Finset.range (x3 x4), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x6 + (1 : ℕ)) * x5)) / ↑(x3 x4); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | x6 ∉ x2 x5 ∧ (1 / 2 : ℝ) < x4 x5 x6}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => intervalIntegral ((x5 x6).indicator fun (x8 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x7 * x8)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => if x7 ∣ x8 then (1 : ℝ) else (0 : ℝ); ∃ (x8 : ℕ), ∀ x9 ≥ x8, Even x9 → ∀ (x12 : ℕ), x12 = (2 : ℕ) ∨ x12 = (6 : ℕ) ∨ x12 = (10 : ℕ) ∨ x12 = (30 : ℕ) → ∑ x14 ∈ Finset.Icc (x3 x9 ^ (2 : ℕ) + (1 : ℕ)) x9, ((7 : ℝ) * x7 ((7 : ℕ) * x12) x14 - x7 x12 x14) * (↑(x9 + (1 : ℕ) - x14) * x6 x9 x14) ≤ ↑x9 / (960 : ℝ)) := by
  exact Conjectures.Cuts.DivisorGridFourier.wheel_difference
