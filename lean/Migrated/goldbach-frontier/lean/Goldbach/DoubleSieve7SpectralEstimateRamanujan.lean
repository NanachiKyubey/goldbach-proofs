import Goldbach.DoubleSieve7SpectralEstimateAverages
import Goldbach.DoubleSieve7DeterminantOpening

namespace Goldbach.DS7

open Finset DS5Plan DoubleSieve5Poisson DoubleSieve5TypeI2Shell

noncomputable section

def ramanujanCharacter (h : ℕ) [NeZero h] (f : ℤ) : ℂ :=
  ∑ a : (ZMod h)ˣ, ZMod.stdAddChar ((f : ZMod h) * (a : ZMod h))

theorem ramanujanCharacter_zero (h : ℕ) [NeZero h] : ramanujanCharacter h 0 = (h.totient : ℂ) := by
  simp [ramanujanCharacter, ZMod.card_units_eq_totient]

theorem reducedKloosterman_zeroDeterminant {h : ℕ} [NeZero h] (R : ℕ) (f : ℤ) :
    reducedKloosterman (h := h) R f 0 = ramanujanCharacter h f := by
  simp [reducedKloosterman, ramanujanCharacter, Kloosterman.sum]

theorem reducedKloosterman_zeroFrequency {h R : ℕ} [NeZero h] (hR : R.Coprime h) (d : ℤ) :
    reducedKloosterman (h := h) R 0 d = ramanujanCharacter h d := by
  let u := ZMod.unitOfCoprime R hR
  have hu : (u : ZMod h) = R := ZMod.coe_unitOfCoprime _ _
  have he := Kloosterman.sum_scale (0 : ZMod h) (-(d : ZMod h)) u
  rw [← ZMod.inv_coe_unit, hu, zero_mul] at he
  have hn : Kloosterman.sum 0 (-(d : ZMod h)) = Kloosterman.sum 0 (d : ZMod h) := by
    simpa only [neg_zero] using Kloosterman.sum_neg (0 : ZMod h) (d : ZMod h)
  unfold reducedKloosterman
  rw [Int.cast_zero, he, hn, Kloosterman.sum_swap]
  simp [Kloosterman.sum, ramanujanCharacter]

private theorem coprime_indicator_moebius (h a : ℕ) [NeZero h] :
    (if a.Coprime h then (1 : ℂ) else 0) = ∑ d ∈ h.divisors, if d ∣ a then (srMu d : ℂ) else 0 := by
  have he : h.divisors.filter (fun d => d ∣ a) = (a.gcd h).divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    have hne : a.gcd h ≠ 0 := (Nat.gcd_pos_of_pos_right _ (NeZero.pos h)).ne'
    exact ⟨fun ⟨⟨hdh, _⟩, hda⟩ => ⟨Nat.dvd_gcd hda hdh, hne⟩,
      fun ⟨hd, _⟩ => ⟨⟨hd.trans (Nat.gcd_dvd_right _ _), NeZero.ne h⟩, hd.trans (Nat.gcd_dvd_left _ _)⟩⟩
  rw [← sum_filter, he]
  have hs := congrArg (fun x : ℝ => (x : ℂ)) (ModelCount.sum_moebius_divisors_real (a.gcd h))
  rw [Complex.ofReal_sum] at hs
  simp only [srMu, Nat.Coprime]
  rw [hs]
  split_ifs <;> simp

private theorem sum_multiples_phase {h d : ℕ} (hh : 0 < h) (hd : 0 < d) (hdiv : d ∣ h) (f : ℤ) :
    (∑ a ∈ (range h).filter (fun a => d ∣ a), e ((f : ℝ) * a / h)) =
      if ((h / d : ℕ) : ℤ) ∣ f then ((h / d : ℕ) : ℂ) else 0 := by
  have hhd : 0 < h / d := Nat.div_pos (Nat.le_of_dvd hh hdiv) hd
  have hm : d * (h / d) = h := Nat.mul_div_cancel' hdiv
  rw [← Fourier.sum_e_range _ hhd]
  refine sum_nbij' (· / d) (d * ·) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [mul_comm, hm]
    exact mem_range.mp (mem_filter.mp ha).1
  · intro a ha
    exact mem_filter.mpr ⟨mem_range.mpr (by rw [← hm]; exact Nat.mul_lt_mul_of_pos_left (mem_range.mp ha) hd),
      dvd_mul_right _ _⟩
  · exact fun a ha => Nat.mul_div_cancel' (mem_filter.mp ha).2
  · exact fun a _ => Nat.mul_div_cancel_left a hd
  · intro a ha
    congr 1
    have ha' : (d : ℝ) * ((a / d : ℕ) : ℝ) = a := by exact_mod_cast Nat.mul_div_cancel' (mem_filter.mp ha).2
    have hm' : (d : ℝ) * ((h / d : ℕ) : ℝ) = h := by exact_mod_cast hm
    have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [← ha', ← hm']
    field_simp

/-- Möbius inversion on the unit group, valid for both signs of the
frequency and at every positive modulus. -/
theorem ramanujanCharacter_moebius (h : ℕ) [NeZero h] (f : ℤ) :
    ramanujanCharacter h f = ∑ d ∈ h.divisors, (srMu d : ℂ) *
      if ((h / d : ℕ) : ℤ) ∣ f then ((h / d : ℕ) : ℂ) else 0 := by
  have hphase (a : ℕ) : ZMod.stdAddChar ((f : ZMod h) * (a : ZMod h)) = e ((f : ℝ) * a / h) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using stdAddChar_int (q := h) (f * (a : ℤ))
  have hv := sum_reducedNumerators (q := h) (fun a => ZMod.stdAddChar ((f : ZMod h) * (a : ZMod h)))
  simp only [ZMod.natCast_zmod_val] at hv
  unfold ramanujanCharacter
  rw [← hv]
  simp_rw [hphase]
  calc
    _ = ∑ a ∈ range h, (if a.Coprime h then (1 : ℂ) else 0) * e ((f : ℝ) * a / h) := by
      rw [reducedNumerators, sum_filter]
      exact sum_congr rfl fun a _ => by split_ifs <;> simp
    _ = ∑ d ∈ h.divisors, ∑ a ∈ range h, (if d ∣ a then (srMu d : ℂ) else 0) * e ((f : ℝ) * a / h) := by
      simp_rw [coprime_indicator_moebius h, sum_mul]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun d hd => ?_
      simp only [ite_mul, zero_mul]
      rw [← sum_filter, ← mul_sum, sum_multiples_phase (NeZero.pos h) (Nat.pos_of_mem_divisors hd)
        (Nat.dvd_of_mem_divisors hd)]

theorem norm_ramanujanCharacter_le {h : ℕ} [NeZero h] {f : ℤ} (hf : f ≠ 0) :
    ‖ramanujanCharacter h f‖ ≤ commonDivisorWeight h f.natAbs := by
  rw [ramanujanCharacter_moebius]
  calc
    _ ≤ ∑ d ∈ h.divisors, if h / d ∣ f.natAbs then ((h / d : ℕ) : ℝ) else 0 := by
      refine norm_sum_le_of_le _ fun d _ => ?_
      simp only [Int.natCast_dvd]
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
        exact mul_le_of_le_one_left (Nat.cast_nonneg _) (SieveRangePieces.abs_mu_le_one d)
      · simp
    _ = ∑ d ∈ h.divisors.filter (fun d => d ∣ f.natAbs), (d : ℝ) := by
      rw [Nat.sum_div_divisors h (fun d => if d ∣ f.natAbs then (d : ℝ) else 0), ← sum_filter]
    _ = _ := by
      congr 1
      ext d
      rw [mem_filter, mem_filter, Nat.mem_divisors, Nat.mem_divisors]
      have hf₀ : f.natAbs ≠ 0 := by simpa using hf
      exact ⟨fun ⟨⟨hdh, _⟩, hdf⟩ => ⟨⟨hdf, hf₀⟩, hdh⟩,
        fun ⟨⟨hdf, _⟩, hdh⟩ => ⟨⟨hdh, NeZero.ne h⟩, hdf⟩⟩

theorem sum_norm_ramanujanCharacter_le {M : ℕ} {f : ℤ} (hf : f ≠ 0) :
    (∑ h ∈ Icc 1 M, if hh : h = 0 then 0 else
      let _ : NeZero h := ⟨hh⟩
      ‖ramanujanCharacter h f‖) ≤ (M : ℝ) * (f.natAbs.divisors.card : ℝ) := by
  refine (sum_le_sum fun h hh => ?_).trans (sum_commonDivisorWeight_le M f.natAbs)
  have hp := (mem_Icc.mp hh).1
  have hne : h ≠ 0 := by omega
  rw [dif_neg hne]
  let : NeZero h := ⟨hne⟩
  exact norm_ramanujanCharacter_le hf

end

end Goldbach.DS7
