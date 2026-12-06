import Goldbach.SieveRangeDefs

/-! Height of a primary arc and Dirichlet reapproximation at that height. -/

namespace Goldbach

namespace SieveRangeLevels

lemma q_le_height {X : ℕ} (hx : 0 ≤ x X) (d : ArcData) : (d.q : ℝ) ≤ B X d := by
  rw [B, mul_add, mul_one]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hx (abs_nonneg _)))

private lemma sqrt_le_order_add_one (X : ℕ) : Real.sqrt (x X) ≤ (Q X : ℝ) + 1 :=
  (Nat.lt_floor_add_one _).le

private lemma mul_error_le {q order : ℕ} {β : ℝ} (hq : 0 < (q : ℝ))
    (hβ : |β| ≤ 1 / (((order : ℝ) + 1) * q)) :
    (q : ℝ) * |β| ≤ 1 / ((order : ℝ) + 1) :=
  (mul_le_mul_of_nonneg_left hβ hq.le).trans_eq (by field_simp)

lemma arc_height {X : ℕ} {α : ℝ} {d : ArcData} (hd : Arc (Q X) α d) :
    1 ≤ B X d ∧ B X d ≤ 2 * Real.sqrt (x X) := by
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  have hq : 1 ≤ (d.q : ℝ) := Nat.one_le_cast.mpr hd.1
  have hqS : (d.q : ℝ) ≤ Real.sqrt (x X) :=
    (Nat.cast_le.mpr hd.2.1).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hrest : (d.q : ℝ) * (x X * |d.β|) ≤ Real.sqrt (x X) := calc
    _ = x X * ((d.q : ℝ) * |d.β|) := by ring
    _ ≤ x X * (1 / ((Q X : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (mul_error_le (zero_lt_one.trans_le hq) hd.2.2.2.1) hx
    _ ≤ Real.sqrt (x X) := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      exact (Real.mul_self_sqrt hx).symm.le.trans
        (mul_le_mul_of_nonneg_left (sqrt_le_order_add_one X) (Real.sqrt_nonneg _))
  refine ⟨hq.trans (q_le_height hx d), ?_⟩
  rw [B, mul_add, mul_one, two_mul]
  exact add_le_add hqS hrest

private def liftedNumerator (d : ArcData) : ℤ := (d.num : ℤ) + (d.q : ℤ) * d.shift

private lemma liftedNumerator_div (d : ArcData) (hq : 0 < (d.q : ℝ)) :
    (liftedNumerator d : ℝ) / d.q = (d.num : ℝ) / d.q + d.shift := by
  unfold liftedNumerator
  push_cast
  rw [add_div]
  field_simp

private lemma den_dvd_of_cross_eq (d d' : ArcData) (hc : d.num.Coprime d.q)
    (he : liftedNumerator d * (d'.q : ℤ) = liftedNumerator d' * (d.q : ℤ)) : d.q ∣ d'.q := by
  have hcop : IsCoprime (d.num : ℤ) (d.q : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
  have hcop' : IsCoprime (liftedNumerator d) (d.q : ℤ) := hcop.add_mul_left_left d.shift
  have hdvd : (d.q : ℤ) ∣ liftedNumerator d * (d'.q : ℤ) := by
    rw [he, mul_comm]
    exact dvd_mul_right _ _
  exact Int.natCast_dvd_natCast.mp (hcop'.symm.dvd_of_dvd_mul_left hdvd)

end SieveRangeLevels

open SieveRangeLevels

theorem sr_second_arc_of : sr_second_arc := by
  intro X α d hX hd
  have hx : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hx0 : 0 < x X := by linarith only [hx]
  obtain ⟨hBmin, hBmax⟩ := arc_height hd
  have hB : 0 < B X d := zero_lt_one.trans_le hBmin
  refine ⟨hBmin, hBmax, ?_⟩
  let H := srOrder X (B X d)
  have hH : 8 * x X / B X d ≤ (H : ℝ) := Nat.le_ceil _
  have hHpos : 0 < H := Nat.cast_pos.mp ((div_pos (by positivity) hB).trans_le hH)
  have hHB : 8 * x X ≤ (H : ℝ) * B X d := (div_le_iff₀ hB).mp hH
  have hHB' : 8 * x X ≤ ((H : ℝ) + 1) * B X d := by nlinarith only [hHB, hB.le]
  have hxH : x X / ((H : ℝ) + 1) ≤ B X d / 8 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hHB']
  obtain ⟨s, num, γ, i, hs, hsH, hc', hγ, hα'⟩ := Exc.exists_approx α hHpos
  let d' : ArcData := ⟨s, num, γ, i⟩
  obtain ⟨hq, hqQ, hc, hβ, hα⟩ := hd
  have hqR : 0 < (d.q : ℝ) := Nat.cast_pos.mpr hq
  have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hqS : (d.q : ℝ) ≤ Real.sqrt (x X) :=
    (Nat.cast_le.mpr hqQ).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hqB : (d.q : ℝ) * B X d ≤ 2 * x X := calc
    _ ≤ Real.sqrt (x X) * (2 * Real.sqrt (x X)) :=
      mul_le_mul hqS hBmax hB.le (Real.sqrt_nonneg _)
    _ = _ := by nlinarith only [Real.sq_sqrt hx0.le]
  have hqH : (d.q : ℝ) / ((H : ℝ) + 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hB
    nlinarith only [hqB, hHB']
  have hsUpper : (s : ℝ) ≤ 9 * x X / B X d := by
    have hsqrt : 2 ≤ Real.sqrt (x X) := (Real.le_sqrt (by norm_num) hx0.le).mpr (by linarith)
    have hBx : B X d ≤ x X := hBmax.trans <|
      (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hx0.le)
    have hone : 1 ≤ x X / B X d := (one_le_div hB).mpr hBx
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 8 * x X / B X d by positivity)
    change (H : ℝ) < 8 * x X / B X d + 1 at hceil
    have hsH' : (s : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hsH
    rw [mul_div_assoc] at hceil ⊢
    linarith only [hceil, hsH', hone]
  have hsError : |γ| ≤ 1 / (s : ℝ) ^ 2 := by
    refine hγ.trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hsH).trans (by linarith)) hsR.le
  refine ⟨d', ⟨hs, hsH, hc', hγ, hα'⟩, ?_, hsUpper, hsError⟩
  let det : ℤ := liftedNumerator d * (s : ℤ) - liftedNumerator d' * (d.q : ℤ)
  have hdiff : (liftedNumerator d : ℝ) / d.q - (liftedNumerator d' : ℝ) / s = γ - d.β := by
    rw [liftedNumerator_div d hqR, liftedNumerator_div d' hsR]
    change (d.num : ℝ) / d.q + d.shift - ((num : ℝ) / s + i) = γ - d.β
    linarith only [hα, hα']
  have hdet : (det : ℝ) = (d.q : ℝ) * s * (γ - d.β) := by
    rw [← hdiff]
    unfold det
    push_cast
    change (liftedNumerator d : ℝ) * s - (liftedNumerator d' : ℝ) * d.q =
      (d.q : ℝ) * s * ((liftedNumerator d : ℝ) / d.q - (liftedNumerator d' : ℝ) / s)
    field_simp
  by_cases hzero : det = 0
  · have heq := sub_eq_zero.mp hzero
    have hden : d.q = s :=
      Nat.dvd_antisymm (den_dvd_of_cross_eq d d' hc heq) (den_dvd_of_cross_eq d' d hc' heq.symm)
    have herr : d.β = γ := by
      rw [hzero, Int.cast_zero, eq_comm, mul_eq_zero] at hdet
      exact (sub_eq_zero.mp (hdet.resolve_left (mul_ne_zero hqR.ne' hsR.ne'))).symm
    have hsmall : (s : ℝ) * (x X * |γ|) ≤ B X d / 8 := calc
      _ = x X * ((s : ℝ) * |γ|) := by ring
      _ ≤ x X * (1 / ((H : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (mul_error_le hsR hγ) hx0.le
      _ = x X / ((H : ℝ) + 1) := mul_one_div _ _
      _ ≤ _ := hxH
    have hheight : B X d = (s : ℝ) + (s : ℝ) * (x X * |γ|) := by
      rw [B, hden, herr, mul_add, mul_one]
    change B X d / 4 ≤ (s : ℝ)
    linarith only [hheight, hsmall, hBmin]
  · have hsep : (1 : ℝ) ≤ |(det : ℝ)| := by exact_mod_cast Int.one_le_abs hzero
    have hsum : (1 : ℝ) ≤ (s : ℝ) / ((Q X : ℝ) + 1) + (d.q : ℝ) / ((H : ℝ) + 1) := calc
      _ ≤ |(det : ℝ)| := hsep
      _ = (d.q : ℝ) * s * |γ - d.β| := by rw [hdet, abs_mul, abs_of_pos (mul_pos hqR hsR)]
      _ ≤ (d.q : ℝ) * s * (|γ| + |d.β|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (mul_pos hqR hsR).le
      _ = (s : ℝ) * ((d.q : ℝ) * |d.β|) + (d.q : ℝ) * ((s : ℝ) * |γ|) := by ring
      _ ≤ (s : ℝ) * (1 / ((Q X : ℝ) + 1)) + (d.q : ℝ) * (1 / ((H : ℝ) + 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_error_le hqR hβ) hsR.le)
          (mul_le_mul_of_nonneg_left (mul_error_le hsR hγ) hqR.le)
      _ = _ := by simp only [mul_one_div]
    have hsQ : (3 : ℝ) / 4 ≤ (s : ℝ) / ((Q X : ℝ) + 1) := by linarith only [hsum, hqH]
    rw [le_div_iff₀ (by positivity)] at hsQ
    change B X d / 4 ≤ (s : ℝ)
    linarith only [hsQ, hBmax, sqrt_le_order_add_one X, Real.sqrt_nonneg (x X)]

end Goldbach
