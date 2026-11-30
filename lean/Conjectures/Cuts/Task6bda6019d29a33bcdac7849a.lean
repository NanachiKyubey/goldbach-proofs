import Mathlib

private theorem rational_gap {r s : ℚ} (hne : r ≠ s) :
    1 ≤ |(r : ℝ) - (s : ℝ)| * r.den * s.den := by
  have hi : (1 : ℤ) ≤ |r.num * (s.den : ℤ) - s.num * (r.den : ℤ)| :=
    Int.one_le_abs (sub_ne_zero.mpr (fun h => hne (Rat.eq_iff_mul_eq_mul.mpr (by simpa [mul_comm] using h))))
  have hr : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hs : (0 : ℝ) < s.den := by exact_mod_cast s.pos
  have hid : ((r : ℝ) - (s : ℝ)) * r.den * s.den =
      (r.num : ℝ) * s.den - (s.num : ℝ) * r.den := by
    rw [Rat.cast_def, Rat.cast_def]
    field_simp
  have h := congrArg abs hid
  simp only [abs_mul, abs_of_pos hr, abs_of_pos hs] at h
  rw [h]
  exact_mod_cast hi

theorem Conjectures.Cuts.Task6bda6019d29a33bcdac7849a : (∀ (x1 x2 : ℕ) (x3 : ℤ) (x4 : ℝ),   (2 : ℕ) ≤ x1 →     (0 : ℕ) < x2 →       x2 ^ (2 : ℕ) ≤ x1 →         x3.natAbs.Coprime x2 →           |x4 - ↑x3 / ↑x2| ≤ (1 : ℝ) / (↑x2 * √↑x1) →             have x10 : ℝ := Max.max (↑x2) (↑x2 * ↑x1 * |x4 - ↑x3 / ↑x2|);             ∃ (x11 : ℚ), x10 ≤ (2 : ℝ) * ↑x11.den ∧ x10 * ↑x11.den ≤ (3 : ℝ) * ↑x1 ∧ ↑x1 * |x4 - ↑x11| ≤ (1 : ℝ)) := by
  intro N q a x hN hq hq2 hcop he
  let r₀ : ℚ := Rat.mk' a q hq.ne' hcop
  have hden : r₀.den = q := rfl
  have hcast : (r₀ : ℝ) = (a : ℝ) / q := by rw [Rat.cast_def]
  let e := |x - (a : ℝ) / q|
  let B := max (q : ℝ) ((q : ℝ) * N * e)
  change ∃ r : ℚ, B ≤ 2 * (r.den : ℝ) ∧ B * r.den ≤ 3 * N ∧ (N : ℝ) * |x - (r : ℝ)| ≤ 1
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hroot := Real.sqrt_pos.mpr hn
  have hrsq := Real.sq_sqrt hn.le
  have hqroot : (q : ℝ) ≤ Real.sqrt N := by
    apply (sq_le_sq₀ hqr.le hroot.le).mp
    rw [hrsq]
    exact_mod_cast hq2
  have he1 : e * ((q : ℝ) * Real.sqrt N) ≤ 1 := (le_div_iff₀ (by positivity)).mp he
  have hbr : B ≤ Real.sqrt N := by
    apply max_le hqroot
    calc
      _ = (e * ((q : ℝ) * Real.sqrt N)) * Real.sqrt N  := by linear_combination -(e * q) * hrsq 
      _ ≤ 1 * Real.sqrt N := mul_le_mul_of_nonneg_right he1 hroot.le
      _ = _ := one_mul _
  have hqb : (q : ℝ) ≤ B := le_max_left .. 
  have hB : 0 < B := hqr.trans_le hqb
  have hb2 : B * B ≤ N := by simpa [← sq, hrsq] using mul_le_mul hbr hbr hB.le hroot.le
  have hbn : B ≤ N := hbr.trans (Real.sqrt_le_self_iff.mpr (Or.inr hn1))
  by_cases hsmall : (N : ℝ) * e ≤ 1
  · have hbeq : B = q := max_eq_left (by nlinarith [mul_le_mul_of_nonneg_left hsmall hqr.le])
    refine ⟨r₀, ?_, ?_, ?_⟩
    · rw [hden, hbeq]; linarith
    · rw [hden, ← hbeq]; linarith
    · simpa [hcast, e] using hsmall
  have hlarge : 1 < (N : ℝ) * e := lt_of_not_ge hsmall
  have hbeq : B = (q : ℝ) * N * e := max_eq_right (by nlinarith [mul_lt_mul_of_pos_left hlarge hqr])
  let Q : ℕ := ⌈2 * (N : ℝ) / B⌉₊
  have hQlo : 2 * (N : ℝ) ≤ (Q : ℝ) * B := (div_le_iff₀ hB).mp (Nat.le_ceil _)
  have hQhi : (Q : ℝ) * B ≤ 2 * N + B := by
    have hu := Nat.ceil_lt_add_one (show 0 ≤ 2 * (N : ℝ) / B by positivity)
    have h := mul_lt_mul_of_pos_right hu hB
    dsimp [Q]
    rw [add_mul, div_mul_cancel₀ _ hB.ne', one_mul] at h
    exact h.le
  have hQpos : 0 < Q := by
    by_contra! h
    have hzero : Q = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_mul] at hQlo
    linarith
  have hqQ : 2 * (q : ℝ) ≤ (Q : ℝ) := by
    apply (le_of_mul_le_mul_right _ hB)
    nlinarith [mul_le_mul_of_nonneg_right hqb hB.le]
  obtain ⟨r, happ, hdenQ⟩ := Real.exists_rat_abs_sub_le_and_den_le x hQpos
  have hs : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have herr : |x - (r : ℝ)| * (r.den : ℝ) * ((Q : ℝ) + 1) ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).mp happ
    linarith only [show |x - (r : ℝ)| * (r.den : ℝ) * ((Q : ℝ) + 1) =
      |x - (r : ℝ)| * (((Q : ℝ) + 1) * r.den) by ring, this]
  have hne : r₀ ≠ r := by
    intro eq
    rw [← eq, hden, hcast] at herr
    change e * (q : ℝ) * ((Q : ℝ) + 1) ≤ 1 at herr
    have h := mul_le_mul_of_nonneg_left herr hn.le
    rw [hbeq] at hQlo
    nlinarith only [h, hQlo, hB, hbeq, hn]
  have hgap := rational_gap hne
  rw [hden] at hgap
  have htri : |(r₀ : ℝ) - (r : ℝ)| ≤ e + |x - (r : ℝ)| := by
    simpa only [hcast, abs_sub_comm (a := (a : ℝ) / q) (b := x), e] using
      (abs_sub_le (r₀ : ℝ) x (r : ℝ))
  have hsmallerr : 2 * (|x - (r : ℝ)| * r.den * q) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hqQ (show 0 ≤ |x - (r : ℝ)| * r.den by positivity)
    nlinarith [mul_nonneg (abs_nonneg (x - (r : ℝ))) hs.le]
  have hhalf : 1 ≤ 2 * (e * q * r.den) := by
    have h := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htri hqr.le) hs.le)
    linarith only [hgap, hsmallerr, show (e + |x - (r : ℝ)|) * q * r.den =
      e * q * r.den + |x - (r : ℝ)| * r.den * q by ring, h]
  have hl : B ≤ 2 * (r.den : ℝ) := by
    apply (le_of_mul_le_mul_right _ hB)
    have h := mul_le_mul_of_nonneg_left hhalf hn.le
    calc
      _ ≤ (N : ℝ) := hb2
      _ ≤ 2 * (r.den : ℝ) * B := by rw [hbeq]; nlinarith only [h]
  refine ⟨r, hl, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (show (r.den : ℝ) ≤ Q by exact_mod_cast hdenQ) hB.le
    nlinarith
  · have hns : (N : ℝ) ≤ (r.den : ℝ) * ((Q : ℝ) + 1) := by
      nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (Q : ℝ) by positivity)]
    have h := mul_le_mul_of_nonneg_right hns (abs_nonneg (x - (r : ℝ)))
    nlinarith only [h, herr]
