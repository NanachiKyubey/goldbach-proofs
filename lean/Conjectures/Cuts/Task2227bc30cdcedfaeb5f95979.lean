import Mathlib

namespace FiniteArcCover

private lemma width_estimate (n k l : ℕ) (hk : k ^ 3 ≤ n)
    (hl : 2 ^ l ≤ n + 2) (hn : n ≤ 256 * k * l ^ 2 * l ^ 2) :
    n ≤ 256 * ⌊(n : ℝ) ^ (1/3 : ℝ)⌋₊ * (Nat.log 2 (n+2))^2 * (Nat.log 2 (n+2))^2 := by
  have hc : (k : ℝ) ^ (3 : ℕ) ≤ n := by exact_mod_cast hk
  have hc' := Real.rpow_le_rpow (by positivity : 0 ≤ (k : ℝ) ^ (3 : ℕ)) hc
    (by norm_num : 0 ≤ (1/3 : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (k : ℝ))] at hc'
  norm_num at hc'
  have hk' := Nat.le_floor hc'
  have hl' := Nat.le_log_of_pow_le (by decide : 1 < 2) hl
  exact hn.trans (by gcongr)

private lemma cover_bound (n : ℕ) (hn : 0 < n) (hn' : n ≤ 10 ^ 12) :
    n ≤ 256 * ⌊(n : ℝ) ^ (1/3 : ℝ)⌋₊ * (Nat.log 2 (n+2))^2 * (Nat.log 2 (n+2))^2 := by
  by_cases h₁ : n ≤ 256
  · apply width_estimate n 1 1 <;> omega
  by_cases h₂ : n ≤ 6291456
  · apply width_estimate n 6 8 <;> omega
  by_cases h₃ : n ≤ 11034394624
  · apply width_estimate n 184 22 <;> omega
  by_cases h₄ : n ≤ 675804197376
  · apply width_estimate n 2226 33 <;> omega
  apply width_estimate n 8775 39 <;> omega

private lemma covers_unit (n Q W : ℕ) (hn : 0 < n) (hQ : 0 < Q) (hW : n ≤ W * Q)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / q| ≤ (W : ℝ) / ((q : ℝ) * n) := by
  obtain ⟨r, hr, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le t hQ
  have hdp : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hQp : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have haux : |t*(r.den : ℝ) - (r.num : ℝ)| ≤ 1 / ((Q : ℝ)+1) := by
    rw [Rat.cast_def] at hr
    calc
      _ = |(t - (r.num : ℝ) / r.den) * r.den| := by
        congr 1
        field_simp
      _ = |t - (r.num : ℝ) / r.den| * r.den := by rw [abs_mul, abs_of_pos hdp]
      _ ≤ (1 / (((Q : ℝ) + 1) * r.den)) * r.den := mul_le_mul_of_nonneg_right hr hdp.le
      _ = _ := by field_simp
  have hsmall : 1 / ((Q : ℝ)+1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have ha := abs_lt.mp (lt_of_le_of_lt haux hsmall)
  have hlow : 0 ≤ r.num := by
    by_contra! hh
    have h' : (r.num : ℝ) ≤ -1 := by exact_mod_cast (show r.num ≤ -1 by omega)
    have := mul_nonneg ht.1 hdp.le
    linarith
  have hupp : r.num ≤ (r.den : ℤ) := by
    by_contra! hh
    have h' : (r.den : ℝ) + 1 ≤ (r.num : ℝ) := by exact_mod_cast (show (r.den : ℤ) + 1 ≤ r.num by omega)
    have := mul_le_mul_of_nonneg_right ht.2 hdp.le
    linarith
  refine ⟨r.den, r.num.natAbs, r.den_pos, hd, ?_, r.reduced, ?_⟩
  · exact_mod_cast (show (r.num.natAbs : ℤ) ≤ r.den by simpa [Int.natCast_natAbs,abs_of_nonneg hlow] using hupp)
  have hnum : ((r.num.natAbs : ℕ) : ℝ) = (r.num : ℝ) := by
    rw [Nat.cast_natAbs, abs_of_nonneg hlow]
  rw [hnum, ← Rat.cast_def]
  apply hr.trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h' : (n : ℝ) ≤ (W : ℝ) * Q := by exact_mod_cast hW
  nlinarith [mul_le_mul_of_nonneg_right h' hdp.le, mul_nonneg (show (0:ℝ) ≤ W by positivity) hdp.le]

private def arcs (n cap width : ℕ) : Set ℝ :=
  {t | ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ cap ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ (width : ℝ) / ((q : ℝ)*n)}

private abbrev Q (n : ℕ) := Nat.log 2 (n+2)^2
private noncomputable abbrev B (n : ℕ) := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
private noncomputable abbrev W (n : ℕ) := 256*B n*Q n

private theorem band_zero (n : ℕ) (hn : n ≤ 10^12)
    (f : ℝ → ℂ) (narrow : Set ℝ) :
    (∫ t : ℝ in (0:ℝ)..1, (((arcs n (B n) (W n) \ arcs n (Q n) (Q n)) \ (arcs n (Q n) (W n) \ arcs n (Q n) (Q n))) \ narrow).indicator f t) = 0 := by
  calc
    _ = ∫ t : ℝ in (0:ℝ)..1, (0 : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      apply Set.indicator_of_notMem
      intro hm
      have h₁ := hm.1.1
      have h₂ := hm.1.2
      have hsmall := h₁.2
      by_cases hpos : n = 0
      · subst n
        obtain ⟨q, a, hq, hB, _⟩ := h₁.1
        norm_num [B] at hB
        omega
      · apply h₂
        refine ⟨?_,hsmall⟩
        apply covers_unit n (Q n) (W n) (Nat.pos_of_ne_zero hpos)
        · have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^1 ≤ n+2 by omega)
          exact pow_pos (by omega : 0 < Nat.log 2 (n+2)) 2
        · exact cover_bound n (Nat.pos_of_ne_zero hpos) hn
        · simpa only [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
    _ = 0 := by simp

end FiniteArcCover


theorem Conjectures.Cuts.Task2227bc30cdcedfaeb5f95979 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x7 x8 * x4 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x7 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x8 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x4 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑(x8 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => x10 x11 \ x5 x11; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => (x9 x12 \ x5 x12) \ x11 x12; have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x7 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x4 x13) : ℝ) * (↑x13 : ℝ) ^ (1 / 6 : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; have x14 : ℕ → Set ℝ → ℝ := fun (x14 : ℕ) (x15 : Set ℝ) => (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), x15.indicator (x6 x14) x16).re; have x15 : (ℕ → Set ℝ) → Prop := fun (x15 : ℕ → Set ℝ) => ∀ (x16 : ℝ), (0 : ℝ) < x16 → ∀ x18 ≤ (10 : ℕ) ^ (12 : ℕ), Even x18 → -(x16 * (↑x18 : ℝ)) ≤ x14 x18 (x15 x18); x15 fun (x16 : ℕ) => x12 x16 \ x13 x16) := by
  intro w E S Q arcs integrand B W high low middle remainder inner J condition ε hε n hn heven
  have hzero := FiniteArcCover.band_zero n hn (f := integrand n) (narrow := inner n)
  change -(ε * (n : ℝ)) ≤ (∫ t : ℝ in (0:ℝ)..1,
    ((remainder n \ inner n).indicator (integrand n)) t).re
  rw [show (∫ t : ℝ in (0:ℝ)..1, ((remainder n \ inner n).indicator (integrand n)) t) = 0 from hzero]
  simp only [Complex.zero_re]
  exact neg_nonpos.mpr (mul_nonneg hε.le (Nat.cast_nonneg n))
