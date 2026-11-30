import Mathlib
import Conjectures.Cuts.Task15427979739773da697a0459
import Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b

-- child 1 zh: 三次整系数多项式：控制能量超过支撑大小乘 M^(ε/2) 的部分，以四次谱权积分。
-- child 1 en: For integer cubics, bound the fourth-power weighted excess of the squared spectrum above support size times M^(ε/2).
-- child 2 zh: 次数至少四的整系数多项式：控制同一大谱值加权余量。
-- child 2 en: For integer polynomials of degree at least four, bound the same weighted large-spectrum excess.

set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Cut6ecd25570d5d8a9ee687aabc
  (h₁ : (let S := fun (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) =>
      ∑ j : ↥A, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (j.val : ℤ) : ℤ) : ℂ) * (t : ℂ))
    ∀ P : Polynomial ℤ, P.natDegree = 3 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
        (∫ t in (0 : ℝ)..1, max 0 (‖S P A t‖^2 - (A.card : ℝ) * (M : ℝ)^(ε/2)) * ‖S P A t‖^4)
          ≤ C * (M : ℝ)^ε * (A.card : ℝ)^3))
  (h₂ : (let S := fun (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) =>
      ∑ j : ↥A, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (j.val : ℤ) : ℤ) : ℂ) * (t : ℂ))
    ∀ P : Polynomial ℤ, 4 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
        (∫ t in (0 : ℝ)..1, max 0 (‖S P A t‖^2 - (A.card : ℝ) * (M : ℝ)^(ε/2)) * ‖S P A t‖^4)
          ≤ C * (M : ℝ)^ε * (A.card : ℝ)^3)) : (have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → x4 ≤ (1 : ℝ) → ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (2 : ℕ) ≤ x8 → ∀ x10 ⊆ Finset.Icc (1 : ℕ) x8, ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x10 x12‖ ^ (6 : ℕ) - ↑x10.card ^ (2 : ℕ) * ‖x1 x2 x10 x12‖ ^ (2 : ℕ)) ≤ x7 * ↑x8 ^ x4 * ↑x10.card ^ (3 : ℕ)) := by
  intro S P hP ε hε hε₁
  have he : 0 < ε / 2 := by positivity
  obtain ⟨D, hD, hfour⟩ := Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b P (by omega) (ε/2) he
  have htail : ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      (∫ t in (0 : ℝ)..1, max 0 (‖S P A t‖^2 - (A.card : ℝ) * (M : ℝ)^(ε/2)) * ‖S P A t‖^4)
        ≤ C * (M : ℝ)^ε * (A.card : ℝ)^3 := by
    by_cases h : P.natDegree = 3
    · exact h₁ P h ε hε hε₁
    · exact h₂ P (by omega) ε hε hε₁
  obtain ⟨C, hC, hc⟩ := htail
  refine ⟨C+D, by positivity, ?_⟩
  intro M hM A hA
  let r : ℝ := (M : ℝ)^(ε/2)
  let n : ℝ := A.card
  let f := fun t : ℝ => ‖S P A t‖
  let B : ℝ := n*r
  let F := fun t : ℝ => max 0 (f t^2-B)*f t^4
  have hB : 0 ≤ B := by dsimp [B,n,r]; positivity
  have hf : Continuous f := by dsimp [f,S]; fun_prop
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hg : Continuous (fun t => max 0 (f t^6-n^2*f t^2)) := by fun_prop
  have hb : Continuous (fun t => B*f t^4) := by fun_prop
  have hpt (t : ℝ) : max 0 (f t^6-n^2*f t^2) ≤ F t+B*f t^4 := by
    have h₀ := mul_nonneg (le_max_left (0:ℝ) (f t^2-B)) (pow_nonneg (norm_nonneg (S P A t)) 4)
    have h₁ := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (f t^2-B))
      (pow_nonneg (norm_nonneg (S P A t)) 4)
    have h₂ := mul_nonneg hB (pow_nonneg (norm_nonneg (S P A t)) 4)
    have h₃ := mul_nonneg (sq_nonneg n) (sq_nonneg (f t))
    dsimp only [F]
    apply max_le
    · exact add_nonneg h₀ h₂
    · nlinarith only [h₁,h₃]
  have hI : (∫ t in (0:ℝ)..1, max 0 (f t^6-n^2*f t^2)) ≤
      (∫ t in (0:ℝ)..1, F t) + B*(∫ t in (0:ℝ)..1, f t^4) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hF.intervalIntegrable ..) (hb.intervalIntegrable ..)]
    exact intervalIntegral.integral_mono (by norm_num) (hg.intervalIntegrable ..)
      ((hF.add hb).intervalIntegrable ..) hpt
  have hQ : (∫ t in (0:ℝ)..1, f t^4) ≤ D*r*n^2 := by
    have horth := Conjectures.Cuts.Task15427979739773da697a0459
      (fun k : ℕ => P.eval (k : ℤ)) A 2
    change (∫ t in (0:ℝ)..1, f t^4) = _ at horth
    rw [horth]
    exact hfour M hM A hA
  have hR : r*r = (M:ℝ)^ε := by
    dsimp only [r]
    rw [← Real.rpow_add (by positivity), show ε/2+ε/2=ε by ring]
  change (∫ t in (0:ℝ)..1, max 0 (f t^6-n^2*f t^2)) ≤ (C+D)*(M:ℝ)^ε*n^3
  calc
    _ ≤ _ := hI
    _ ≤ C*(M:ℝ)^ε*n^3+B*(D*r*n^2) := by
      have htailBound := hc M hM A hA
      have hmomentBound := mul_le_mul_of_nonneg_left hQ hB
      linarith only [htailBound, hmomentBound]
    _ = _ := by
      dsimp only [B]
      rw [← hR]
      ring
