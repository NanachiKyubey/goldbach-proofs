import Goldbach.DoubleSieve5TypeI2ShellSmoothingWeights
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset Function Filter DS5Plan
open scoped Classical ContDiff Topology

noncomputable section

private theorem compact_derivative_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f)
    {s : Set E} (hs : IsCompact s) :
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ ∀ j x, x ∈ s → ‖iteratedFDeriv ℝ j f x‖ ≤ C j := by
  have hb (j : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
    have hc := ((hf.continuous_iteratedFDeriv (m := j)
      (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).norm).continuousOn (s := s)
    obtain ⟨B, hB⟩ := hs.bddAbove_image hc
    exact ⟨max 1 B, le_max_left _ _, fun x hx =>
      (hB (Set.mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩
  choose C hC using hb
  exact ⟨C, fun j => (hC j).1, fun j x hx => (hC j).2 x hx⟩

private theorem constant_tails_derivative_bound {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} {l u : ℂ} (hl : ∀ x < a, f x = l) (hu : ∀ x > b, f x = u) :
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ ∀ j x, ‖iteratedFDeriv ℝ j f x‖ ≤ C j := by
  obtain ⟨C, hC, hb⟩ := compact_derivative_bound hf (s := Set.Icc a b) isCompact_Icc
  let M (j : ℕ) := max (C j) (max ‖l‖ ‖u‖)
  refine ⟨M, fun j => (hC j).trans (le_max_left _ _), ?_⟩
  intro j x
  by_cases h : x ∈ Set.Icc a b
  · exact (hb j x h).trans (le_max_left _ _)
  have hconst (c : ℂ) (he : f =ᶠ[𝓝 x] fun _ => c) (hc : ‖c‖ ≤ max ‖l‖ ‖u‖) :
      ‖iteratedFDeriv ℝ j f x‖ ≤ M j := by
    have h' := (he.iteratedFDeriv ℝ j).eq_of_nhds
    rw [h']
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact hc.trans (le_max_right _ _)
    | succ j =>
      simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact zero_le_one.trans ((hC _).trans (le_max_left _ _))
  have h' : x < a ∨ b < x := by
    by_contra! h'
    exact h ⟨h'.1, h'.2⟩
  rcases h' with h' | h'
  · apply hconst l _ (le_max_left _ _)
    filter_upwards [gt_mem_nhds h'] with y hy using hl y hy
  · apply hconst u _ (le_max_right _ _)
    filter_upwards [lt_mem_nhds h'] with y hy using hu y hy

def complexTransition (t : ℝ) : ℂ := (Real.smoothTransition t : ℂ)

theorem complexTransition_contDiff : ContDiff ℝ ∞ complexTransition :=
  Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff

theorem complexTransition_derivative_bound :
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ ∀ j x, ‖iteratedFDeriv ℝ j complexTransition x‖ ≤ C j := by
  refine constant_tails_derivative_bound complexTransition_contDiff (a := 0) (b := 1) (l := 0) (u := 1) ?_ ?_
  · intro t ht
    simp [complexTransition, Real.smoothTransition.zero_of_nonpos ht.le]
  · intro t ht
    simp [complexTransition, Real.smoothTransition.one_of_one_le ht.le]

theorem phase_derivative_bound :
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ ∀ j t, ‖iteratedFDeriv ℝ j e t‖ ≤ C j := by
  have he : ContDiff ℝ ∞ e := by
    have hc : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    unfold e
    fun_prop
  obtain ⟨C, hC, h⟩ := compact_derivative_bound he (s := Set.Icc (0 : ℝ) 1) isCompact_Icc
  refine ⟨C, hC, fun j t => ?_⟩
  let u := Int.fract t
  have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have heq : e = fun x => e (x + (⌊t⌋ : ℝ)) := funext fun x => (Exc.e_add_int _ _).symm
  have ht : u + (⌊t⌋ : ℝ) = t := Int.fract_add_floor t
  have hder := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := e) j (⌊t⌋ : ℝ) u
  rw [← heq, ht] at hder
  rw [← hder]
  exact h j u hu

private def logGuard (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t - 1) * Real.smoothTransition (4 - t)

def guardedLog (t : ℝ) : ℂ := (Real.log (1 + logGuard t * (t - 1)) : ℂ)

private theorem logGuard_eq_zero {t : ℝ} (ht : t ≤ 1 / 4 ∨ 4 ≤ t) : logGuard t = 0 := by
  unfold logGuard
  rcases ht with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos (show 4 * t - 1 ≤ 0 by linarith only [ht]), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (show 4 - t ≤ 0 by linarith only [ht]), mul_zero]

private theorem logGuard_argument_pos (t : ℝ) : 0 < 1 + logGuard t * (t - 1) := by
  by_cases h : t ≤ 1 / 4
  · rw [logGuard_eq_zero (Or.inl h)]
    norm_num
  have hθ : 0 ≤ logGuard t :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hθ' : logGuard t ≤ 1 :=
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)
  by_cases h' : 1 ≤ t
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hθ (sub_nonneg.mpr h'))
  · have hp := mul_le_mul_of_nonpos_right hθ' (show t - 1 ≤ 0 by linarith)
    linarith only [h, hp]

theorem guardedLog_contDiff : ContDiff ℝ ∞ guardedLog := by
  have ht : ContDiff ℝ ∞ logGuard := by
    unfold logGuard
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  have he : ContDiff ℝ ∞ (fun t : ℝ => 1 + logGuard t * (t - 1)) :=
    contDiff_const.add (ht.mul (by fun_prop))
  exact Complex.ofRealCLM.contDiff.comp (he.log fun t => (logGuard_argument_pos t).ne')

theorem guardedLog_eq {t : ℝ} (ht : t ∈ Set.Icc (1 / 2 : ℝ) 3) : guardedLog t = (Real.log t : ℂ) := by
  unfold guardedLog logGuard
  rw [Real.smoothTransition.one_of_one_le (by linarith only [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith only [ht.2]), one_mul, one_mul]
  congr 2
  ring

theorem guardedLog_derivative_bound :
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ ∀ j x, ‖iteratedFDeriv ℝ j guardedLog x‖ ≤ C j := by
  refine constant_tails_derivative_bound guardedLog_contDiff (a := 1 / 4) (b := 4) (l := 0) (u := 0) ?_ ?_
  · intro t ht
    simp [guardedLog, logGuard_eq_zero (Or.inl ht.le)]
  · intro t ht
    simp [guardedLog, logGuard_eq_zero (Or.inr ht.le)]

/-- Uniform derivatives of a bounded smooth outer function composed with a
shift and a scaled inner function on a fixed compact set. -/
theorem shifted_scaled_comp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℂ} {g : E → ℝ} {S : Set E} (hS : IsCompact S)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hF : ∃ A : ℕ → ℝ, (∀ j, 1 ≤ A j) ∧ ∀ j t, ‖iteratedFDeriv ℝ j f t‖ ≤ A j) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ (j : ℕ) (shift scale R : ℝ) (z : E), z ∈ S →
      1 ≤ R → |scale| ≤ R →
      ‖iteratedFDeriv ℝ j (fun x => f (shift + scale * g x)) z‖ ≤ C j * R ^ j := by
  obtain ⟨A, hA, ha⟩ := hF
  obtain ⟨B, hB, hb⟩ := compact_derivative_bound hg hS
  let A₀ (j : ℕ) := ∑ i ∈ range (j + 1), A i
  let B₀ (j : ℕ) := 1 + ∑ i ∈ range (j + 1), B i
  have hA₀ (j : ℕ) : 0 ≤ A₀ j := Finset.sum_nonneg fun i _ => zero_le_one.trans (hA i)
  have hB₀ (j : ℕ) : 1 ≤ B₀ j := le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => zero_le_one.trans (hB i))
  refine ⟨fun j => (j.factorial : ℝ) * A₀ j * B₀ j ^ j, fun j => by positivity [hA₀ j, hB₀ j], ?_⟩
  intro j shift scale R z hz hR hs
  have hj : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  let G (z : E) := shift + scale * g z
  have hG : ContDiff ℝ ∞ G := contDiff_const.add (contDiff_const.mul hg)
  have he (i : ℕ) (hi : 1 ≤ i) : iteratedFDeriv ℝ i G z = scale • iteratedFDeriv ℝ i g z := by
    have hi₀ : (i : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤)
    unfold G
    rw [fun_iteratedFDeriv_add_apply contDiffAt_const ((contDiff_const.mul hg).contDiffAt.of_le (mod_cast hi₀)),
      iteratedFDeriv_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, zero_add]
    exact iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := scale) (hg.contDiffAt.of_le (mod_cast hi₀))
  have hc := norm_iteratedFDeriv_comp_le hf hG hj z (C := A₀ j) (D := B₀ j * R)
  refine (hc (fun i hi => ?_) (fun i hi hij => ?_)).trans_eq ?_
  · exact (ha i _).trans
      (Finset.single_le_sum (fun k _ => zero_le_one.trans (hA k)) (Finset.mem_range.mpr (by omega)))
  · rw [he i hi, norm_smul, Real.norm_eq_abs]
    have hBi : B i ≤ B₀ j := (Finset.single_le_sum (fun k _ => zero_le_one.trans (hB k))
      (Finset.mem_range.mpr (by omega : i < j + 1))).trans (le_add_of_nonneg_left zero_le_one)
    calc
      _ ≤ R * B₀ j := mul_le_mul hs ((hb i z hz).trans hBi) (norm_nonneg _) (zero_le_one.trans hR)
      _ = B₀ j * R := mul_comm _ _
      _ ≤ (B₀ j * R) ^ i := by
        have h₁ := one_le_mul_of_one_le_of_one_le (hB₀ j) hR
        simpa only [pow_one] using pow_le_pow_right₀ h₁ hi
  · rw [mul_pow]
    ring

/-- Products preserve the derivative scale and multiply the zero-order size factors. -/
theorem derivative_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {U V : ℕ → ℝ} {R P Q : ℝ} (hR : 0 ≤ R) (hP : 0 ≤ P)
    (hU : ∀ j, 0 ≤ U j) (z : E) (j : ℕ)
    (hf' : ∀ i, ‖iteratedFDeriv ℝ i f z‖ ≤ U i * R ^ i * P)
    (hg' : ∀ i, ‖iteratedFDeriv ℝ i g z‖ ≤ V i * R ^ i * Q) :
    ‖iteratedFDeriv ℝ j (fun x => f x * g x) z‖ ≤
      (∑ i ∈ range (j + 1), (j.choose i : ℝ) * U i * V (j - i)) * R ^ j * (P * Q) := by
  have hj : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  refine (norm_iteratedFDeriv_mul_le hf hg z hj).trans ?_
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hUi := hU i
  have he : R ^ i * R ^ (j - i) = R ^ j := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  calc
    _ ≤ (j.choose i : ℝ) * (U i * R ^ i * P) * (V (j - i) * R ^ (j - i) * Q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hf' i) (Nat.cast_nonneg _)) (hg' (j - i))
        (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← he]
      ring

end

end Goldbach.DoubleSieve5TypeI2Shell
