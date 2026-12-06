import Goldbach.BarrierDefs

/-!
# B1 (`BarrierHoeffding`): Chernoff–Hoeffding by counting over choice functions `Fin m → Fin 6`

Elementary proof of `barrier_hoeffding`, with no measure theory (Hoeffding bound
for finite choice functions).

* `barrierHoeffding_coord`: for `x : Fin 6 → ℝ` with `∑ x = 0` and `|x k| ≤ b`, convexity of `exp` on
  `[-b, b]` gives `∑_k exp (λ x_k) ≤ 6 cosh (λ b) ≤ 6 exp (λ² b² / 2)` (the case `b = 0` is trivial).
* `barrierHoeffding_mgf`: `∑_σ exp (λ ∑_i X i (σ i)) = ∏_i ∑_k exp (λ X i k)`
  (`Finset.prod_univ_sum`, `Real.exp_sum`).
* `barrierHoeffding_markov`: `#{σ : t ≤ S σ} · exp (λ t) ≤ ∑_σ exp (λ S σ)` for `λ ≥ 0`.
* `barrier_hoeffding_of`: combine, with `λ = t / V`.
-/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

/-- Hoeffding's lemma for one uniform coordinate on `Fin 6`: if `∑ x = 0` and `|x k| ≤ b` then
`∑_k exp (lam * x k) ≤ 6 * exp (lam² b² / 2)`. -/
theorem barrierHoeffding_coord (x : Fin 6 → ℝ) (b lam : ℝ) (hsum : ∑ k, x k = 0)
    (hb : ∀ k, |x k| ≤ b) :
    ∑ k, Real.exp (lam * x k) ≤ 6 * Real.exp (lam ^ 2 * b ^ 2 / 2) := by
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hb 0)
  rcases hb0.eq_or_lt with h0 | hpos
  · -- `b = 0`: every `x k` vanishes
    subst h0
    have hx : ∀ k, x k = 0 := fun k => abs_nonpos_iff.mp (hb k)
    simp [hx]
  · -- `b > 0`: convexity of `exp` on `[-(lam b), lam b]`
    have hb' : b ≠ 0 := hpos.ne'
    have key : ∀ k, Real.exp (lam * x k) ≤
        (b - x k) / (2 * b) * Real.exp (-(lam * b)) + (b + x k) / (2 * b) * Real.exp (lam * b) := by
      intro k
      have hxl : -b ≤ x k := (abs_le.mp (hb k)).1
      have hxu : x k ≤ b := (abs_le.mp (hb k)).2
      have ha : 0 ≤ (b - x k) / (2 * b) := div_nonneg (by linarith) (by positivity)
      have hc : 0 ≤ (b + x k) / (2 * b) := div_nonneg (by linarith) (by positivity)
      have hac : (b - x k) / (2 * b) + (b + x k) / (2 * b) = 1 := by
        field_simp
        ring
      have hconv := convexOn_exp.2 (Set.mem_univ (-(lam * b))) (Set.mem_univ (lam * b)) ha hc hac
      simp only [smul_eq_mul] at hconv
      have heq : (b - x k) / (2 * b) * (-(lam * b)) + (b + x k) / (2 * b) * (lam * b) =
          lam * x k := by
        field_simp
        ring
      rw [heq] at hconv
      exact hconv
    have e1 : ∑ k, (b - x k) / (2 * b) = 3 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum]
      simp
      field_simp
      norm_num
    have e2 : ∑ k, (b + x k) / (2 * b) = 3 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, hsum]
      simp
      field_simp
      norm_num
    calc ∑ k, Real.exp (lam * x k)
        ≤ ∑ k, ((b - x k) / (2 * b) * Real.exp (-(lam * b)) +
            (b + x k) / (2 * b) * Real.exp (lam * b)) :=
          Finset.sum_le_sum (fun k _ => key k)
      _ = (∑ k, (b - x k) / (2 * b)) * Real.exp (-(lam * b)) +
            (∑ k, (b + x k) / (2 * b)) * Real.exp (lam * b) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
      _ = 6 * Real.cosh (lam * b) := by
          rw [e1, e2, Real.cosh_eq]
          ring
      _ ≤ 6 * Real.exp ((lam * b) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (by norm_num)
      _ = 6 * Real.exp (lam ^ 2 * b ^ 2 / 2) := by
          congr 2
          ring

/-- The moment generating function of a sum of independent coordinates is the product of the
coordinate moment generating functions (sum over all choice functions). -/
theorem barrierHoeffding_mgf (m : ℕ) (X : Fin m → Fin 6 → ℝ) (lam : ℝ) :
    ∑ σ : Fin m → Fin 6, Real.exp (lam * ∑ i, X i (σ i)) =
      ∏ i, ∑ k, Real.exp (lam * X i k) := by
  have h := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (Fin 6)))
    (fun i k => Real.exp (lam * X i k))
  rw [Fintype.piFinset_univ] at h
  rw [h]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Finset.mul_sum, Real.exp_sum]

/-- Markov's inequality by counting: for `lam ≥ 0`,
`#{σ : t ≤ S σ} · exp (lam t) ≤ ∑_σ exp (lam S σ)`. -/
theorem barrierHoeffding_markov (m : ℕ) (S : (Fin m → Fin 6) → ℝ) (t lam : ℝ) (hlam : 0 ≤ lam) :
    ((univ.filter fun σ : Fin m → Fin 6 => t ≤ S σ).card : ℝ) * Real.exp (lam * t) ≤
      ∑ σ : Fin m → Fin 6, Real.exp (lam * S σ) := by
  calc ((univ.filter fun σ : Fin m → Fin 6 => t ≤ S σ).card : ℝ) * Real.exp (lam * t)
      = ∑ σ ∈ univ.filter (fun σ : Fin m → Fin 6 => t ≤ S σ), Real.exp (lam * t) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ σ ∈ univ.filter (fun σ : Fin m → Fin 6 => t ≤ S σ), Real.exp (lam * S σ) := by
        apply Finset.sum_le_sum
        intro σ hσ
        have h : t ≤ S σ := (Finset.mem_filter.mp hσ).2
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hlam)
    _ ≤ ∑ σ : Fin m → Fin 6, Real.exp (lam * S σ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro σ _ _
        exact (Real.exp_pos _).le

/-- **B1.** Chernoff–Hoeffding by counting over `Fin m → Fin 6`. -/
theorem barrier_hoeffding_of : barrier_hoeffding := by
  intro m X b V t hsum hbd hV hVpos ht
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = t / V := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; exact div_nonneg ht hVpos.le
  -- the moment generating function bound
  have hmgf : ∑ σ : Fin m → Fin 6, Real.exp (lam * ∑ i, X i (σ i)) ≤
      6 ^ m * Real.exp (lam ^ 2 * V / 2) := by
    rw [barrierHoeffding_mgf]
    calc ∏ i, ∑ k, Real.exp (lam * X i k)
        ≤ ∏ i : Fin m, (6 * Real.exp (lam ^ 2 * b i ^ 2 / 2)) := by
          apply Finset.prod_le_prod₀
          · intro i _
            exact Finset.sum_nonneg (fun k _ => (Real.exp_pos _).le)
          · intro i _
            exact barrierHoeffding_coord (X i) (b i) lam (hsum i) (hbd i)
      _ = 6 ^ m * Real.exp (∑ i, lam ^ 2 * b i ^ 2 / 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Real.exp_sum]
      _ ≤ 6 ^ m * Real.exp (lam ^ 2 * V / 2) := by
          have hle : ∑ i, lam ^ 2 * b i ^ 2 / 2 ≤ lam ^ 2 * V / 2 := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
            have := mul_le_mul_of_nonneg_left hV (sq_nonneg lam)
            linarith
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
  -- Markov's inequality
  have hmk := barrierHoeffding_markov m (fun σ => ∑ i, X i (σ i)) t lam hlam0
  have h1 := hmk.trans hmgf
  have hlt : lam * t = t ^ 2 / V := by rw [hlam]; ring
  have hl2 : lam ^ 2 * V / 2 = t ^ 2 / (2 * V) := by
    rw [hlam]
    field_simp
  rw [hlt, hl2] at h1
  have hexp : Real.exp (t ^ 2 / (2 * V)) =
      Real.exp (-(t ^ 2) / (2 * V)) * Real.exp (t ^ 2 / V) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hexp] at h1
  have hpos : 0 < Real.exp (t ^ 2 / V) := Real.exp_pos _
  refine le_of_mul_le_mul_right ?_ hpos
  calc ((univ.filter fun σ : Fin m → Fin 6 => t ≤ ∑ i, X i (σ i)).card : ℝ) *
        Real.exp (t ^ 2 / V)
      ≤ 6 ^ m * (Real.exp (-(t ^ 2) / (2 * V)) * Real.exp (t ^ 2 / V)) := h1
    _ = (6 : ℝ) ^ m * Real.exp (-(t ^ 2) / (2 * V)) * Real.exp (t ^ 2 / V) := by ring

end

end Goldbach
