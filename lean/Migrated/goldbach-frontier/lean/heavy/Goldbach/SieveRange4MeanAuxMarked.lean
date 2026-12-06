import Goldbach.SieveRange4MeanAuxLimit

/-! The marked mean of the physical weight and the eventual lower bound for its mass. -/

namespace Goldbach

open Finset Filter
open scoped Classical Topology

noncomputable section

namespace SieveRange4Mean

open SieveRange2Mean (primeExponent primeExponent_lt_iff primeExponent_le_iff le_primeExponent_iff)
open SieveRangeMean (phi_eq_one_iff)

lemma sliceBounds_exist (hrough : sr4_rough_count) (hdelay : sr3_delay)
    (H : DirichletLZerosOnLine) : ∃ C F : ℝ, ∃ X₀ : ℕ, SliceBounds C F X₀ := by
  obtain ⟨C, -, X₀, hX₀, hest⟩ := slice_estimate hrough H
  obtain ⟨F, hF⟩ := isCompact_Icc.exists_bound_of_continuousOn (density_continuous hdelay)
  exact ⟨C, F, X₀, ⟨hX₀, hest, fun s hs => by simpa [Real.norm_eq_abs] using hF s hs⟩⟩

lemma slice_one_tendsto {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds C F X₀) :
    Tendsto (fun X => slice X 1) atTop (𝓝 (sr4F 1)) := by
  have hdiff : Tendsto (fun X => slice X 1 - sr4F 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_C_div_L C)
    filter_upwards [eventually_ge_atTop X₀] with X hX
    have hx1 : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by have := hb.two_le; omega)
    have h := hb.est X hX 1 one_pos (by
      simpa using Real.one_le_rpow hx1 (by norm_num))
    rw [primeExponent_one, sub_zero, Nat.cast_one, one_mul] at h
    simpa [Real.norm_eq_abs] using h
  simpa using hdiff.add_const (sr4F 1)

/-- The eligible squarefree mark term with cells relative to `n`. -/
def markN (X : ℕ) : ℝ := (1 / 10000) * (Real.log (x X) / (x X / 4)) *
  ∑ n ∈ srI X, srPhi (sr2Z X sr4Theta) n * numSum n n

lemma markN_tendsto {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds C F X₀) (hdelay : sr3_delay)
    (hF0 : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ sr4F s) :
    Tendsto markN atTop (𝓝 ((sr4MarkBoxes.map fun b =>
      (sr4Num b : ℝ) / (10000 * (sr3Sym b : ℝ)) * sr4IntBox sr4Clip b 1).sum)) := by
  have hrep := replacement_tendsto hb
  have hX := markX_tendsto hb hdelay hF0
  have hdiff : Tendsto (fun X => markN X - markX X) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hrep.const_mul ((2 : ℝ) ^ 31 / 10000))
    filter_upwards [eventually_ge_atTop 16] with X hX
    rw [Real.norm_eq_abs]
    have hfac : 0 ≤ (1 / 10000 : ℝ) * (Real.log (x X) / (x X / 4)) := by
      have := Real.log_natCast_nonneg X
      have : 0 ≤ x X := Nat.cast_nonneg X
      positivity
    have heq : markN X - markX X = (1 / 10000) * (Real.log (x X) / (x X / 4)) *
        ∑ n ∈ srI X, srPhi (sr2Z X sr4Theta) n * (numSum n n - numSum X n) := by
      unfold markN markX
      rw [← mul_sub, ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun n _ => by ring
    rw [heq, abs_mul, abs_of_nonneg hfac]
    calc (1 / 10000) * (Real.log (x X) / (x X / 4)) *
          |∑ n ∈ srI X, srPhi (sr2Z X sr4Theta) n * (numSum n n - numSum X n)|
        ≤ (1 / 10000) * (Real.log (x X) / (x X / 4)) *
            ∑ n ∈ srI X, srPhi (sr2Z X sr4Theta) n * (2 ^ 31 * badCount X n) := by
          apply mul_le_mul_of_nonneg_left _ hfac
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
          rcases phi_cases (sr2Z X sr4Theta) n with h0 | h1
          · simp [h0]
          · rw [h1, one_mul, one_mul]
            exact numSum_diff_le hX hn h1
      _ = (2 : ℝ) ^ 31 / 10000 * ((Real.log (x X) / (x X / 4)) *
            ∑ n ∈ srI X, srPhi (sr2Z X sr4Theta) n * badCount X n) := by
          rw [mul_sum, mul_sum, mul_sum]
          exact sum_congr rfl fun n _ => by ring
  have h := hdiff.add hX
  rw [zero_add] at h
  exact h.congr fun X => by ring

end SieveRange4Mean

open SieveRange4Mean

/-- The normalized physical mass converges to the marked mean `sr4Limit`. -/
theorem sr4_marked_mean_of (hrough : sr4_rough_count) (hdelay : sr3_delay) : sr4_marked_mean := by
  intro H
  obtain ⟨C, F, X₀, hb⟩ := sliceBounds_exist hrough hdelay H
  have hlim := (((slice_one_tendsto hb).add
    (markN_tendsto hb hdelay (density_nonneg hrough H))).sub
    ((roots_tendsto hb).const_mul 1024)).sub (squares_tendsto.const_mul 1024)
  simp only [mul_zero, sub_zero] at hlim
  have hL : sr4F 1 + (sr4MarkBoxes.map fun b =>
      (sr4Num b : ℝ) / (10000 * (sr3Sym b : ℝ)) * sr4IntBox sr4Clip b 1).sum = sr4Limit := rfl
  rw [hL] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 8] with X hX
  rw [mass_div_eq hX]
  simp only [markN]

/-- The eventual lower bound `x/10000 ≤ mass` from the mean certificate. -/
theorem sr4_mean_of (hrough : sr4_rough_count) (hdelay : sr3_delay)
    (hcert : sr4_mean_certificate) : sr4_mean := by
  intro H
  have hlim := sr4_marked_mean_of hrough hdelay H
  have hpos : (1 : ℝ) / 2500 < sr4Limit := by
    have := hcert
    unfold sr4_mean_certificate at this
    linarith
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hlim.eventually_const_lt hpos)
  refine ⟨max 3 X₁, le_max_left _ _, fun X hX => ?_⟩
  have hx : 0 < x X := by unfold x; exact_mod_cast (show 0 < X by omega)
  have h := (lt_div_iff₀ (by positivity : 0 < x X / 4)).mp (hX₁ X ((le_max_right _ _).trans hX))
  calc (1 / 1250 : ℝ) * x X / 8 = (1 / 2500) * (x X / 4) := by ring
    _ ≤ sr4Mass sr4W X := h.le

end
end Goldbach
