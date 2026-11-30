import Mathlib
import Conjectures.Goldbach.ProperPowerCorrection
import Conjectures.Goldbach.PowerErrorSublinear
import Conjectures.Goldbach.WeightCountSandwich

open Finset

/-- Uniform removal of higher prime powers, including targets near zero. -/
theorem Conjectures.Cuts.Taskb42293015485953de41847ba : (by
    classical
    let W := fun m : ℕ => ∑ k ∈ range (m + 1),
      ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (m-k)
    let G := fun m : ℕ => ((Icc 2 m).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card
    exact ∀ b : ℝ, 0 < b → ∃ T : ℕ, ∀ X ≥ T, ∀ m ≤ 2*X,
      W m ≤ b*(X:ℝ) + 4*(Real.log (X:ℝ))^2 * (G m:ℝ)) := by
  classical
  dsimp only
  intro b hb
  obtain ⟨C, hC, hcorr⟩ := Conjectures.Goldbach.ProperPowerCorrection
  obtain ⟨T, hT⟩ := Conjectures.Goldbach.PowerErrorSublinear C (b/2) (by positivity)
  refine ⟨max T 2, ?_⟩
  intro X hX m hm
  have hx2 : 2 ≤ X := by omega
  have hxR : (2:ℝ) ≤ X := by exact_mod_cast hx2
  have hx : (0:ℝ) < X := by linarith
  have hbX : 0 ≤ b*(X:ℝ) := by positivity
  by_cases hm2 : 2 ≤ m
  · let w (k : ℕ) := if k.Prime then Real.log (k:ℝ) else 0
    let P := ((Icc 2 m).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p)))
    let S := ∑ k ∈ range (m+1), w k * w (m-k)
    let A := ∑ k ∈ range (m+1),
      ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (m-k)
    change A ≤ b*(X:ℝ) + 4*(Real.log (X:ℝ))^2 * (P.card:ℝ)
    have hAS : A-S ≤ C*Real.sqrt (m:ℝ)*(Real.log (m:ℝ))^3 := (hcorr m hm2).2
    have hcast : (m:ℝ) ≤ (2*X:ℕ) := by exact_mod_cast hm
    have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hlog := Real.log_le_log hmpos hcast
    have hlogm := Real.log_natCast_nonneg m
    have hlogX := Real.log_natCast_nonneg X
    have hroot := Real.sqrt_le_sqrt hcast
    have hbudget := hT (2*X) (by omega)
    have hsub : A-S ≤ b*(X:ℝ) := calc
      _ ≤ C*Real.sqrt (m:ℝ)*(Real.log (m:ℝ))^3 := hAS
      _ ≤ C*Real.sqrt ((2*X:ℕ):ℝ)*(Real.log ((2*X:ℕ):ℝ))^3 := by gcongr
      _ ≤ (b/2)*((2*X:ℕ):ℝ) := hbudget
      _ = b*(X:ℝ) := by push_cast; ring
    have hset : ((range (m+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))) = P := by
      ext p
      simp only [P, mem_filter, mem_range, mem_Icc]
      constructor
      · rintro ⟨hp, hprime, hq⟩
        exact ⟨⟨hprime.two_le, by omega⟩, hprime, hq⟩
      · rintro ⟨⟨_, hp⟩, hprime, hq⟩
        exact ⟨by omega, hprime, hq⟩
    have hprime := (Conjectures.Goldbach.WeightCountSandwich m hm2).2
    change S ≤ (((range (m+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card:ℝ)
      * (Real.log (m:ℝ))^2 at hprime
    rw [hset] at hprime
    have htwolog : Real.log (m:ℝ) ≤ 2*Real.log (X:ℝ) := by
      push_cast at hlog
      rw [Real.log_mul (by norm_num) hx.ne'] at hlog
      linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hxR]
    have hsquare := pow_le_pow_left₀ hlogm htwolog 2
    have hs := hprime.trans (mul_le_mul_of_nonneg_left hsquare (Nat.cast_nonneg _))
    linarith only [hsub, hs]
  · have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with rfl | rfl <;> simpa [Finset.sum_range_succ] using hbX
