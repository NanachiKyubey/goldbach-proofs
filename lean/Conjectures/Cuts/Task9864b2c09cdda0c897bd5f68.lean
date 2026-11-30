import Mathlib

open Finset ArithmeticFunction

namespace PrimeSquareLongCutoff

-- Positive lags, the strict cutoff and the prime weight match the research desk.
private noncomputable def corr (w : ℕ → ℝ) (X q : ℕ) :=
  ∑ d ∈ Icc 1 ((X-1)/q), ∑ k ∈ range (X-q*d), w k * w (k+q*d)

private noncomputable def unitWeight (p k : ℕ) : ℝ := if p ∣ k then 0 else vonMangoldt k

private noncomputable def total (p X : ℕ) : ℝ :=
  ∑ k ∈ (range X).filter (fun k => ¬ p ∣ k), vonMangoldt k

private theorem corr_le_pairs (N X p : ℕ) (h2 : 2 ≤ N) (hX : X ≤ N) :
    corr (unitWeight p) X (p^2) ≤
      (((X-1)/(p^2) : ℕ):ℝ) * (X:ℝ) * Real.log (N:ℝ)^2 := by
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hpoint (k : ℕ) (hk : k < X) : unitWeight p k ≤ Real.log (N:ℝ) := by
    by_cases hd : p ∣ k
    · simpa [unitWeight, hd] using hlog
    · have hk0 : k ≠ 0 := by rintro rfl; simp at hd
      simp only [unitWeight, ite_eq_right hd]
      exact le_trans vonMangoldt_le_log (Real.log_le_log
        (by exact_mod_cast Nat.pos_of_ne_zero hk0) (by exact_mod_cast (show k ≤ N by omega)))
  have hnon (k : ℕ) : 0 ≤ unitWeight p k := by
    dsimp [unitWeight]
    split_ifs <;> first | exact le_rfl | exact vonMangoldt_nonneg
  have hinner (d : ℕ) : (∑ k ∈ range (X-p^2*d), unitWeight p k * unitWeight p (k+p^2*d)) ≤
      (X:ℝ)*Real.log (N:ℝ)^2 := by
    calc
      _ ≤ ∑ _k ∈ range (X-p^2*d), Real.log (N:ℝ)^2 := by
        apply sum_le_sum
        intro k hk
        have hkr := mem_range.mp hk
        calc
          _ ≤ Real.log (N:ℝ) * Real.log (N:ℝ) :=
            mul_le_mul (hpoint k (by omega)) (hpoint (k+p^2*d) (by omega))
              (hnon (k+p^2*d)) hlog
          _ = _ := (sq _).symm
      _ ≤ _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le X (p^2*d))) (sq_nonneg _)
  calc
    _ ≤ ∑ _d ∈ Icc 1 ((X-1)/(p^2)), (X:ℝ)*Real.log (N:ℝ)^2 :=
      sum_le_sum fun d _ => hinner d
    _ = _ := by simp [Nat.card_Icc, mul_assoc]

-- This covers a genuine strip above X = N^(3/4), with the actual error exponent.
private theorem long_band_bound (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ (N p X : ℕ), N₀ ≤ N → 2 ≤ N → p.Prime →
      N ≤ 4*(p^2)^2 → X ≤ N → (X:ℝ) ≤ (N:ℝ)^(3/4+η/4 : ℝ) →
      corr (unitWeight p) X (p^2) - (total p X)^2 /(2*(p:ℝ)*((p:ℝ)-1)) ≤
        (N:ℝ)^(1+η)/4 := by
  have eventuallyLog : ∀ᶠ n : ℕ in Filter.atTop,
      ‖Real.log (n:ℝ) ^ (2:ℝ)‖ ≤ (1/8:ℝ) * ‖(n:ℝ)^(η/2)‖ :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((isLittleO_log_rpow_rpow_atTop 2 (show 0 < η/2 by linarith)).bound
        (show (0:ℝ) < 1/8 by norm_num))
  obtain ⟨N₀,hBound⟩ := Filter.eventually_atTop.mp eventuallyLog
  refine ⟨N₀, ?_⟩
  intro N p X hN h2 hp hNp hX hwide
  have hreal : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpR : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hq : (0:ℝ) < (p:ℝ)^2 := by positivity
  have hlog : Real.log (N:ℝ)^2 ≤ (1/8:ℝ)*(N:ℝ)^(η/2) := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (N:ℝ))),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hBound N hN
  have hfloor : (((X-1)/(p^2):ℕ):ℝ)*(p:ℝ)^2 ≤ (X:ℝ) := by
    exact_mod_cast (le_trans (Nat.div_mul_le_self (X-1) (p^2)) (Nat.sub_le X 1))
  have hroot : (N:ℝ)^(1/2:ℝ) ≤ 2*(p:ℝ)^2 := by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    have hcast : (N:ℝ) ≤ 4*((p:ℝ)^2)^2 := by exact_mod_cast hNp
    nlinarith only [hcast]
  have hx2 : (X:ℝ)^2 ≤ (N:ℝ)^(3/2+η/2 : ℝ) := by
    calc
      _ ≤ ((N:ℝ)^(3/4+η/4 : ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hwide 2
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hreal.le]; congr 1; norm_num; ring
  have hprod : (((X-1)/(p^2):ℕ):ℝ)*(X:ℝ) ≤ 2*(N:ℝ)^(1+η/2) := by
    apply (le_of_mul_le_mul_right (a := (p:ℝ)^2) _ hq)
    calc
      _ = ((((X-1)/(p^2):ℕ):ℝ)*(p:ℝ)^2)*(X:ℝ) := by ring
      _ ≤ (X:ℝ)^2 := by simpa [sq] using mul_le_mul_of_nonneg_right hfloor (Nat.cast_nonneg X)
      _ ≤ (N:ℝ)^(3/2+η/2 : ℝ) := hx2
      _ = (N:ℝ)^(1+η/2)*(N:ℝ)^(1/2:ℝ) := by rw [← Real.rpow_add hreal]; congr 1; ring
      _ ≤ (N:ℝ)^(1+η/2)*(2*(p:ℝ)^2) :=
        mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hreal.le _)
      _ = _ := by ring
  have hmain : 0 ≤ (total p X)^2 /(2*(p:ℝ)*((p:ℝ)-1)) := by positivity
  calc
    _ ≤ corr (unitWeight p) X (p^2) := sub_le_self _ hmain
    _ ≤ _ := corr_le_pairs N X p h2 hX
    _ ≤ (2*(N:ℝ)^(1+η/2))*((1/8:ℝ)*(N:ℝ)^(η/2)) :=
      mul_le_mul hprod hlog (sq_nonneg _) (by positivity)
    _ = _ := by
      have he : (N:ℝ)^(1+η/2)*(N:ℝ)^(η/2) = (N:ℝ)^(1+η) := by
        rw [← Real.rpow_add hreal]; congr 1; ring
      linarith only [he]

end PrimeSquareLongCutoff

theorem Conjectures.Cuts.Task9864b2c09cdda0c897bd5f68 : (have x1 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x1 : ℕ → ℝ) (x2 x3 : ℕ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) ((x2 - (1 : ℕ)) / x3), ∑ x5 ∈ Finset.range (x2 - x3 * x4), x1 x5 * x1 (x5 + x3 * x4); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => if x2 ∣ x3 then (0 : ℝ) else (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3; have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => ∑ x5 ∈ Finset.range x4 with ¬x3 ∣ x5, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x5; ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℕ), ∀ (x7 x8 x9 : ℕ), x6 ≤ x7 → (2 : ℕ) ≤ x7 → Nat.Prime x8 → x7 ≤ (4 : ℕ) * (x8 ^ (2 : ℕ)) ^ (2 : ℕ) → x9 ≤ x7 → (↑x9 : ℝ) ≤ (↑x7 : ℝ) ^ ((3 / 4 : ℝ) + x4 / (4 : ℝ)) → x1 (x2 x8) x9 (x8 ^ (2 : ℕ)) - x3 x8 x9 ^ (2 : ℕ) / ((2 : ℝ) * (↑x8 : ℝ) * ((↑x8 : ℝ) - (1 : ℝ))) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) + x4) / (4 : ℝ)) := by
  intro C U T
  exact PrimeSquareLongCutoff.long_band_bound
