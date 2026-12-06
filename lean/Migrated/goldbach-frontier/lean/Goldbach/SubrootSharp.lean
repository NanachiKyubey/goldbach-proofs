import Goldbach.Subroot
import Goldbach.SubrootSharpAux1
import Goldbach.ACInputAux1
import Goldbach.BSG
import Goldbach.Bogolyubov

/-!
# The sub-square-root bound for every `η < 1/6`

Balog–Szemerédi–Gowers passes from large energy to a subset `B` with difference
ratio `D = K^c`. The homogeneous progression in `2B - 2B` has length `H` and
bounds `log |B|` by a constant times `(1 + log D)^5 (1 + log H)`.
Plünnecke–Ruzsa and the progression count give `log H = O((log X)^η)` if the
original set is larger than `√X exp(-(log X)^η)`. The resulting upper bound
`log |B| = O((log X)^(6η))` contradicts the size bound on `B` for large `X`.
-/

namespace Goldbach.SubrootSharp

open Finset
open scoped Classical Pointwise

/-- Divide the energy estimate by `|A|` and transfer it to the integer copy of `A`. -/
private theorem energy_parameter {A : Finset ℕ} {R : ℝ}
    (hA : 0 < (A.card : ℝ)) (hR : 0 ≤ R)
    (hE : (A.card : ℝ) ^ 4 ≤ R * (Finset.addEnergy A A : ℝ)) :
    ((A.image (Nat.cast : ℕ → ℤ)).card : ℝ) ^ 3 ≤
      max 2 (R / (A.card : ℝ)) * (Finset.addEnergy (A.image (Nat.cast : ℕ → ℤ))
        (A.image (Nat.cast : ℕ → ℤ)) : ℝ) := by
  let AI := A.image (Nat.cast : ℕ → ℤ)
  have hcard : AI.card = A.card := Finset.card_image_of_injective _ Nat.cast_injective
  have hcast : (Finset.addEnergy A A : ℝ) ≤ (Finset.addEnergy AI AI : ℝ) :=
    Nat.cast_le.mpr (Subroot.addEnergy_le_cast A)
  change (AI.card : ℝ) ^ 3 ≤ max 2 (R / (A.card : ℝ)) * (Finset.addEnergy AI AI : ℝ)
  rw [hcard]
  calc
    _ ≤ (R / (A.card : ℝ)) * (Finset.addEnergy AI AI : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hA, ← pow_succ]
      exact hE.trans (mul_le_mul_of_nonneg_left hcast hR)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)

/-- Translate the progression from the fifth-power bound so it meets `A` in at least
`H / D^5` points. The covering argument uses `B ⊆ A` and `|3B - 2B| ≤ D^5 |B|`. -/
private theorem exists_dense_progression {A B : Finset ℤ} {D : ℝ} (hBA : B ⊆ A)
    (hB : B.Nonempty) (hD : 1 ≤ D) (hBB : ((B - B).card : ℝ) ≤ D * (B.card : ℝ)) :
    ∃ (a d : ℤ) (H : ℕ), d ≠ 0 ∧ 1 ≤ H ∧
      Real.log (B.card : ℝ) ≤ (2 : ℝ) ^ 73 * (1 + Real.log D) ^ 5 * (1 + Real.log (H : ℝ)) ∧
      (H : ℝ) ≤ D ^ 5 * (((range H).filter (fun j : ℕ => a + d * (j : ℤ) ∈ A)).card : ℝ) := by
  obtain ⟨e, L, he, hmem, hlog⟩ := longProgression_fifthPower B D hB hD hBB
  obtain ⟨a₀, d, hd, hside⟩ := ACInput.exists_translate_of_homogeneous he hmem
  have hD0 := zero_le_one.trans hD
  obtain ⟨a, hcover⟩ := ACInput.exists_dense_translate hB hD0 hBB a₀ d (2 * L + 1) hside
  refine ⟨a, d, 2 * L + 1, hd, by omega, ?_, hcover.trans ?_⟩
  · push_cast
    exact hlog
  · refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card ?_)) (pow_nonneg hD0 5)
    intro j hj
    obtain ⟨hr, hjB⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hr, hBA hjB⟩

/-- A family in `[X, 2X]` with the given energy and progression bounds has at most
`C √X exp(-(log X)^η)` elements for every `0 < η < 1/6`. -/
theorem subroot_abstract (E : ℕ → Finset ℕ) (hsub : ∀ X, E X ⊆ Icc X (2 * X))
    (hE : ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((E X).card : ℝ) ^ 4 ≤
        C * Real.sqrt X * (Real.log (2 * X)) ^ B * (Finset.addEnergy (E X) (E X) : ℝ))
    (hP : ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
      (((range H).filter (fun j => n₀ + d * j ∈ E X)).card : ℝ) ≤
        C * (H : ℝ) ^ (2 / 3 : ℝ) * (Real.log (2 * X)) ^ B) :
    ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((E X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) := by
  intro η hη hηsixth
  obtain ⟨CE, BE, hCE, hE⟩ := hE
  obtain ⟨CP, BP, hCP, hP⟩ := hP
  obtain ⟨c, hc, hBSG⟩ := bsgStatement
  obtain ⟨t₀, ht₀, hthreshold⟩ := exists_threshold c CE CP BE BP hc hη hηsixth
  let C : ℝ := 2 * Real.exp (t₀ + t₀ ^ η)
  have ht₀0 : 0 ≤ t₀ := zero_le_one.trans ht₀
  have hC1 : 1 ≤ C := by
    have hexp := Real.one_le_exp_iff.mpr (add_nonneg ht₀0 (Real.rpow_nonneg ht₀0 η))
    dsimp [C]
    linarith only [hexp]
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  refine ⟨C, zero_lt_one.trans_le hC1, ?_⟩
  intro X hX
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hX0 : (0 : ℝ) < X := zero_lt_one.trans_le hX1
  let t := Real.log (X : ℝ)
  change ((E X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(t ^ η))
  by_cases hlarge : t₀ ≤ t
  · have hmain : ((E X).card : ℝ) ≤ Real.sqrt X * Real.exp (-(t ^ η)) := by
      by_contra! hM
      have ht1 := ht₀.trans hlarge
      obtain ⟨hElog, hPlog, hdom⟩ := hthreshold t hlarge
      let L := Real.log (2 * (X : ℝ))
      have hL : L = t + Real.log 2 := by
        dsimp [L, t]
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX0.ne', add_comm]
      have hL0 : 0 < L := by
        rw [hL]
        linarith only [ht1, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      let M : ℝ := (E X).card
      change Real.sqrt X * Real.exp (-(t ^ η)) < M at hM
      have hS := Real.sqrt_pos.mpr hX0
      have hM0 := (mul_pos hS (Real.exp_pos _)).trans hM
      have hEne : (E X).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hM0)
      let A := (E X).image (Nat.cast : ℕ → ℤ)
      have hcard : (A.card : ℝ) = M := by
        dsimp [A, M]
        rw [Finset.card_image_of_injective _ Nat.cast_injective]
      let K : ℝ := max 2 (CE * Real.sqrt X * L ^ BE / M)
      have hK : 2 ≤ K := le_max_left _ _
      have hKlog : Real.log K ≤ 2 * t ^ η :=
        Subroot.log_K_le (BE := BE) hCE hS hL0 (Real.one_le_rpow ht1 hη.le)
          (by rw [hL]; exact hElog) hM
      have hKenergy : (A.card : ℝ) ^ 3 ≤ K * (Finset.addEnergy A A : ℝ) :=
        energy_parameter (A := E X) (R := CE * Real.sqrt X * L ^ BE) hM0 (by positivity) (hE X hX)
      obtain ⟨B, hBA, hB, hBsize, hBB⟩ := hBSG A K (hEne.image _) hK hKenergy
      have hD1 : 1 ≤ K ^ c := Real.one_le_rpow (by linarith only [hK]) (zero_le_one.trans hc)
      obtain ⟨a, d, H, hd, hH, hlogB, hcover⟩ := exists_dense_progression hBA hB hD1 hBB
      obtain ⟨n₀, d', hd', hcount⟩ := Subroot.prog_count (E X) a d H hd
      have hHP : (H : ℝ) ≤ (K ^ c) ^ 5 * (CP * (H : ℝ) ^ (2 / 3 : ℝ) * L ^ BP) :=
        hcover.trans (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hcount).trans (hP X n₀ d' H hX hd'))
          (pow_nonneg (zero_le_one.trans hD1) 5))
      have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
      rw [hcard] at hBsize
      exact core_false hc hη ht1 hCP hL0 hK hH1 (Nat.cast_pos.mpr hB.card_pos) hS
        (Real.log_sqrt hX0.le) hM hKlog (by rw [hL]; exact hPlog) hdom hBsize hHP hlogB
    refine hmain.trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC1 (Real.sqrt_nonneg (X : ℝ))) (Real.exp_pos (-(t ^ η))).le
  · have htle : t ≤ t₀ := (lt_of_not_ge hlarge).le
    have hcardN : (E X).card ≤ X + 1 := by
      have h := Finset.card_le_card (hsub X)
      rw [Nat.card_Icc] at h
      omega
    have hcard : ((E X).card : ℝ) ≤ (X : ℝ) + 1 := by exact_mod_cast hcardN
    have hXexp : (X : ℝ) ≤ Real.exp t₀ := by
      calc (X : ℝ) = Real.exp t := (Real.exp_log hX0).symm
        _ ≤ _ := Real.exp_le_exp.mpr htle
    have hexp : Real.exp (-(t₀ ^ η)) ≤ Real.exp (-(t ^ η)) :=
      Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow (Real.log_nonneg hX1) htle hη.le))
    calc
      _ ≤ (X : ℝ) + 1 := hcard
      _ ≤ 2 * Real.exp t₀ := by linarith only [hXexp, hX1]
      _ = (C * 1) * Real.exp (-(t₀ ^ η)) := by
        dsimp [C]
        rw [mul_one, mul_assoc, ← Real.exp_add, add_neg_cancel_right]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hX1) hC0)
        hexp (Real.exp_pos _).le (mul_nonneg hC0 (Real.sqrt_nonneg _))

end Goldbach.SubrootSharp
