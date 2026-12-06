import MellinZeroWindowCoefficients

namespace GoldbachBridge.GRHTransfer

open Finset GlobalTheory.Mem.An GlobalTheory.ExplicitFormulaRight
open scoped Classical

theorem mellin_ordinate_abs_le {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ mellinZeros T) : |ρ.im| ≤ T := by
  obtain ⟨_,_,h,_⟩ := (zfin (1 : DirichletCharacter ℂ 1) 0 T).mem_toFinset.mp hρ
  simpa using h

/-- Uniform integer-bin counts with the actual analytic zero multiplicities. -/
theorem mellin_zero_floor_bins :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∃ B : ℕ, (B:ℝ) ≤ C*(1+Real.log (T+3)) ∧
      ∀ k : ℤ, ∑ ρ ∈ (mellinZeros T).filter (fun ρ => ⌊ρ.im⌋ = k), mellinMultiplicity ρ ≤ B := by
  obtain ⟨A,hA⟩ := zeroCount_holds
  let C := |A|+1
  have hC : 1 ≤ C := by dsimp [C]; linarith [abs_nonneg A]
  have hAC : A ≤ C := (le_abs_self A).trans (by dsimp [C]; linarith)
  refine ⟨C+1,by linarith,?_⟩
  intro T hT
  have hl : 0 ≤ Real.log (T+3) := Real.log_nonneg (by linarith)
  let B := ⌈C*Real.log (T+3)⌉₊
  have hB : (B:ℝ) ≤ C*Real.log (T+3)+1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨B,by nlinarith only [hB,hC,hl],?_⟩
  intro k
  let S := (mellinZeros T).filter (fun ρ => ⌊ρ.im⌋ = k)
  change ∑ ρ ∈ S, mellinMultiplicity ρ ≤ B
  by_cases hne : S.Nonempty
  · obtain ⟨z,hz⟩ := hne
    obtain ⟨hzT,hzfloor⟩ := mem_filter.mp hz
    have hg := abs_le.mp (mellin_ordinate_abs_le hzT)
    have hkl : (k:ℝ) ≤ z.im := hzfloor ▸ Int.floor_le _
    have hku : z.im < (k:ℝ)+1 := hzfloor ▸ Int.lt_floor_add_one _
    have hk : |(k:ℝ)| ≤ T+1 := abs_le.mpr ⟨by linarith,by linarith⟩
    let χ := (1 : DirichletCharacter ℂ 1)
    have sub : S ⊆ (zfin χ (k:ℝ) 1).toFinset := by
      intro ρ hρ
      obtain ⟨ht,hfloor⟩ := mem_filter.mp hρ
      obtain ⟨ha,hb,_,hc⟩ := (zfin χ 0 T).mem_toFinset.mp ht
      have h₁ : (k:ℝ) ≤ ρ.im := hfloor ▸ Int.floor_le _
      have h₂ : ρ.im < (k:ℝ)+1 := hfloor ▸ Int.lt_floor_add_one _
      exact (zfin χ (k:ℝ) 1).mem_toFinset.mpr ⟨ha,hb,abs_le.mpr ⟨by linarith,by linarith⟩,hc⟩
    have hu := hA 1 χ DirichletCharacter.isPrimitive_one_level_one (k:ℝ)
    rw [zsumR_eq] at hu
    simp only [mul_one,Nat.cast_one,one_mul] at hu
    have hlog : 0 ≤ Real.log (|(k:ℝ)|+2) := Real.log_nonneg (by linarith [abs_nonneg (k:ℝ)])
    have hbnd : ∑ ρ ∈ S, (mellinMultiplicity ρ:ℝ) ≤ C*Real.log (T+3) := calc
      _ ≤ ∑ ρ ∈ (zfin χ (k:ℝ) 1).toFinset, (zmult χ ρ:ℝ) :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ _ := hu.trans ((mul_le_mul_of_nonneg_right hAC hlog).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) (by linarith only [hC])))
    exact_mod_cast hbnd.trans (Nat.le_ceil _)
  · simp [not_nonempty_iff_eq_empty.mp hne]

/-- The total zero multiplicity is bounded by the unit-bin cap times the number
of integer bins that meet the truncated interval. -/
theorem mellin_total_multiplicity {T : ℝ} (hT : 2 ≤ T) {B : ℕ}
    (hbin : ∀ k : ℤ, ∑ ρ ∈ (mellinZeros T).filter (fun ρ => ⌊ρ.im⌋ = k), mellinMultiplicity ρ ≤ B) :
    (∑ ρ ∈ mellinZeros T, (mellinMultiplicity ρ:ℝ)) ≤ (2*T+5)*B := by
  let M := ⌈T⌉₊
  let D := Icc (-(M:ℤ)-1) (M:ℤ)
  have hTc : T ≤ (M:ℝ) := Nat.le_ceil _
  have maps : ∀ ρ ∈ mellinZeros T, ⌊ρ.im⌋ ∈ D := by
    intro ρ hρ
    obtain ⟨hlo,hhi⟩ := abs_le.mp (mellin_ordinate_abs_le hρ)
    have h₁ := Int.floor_le ρ.im
    have h₂ := Int.lt_floor_add_one ρ.im
    apply mem_Icc.mpr
    constructor
    · exact_mod_cast (show -(M:ℝ)-1 ≤ (⌊ρ.im⌋:ℝ) by linarith)
    · exact_mod_cast (show (⌊ρ.im⌋:ℝ) ≤ (M:ℝ) by linarith)
  have cardD : D.card = 2*M+2 := by simp only [D,Int.card_Icc]; omega
  have hm : ∑ ρ ∈ mellinZeros T, mellinMultiplicity ρ ≤ (2*M+2)*B := calc
    _ = ∑ k ∈ D, ∑ ρ ∈ (mellinZeros T).filter (fun ρ => ⌊ρ.im⌋ = k), mellinMultiplicity ρ :=
      (sum_fiberwise_of_maps_to maps _).symm
    _ ≤ ∑ _k ∈ D, B := sum_le_sum (fun k _ => hbin k)
    _ = _ := by simp [cardD]
  have hc : (M:ℝ) ≤ T+1 := (Nat.ceil_lt_add_one (by linarith only [hT])).le
  have hm' : (∑ ρ ∈ mellinZeros T, (mellinMultiplicity ρ:ℝ)) ≤ (2*(M:ℝ)+2)*(B:ℝ) := by exact_mod_cast hm
  exact hm'.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

end GoldbachBridge.GRHTransfer
