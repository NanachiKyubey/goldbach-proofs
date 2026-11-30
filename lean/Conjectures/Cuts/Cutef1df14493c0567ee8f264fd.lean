import Mathlib

open scoped BigOperators

-- child 1 zh: 正首项的整数二次多项式在充分大的正整数处使两倍函数值大于二。
-- child 1 en: An integer quadratic with positive leading coefficient has twice its value above two at every sufficiently large index.
-- child 2 zh: 在正的二次目标值上，双素数对数权和按目标归一化后，其低于固定正基准的缺口平方和满足给定的例外指数。
-- child 2 en: Sum the squared positive deficiencies of the normalized log-weighted prime pair counts over positive quadratic targets.

theorem Conjectures.Cuts.Cutef1df14493c0567ee8f264fd
    (hGrowth : ∀ P : Polynomial ℤ, P.natDegree = 2 → 0 < P.leadingCoeff →
      ∃ B : ℕ, ∀ n : ℕ, B ≤ n → 2 < 2 * P.eval (↑n : ℤ))
    (hEnergy : (by
      classical
      let weights := fun z : ℤ => ∑ p ∈ (Finset.Icc 2 z.toNat).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (z.toNat - p)),
        Real.log (p : ℝ) * Real.log ((z.toNat - p : ℕ) : ℝ)
      exact ∀ P : Polynomial ℤ, P.natDegree = 2 → 0 < P.leadingCoeff →
        ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ N : ℕ, 2 ≤ N →
        let target := fun n : ℕ => 2 * P.eval (↑n : ℤ)
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => 2 < target n),
          (max 0 (2*c - weights (target n) / (target n : ℝ)))^2) ≤ C*(N : ℝ)^((3 : ℝ)/7+ε))) :
    (by
  classical
  let reps := fun z : ℤ => ((Finset.Icc 2 z.toNat).filter (fun p => Nat.Prime p ∧ Nat.Prime (z.toNat-p))).card
  exact ∀ P : Polynomial ℤ, P.natDegree = 2 → 0 < P.leadingCoeff → ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    (((Finset.Icc 1 N).filter (fun n => let z := 2 * P.eval (n : ℤ); z ≤ 2 ∨ (reps z : ℝ) < c * (z : ℝ) / (Real.log (z : ℝ))^2)).card : ℝ) ≤ C*(N : ℝ)^((3 : ℝ)/7+ε)) := by
  classical
  dsimp only
  intro P hP hLead
  obtain ⟨B, hB⟩ := hGrowth P hP hLead
  obtain ⟨c, hc, hE⟩ := hEnergy P hP hLead
  refine ⟨c, hc, ?_⟩
  intro ε hε
  obtain ⟨C, hC, hBound⟩ := hE ε hε
  have hc2 : 0 < c^2 := pow_pos hc 2
  refine ⟨(B : ℝ) + C/c^2, by positivity, ?_⟩
  intro N hN
  let target := fun n : ℕ => 2 * P.eval (↑n : ℤ)
  let pairs := fun z : ℤ => (Finset.Icc 2 z.toNat).filter
    (fun p => Nat.Prime p ∧ Nat.Prime (z.toNat - p))
  let weights := fun z : ℤ => ∑ p ∈ pairs z,
    Real.log (p : ℝ) * Real.log ((z.toNat - p : ℕ) : ℝ)
  let less := fun n : ℕ => ((pairs (target n)).card : ℝ) <
    c*(target n : ℝ)/(Real.log (target n : ℝ))^2
  let U := Finset.Icc 1 N
  let V := U.filter (fun n => 2 < target n)
  let small := U.filter (fun n => target n ≤ 2)
  let few := V.filter less
  let bad := U.filter (fun n => target n ≤ 2 ∨ less n)
  let score := fun n : ℕ => (max 0 (2*c - weights (target n)/(target n : ℝ)))^2
  let scale := (N : ℝ)^((3 : ℝ)/7+ε)
  let badInt := fun n : ℤ =>
    let z := 2 * P.eval n
    z ≤ 2 ∨ ((pairs z).card : ℝ) < c*(z : ℝ)/(Real.log (z : ℝ))^2
  change ((((U >>= (pure ∘ Int.ofNat)).filter badInt).card : ℝ)) ≤ ((B : ℝ) + C/c^2)*scale
  have cast_image : (U >>= (pure ∘ Int.ofNat)) = U.image Int.ofNat := by
    ext i
    simp [Finset.bind_def, Finset.sup_eq_biUnion, Finset.pure_def, Function.comp_def, eq_comm]
  have cast_injective : Function.Injective Int.ofNat := fun _ _ h => Int.ofNat.inj h
  rw [cast_image, Finset.filter_image, Finset.card_image_of_injective _ cast_injective]
  change (bad.card : ℝ) ≤ ((B : ℝ) + C/c^2)*scale

  have weight_le (z : ℤ) (hz : 2 < z) :
      weights z ≤ ((pairs z).card : ℝ) * (Real.log (z : ℝ))^2 := by
    have hcast : (z.toNat : ℝ) = (z : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ z by omega)
    calc
      _ ≤ ∑ _p ∈ pairs z, (Real.log (z : ℝ))^2 := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpIcc, hpPrime, hqPrime⟩ := Finset.mem_filter.mp hp
        have hpNat : p ≤ z.toNat := (Finset.mem_Icc.mp hpIcc).2
        have hqNat : z.toNat - p ≤ z.toNat := Nat.sub_le _ _
        have hpLe : (p : ℝ) ≤ z := by rw [← hcast]; exact_mod_cast hpNat
        have hqLe : ((z.toNat-p : ℕ) : ℝ) ≤ z := by rw [← hcast]; exact_mod_cast hqNat
        have hpPos : 0 < (p : ℝ) := by exact_mod_cast hpPrime.pos
        have hqPos : 0 < ((z.toNat-p : ℕ) : ℝ) := by exact_mod_cast hqPrime.pos
        have hqLog : 0 ≤ Real.log ((z.toNat-p : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ z.toNat-p by have := hqPrime.two_le; omega))
        have hzLog : 0 ≤ Real.log (z : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
        rw [pow_two]
        exact mul_le_mul (Real.log_le_log hpPos hpLe) (Real.log_le_log hqPos hqLe) hqLog hzLog
      _ = _ := by simp

  have few_energy (n : ℕ) (hn : n ∈ few) : c^2 ≤ score n := by
    obtain ⟨hnV, hLess⟩ := Finset.mem_filter.mp hn
    have hz : 2 < target n := (Finset.mem_filter.mp hnV).2
    have hzPos : 0 < (target n : ℝ) := by exact_mod_cast (show 0 < target n by omega)
    have hlog : 0 < Real.log (target n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < target n by omega))
    have hLog2 : 0 < (Real.log (target n : ℝ))^2 := pow_pos hlog 2
    have hLt : weights (target n) < c * (target n : ℝ) :=
      (weight_le (target n) hz).trans_lt ((lt_div_iff₀ hLog2).mp hLess)
    have hNorm : weights (target n)/(target n : ℝ) < c :=
      (div_lt_iff₀ hzPos).mpr hLt
    have hFloor : c ≤ max 0 (2*c - weights (target n)/(target n : ℝ)) :=
      (show c ≤ 2*c - weights (target n)/(target n : ℝ) by linarith only [hNorm]).trans
        (le_max_right _ _)
    dsimp only [score]
    exact (sq_le_sq₀ hc.le (le_max_left _ _)).mpr hFloor

  have small_le : small.card ≤ B := by
    suffices small ⊆ Finset.range B from
      (Finset.card_le_card this).trans_eq (Finset.card_range B)
    intro n hn
    have hLow : target n ≤ 2 := (Finset.mem_filter.mp hn).2
    apply Finset.mem_range.mpr
    by_contra! hBn
    exact (hB n hBn).not_ge hLow

  have few_scaled : (few.card : ℝ)*c^2 ≤ C*scale := by
    calc
      _ = ∑ _n ∈ few, c^2 := by simp
      _ ≤ ∑ n ∈ few, score n := Finset.sum_le_sum few_energy
      _ ≤ ∑ n ∈ V, score n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun n _ _ => sq_nonneg _)
      _ ≤ C*scale := hBound N hN
  have few_le : (few.card : ℝ) ≤ (C/c^2)*scale := by
    refine ((le_div_iff₀ hc2).mpr few_scaled).trans_eq ?_
    ring

  have covers : bad ⊆ small ∪ few := by
    intro n hn
    obtain ⟨hnU, hnLow | hnFew⟩ := Finset.mem_filter.mp hn
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hnU, hnLow⟩))
    · by_cases hLow : target n ≤ 2
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hnU, hLow⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hnU, lt_of_not_ge hLow⟩, hnFew⟩))
  have cardinal : (bad.card : ℝ) ≤ (small.card : ℝ) + (few.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card covers).trans (Finset.card_union_le _ _)
  have scale_ge : 1 ≤ scale :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by positivity)
  calc
    _ ≤ (B : ℝ) + (C/c^2)*scale :=
      cardinal.trans (add_le_add (by exact_mod_cast small_le) few_le)
    _ ≤ (B : ℝ)*scale + (C/c^2)*scale := by
      have hBscale := le_mul_of_one_le_right (show (0 : ℝ) ≤ B by positivity) scale_ge
      linarith only [hBscale]
    _ = _ := by ring
