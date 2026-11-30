import Mathlib

/-!
# Premise 1/2 of the exceptions cut

The left-hand side is a sum over `(Finset.Ioc (x5 ^ 2) (x5 ^ 2 + 1)).filter Even`, a set with at
most one element, and each summand is a product of factors `1 - (1 - exp (-1)) * c` with
`0 ≤ c ≤ 1` (the projection onto `Icc 0 1`).  Every such factor lies in `[exp (-1), 1]`, so each
product is at most `1` and the whole left-hand side is at most `1`, uniformly in `x5` and `x2`.
Meanwhile `(2 * x5 + 1) / log (x5 ^ 2) ^ 3` tends to `+∞`, because `log x ^ 3 = o(x)`.
So `x1 = 1` and `x4 = 1` work.
-/

namespace Conjectures.Cuts

private lemma eventually_log_cube_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ (3 : ℕ) ≤ c * x := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).eventually
    (Iio_mem_nhds hc)
  filter_upwards [h, Filter.eventually_gt_atTop (0 : ℝ)] with x hx hxpos
  have h1 : Real.log x ^ (3 : ℕ) / x < c := by simpa using hx
  rw [div_lt_iff₀ hxpos] at h1
  linarith

private lemma factor_bounds (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ (1 : ℝ) - (1 - Real.exp (-1 : ℝ)) * c ∧ (1 : ℝ) - (1 - Real.exp (-1 : ℝ)) * c ≤ 1 := by
  have he : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hepos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
  have hnn : 0 ≤ 1 - Real.exp (-1 : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hc1 hnn
  rw [mul_one] at hmul
  have hmul2 := mul_le_mul_of_nonneg_right hc0 hnn
  constructor <;> linarith

private lemma prod_le_one_of_bounds {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := h a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hih := ih hs
    have hnn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => (hs i hi).1)
    calc f a * ∏ i ∈ s, f i ≤ 1 * ∏ i ∈ s, f i :=
          mul_le_mul_of_nonneg_right ha'.2 hnn
      _ = ∏ i ∈ s, f i := one_mul _
      _ ≤ 1 := hih

theorem Task536589501644d555d53c92be :
    ∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       x1 ≤ x2 →         ∃ (x4 : ℝ),           (0 : ℝ) < x4 ∧             ∀ᶠ (x5 : ℕ) in Filter.atTop,               have x6 : ℕ → (↑(Set.Icc (0 : ℝ) (1 : ℝ)) : Type) := fun (x6 : ℕ) => Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one (x2 * Real.log (↑x6 : ℝ) * Real.log (Real.log (↑x6 : ℝ)) / (↑x6 : ℝ));               have x7 : Finset ℕ := Finset.filter Even (Finset.Ioc (x5 ^ (2 : ℕ)) ((x5 + (1 : ℕ)) ^ (2 : ℕ)));               have x8 : ℕ → Finset ℕ := fun (x8 : ℕ) => {x9 ∈ Finset.Icc x5 (x5 ^ (2 : ℕ) / (2 : ℕ)) | Nat.Prime x9 ∧ Nat.Prime (x8 - x9)};               ∑ x9 ∈ Finset.Ioc (x5 ^ (2 : ℕ)) (x5 ^ (2 : ℕ) + (1 : ℕ)) with Even x9, ∏ x10 ∈ x8 x9, ((1 : ℝ) - ((1 : ℝ) - Real.exp (-1 : ℝ)) * (↑(x6 x10) : ℝ)) ≤ x4 * (((2 : ℝ) * (↑x5 : ℝ) + (1 : ℝ)) / Real.log (↑(x5 ^ (2 : ℕ)) : ℝ) ^ (3 : ℕ)) := by
  refine ⟨1, one_pos, fun x2 _ => ⟨1, one_pos, ?_⟩⟩
  have hlog := eventually_log_cube_le (1 / 8 : ℝ) (by norm_num)
  have hnat : ∀ᶠ x5 : ℕ in Filter.atTop, Real.log (x5 : ℝ) ^ (3 : ℕ) ≤ (1 / 8 : ℝ) * (x5 : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually hlog
  filter_upwards [hnat, Filter.eventually_ge_atTop 2] with x5 h5 h52
  dsimp only
  have hcard : ((Finset.Ioc (x5 ^ (2 : ℕ)) (x5 ^ (2 : ℕ) + (1 : ℕ))).filter Even).card ≤ 1 := by
    have hsub : (Finset.Ioc (x5 ^ (2 : ℕ)) (x5 ^ (2 : ℕ) + (1 : ℕ))).filter Even ⊆
        Finset.Ioc (x5 ^ (2 : ℕ)) (x5 ^ (2 : ℕ) + (1 : ℕ)) :=
      Finset.filter_subset (p := fun n : ℕ => Even n) _
    have h := Finset.card_le_card hsub
    have h2 : (Finset.Ioc (x5 ^ (2 : ℕ)) (x5 ^ (2 : ℕ) + (1 : ℕ))).card = 1 := by
      rw [Nat.card_Ioc]; omega
    omega
  have hprod : ∀ x9 ∈ (Finset.Ioc (x5 ^ (2 : ℕ)) (x5 ^ (2 : ℕ) + (1 : ℕ))).filter Even,
      (∏ x10 ∈ {x9' ∈ Finset.Icc x5 (x5 ^ (2 : ℕ) / (2 : ℕ)) | Nat.Prime x9' ∧ Nat.Prime (x9 - x9')},
        ((1 : ℝ) - ((1 : ℝ) - Real.exp (-1 : ℝ)) *
          (↑(Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one
            (x2 * Real.log (↑x10 : ℝ) * Real.log (Real.log (↑x10 : ℝ)) / (↑x10 : ℝ))) : ℝ))) ≤ 1 := by
    intro x9 _
    refine prod_le_one_of_bounds _ _ (fun x10 _ => ?_)
    exact factor_bounds _ (Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one _).2.1
      (Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one _).2.2
  have hlhs : (∑ x9 ∈ (Finset.Ioc (x5 ^ (2 : ℕ)) (x5 ^ (2 : ℕ) + (1 : ℕ))).filter Even,
      ∏ x10 ∈ {x9' ∈ Finset.Icc x5 (x5 ^ (2 : ℕ) / (2 : ℕ)) | Nat.Prime x9' ∧ Nat.Prime (x9 - x9')},
        ((1 : ℝ) - ((1 : ℝ) - Real.exp (-1 : ℝ)) *
          (↑(Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one
            (x2 * Real.log (↑x10 : ℝ) * Real.log (Real.log (↑x10 : ℝ)) / (↑x10 : ℝ))) : ℝ))) ≤ 1 := by
    calc _ ≤ ∑ _ ∈ (Finset.Ioc (x5 ^ (2 : ℕ)) (x5 ^ (2 : ℕ) + (1 : ℕ))).filter Even, (1 : ℝ) :=
        Finset.sum_le_sum hprod
      _ = (((Finset.Ioc (x5 ^ (2 : ℕ)) (x5 ^ (2 : ℕ) + (1 : ℕ))).filter Even).card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
  have hx5r : (2 : ℝ) ≤ (x5 : ℝ) := by exact_mod_cast h52
  have hcast : ((x5 ^ (2 : ℕ) : ℕ) : ℝ) = (x5 : ℝ) ^ (2 : ℕ) := by push_cast; ring
  have hL : Real.log ((x5 ^ (2 : ℕ) : ℕ) : ℝ) ^ (3 : ℕ) ≤ 2 * (x5 : ℝ) + 1 := by
    rw [hcast, Real.log_pow]
    have h8 : (((2 : ℕ) : ℝ) * Real.log (x5 : ℝ)) ^ (3 : ℕ) = 8 * Real.log (x5 : ℝ) ^ (3 : ℕ) := by ring
    rw [h8]
    have hmul := mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 8)
    linarith
  have hrhs : (1 : ℝ) ≤ ((2 : ℝ) * (x5 : ℝ) + 1) / Real.log ((x5 ^ (2 : ℕ) : ℕ) : ℝ) ^ (3 : ℕ) := by
    have hpos : 0 < Real.log ((x5 ^ (2 : ℕ) : ℕ) : ℝ) ^ (3 : ℕ) := by
      rw [hcast, Real.log_pow]
      have : 0 < Real.log (x5 : ℝ) := Real.log_pos (by linarith)
      positivity
    rw [one_le_div hpos]
    exact hL
  calc _ ≤ 1 := hlhs
    _ ≤ 1 * (((2 : ℝ) * (x5 : ℝ) + 1) / Real.log ((x5 ^ (2 : ℕ) : ℕ) : ℝ) ^ (3 : ℕ)) := by
        rw [one_mul]; exact hrhs

end Conjectures.Cuts
