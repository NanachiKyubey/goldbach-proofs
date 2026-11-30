import Mathlib

namespace WeycherDiagonalMoment
open Finset MeasureTheory
open scoped BigOperators Classical ComplexConjugate
noncomputable section

def mode (k : ℤ) (t : ℝ) : ℂ := Complex.exp (((k:ℂ)*(2*Real.pi*Complex.I))*(t:ℂ))

theorem mode_mul (k l : ℤ) (t : ℝ) : mode k t * mode l t = mode (k+l) t := by
  unfold mode
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mode_mean (k : ℤ) :
    (∫ t in (0:ℝ)..1, mode k t) = (if k=0 then 1 else 0) := by
  by_cases h : k=0
  · subst k
    simp [mode]
  · have hk : (k:ℂ) ≠ 0 := by exact_mod_cast h
    have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    unfold mode
    rw [integral_exp_mul_complex (mul_ne_zero hk (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero))]
    simp [h, Complex.exp_int_mul_two_pi_mul_I]

theorem mode_conj (k : ℤ) (t : ℝ) : conj (mode k t) = mode (-k) t := by
  unfold mode
  rw [←Complex.exp_conj]
  congr 1
  simp only [map_mul, map_intCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
  ring

def charSum {ι : Type*} (A : Finset ι) (F : ι → ℤ) (x : ℝ) := ∑ a ∈ A, mode (F a) x

theorem double_charSum {ι : Type*} (A : Finset ι) (F : ι → ℤ) (x : ℝ) :
    charSum A F x ^ 2 = charSum (A ×ˢ A) (fun i => F i.1 + F i.2) x := by
  unfold charSum
  rw [pow_two, sum_product]
  simp_rw [←mode_mul]
  exact sum_mul_sum ..

theorem collision_energy {ι : Type*} (A : Finset ι) (F : ι → ℤ) :
    (∫ t in (0:ℝ)..1, ‖charSum A F t‖^2) =
    (((A ×ˢ A).filter fun z => F z.1 = F z.2).card : ℝ) := by
  classical
  let U := A ×ˢ A
  have point (x : ℝ) : ((‖charSum A F x‖^2 : ℝ):ℂ) =
      ∑ z ∈ U, mode (F z.1 - F z.2) x := by
    rw [←Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
    dsimp [U,charSum]
    rw [map_sum, sum_mul_sum, sum_product]
    simp only [mode_conj,mode_mul,sub_eq_add_neg]
  apply Complex.ofReal_injective
  rw [←intervalIntegral.integral_ofReal]
  simp_rw [point]
  rw [intervalIntegral.integral_finsetSum (s:=U) (fun z _ =>
    (show Continuous (mode (F z.1 - F z.2)) by unfold mode; fun_prop).intervalIntegrable ..)]
  simp_rw [mode_mean, sub_eq_zero]
  simpa only [U, Complex.ofReal_natCast] using
    (show (∑ z ∈ U, if F z.1=F z.2 then (1:ℂ) else 0) =
        (((U.filter fun z => F z.1=F z.2).card:ℕ):ℂ) by
      rw [←sum_filter]; simp)

theorem eighth_as_collisions {ι : Type*} (A : Finset ι) (F : ι → ℤ) :
    let U := (A ×ˢ A) ×ˢ (A ×ˢ A)
    let G := fun v : (ι×ι)×(ι×ι) => F v.1.1 + F v.1.2 + (F v.2.1 + F v.2.2)
    (∫ t in (0:ℝ)..1, ‖charSum A F t‖^8) =
      (((U ×ˢ U).filter fun z => G z.1=G z.2).card : ℝ) := by
  dsimp only
  refine Eq.trans ?_ (collision_energy ((A ×ˢ A) ×ˢ (A ×ˢ A))
    (fun v => F v.1.1 + F v.1.2 + (F v.2.1 + F v.2.2)))
  apply intervalIntegral.integral_congr
  intro x _
  have m := double_charSum (A ×ˢ A) (fun i => F i.1+F i.2) x
  rw [←double_charSum A F x] at m
  dsimp only
  rw [←m, norm_pow, norm_pow]
  ring

end
end WeycherDiagonalMoment

namespace WeycherDiagonalMoment
open Finset MeasureTheory

/-- Every ordered quadruple supplies a collision with itself. -/
theorem diagonal_eighth (A : Finset ℕ) (F : ℕ → ℤ) :
    (A.card : ℝ) ^ (4 : ℕ) ≤ (∫ t in Set.Icc (0 : ℝ) 1, ‖charSum A F t‖ ^ (8 : ℕ)) := by
  classical
  let U := (A ×ˢ A) ×ˢ (A ×ˢ A)
  let G (v : (ℕ × ℕ) × (ℕ × ℕ)) := F v.1.1 + F v.1.2 + (F v.2.1 + F v.2.2)
  let collisions := (U ×ˢ U).filter (fun z => G z.1 = G z.2)
  have diagonal : U.card ≤ collisions.card := by
    apply Finset.card_le_card_of_injOn (fun u => (u, u))
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩
    · intro u _ v _ eq
      exact congrArg Prod.fst eq
  have count : U.card = A.card ^ 4 := by
    simp only [U, Finset.card_product]
    ring
  rw [integral_Icc_eq_integral_Ioc, ←intervalIntegral.integral_of_le zero_le_one,
    eighth_as_collisions]
  rw [count] at diagonal
  exact_mod_cast diagonal

end WeycherDiagonalMoment

namespace WeycherDiagonalMoment
open Finset MeasureTheory

theorem full_eighth_mono {B A : Finset ℕ} (h : B ⊆ A) (F : ℕ → ℤ) :
    (∫ t in Set.Icc (0 : ℝ) 1, ‖charSum B F t‖ ^ 8) ≤
      ∫ t in Set.Icc (0 : ℝ) 1, ‖charSum A F t‖ ^ 8 := by
  classical
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    eighth_as_collisions]
  have pairs := Finset.product_subset_product h h
  have quads := Finset.product_subset_product pairs pairs
  apply Nat.cast_le.mpr
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.product_subset_product quads quads))

end WeycherDiagonalMoment

open MeasureTheory

theorem Conjectures.Cuts.Taskc54ac21ff37eacae844d0dfc : (∀ (x1 : ℕ) (x2 x3 x4 : ℝ) (x5 x6 : Finset ℕ) (x7 : ℕ → ℤ),   have x8 : ℝ := ↑x1 ^ ((1 / 2 : ℝ) + x2 / (4 : ℝ));   have x9 : Finset ℕ → ℝ := fun (x9 : Finset ℕ) => ∫ (x10 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ), ‖∑ x11 ∈ x9, Complex.exp (↑(x7 x11) * ((2 : ℂ) * ↑Real.pi * Complex.I) * ↑x10)‖ ^ (8 : ℕ);   (2 : ℕ) ≤ x1 → (0 : ℝ) < x2 → (1 : ℝ) ≤ x3 → (1 : ℝ) ≤ x4 → ↑x6.card ≤ x3 * x8 → (x8 < ↑(x5 \ x6).card → ↑(x5 \ x6).card ^ (8 : ℕ) ≤ x4 * ↑x1 ^ ((2 : ℝ) + x2) * x9 (x5 \ x6)) → ↑x5.card ^ (8 : ℕ) ≤ Max.max (((2 : ℝ) * x3) ^ (4 : ℕ)) ((256 : ℝ) * x4) * ↑x1 ^ ((2 : ℝ) + x2) * x9 x5) := by
  intro M η C D A E F
  dsimp only
  intro _ _ hC hD hE good
  let T := (M : ℝ) ^ (1 / 2 + η / 4 : ℝ)
  let K (S : Finset ℕ) := ∫ t in Set.Icc (0 : ℝ) 1, ‖WeycherDiagonalMoment.charSum S F t‖ ^ (8 : ℕ)
  let B := A \ E
  let S := (M : ℝ) ^ (2 + η)
  change (E.card : ℝ) ≤ C*T at hE
  change T < (B.card : ℝ) → (B.card : ℝ)^8 ≤ D*S*K B at good
  change (A.card : ℝ)^8 ≤ max ((2*C)^4) (256*D) * S * K A
  have t0 : 0 ≤ T := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have s0 : 0 ≤ S := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have k0 : 0 ≤ K A := integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) _)
  have scale : T^4 = S := by
    dsimp only [T, S]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg M)]
    congr 1
    push_cast
    ring
  by_cases medium : (A.card : ℝ) ≤ (2*C)*T
  · have cap : (A.card : ℝ)^4 ≤ (2*C)^4*S := by
      calc
        _ ≤ ((2*C)*T)^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) medium _
        _ = _ := by rw [mul_pow, scale]
    have diagonal : (A.card : ℝ)^4 ≤ K A := WeycherDiagonalMoment.diagonal_eighth A F
    calc
      _ = (A.card : ℝ)^4 * (A.card : ℝ)^4 := by ring
      _ ≤ ((2*C)^4*S) * K A := mul_le_mul cap diagonal (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) s0) k0
  · have sumBound : (A.card : ℝ) ≤ (B.card : ℝ) + (E.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := A) (t := E))
    have gt := lt_of_not_ge medium
    have t_small := le_mul_of_one_le_left t0 hC
    have retainedLarge : T < (B.card : ℝ) := by linarith
    have doubling : (A.card : ℝ) ≤ 2*(B.card : ℝ) := by linarith
    have mono : K B ≤ K A := WeycherDiagonalMoment.full_eighth_mono
      (Finset.sdiff_subset : A \ E ⊆ A) F
    have d0 : 0 ≤ D := zero_le_one.trans hD
    calc
      _ ≤ (2*(B.card : ℝ))^8 := pow_le_pow_left₀ (Nat.cast_nonneg _) doubling _
      _ = 256 * (B.card : ℝ)^8 := by ring
      _ ≤ 256 * (D*S*K B) := mul_le_mul_of_nonneg_left (good retainedLarge) (by norm_num)
      _ ≤ 256 * (D*S*K A) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left mono (mul_nonneg d0 s0)) (by norm_num)
      _ = (256*D)*S*K A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) s0) k0
