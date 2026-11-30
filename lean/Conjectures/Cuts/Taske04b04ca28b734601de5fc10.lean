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

open MeasureTheory

theorem Conjectures.Cuts.Taske04b04ca28b734601de5fc10 : (∀ (x1 : ℕ) (x2 : ℝ) (x3 : Finset ℕ) (x4 : ℕ → ℤ), (2 : ℕ) ≤ x1 → (0 : ℝ) < x2 → (↑x3.card : ℝ) ≤ (↑x1 : ℝ) ^ ((1 / 2 : ℝ) + x2 / (4 : ℝ)) → (↑x3.card : ℝ) ^ (8 : ℕ) ≤ (↑x1 : ℝ) ^ ((2 : ℝ) + x2) * ∫ (x8 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ), ‖∑ x9 ∈ x3, Complex.exp ((↑(x4 x9) : ℂ) * ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I) * (↑x8 : ℂ))‖ ^ (8 : ℕ)) := by
  intro M η A F _ _ small
  have cap : (A.card : ℝ) ^ (4 : ℕ) ≤ (M : ℝ) ^ (2 + η) := by
    calc
      _ ≤ ((M : ℝ) ^ (1 / 2 + η / 4 : ℝ)) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) small 4
      _ = _ := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg M)]
        congr 1
        push_cast
        ring
  change (A.card : ℝ) ^ (8 : ℕ) ≤ (M : ℝ) ^ (2 + η) *
    (∫ t in Set.Icc (0 : ℝ) 1, ‖WeycherDiagonalMoment.charSum A F t‖ ^ (8 : ℕ))
  calc
    _ = (A.card : ℝ) ^ (4 : ℕ) * (A.card : ℝ) ^ (4 : ℕ) := by ring
    _ ≤ _ := mul_le_mul cap (WeycherDiagonalMoment.diagonal_eighth A F)
      (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg M) _)
