import Mathlib

/-! On the equal-moment locus, the two monic root polynomials differ by a constant.
Synthetic division makes the fourth quotient positive as soon as a selected right
coordinate exceeds a coefficient bound. Summing the interpolation identity then
forces a common coordinate. -/

namespace QuadSyntheticCore
open Polynomial Finset
noncomputable section

def synthetic (P : Polynomial ℤ) (r : ℤ) := P /ₘ (X - C r)

private theorem synthetic_eval (P : Polynomial ℤ) (r x : ℤ) :
    P.eval x = P.eval r + (x-r) * (synthetic P r).eval x := by
  have h := congrArg (fun p : Polynomial ℤ => p.eval x)
    (X_sub_C_mul_divByMonic_eq_sub_modByMonic P r)
  simp only [modByMonic_X_sub_C_eq_C_eval, eval_mul, eval_sub, eval_X, eval_C] at h
  unfold synthetic
  linarith

private theorem synthetic_coeff_rec (P : Polynomial ℤ) (r : ℤ) (i : ℕ) :
    (synthetic P r).coeff i = P.coeff (i+1) + r*(synthetic P r).coeff (i+1) :=
  coeff_divByMonic_X_sub_C_rec ..

def cutoff (P : Polynomial ℤ) : ℕ := 1 + ∑ i ∈ P.support, (P.coeff i).natAbs

private theorem coeff_above_neg (P : Polynomial ℤ) (i : ℕ) (r : ℤ) (hr : (cutoff P : ℤ) ≤ r) :
    -P.coeff i < r := by
  have hb : (P.coeff i).natAbs ≤ ∑ j ∈ P.support, (P.coeff j).natAbs := by
    by_cases hi : i ∈ P.support
    · exact Finset.single_le_sum (f := fun j => (P.coeff j).natAbs) (by intros; omega) hi
    · simp only [mem_support_iff, not_not] at hi
      simp [hi]
  change ((1 + ∑ j ∈ P.support, (P.coeff j).natAbs : ℕ) : ℤ) ≤ r at hr
  omega

private theorem first_coeff_pos (P : Polynomial ℤ) (r : ℤ) (hr : (cutoff P : ℤ) ≤ r)
    (hlead : 0 < P.leadingCoeff) (i : ℕ) (hi : i < P.natDegree) :
    0 < (synthetic P r).coeff i := by
  have hr0 : 0 ≤ r := le_trans (by positivity : (0:ℤ) ≤ (cutoff P : ℤ)) hr
  have aux : ∀ k j : ℕ, j+1+k=P.natDegree → 0 < (synthetic P r).coeff j := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have e : j+1=P.natDegree := by omega
      have hzero : (synthetic P r).coeff (j+1) = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [synthetic, natDegree_divByMonic P (monic_X_sub_C r), natDegree_X_sub_C]
        omega
      rw [synthetic_coeff_rec, hzero, mul_zero, add_zero, e]
      exact hlead
    | succ k ih =>
      intro j hj
      have hprev := ih (j+1) (by omega)
      have hone : (1:ℤ) ≤ (synthetic P r).coeff (j+1) := by omega
      have hmul := mul_le_mul_of_nonneg_left hone hr0
      have hcoef := coeff_above_neg P (j+1) r hr
      rw [synthetic_coeff_rec]
      linarith
  exact aux (P.natDegree-(i+1)) i (by omega)

private theorem synthetic_nonneg (P : Polynomial ℤ) (hP : ∀ i, 0 ≤ P.coeff i)
    (r : ℤ) (hr : 0 ≤ r) (i : ℕ) : 0 ≤ (synthetic P r).coeff i := by
  rw [synthetic, coeff_divByMonic_X_sub_C]
  exact sum_nonneg fun j _ => mul_nonneg (pow_nonneg hr _) (hP j)

private theorem coeff_le_synthetic (P : Polynomial ℤ) (hP : ∀ i, 0 ≤ P.coeff i)
    (r : ℤ) (hr : 0 ≤ r) (i : ℕ) : P.coeff (i+1) ≤ (synthetic P r).coeff i := by
  rw [synthetic_coeff_rec]
  exact le_add_of_nonneg_right (mul_nonneg hr (synthetic_nonneg P hP r hr (i+1)))

private theorem eval_pos_of_coeffs (P : Polynomial ℤ) (hP : ∀ i, 0 ≤ P.coeff i)
    (hc : 0 < P.coeff 0) (x : ℤ) (hx : 0 ≤ x) : 0 < P.eval x := by
  rw [eval_eq_sum_range]
  have h := Finset.single_le_sum (s := Finset.range (P.natDegree+1))
    (f := fun i => P.coeff i * x^i) (fun i _ => mul_nonneg (hP i) (pow_nonneg hx i))
    (show 0 ∈ Finset.range (P.natDegree+1) by simp)
  simpa using (lt_of_lt_of_le (by simpa using hc : 0 < P.coeff 0*x^0) h)

def rootValue (y : Fin 4 → ℤ) (t : ℤ) := (t-y 0)*(t-y 1)*(t-y 2)*(t-y 3)

def fourthQuotient (P : Polynomial ℤ) (y : Fin 4 → ℤ) :=
  synthetic (synthetic (synthetic (synthetic P (y 3)) (y 2)) (y 1)) (y 0)

private theorem fourth_positive (P : Polynomial ℤ) (hd : 4 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (y : Fin 4 → ℤ) (hy : ∀ i, 0 ≤ y i)
    (hf : (cutoff P : ℤ) ≤ y 3) (x : ℤ) (hx : 0 ≤ x) :
    0 < (fourthQuotient P y).eval x := by
  let Q := synthetic P (y 3)
  let S := synthetic Q (y 2)
  let T := synthetic S (y 1)
  have hQ : ∀ i, 0 ≤ Q.coeff i := by
    intro i
    by_cases hi : i<P.natDegree
    · exact (first_coeff_pos P (y 3) hf hlead i hi).le
    · change 0 ≤ (synthetic P (y 3)).coeff i
      rw [coeff_eq_zero_of_natDegree_lt (by
        rw [synthetic, natDegree_divByMonic P (monic_X_sub_C (y 3)), natDegree_X_sub_C]
        omega)]
  have hS : ∀ i, 0 ≤ S.coeff i := synthetic_nonneg Q hQ (y 2) (hy 2)
  have hT : ∀ i, 0 ≤ T.coeff i := synthetic_nonneg S hS (y 1) (hy 1)
  apply eval_pos_of_coeffs _ (synthetic_nonneg T hT (y 0) (hy 0)) _ _ hx
  have h3 := first_coeff_pos P (y 3) hf hlead 3 (by omega)
  exact (((h3.trans_le (coeff_le_synthetic Q hQ (y 2) (hy 2) 2)).trans_le
    (coeff_le_synthetic S hS (y 1) (hy 1) 1)).trans_le (coeff_le_synthetic T hT (y 0) (hy 0) 0))

/-- The Newton interpolation remainder after four successive synthetic divisions. -/
theorem fourth_expansion (P : Polynomial ℤ) (y : Fin 4 → ℤ) :
    ∃ A B C D : ℤ, ∀ t : ℤ, P.eval t = (A+B*t+C*t^2+D*t^3) +
      rootValue y t * (fourthQuotient P y).eval t := by
  let f := y 3
  let e := y 2
  let d := y 1
  let c := y 0
  let Q := synthetic P f
  let S := synthetic Q e
  let T := synthetic S d
  let U := synthetic T c
  refine ⟨P.eval f - f*Q.eval e + f*e*S.eval d - f*e*d*T.eval c,
    Q.eval e - (f+e)*S.eval d + (f*e+f*d+e*d)*T.eval c,
    S.eval d - (f+e+d)*T.eval c, T.eval c, ?_⟩
  intro t
  have hP : P.eval t = P.eval f + (t-f)*Q.eval t := synthetic_eval P f t
  have hQ : Q.eval t = Q.eval e + (t-e)*S.eval t := synthetic_eval Q e t
  have hS : S.eval t = S.eval d + (t-d)*T.eval t := synthetic_eval S d t
  have hT : T.eval t = T.eval c + (t-c)*U.eval t := synthetic_eval T c t
  rw [hP,hQ,hS,hT]
  change _ = (_ + _*t + _*t^2 + _*t^3) + ((t-c)*(t-d)*(t-e)*(t-f))*U.eval t
  ring

private theorem root_self (y : Fin 4 → ℤ) (i : Fin 4) : rootValue y (y i) = 0 := by
  fin_cases i <;> simp [rootValue]

/-- Assume the first three moments make the right root polynomial constant on the
left tuple. A collision beyond the coefficient threshold then has a shared index. -/
theorem shared_of_constant_root (P : Polynomial ℤ) (hd : 4 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (x y : Fin 4 → ℤ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hf : (cutoff P : ℤ) ≤ y 3) (k : ℤ) (hk : ∀ i, rootValue y (x i)=k)
    (hm : ∀ A B C D : ℤ, (∑ i, (A+B*x i+C*(x i)^2+D*(x i)^3)) =
      ∑ i, (A+B*y i+C*(y i)^2+D*(y i)^3))
    (hp : (∑ i, P.eval (x i)) = ∑ i, P.eval (y i)) : ∃ j, x 0 = y j := by
  obtain ⟨A,B,C,D,expand⟩ := fourth_expansion P y
  let r (t : ℤ) := A+B*t+C*t^2+D*t^3
  let q (t : ℤ) := (fourthQuotient P y).eval t
  have hxsum : (∑ i, P.eval (x i)) = (∑ i, r (x i)) + k*(∑ i, q (x i)) := by
    rw [mul_sum, ← sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [r, q, hk] using expand (x i)
  have hysum : (∑ i, P.eval (y i)) = ∑ i, r (y i) := by
    apply Finset.sum_congr rfl
    intro i _
    simpa only [r, root_self, zero_mul, add_zero] using expand (y i)
  have htest : (∑ i, r (x i)) = ∑ i, r (y i) := hm A B C D
  have hzero : k*(∑ i, q (x i))=0 := by linarith only [hxsum,hysum,htest,hp]
  have hpos : 0 < ∑ i, q (x i) := Finset.sum_pos (fun i _ => fourth_positive P hd hlead y hy hf (x i) (hx i)) Finset.univ_nonempty
  have heq := (mul_eq_zero.mp hzero).resolve_right hpos.ne'
  have hroot := (hk 0).trans heq
  simp only [rootValue, mul_eq_zero, sub_eq_zero] at hroot
  rcases hroot with ((h|h)|h)|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

end
end QuadSyntheticCore

/-! Newton identities and cubic test polynomials for two integer quadruples. -/

open scoped BigOperators

namespace SolQuadMoments

/-- The monic quartic having the four entries of `y` as roots with multiplicity. -/
def rootProduct (y : Fin 4 → ℤ) (t : ℤ) : ℤ :=
  (t - y 0) * (t - y 1) * (t - y 2) * (t - y 3)

@[simp] theorem rootProduct_self (y : Fin 4 → ℤ) (i : Fin 4) : rootProduct y (y i) = 0 := by
  calc
    rootProduct y (y i) = ∏ j, (y i - y j) :=
      (Fin.prod_univ_four (fun j : Fin 4 => y i - y j)).symm
    _ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (y i))

private def e₂ (z : Fin 4 → ℤ) : ℤ :=
  z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3

private def e₃ (z : Fin 4 → ℤ) : ℤ :=
  z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 2 * z 3 + z 1 * z 2 * z 3

private theorem newton_two (z : Fin 4 → ℤ) :
    2 * e₂ z + (∑ i, z i ^ 2) = (∑ i, z i) ^ 2 := by
  simp only [e₂, Fin.sum_univ_four]
  ring

private theorem newton_three (z : Fin 4 → ℤ) :
    3 * e₃ z + (∑ i, z i) * (∑ i, z i ^ 2) = (∑ i, z i) * e₂ z + (∑ i, z i ^ 3) := by
  simp only [e₃, e₂, Fin.sum_univ_four]
  ring

private theorem rootProduct_expand (z : Fin 4 → ℤ) (t : ℤ) :
    rootProduct z t = t ^ 4 - (∑ i, z i) * t ^ 3 + e₂ z * t ^ 2 - e₃ z * t + ∏ i, z i := by
  simp only [rootProduct, e₂, e₃, Fin.sum_univ_four, Fin.prod_univ_four]
  ring

section EqualMoments

variable {x y : Fin 4 → ℤ}
  (h₁ : (∑ i, x i) = ∑ i, y i)
  (h₂ : (∑ i, x i ^ 2) = ∑ i, y i ^ 2)
  (h₃ : (∑ i, x i ^ 3) = ∑ i, y i ^ 3)
include h₁ h₂ h₃

private theorem elementary_eq : e₂ x = e₂ y ∧ e₃ x = e₃ y := by
  have n₂ := newton_two x
  rw [h₁, h₂] at n₂
  have he₂ : e₂ x = e₂ y := by
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    linear_combination n₂ - newton_two y
  have n₃ := newton_three x
  rw [h₁, h₂, he₂, h₃] at n₃
  refine ⟨he₂, ?_⟩
  apply mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
  linear_combination n₃ - newton_three y

/-- For every argument, the difference of the two quartics is their constant-term difference. -/
theorem rootProduct_sub_rootProduct (t : ℤ) :
    rootProduct y t - rootProduct x t = (∏ i, y i) - (∏ i, x i) := by
  obtain ⟨he₂, he₃⟩ := elementary_eq h₁ h₂ h₃
  rw [rootProduct_expand y t, rootProduct_expand x t, h₁, he₂, he₃]
  ring

/-- Evaluating the quartic with roots `y` at any entry of `x` gives the same integer. -/
theorem exists_rootProduct_eq : ∃ k : ℤ, ∀ i, rootProduct y (x i) = k := by
  refine ⟨(∏ j, y j) - (∏ j, x j), fun i => ?_⟩
  simpa only [rootProduct_self, sub_zero] using rootProduct_sub_rootProduct h₁ h₂ h₃ (x i)

/-- The cubic test function `a + b*t + c*t^2 + d*t^3` has equal sums on the two quadruples. -/
theorem sum_cubic_eq (a b c d : ℤ) :
    (∑ i, (a + b * x i + c * x i ^ 2 + d * x i ^ 3)) =
      ∑ i, (a + b * y i + c * y i ^ 2 + d * y i ^ 3) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₂, h₃]

end EqualMoments
end SolQuadMoments
namespace QuadSyntheticCore
open Finset Polynomial

noncomputable def height (P : Polynomial ℤ) := max (cutoff P) (cutoff (-P))

theorem shared_of_moment_equality (P : Polynomial ℤ) (hd : 4 ≤ P.natDegree)
    (x y : Fin 4 → ℤ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : (∑ i, x i) = ∑ i, y i) (hq : (∑ i, (x i)^2) = ∑ i, (y i)^2)
    (hc : (∑ i, (x i)^3) = ∑ i, (y i)^3)
    (hp : (∑ i, P.eval (x i)) = ∑ i, P.eval (y i))
    (hlarge : (height P : ℤ) ≤ y 3) : ∃ j, x 0 = y j := by
  obtain ⟨k,hk⟩ := SolQuadMoments.exists_rootProduct_eq hs hq hc
  have cubic := SolQuadMoments.sum_cubic_eq hs hq hc
  have nz : P.leadingCoeff ≠ 0 := fun h => by
    have eq := leadingCoeff_eq_zero.mp h
    simp [eq] at hd
  have h₁ : (cutoff P : ℤ) ≤ y 3 := (by exact_mod_cast le_max_left (cutoff P) (cutoff (-P)) : (cutoff P : ℤ) ≤ (height P : ℤ)).trans hlarge
  have h₂ : (cutoff (-P) : ℤ) ≤ y 3 := (by exact_mod_cast le_max_right (cutoff P) (cutoff (-P)) : (cutoff (-P) : ℤ) ≤ (height P : ℤ)).trans hlarge
  rcases lt_or_gt_of_ne nz with hn | hl
  · apply shared_of_constant_root (-P) (by simpa using hd) (by simpa using hn) x y hx hy h₂ k hk cubic
    simpa only [eval_neg, Finset.sum_neg_distrib] using congrArg Neg.neg hp
  · exact shared_of_constant_root P hd hl x y hx hy h₁ k hk cubic hp

theorem coord_lt_of_matched_moments (P : Polynomial ℤ) (hd : 4 ≤ P.natDegree)
    (x y : Fin 4 → ℕ) (hs : (∑ i, x i) = ∑ i, y i)
    (hq : (∑ i, (x i)^2) = ∑ i, (y i)^2) (hc : (∑ i, (x i)^3) = ∑ i, (y i)^3)
    (hp : (∑ i, P.eval (x i : ℤ)) = ∑ i, P.eval (y i : ℤ))
    (hdis : ∀ i j, x i ≠ y j) (j : Fin 4) : y j < height P := by
  classical
  by_contra! hlarge
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 3 j
  let w (i : Fin 4) := y (σ i)
  have hw : w 3 = y j := by simp [w,σ]
  have hs' : (∑ i, x i) = ∑ i, w i := hs.trans (Equiv.sum_comp σ y).symm
  have hq' : (∑ i, (x i)^2) = ∑ i, (w i)^2 := hq.trans (Equiv.sum_comp σ (fun i => (y i)^2)).symm
  have hc' : (∑ i, (x i)^3) = ∑ i, (w i)^3 := hc.trans (Equiv.sum_comp σ (fun i => (y i)^3)).symm
  have hp' : (∑ i, P.eval (x i : ℤ)) = ∑ i, P.eval (w i : ℤ) := hp.trans (Equiv.sum_comp σ (fun i => P.eval (y i : ℤ))).symm
  have hm : height P ≤ w 3 := hw.symm ▸ hlarge
  obtain ⟨i,hi⟩ := shared_of_moment_equality P hd (fun i => (x i : ℤ)) (fun i => (w i : ℤ))
    (fun i => by positivity) (fun i => by positivity) (by exact_mod_cast hs')
    (by exact_mod_cast hq') (by exact_mod_cast hc') hp' (by exact_mod_cast hm)
  exact hdis 0 (σ i) (by exact_mod_cast hi : x 0 = w i)

end QuadSyntheticCore

theorem Conjectures.Cuts.Task6ea3b081bb99e097186735e5 : (∀ (x1 : Polynomial ℤ), (4 : ℕ) ≤ x1.natDegree → ∃ (x3 : ℕ), ∀ (x4 x5 : Fin (4 : ℕ) → ℕ), ∑ x6 : Fin (4 : ℕ), x4 x6 = ∑ x6 : Fin (4 : ℕ), x5 x6 → ∑ x7 : Fin (4 : ℕ), x4 x7 ^ (2 : ℕ) = ∑ x7 : Fin (4 : ℕ), x5 x7 ^ (2 : ℕ) → ∑ x8 : Fin (4 : ℕ), x4 x8 ^ (3 : ℕ) = ∑ x8 : Fin (4 : ℕ), x5 x8 ^ (3 : ℕ) → ∑ x9 : Fin (4 : ℕ), Polynomial.eval (↑(x4 x9)) x1 = ∑ x9 : Fin (4 : ℕ), Polynomial.eval (↑(x5 x9)) x1 → (∀ (x10 x11 : Fin (4 : ℕ)), x4 x10 ≠ x5 x11) → ∀ (x11 : Fin (4 : ℕ)), x5 x11 < x3) := by
  intro P hP
  exact ⟨QuadSyntheticCore.height P, QuadSyntheticCore.coord_lt_of_matched_moments P hP⟩
