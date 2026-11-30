import Mathlib

-- child 1 zh: 在有限区间上把切比雪夫误差积分写成真正的 ζ 零点贡献之和，并给出端点初等项的上界。
-- child 1 en: Bound the finite Chebyshev error integral by the low and high zeta-zero contributions with an elementary endpoint allowance.
-- child 2 zh: 在指定的 y 范围控制低于三万亿的零点对两个积分端点的有符号贡献，按实际解析重数计数。
-- child 2 en: Bound the signed low-zero contribution at the two endpoints, retaining analytic multiplicities and the oscillation of the conjugate pairs.
-- child 3 zh: 对高度至少三万亿的全部零点，用零点计数和单零点积分界控制两个端点的合计贡献。
-- child 3 en: Bound the combined contribution from all zeros at or above three trillion using the zero count and the single-zero integral estimate.

open MeasureTheory
theorem Conjectures.Cuts.Cut6ca386aa859213d743243cff (form : let I := fun (v : ℝ) (r : ℂ) => ∫ t : ℝ in Set.Ioi v,
      (((Real.log t+1)/(t^2*(Real.log t)^2):ℝ):ℂ)*(t:ℂ)^r/r
    let L := {r : ℂ // 0<r.re ∧ r.re<1 ∧ riemannZeta r=0 ∧ |r.im|<3000000000000}
    let U := {r : ℂ // 0<r.re ∧ r.re<1 ∧ riemannZeta r=0 ∧ 3000000000000≤|r.im|}
    ∀ y : ℝ,90000000000≤y → y≤10^12 → -(∫ t : ℝ in y..(10:ℝ)^19,(Chebyshev.psi t-t)*(Real.log t+1)/(t^2*(Real.log t)^2))≤(∑' r : L,(analyticOrderNatAt riemannZeta r.val:ℂ)*(I y r.val-I (10^19) r.val)).re+(∑' r : U,(analyticOrderNatAt riemannZeta r.val:ℂ)*(I y r.val-I (10^19) r.val)).re+2/(y*Real.log y)) (low : let I := fun (v : ℝ) (r : ℂ) => ∫ t : ℝ in Set.Ioi v,
      (((Real.log t+1)/(t^2*(Real.log t)^2):ℝ):ℂ)*(t:ℂ)^r/r
    let L := {r : ℂ // 0<r.re ∧ r.re<1 ∧ riemannZeta r=0 ∧ |r.im|<3000000000000}
    ∀ y : ℝ,90000000000≤y → y≤10^12 → Real.sqrt y*Real.log y*(∑' r : L,(analyticOrderNatAt riemannZeta r.val:ℂ)*(I y r.val-I (10^19) r.val)).re≤0.04779) (high : let I := fun (v : ℝ) (r : ℂ) => ∫ t : ℝ in Set.Ioi v,
      (((Real.log t+1)/(t^2*(Real.log t)^2):ℝ):ℂ)*(t:ℂ)^r/r
    let U := {r : ℂ // 0<r.re ∧ r.re<1 ∧ riemannZeta r=0 ∧ 3000000000000≤|r.im|}
    ∀ y : ℝ,90000000000≤y → y≤10^12 → Real.sqrt y*Real.log y*(∑' r : U,(analyticOrderNatAt riemannZeta r.val:ℂ)*(I y r.val-I (10^19) r.val)).re≤0.0002) : (∀ (x1 : ℝ), (90000000000 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → -(48 / 1000 : ℝ) ≤ √x1 * Real.log x1 * ∫ (x4 : ℝ) in x1..(10 : ℝ) ^ (19 : ℕ), (Chebyshev.psi x4 - x4) * (Real.log x4 + (1 : ℝ)) / (x4 ^ (2 : ℕ) * Real.log x4 ^ (2 : ℕ))) := by
  let I := fun (v : ℝ) (r : ℂ) => ∫ t : ℝ in Set.Ioi v,
      (((Real.log t+1)/(t^2*(Real.log t)^2):ℝ):ℂ)*(t:ℂ)^r/r
  let L := {r : ℂ // 0<r.re ∧ r.re<1 ∧ riemannZeta r=0 ∧ |r.im|<3000000000000}
  let U := {r : ℂ // 0<r.re ∧ r.re<1 ∧ riemannZeta r=0 ∧ 3000000000000≤|r.im|}
  let A := fun y : ℝ => (∫ t : ℝ in y..(10:ℝ)^19,(Chebyshev.psi t-t)*(Real.log t+1)/(t^2*(Real.log t)^2))
  let lo := fun y : ℝ => (∑' r : L,(analyticOrderNatAt riemannZeta r.val:ℂ)*(I y r.val-I (10^19) r.val)).re
  let hi := fun y : ℝ => (∑' r : U,(analyticOrderNatAt riemannZeta r.val:ℂ)*(I y r.val-I (10^19) r.val)).re
  change ∀ y : ℝ,90000000000≤y → y≤10^12 → -(48/1000:ℝ)≤Real.sqrt y*Real.log y*A y
  change ∀ y : ℝ,90000000000≤y → y≤10^12 → -A y≤lo y+hi y+2/(y*Real.log y) at form
  change ∀ y : ℝ,90000000000≤y → y≤10^12 → Real.sqrt y*Real.log y*lo y≤0.04779 at low
  change ∀ y : ℝ,90000000000≤y → y≤10^12 → Real.sqrt y*Real.log y*hi y≤0.0002 at high
  intro y a b
  have hy : 1<y := by linarith
  have ly:=Real.log_pos hy
  have sy:=Real.sqrt_pos.mpr (zero_lt_one.trans hy)
  have big : (300000:ℝ)≤Real.sqrt y := (Real.le_sqrt (by norm_num) (by linarith : 0≤y)).mpr (by norm_num;exact a)
  have elem : (Real.sqrt y*Real.log y)*(2/(y*Real.log y))=2/Real.sqrt y := by
    field_simp
    <;> rw [Real.sq_sqrt (zero_lt_one.trans hy).le]
  have small:=div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (by norm_num) big
  have hb:=mul_le_mul_of_nonneg_left (form y a b) (mul_nonneg sy.le ly.le)
  rw [mul_add,mul_add,elem,mul_neg] at hb
  linarith only [hb,low y a b,high y a b,small]
