import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace GBLinnikE2Scalar
open Real

def e1 : ℝ := exp 1
def d : ℝ := (e1^2)⁻¹
def J : ℝ := (Real.sqrt (1-d))⁻¹

def S1 : ℝ := 1 + (2*π)* (3/4)*d + (2*π)*10*d/3 + (3/2)/9

def moment (k : ℝ) : ℝ := k*d

def S2 (r : ℝ) : ℝ :=
  let m0 := moment 1
  let m1 := moment (5/2)
  let m2 := moment 9
  let m3 := moment (73/2)
  J^2*(m1+(2*m2+r*m1)/3+m3/9+(2*π)*d*
    ((3/4)*(m0+(2*m1+r*m0)/3+m2/9)+10*(m0/3+m1/9)))

def C (r : ℝ) : ℝ :=
  (21/10)*(Real.sqrt S1 + Real.sqrt (S2 r)*(2*(1-(Real.sqrt e1)⁻¹)))^2 *
    (e1 * (J/(2*π)) * (e1/(e1-1)))

lemma e1_bounds : 2.718 ≤ e1 ∧ e1 ≤ 2.719 := by
  unfold e1
  constructor
  · exact (show (2.718:ℝ) ≤ 2.7182818283 by norm_num).trans Real.exp_one_gt_d9.le
  · exact Real.exp_one_lt_d9.le.trans (by norm_num)

lemma d_bounds : 0 ≤ d ∧ d ≤ 0.136 := by
  have e0 := e1_bounds.1
  have he : 0 < e1 := by linarith
  unfold d
  constructor
  · positivity
  · rw [← one_div]
    apply (div_le_iff₀ (sq_pos_of_pos he)).2
    have h := pow_le_pow_left₀ (show 0≤(2.718:ℝ) by norm_num) e0 2
    nlinarith only [h]

lemma J_bounds : 0 ≤ J ∧ J ≤ 1.076 := by
  have hj : 0 < 1-d := by linarith [d_bounds.2]
  have hS : 0 < √(1-d) := Real.sqrt_pos.2 hj
  unfold J
  refine ⟨by positivity, ?_⟩
  rw [← one_div]
  apply (div_le_iff₀ hS).2
  have hq : (1:ℝ)/1.076 ≤ √(1-d) := by
    apply (Real.le_sqrt (by norm_num) hj.le).2
    linarith [d_bounds.2, show ((1:ℝ)/1.076)^2 ≤ 0.864 by norm_num]
  linarith

lemma S1_bound : S1 ≤ 4.657 := by
  have hπ : 0 ≤ π := Real.pi_pos.le
  have hπ' : π ≤ 3.142 := Real.pi_lt_d6.le.trans (by norm_num)
  have h : (2*π)*d ≤ 6.284*0.136 := by
    exact mul_le_mul (by linarith) d_bounds.2 d_bounds.1 (by norm_num)
  unfold S1
  linarith only [h, show (1:ℝ)+6.284*0.136*(3/4)+6.284*0.136*10/3+(3/2)/9 ≤ 4.657 by norm_num]

lemma S2_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 47/15) : S2 r ≤ 3.687 := by
  have hπ : 0 ≤ π := Real.pi_pos.le
  have hπ' : π ≤ 3.142 := Real.pi_lt_d6.le.trans (by norm_num)
  have hd := d_bounds.1
  have hd' := d_bounds.2
  have hJ := J_bounds.1
  have hJ' := J_bounds.2
  unfold S2 moment
  dsimp only
  calc
    _ ≤ (1.076:ℝ)^2*((5/2)*0.136+(2*(9*0.136)+(47/15)*((5/2)*0.136))/3+((73/2)*0.136)/9+
      (2*3.142)*0.136*((3/4)*(1*0.136+(2*((5/2)*0.136)+(47/15)*(1*0.136))/3+(9*0.136)/9)
        +10*((1*0.136)/3+((5/2)*0.136)/9))) := by gcongr
    _ ≤ _ := by norm_num

lemma coefficient_bound : 0 ≤ 2*(1-(√e1)⁻¹) ∧ 2*(1-(√e1)⁻¹) ≤ 0.788 := by
  have hu : √e1 ≤ 1.65 :=
    (Real.sqrt_le_iff).2 ⟨by norm_num, e1_bounds.2.trans (by norm_num)⟩
  have hl : 1≤√e1 := (Real.le_sqrt (by norm_num) (by linarith [e1_bounds.1])).2
    (by linarith [e1_bounds.1])
  have hp : 0<√e1 := by linarith
  have h₁ : (√e1)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ hp).2 (by linarith)
  have h₂ : (1:ℝ)/1.65 ≤ (√e1)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hp hu
  constructor <;> linarith

lemma geom_bound : e1/(e1-1) ≤ 1.583 := by
  have hp : 0 < e1-1 := by linarith [e1_bounds.1]
  apply (div_le_iff₀ hp).2
  linarith [e1_bounds.1]

theorem scalar_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 47/15) : C r ≤ 21 := by
  have h1 : √S1 ≤ 2.159 :=
    (Real.sqrt_le_iff).2 ⟨by norm_num, S1_bound.trans (by norm_num)⟩
  have h2 : √(S2 r) ≤ 1.921 :=
    (Real.sqrt_le_iff).2 ⟨by norm_num, (S2_bound hr hr').trans (by norm_num)⟩
  have hπ : 3.14 ≤ π := Real.pi_gt_d2.le
  have hp : 0 < 2*π := by positivity
  have hJ : J/(2*π) ≤ 1.076/6.28 := by
    exact div_le_div_of_nonneg_right J_bounds.2 hp.le |>.trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have he : 0 < e1-1 := by linarith [e1_bounds.1]
  unfold C
  calc
    _ ≤ (21/10:ℝ)*(2.159+1.921*0.788)^2*(2.719*(1.076/6.28)*1.583) := by
      have := coefficient_bound.1
      have := coefficient_bound.2
      have := e1_bounds.1
      have := e1_bounds.2
      have := geom_bound
      have := J_bounds.1
      gcongr
    _ ≤ _ := by norm_num

#print axioms scalar_bound
end GBLinnikE2Scalar
