import GBLinnikTransferAxisCap
import Mathlib.Data.Rat.Floor

namespace GBLinnikTransfer
open Finset

def axisScale : ℕ := 2^80
def axisP : ℚ := 314159265358979323846 / 10^20
def axisE : ℚ := 1 / 10^20
def axisPhase (H j : ℕ) : ℚ := 2*axisP*(min j (2*H-j-1):ℕ)/(2*(H:ℚ))

def axisCosPoly (y : ℚ) : ℚ :=
  ∑ k ∈ range 16, (-1:ℚ)^k*y^(2*k)/(2*k).factorial

def axisTailQ : ℚ := 2*(22/7:ℚ)^32/(Nat.factorial 32)

def axisRound (u : ℚ) : ℚ := ((⌈u*axisScale⌉ : ℤ):ℚ)/axisScale

def axisCapQ (H j : ℕ) : ℚ := axisRound (axisCosPoly (axisPhase H j)+axisTailQ+axisE)

theorem axisRound_bounds (u : ℚ) :
    u ≤ axisRound u ∧ axisRound u ≤ u+(1:ℚ)/axisScale := by
  have h0 : (0:ℚ) < axisScale := by norm_num [axisScale]
  constructor
  · apply (le_div_iff₀ h0).mpr
    exact Int.le_ceil _
  · apply (div_le_iff₀ h0).mpr
    rw [add_mul, div_mul_cancel₀ _ h0.ne']
    exact (Int.ceil_lt_add_one _).le

private theorem axisPhase_bounds {H j : ℕ} (hj : j < 2*H) :
    (0:ℝ) ≤ (axisPhase H j : ℝ) ∧
      (axisPhase H j : ℝ) ≤ 22/7 ∧
      |2*Real.pi*((min j (2*H-j-1):ℕ):ℝ)/(2*(H:ℝ))-(axisPhase H j:ℝ)|
        ≤ (axisE:ℝ) := by
  have hH : (0:ℝ) < H := by exact_mod_cast (show 0<H by omega)
  let i := min j (2*H-j-1)
  have hi : (i:ℝ) ≤ H := by
    exact_mod_cast (show i≤H by unfold i; omega)
  have hπ0 : (0:ℝ) ≤ axisP := by norm_num [axisP]
  have hπ1 : (axisP:ℝ) ≤ 22/7 := by norm_num [axisP]
  have h₀ : 0 ≤ Real.pi-(axisP:ℝ) := by
    apply sub_nonneg.mpr
    exact (show (axisP:ℝ) ≤ 3.14159265358979323846 by norm_num [axisP]).trans Real.pi_gt_d20.le
  have h₁ : Real.pi-(axisP:ℝ) ≤ (axisE:ℝ) := by
    have hp := Real.pi_lt_d20
    norm_num [axisP,axisE]
    linarith
  have hHi : (i:ℝ)/(H:ℝ) ≤ 1 := (div_le_iff₀ hH).mpr (by simpa using hi)
  have hI0 : 0 ≤ (i:ℝ)/(H:ℝ) := by positivity
  have he : (axisPhase H j:ℝ) = (axisP:ℝ)*((i:ℝ)/(H:ℝ)) := by
    unfold axisPhase i
    push_cast
    ring
  rw [he]
  refine ⟨by positivity, (mul_le_mul_of_nonneg_left hHi hπ0).trans_eq (mul_one _)
    |>.trans hπ1, ?_⟩
  have heq : 2*Real.pi*(i:ℝ)/(2*(H:ℝ))-(axisP:ℝ)*((i:ℝ)/(H:ℝ)) =
      (Real.pi-(axisP:ℝ))*((i:ℝ)/(H:ℝ)) := by ring
  change |2*Real.pi*(i:ℝ)/(2*(H:ℝ))-(axisP:ℝ)*((i:ℝ)/(H:ℝ))| ≤ _
  rw [heq, abs_of_nonneg (mul_nonneg h₀ hI0)]
  exact (mul_le_mul_of_nonneg_left hHi h₀).trans_eq (mul_one _) |>.trans h₁

private theorem axisPoly_error {H j : ℕ} (hj : j < 2*H) :
    |Real.cos (axisPhase H j:ℝ)-(axisCosPoly (axisPhase H j):ℝ)| ≤ (axisTailQ:ℝ) := by
  obtain ⟨h0,h1,_⟩ := axisPhase_bounds hj
  have h := cos_rat_poly_enclosure (n:=16) (x:=(axisPhase H j:ℝ)) (A:=22/7)
    (by simpa [abs_of_nonneg h0] using h1) (by norm_num)
  unfold axisCosPoly axisTailQ
  push_cast
  exact h

theorem axisCapQ_upper {H j : ℕ} (hj : j < 2*H) {x : ℝ}
    (hx : (j:ℝ)/(2*(H:ℝ)) ≤ x) (hx' : x ≤ ((j:ℝ)+1)/(2*(H:ℝ))) :
    Real.cos (2*Real.pi*x) ≤ (axisCapQ H j:ℝ) := by
  have h := axis_cell_endpoint hj hx hx'
  have hLip := (Real.abs_cos_sub_cos_le _ _).trans (axisPhase_bounds hj).2.2
  have hmax := (le_abs_self _).trans hLip
  have ht := (le_abs_self _).trans (axisPoly_error hj)
  have hround : ((axisCosPoly (axisPhase H j)+axisTailQ+axisE : ℚ):ℝ) ≤
      (axisCapQ H j:ℝ) := by exact_mod_cast (axisRound_bounds _).1
  push_cast at hround
  linarith

theorem axisCapQ_abs {H j : ℕ} (hj : j < 2*H) : |(axisCapQ H j:ℝ)| ≤ 101/100 := by
  have he := abs_le.mp (axisPoly_error hj)
  have hc0 := Real.neg_one_le_cos (axisPhase H j:ℝ)
  have hc1 := Real.cos_le_one (axisPhase H j:ℝ)
  have hu := axisRound_bounds (axisCosPoly (axisPhase H j)+axisTailQ+axisE)
  have hl : ((axisCosPoly (axisPhase H j)+axisTailQ+axisE : ℚ):ℝ) ≤ (axisCapQ H j:ℝ) := by exact_mod_cast hu.1
  have hu' : (axisCapQ H j:ℝ) ≤ ((axisCosPoly (axisPhase H j)+axisTailQ+axisE+1/axisScale : ℚ):ℝ) := by exact_mod_cast hu.2
  push_cast at hl hu'
  have hsmall : (axisTailQ:ℝ) ≤ 1/1000 := by norm_num [axisTailQ,Nat.factorial]
  have hE : (axisE:ℝ) ≤ 1/1000 := by norm_num [axisE]
  have hS : (1:ℝ)/(axisScale:ℝ) ≤ 1/1000 := by norm_num [axisScale]
  have hEn : (0:ℝ) ≤ axisE := by norm_num [axisE]
  rw [abs_le]
  constructor <;> linarith [he.1,he.2]

#print axioms axisCapQ_upper
#print axioms axisCapQ_abs

def axisExpPoly (z : ℚ) : ℚ := ∑ i ∈ range 24, z^i/i.factorial

def axisExpErr : ℚ := 2*(3/2:ℚ)^24/(Nat.factorial 24)

def axisExpUpper (z : ℚ) : ℚ := axisExpPoly z + axisExpErr

def axisWeightI (c : ℚ) (H j : ℕ) : ℕ :=
  (⌈axisExpUpper (c*axisCapQ H j)*axisScale/2⌉ : ℤ).toNat

theorem axisWeightI_sound {H j : ℕ} (hj : j < 2*H) (c : ℚ) (hc0 : 0 ≤ c) (hc1 : c ≤ 29/20)
    {x : ℝ} (hx : (j:ℝ)/(2*(H:ℝ)) ≤ x) (hx' : x ≤ ((j:ℝ)+1)/(2*(H:ℝ))) :
    Real.exp ((c:ℝ)*Real.cos (2*Real.pi*x))/2 ≤ (axisWeightI c H j:ℝ)/axisScale := by
  let z : ℚ := c*axisCapQ H j
  have hC0 : (0:ℝ) ≤ c := by exact_mod_cast hc0
  have hZQ : |z| ≤ (3/2:ℚ) := by
    unfold z
    rw [abs_mul,abs_of_nonneg hc0]
    have hcap := axisCapQ_abs hj
    have h' : |axisCapQ H j| ≤ (101/100:ℚ) := by
      apply Rat.cast_le (K:=ℝ).mp
      simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using hcap
    calc
      _ ≤ (29/20:ℚ)*(101/100) := mul_le_mul hc1 h' (abs_nonneg _) (by norm_num)
      _ ≤ (3/2:ℚ) := by norm_num
  have hZ : |(z:ℝ)| ≤ 3/2 := by
    simpa only [Rat.cast_abs,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hZQ
  have ht := exp_taylor_general (n:=24) (A:=3/2) hZ (by norm_num)
  have ht' : Real.exp (z:ℝ) ≤ (axisExpUpper z:ℝ) := by
    unfold axisExpUpper axisExpPoly axisExpErr
    push_cast
    convert ht using 1 <;> ring
  have ht0 : 0 ≤ axisExpUpper z := by
    exact_mod_cast ((Real.exp_nonneg (z:ℝ)).trans ht')
  have hs0 : (0:ℚ) ≤ axisScale := by positivity
  let u := axisExpUpper z*axisScale/2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hceil0 : (0:ℤ) ≤ ⌈u⌉ := Int.ceil_nonneg hu
  have hr : u ≤ (axisWeightI c H j:ℚ) := by
    unfold axisWeightI
    change u ≤ (((⌈u⌉ : ℤ).toNat : ℕ):ℚ)
    have hh := Int.toNat_of_nonneg hceil0
    rw [← Int.cast_natCast, hh]
    exact Int.le_ceil _
  have hRR : (u:ℝ) ≤ axisWeightI c H j := by exact_mod_cast hr
  have hExp := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (axisCapQ_upper hj hx hx') hC0)).trans ht'
  apply (le_div_iff₀ (by norm_num [axisScale])).mpr
  have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hExp (by norm_num : (0:ℝ)≤2))
    (show (0:ℝ) ≤ axisScale by positivity)
  apply hh.trans
  unfold u at hRR
  push_cast at hRR
  exact (by simpa only [div_mul_eq_mul_div] using hRR)

#print axioms axisWeightI_sound
end GBLinnikTransfer
