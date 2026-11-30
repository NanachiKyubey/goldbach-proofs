import GBLinnikDyadicPaddedCell
import GBLinnikTransferEvents

open Real Finset Set MeasureTheory
open scoped BigOperators
noncomputable section
namespace GBLinnikDyadicArcGeometry
open GBLinnikDyadicVertical (width)
open GBLinnikDyadicCompact (reduced)
open GBLinnikTransfer

local instance (k : ℕ) : NeZero (2^k : ℕ) := ⟨pow_ne_zero _ (by norm_num)⟩

/-- A dyadic center reduces to a unit numerator, or to the endpoints 0 and 1.
The new radius can only grow when denominator is reduced. -/
theorem reduce_center (k a : ℕ) (ha : a≤2^k) {x d : ℝ} (hd : 0≤d)
    (hx : |x-(a:ℝ)/(2:ℝ)^k|≤width k d) :
    |x|≤d ∨ |x-1|≤d ∨ ∃ l≤k, ∃ b : ZMod (2^l),
      b ∈ reduced l ∧ |x-(b.val:ℝ)/(2:ℝ)^l|≤width l d := by
  induction k generalizing a with
  | zero =>
    norm_num at ha hx
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
    · left
      simpa [width] using hx
    · right; left
      simpa [width] using hx
  | succ k ih =>
    by_cases hEven : 2∣a
    · obtain ⟨b,rfl⟩ := hEven
      have hb : b≤2^k := by rw [pow_succ] at ha; omega
      have he : ((2*b:ℕ):ℝ)/(2:ℝ)^(k+1)=(b:ℝ)/(2:ℝ)^k := by
        push_cast; rw [pow_succ]; field_simp
      have hr : width (k+1) d≤width k d := by
        unfold width
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd (by norm_num)) (by positivity)
      have hh := ih b hb ((he ▸ hx).trans hr)
      rcases hh with h|h|⟨l,hl,c,hc,h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨l,hl.trans (Nat.le_succ _),c,hc,h⟩)
    · have hlt : a<2^(k+1) := lt_of_le_of_ne ha (fun h => hEven ⟨2^k,by rw [h,pow_succ,mul_comm]⟩)
      have hu : IsUnit (a : ZMod (2^(k+1))) := by
        apply (ZMod.isUnit_iff_coprime _ _).mpr
        rw [Nat.coprime_pow_right_iff (Nat.succ_pos _),Nat.coprime_comm]
        exact Nat.prime_two.coprime_iff_not_dvd.mpr hEven
      right; right
      refine ⟨k+1,le_rfl,(a:ZMod (2^(k+1))),?_,?_⟩
      · exact mem_filter.mpr ⟨mem_univ _,hu⟩
      · rwa [ZMod.val_natCast_of_lt hlt]

/-- This covers the transfer's omitted cylinders by the exact reduced dyadic
arcs used for energy, including the two pieces at the endpoints of the circle. -/
theorem cylinder_reduced (k M : ℕ) (hM : 0<M) {x : ℝ} (hx : x∈Icc (0:ℝ) 1)
    (h : extremeCylinder M (Int.fract ((2:ℝ)^k*x))) :
    |x|≤1/(2:ℝ)^M ∨ |x-1|≤1/(2:ℝ)^M ∨
      ∃ l≤k, ∃ b : ZMod (2^l), b∈reduced l ∧ |x-(b.val:ℝ)/(2:ℝ)^l|≤width l (1/(2:ℝ)^M) := by
  obtain ⟨a,ha⟩ := cylinder_mem_closed_arc k M x h
  have hp : 0<(2:ℝ)^k := by positivity
  have he : 1/(2:ℝ)^(k+M) = (1/2:ℝ)^k*(1/(2:ℝ)^M) := by
    rw [pow_add,div_pow,one_pow]
    field_simp
  have hw : 1/(2:ℝ)^M<1 := by
    apply (div_lt_one (by positivity)).mpr
    exact one_lt_pow₀ (by norm_num) hM.ne'
  have hb : |(2:ℝ)^k*x-(a:ℝ)|≤1/(2:ℝ)^M := by
    rw [he] at ha
    have hPow : (2:ℝ)^k*(1/2:ℝ)^k=1 := by rw [← mul_pow]; norm_num
    calc
      |(2:ℝ)^k*x-(a:ℝ)| = (2:ℝ)^k*|x-(a:ℝ)/(2:ℝ)^k| := by
        have hMul := abs_mul ((2:ℝ)^k) (x-(a:ℝ)/(2:ℝ)^k)
        rw [abs_of_pos hp] at hMul
        rw [← hMul]
        apply congrArg abs
        field_simp
      _ ≤ (2:ℝ)^k*((1/2:ℝ)^k*(1/(2:ℝ)^M)) := mul_le_mul_of_nonneg_left ha hp.le
      _ = _ := by rw [←mul_assoc,hPow,one_mul]
  have hBounds := abs_le.mp hb
  have hA₀ : 0≤a := by
    by_contra! hh
    have hNeg : (a:ℝ)≤-1 := by exact_mod_cast (show a≤-1 by omega)
    have hProd := mul_nonneg hp.le hx.1
    linarith [hBounds.2]
  have hA₁ : a≤(2:ℤ)^k := by
    by_contra! hh
    have hPos : (2:ℝ)^k+1≤(a:ℝ) := by exact_mod_cast (show (2:ℤ)^k+1≤a by omega)
    have hProd := mul_le_of_le_one_right hp.le hx.2
    linarith [hBounds.1]
  let an := a.toNat
  have han : ((an:ℕ):ℤ)=a := Int.toNat_of_nonneg hA₀
  have hanR : ((an:ℕ):ℝ)=(a:ℝ) := by exact_mod_cast han
  rw [he,←hanR] at ha
  exact reduce_center k an (by exact_mod_cast (han ▸ hA₁)) (by positivity) ha

#print axioms reduce_center
#print axioms cylinder_reduced
end GBLinnikDyadicArcGeometry
