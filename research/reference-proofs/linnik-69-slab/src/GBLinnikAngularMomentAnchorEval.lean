import GBLinnikAngularMomentAnchorReduce
import GBLinnikAngularMomentDivisorScaled
open Finset
namespace GBLinnikAngularMomentHistogram
open GBLinnikAngularFiniteRadii

def code2 (A m : ℕ) : ℤ := packedEnergy2 A m (rawPack A m)
def code4 (A m : ℕ) : ℤ := digitEnergy m (bigBase A) ((rawPack A m)^2)

def anchorNatEval (qs : Finset ℕ) (Q M A j : ℕ) : ℤ :=
  ∑ m ∈ range (Q+1), divisorWeight qs (phiWeight M) m *
    (if j=2 then code2 A m else code4 A m)

theorem anchorEval2 (qs : Finset ℕ) (Q M A : ℕ) (hA : 4≤A)
    (hM : 0<M) (hqs : ∀ q ∈ qs, 0<q ∧ q≤Q)
    (hW : ∀ q ∈ qs, q.totient^2 ∣ M) :
    anchorMomentR qs A 2 = ((anchorNatEval qs Q M A 2:ℤ):ℝ)/
      ((M:ℝ)*(Wscale A:ℝ)^2) := by
  have hD₀ : 0<Wscale A := by unfold Wscale; omega
  have hD : 0<(Wscale A)^2 := pow_pos hD₀ _
  have hc := scale_swap qs Q M ((Wscale A)^2) hqs hM hD hW (code2 A)
  have hc' := congrArg (fun r : ℚ => (r:ℝ)) hc
  push_cast at hc'
  unfold anchorMomentR anchorNatEval
  simp only [ite_eq_left (show (2:ℕ)=2 by rfl), ite_true]
  push_cast
  rw [←hc']
  apply sum_congr rfl
  intro q hq
  rw [shift_second hA (hqs q hq).1,←n2compact_eq]
  unfold n2compact code2
  rw [div_div]
  push_cast
  all_goals rfl

theorem anchorEval4 (qs : Finset ℕ) (Q M A : ℕ) (hA : 4≤A)
    (hM : 0<M) (hqs : ∀ q ∈ qs, 0<q ∧ q≤Q)
    (hW : ∀ q ∈ qs, q.totient^2 ∣ M) :
    anchorMomentR qs A 4 = ((anchorNatEval qs Q M A 4:ℤ):ℝ)/
      ((M:ℝ)*(Wscale A:ℝ)^4) := by
  have hD₀ : 0<Wscale A := by unfold Wscale; omega
  have hD : 0<(Wscale A)^4 := pow_pos hD₀ _
  have hc := scale_swap qs Q M ((Wscale A)^4) hqs hM hD hW (code4 A)
  have hc' := congrArg (fun r : ℚ => (r:ℝ)) hc
  push_cast at hc'
  unfold anchorMomentR anchorNatEval
  simp only [ite_eq_right (by decide : ¬4=2)]
  push_cast
  rw [←hc']
  apply sum_congr rfl
  intro q hq
  rw [shift_fourth hA (hqs q hq).1,←n4compact_eq]
  unfold n4compact code4
  rw [div_div]
  push_cast
  all_goals rfl

theorem anchorEval0 (qs : Finset ℕ) (A : ℕ)
    (hpos : ∀ q ∈ qs, 0<q) :
    anchorMomentR qs A 0 = ∑ q ∈ qs, (1:ℝ)/(q.totient:ℝ) := by
  unfold anchorMomentR
  apply sum_congr rfl
  intro q hq
  simp only [pow_zero,sum_const,nsmul_eq_mul,mul_one,←Nat.totient_eq_card_coprime,aSet]
  have hp : 0<q.totient := Nat.totient_pos.mpr (hpos q hq)
  field_simp

end GBLinnikAngularMomentHistogram
