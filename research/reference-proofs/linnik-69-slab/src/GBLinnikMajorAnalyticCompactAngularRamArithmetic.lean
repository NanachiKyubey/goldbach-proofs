import GBLinnikMajorAnalyticCompactAngularCorrLoss
import GBLinnikMajorAnalyticRamanujan

open Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikFourier GBLinnikMajorAnalyticRamanujan

noncomputable section

lemma complex_sum_zmod_reduced {q : ℕ} [NeZero q] (f : ℕ→ℂ) :
    (∑ a ∈ reduced q, f a.val) = ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), f a := by
  classical
  apply Finset.sum_bij (fun a _ => a.val)
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.val_lt,mem_reduced.mp ha⟩
  · intro a _ b _ hab
    exact ZMod.val_injective q hab
  · intro b hb
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hb
    have he : (b:ZMod q).val=b := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp h1)]
    exact ⟨(b:ZMod q),mem_reduced.mpr (he.symm ▸ h2),he⟩
  · intro a _
    rfl

theorem ram_nat_divisor_formula (q r : ℕ) (hq : 0<q) :
    ram q (r:ℤ) =
      ∑ d ∈ q.divisors, if d ∣ r then (d:ℂ)*((ArithmeticFunction.moebius (q/d):ℤ):ℂ) else 0 := by
  letI : NeZero q := ⟨hq.ne'⟩
  unfold ram
  rw [complex_sum_zmod_reduced (f:=fun a => wave (r:ℤ) ((a:ℝ)/q))]
  rw [← class_split_aux_ramanujan_divisor_formula q r hq]
  apply Finset.sum_congr rfl
  intro a _
  unfold wave abelE
  push_cast
  congr 1
  ring

theorem ram_nat_real (q r : ℕ) (hq : 0<q) :
    (ram q (r:ℤ)).im=0 := by
  rw [ram_nat_divisor_formula q r hq,Complex.im_sum]
  apply sum_eq_zero
  intro d _
  split <;> simp [Complex.mul_im]

theorem ram_at_zero (q : ℕ) : ram q 0=((reduced q).card:ℂ) := by
  unfold ram
  simp [wave]

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.ram_nat_divisor_formula
