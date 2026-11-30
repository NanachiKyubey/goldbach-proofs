import GBLinnikGateFreeMomentGeneral
import GBLinnikPureDir7FP

namespace GBLinnikGateFree
open GBLinnikPureDir7

def powWeight (m w : ℕ) : ℕ := FP.ceilDiv (2^m*w^(m+1)) (scale^m)

lemma readPow_map {B : ℕ} (f : ℕ→ℕ) (w : List ℕ) (j : Fin (2^(B+1)))
    (h : w.length = 2^(B+1)) :
    readPow (w.map f) j = f (readPow w j) := by
  have h0 : j.val < w.length := by rw [h]; exact j.isLt
  simp [readPow,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h0]

lemma cap_pow {B : ℕ} {p q a : ℚ} {w : List ℕ} (h : cap B p q a w)
    (hLen : w.length = 2^(B+1)) (m : ℕ) :
    cap B p q ((m+1:ℕ)*a) (w.map (powWeight m)) := by
  intro j x hx hy
  rw [readPow_map _ _ _ hLen]
  have hsc : (0:ℝ) < scale := by norm_num [scale]
  have hlit (z : ℕ) :
      ((2:ℝ)*(z:ℝ)/scale)^(m+1) ≤ 2*((powWeight m z:ℝ)/scale) := by
    have hc := FP.div_le_ceilDiv (2^m*z^(m+1)) (scale^m)
      (pow_pos (by decide : 0<scale) _)
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hc
    change (2:ℝ)^m*(z:ℝ)^(m+1)/(scale:ℝ)^m ≤ (powWeight m z:ℝ) at hc
    calc
      ((2:ℝ)*(z:ℝ)/scale)^(m+1)
          = 2*(((2:ℝ)^m*(z:ℝ)^(m+1)/(scale:ℝ)^m)/scale) := by
              rw [div_pow,mul_pow,pow_succ (2:ℝ),pow_succ (scale:ℝ)]
              ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc hsc.le) (by positivity)
  have hg : osc p q ((m+1:ℕ)*a) x = (osc p q a x)^(m+1) := by
    unfold osc
    rw [←Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [hg]
  refine (pow_le_pow_left₀ (by unfold osc; positivity) (h j x hx hy) _).trans ?_
  simpa only [mul_div_assoc] using hlit (readPow w j)

end GBLinnikGateFree
#print axioms GBLinnikGateFree.cap_pow
