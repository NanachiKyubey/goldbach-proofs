import GBLinnikDir6HighPairMoment
import GBLinnikDir6HighNumerics
import GBLinnikHighQ4Actual

namespace GBLinnikHighQ4
open GBLinnikGateFree GBLinnikDir6 GBLinnikHighQ4Actual

theorem powered_second {B : ℕ} {p q t : ℚ} {v : List ℕ}
    (hL : v.length=2^(B+1)) (h : cap B p q (t/3) v) :
    cap B p q (2*t/3) (w2 v) ∧ (w2 v).length=2^(B+1) := by
  have h0 : w2 v = v.map (powWeight 1) := by
    unfold w2
    congr 1
    funext x
    change up (2*x*x) GBLinnikDir6.scale = up (2*x^2) GBLinnikDir6.scale
    congr 1
    ring
  rw [h0,show 2*t/3 = (((1+1:ℕ):ℚ)*(t/3)) by push_cast; ring]
  exact ⟨cap_pow h hL 1, by simp [hL]⟩

theorem powered_third {B : ℕ} {p q t : ℚ} {v : List ℕ}
    (hL : v.length=2^(B+1)) (h : cap B p q (t/3) v) :
    cap B p q t (w3 v) ∧ (w3 v).length=2^(B+1) := by
  have h0 : w3 v = v.map (powWeight 2) := rfl
  rw [h0,show t = (((2+1:ℕ):ℚ)*(t/3)) by push_cast; ring]
  exact ⟨cap_pow h hL 2, by simp [hL]⟩

theorem powered_moment {B start : ℕ} {p q t : ℚ} {w s caps : List ℕ}
    (hL : w.length=2^(B+1)) (h : cap B p q (t/3) w)
    (hd : dominated (pairedBody (w3 w) (pairedStart B w (w2 w)) start) s)
    (hC : pairedCheck B w (w2 w) (w3 w) s caps=true)
    {j : ℕ} (hj : j<caps.length) :
    moment p q t (start+j) ≤ (caps[j]:ℝ) :=
  paired_moment ⟨h,hL⟩ (powered_second hL h) (powered_third hL h) hd hC hj

#print axioms powered_moment

end GBLinnikHighQ4
