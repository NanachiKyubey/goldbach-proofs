import GBLinnikHighQ2PairCore

namespace GBLinnikHighQ2
open GBLinnikGateFree GBLinnikDir6

theorem paired_add (w u : List ℕ) (n s : ℕ) :
    pairedBody w (pairedBody w u s) n = pairedBody w u (s+n) := by
  induction n with
  | zero => rfl
  | succ n h =>
    change pairedAdvance w (pairedBody w (pairedBody w u s) n) = pairedAdvance w (pairedBody w u (s+n))
    rw [h]

theorem powered_moment_shift {B start offset : ℕ} {p q t : ℚ} {w s caps : List ℕ}
    (hL : w.length=2^(B+1)) (h : cap B p q (t/3) w)
    (hd : dominated (pairedBody (w3 w) (pairedStart B w (w2 w)) start) s)
    (hC : pairedCheck B w (w2 w) (w3 w) (pairedBody (w3 w) s offset) caps=true)
    {j : ℕ} (hj : j<caps.length) :
    moment p q t (start+offset+j) ≤ (caps[j]:ℝ) := by
  have hn := pairedBody_mono (w3 w) hd offset
  rw [paired_add] at hn
  exact powered_moment hL h hn hC hj

end GBLinnikHighQ2
