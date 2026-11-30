import GBLinnikDir6PairRangeLink
import GBLinnikDir6SharedWeights

namespace GBLinnikDir6
open GBLinnikGateFree

theorem paired_moment {B start : ℕ} {p q t : ℚ} {w1 w2 w3 state caps : List ℕ}
    (h1 : cap B p q (t/3) w1 ∧ w1.length=2^(B+1))
    (h2 : cap B p q (2*t/3) w2 ∧ w2.length=2^(B+1))
    (h3 : cap B p q t w3 ∧ w3.length=2^(B+1))
    (hd : dominated (pairedBody w3 (pairedStart B w1 w2) start) state)
    (hC : pairedCheck B w1 w2 w3 state caps=true)
    {j : ℕ} (hj : j<caps.length) :
    moment p q t (start+j) ≤ (caps[j]:ℝ) :=
  rounded_moment h1 h2 h3 (paired_batch h1.2 h2.2 h3.2 hd hC hj)

theorem shared_pair_moment {m start : ℕ} {base state caps : List ℕ} (hm : 0<m)
    (hb : rawCap 11 p q (1/60) base) (hL : base.length=4096)
    (hd : dominated (pairedBody (sharedPower (3*m) base)
      (pairedStart 11 (sharedPower m base) (sharedPower (2*m) base)) start) state)
    (hC : pairedCheck 11 (sharedPower m base) (sharedPower (2*m) base)
      (sharedPower (3*m) base) state caps=true)
    {j : ℕ} (hj : j<caps.length) :
    moment p q ((m:ℚ)/20) (start+j) ≤ (caps[j]:ℝ) := by
  obtain ⟨h1,h2,h3⟩ := shared_triplet hm hb hL
  exact paired_moment h1 h2 h3 hd hC hj

end GBLinnikDir6
#print axioms GBLinnikDir6.shared_pair_moment
