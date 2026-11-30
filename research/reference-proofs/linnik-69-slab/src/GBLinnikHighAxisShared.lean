import GBLinnikDir6HighPairMoment

namespace GBLinnikHighAxisShared
open GBLinnikGateFree GBLinnikDir6

theorem shared_cap {B m : ℕ} {p q : ℚ} {w : List ℕ} (hB : 2<2^(B+1))
    (hm : 0<m) (hpq : (p:ℝ)^2+(q:ℝ)^2=1)
    (hbase : rawCap B p q (1/60) w) (hLen : w.length=2^(B+1)) :
    cap B p q ((m:ℚ)/60) (sharedPower m w) ∧ (sharedPower m w).length=2^(B+1) := by
  have hC : cap B p q (1/60) w :=
    cap_fp_sound hB hpq (by norm_num) (by norm_num) hbase
  have h := cap_pow hC hLen (m-1)
  have he : (((m-1)+1:ℕ):ℚ)*(1/60)=(m:ℚ)/60 := by
    rw [show (m-1)+1=m by omega]
    ring
  rw [he] at h
  exact ⟨h,by simp [sharedPower,hLen]⟩

theorem shared_triplet {B m : ℕ} {p q : ℚ} {w : List ℕ} (hB : 2<2^(B+1))
    (hm : 0<m) (hpq : (p:ℝ)^2+(q:ℝ)^2=1)
    (hbase : rawCap B p q (1/60) w) (hLen : w.length=2^(B+1)) :
    (cap B p q (((m:ℚ)/20)/3) (sharedPower m w) ∧ (sharedPower m w).length=2^(B+1)) ∧
    (cap B p q (2*((m:ℚ)/20)/3) (sharedPower (2*m) w) ∧ (sharedPower (2*m) w).length=2^(B+1)) ∧
    (cap B p q ((m:ℚ)/20) (sharedPower (3*m) w) ∧ (sharedPower (3*m) w).length=2^(B+1)) := by
  have h1 := shared_cap hB hm hpq hbase hLen
  have h2 := shared_cap hB (show 0<2*m by omega) hpq hbase hLen
  have h3 := shared_cap hB (show 0<3*m by omega) hpq hbase hLen
  have he1 : ((m:ℚ)/20)/3 = (m:ℚ)/60 := by ring
  have he2 : 2*((m:ℚ)/20)/3 = ((2*m:ℕ):ℚ)/60 := by push_cast; ring
  have he3 : (m:ℚ)/20 = ((3*m:ℕ):ℚ)/60 := by push_cast; ring
  exact ⟨by simpa only [he1] using h1, by simpa only [he2] using h2,
    by simpa only [he3] using h3⟩

theorem shared_pair_moment {B m start : ℕ} {p q : ℚ} {base state caps : List ℕ}
    (hB : 2<2^(B+1)) (hm : 0<m) (hpq : (p:ℝ)^2+(q:ℝ)^2=1)
    (hb : rawCap B p q (1/60) base) (hL : base.length=2^(B+1))
    (hd : dominated (pairedBody (sharedPower (3*m) base)
      (pairedStart B (sharedPower m base) (sharedPower (2*m) base)) start) state)
    (hC : pairedCheck B (sharedPower m base) (sharedPower (2*m) base)
      (sharedPower (3*m) base) state caps=true)
    {j : ℕ} (hj : j<caps.length) :
    moment p q ((m:ℚ)/20) (start+j) ≤ (caps[j]:ℝ) := by
  obtain ⟨h1,h2,h3⟩ := shared_triplet hB hm hpq hb hL
  exact paired_moment h1 h2 h3 hd hC hj

#print axioms shared_pair_moment
end GBLinnikHighAxisShared
