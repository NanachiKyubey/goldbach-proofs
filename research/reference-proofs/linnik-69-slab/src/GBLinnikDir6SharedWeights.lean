import GBLinnikDir6HighLink

namespace GBLinnikDir6
open GBLinnikGateFree

def sharedPower (m : ℕ) (w : List ℕ) := w.map (powWeight (m-1))

theorem shared_cap {m : ℕ} {w : List ℕ} (hm : 0<m)
    (hbase : rawCap 11 p q (1/60) w) (hLen : w.length=4096) :
    cap 11 p q ((m:ℚ)/60) (sharedPower m w) ∧ (sharedPower m w).length=4096 := by
  have hC : cap 11 p q (1/60) w :=
    cap_fp_sound (by decide) (by norm_num [p,q]) (by norm_num) (by norm_num) hbase
  have h := cap_pow hC hLen (m-1)
  have he : (((m-1)+1:ℕ):ℚ)*(1/60)=(m:ℚ)/60 := by
    rw [show (m-1)+1=m by omega]
    ring
  rw [he] at h
  exact ⟨h,by simp [sharedPower,hLen]⟩

theorem shared_triplet {m : ℕ} {w : List ℕ} (hm : 0<m)
    (hbase : rawCap 11 p q (1/60) w) (hLen : w.length=4096) :
    (cap 11 p q (((m:ℚ)/20)/3) (sharedPower m w) ∧ (sharedPower m w).length=4096) ∧
    (cap 11 p q (2*((m:ℚ)/20)/3) (sharedPower (2*m) w) ∧ (sharedPower (2*m) w).length=4096) ∧
    (cap 11 p q ((m:ℚ)/20) (sharedPower (3*m) w) ∧ (sharedPower (3*m) w).length=4096) := by
  have h1 := shared_cap hm hbase hLen
  have h2 := shared_cap (show 0<2*m by omega) hbase hLen
  have h3 := shared_cap (show 0<3*m by omega) hbase hLen
  convert And.intro h1 (And.intro h2 h3) using 2 <;> push_cast <;> ring

end GBLinnikDir6
#print axioms GBLinnikDir6.shared_triplet
