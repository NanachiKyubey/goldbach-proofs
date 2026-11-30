import GBLinnikPureDir11OctBridge
import GBLinnikPureDir11OctCapBlock00
import GBLinnikPureDir11OctCapBlock01
import GBLinnikPureDir11OctCapBlock02
import GBLinnikPureDir11OctCapBlock03
import GBLinnikPureDir11OctCapBlock04
import GBLinnikPureDir11OctCapBlock05
import GBLinnikPureDir11OctCapBlock06
import GBLinnikPureDir11OctCapBlock07
import GBLinnikPureDir11OctCapBlock08
import GBLinnikPureDir11OctCapBlock09
import GBLinnikPureDir11OctCapBlock10
import GBLinnikPureDir11OctCapBlock11
import GBLinnikPureDir11OctCapBlock12
import GBLinnikPureDir11OctCapBlock13
import GBLinnikPureDir11OctCapBlock14
import GBLinnikPureDir11OctCapBlock15
import GBLinnikPureDir11OctCapBlock16
import GBLinnikPureDir11OctCapBlock17
import GBLinnikPureDir11OctCapBlock18
import GBLinnikPureDir11OctCapBlock19
import GBLinnikPureDir11OctCapBlock20
import GBLinnikPureDir11OctCapBlock21
import GBLinnikPureDir11OctCapBlock22
import GBLinnikPureDir11OctCapBlock23
import GBLinnikPureDir11OctCapBlock24
import GBLinnikPureDir11OctCapBlock25
import GBLinnikPureDir11OctCapBlock26
import GBLinnikPureDir11OctCapBlock27
import GBLinnikPureDir11OctCapBlock28
import GBLinnikPureDir11OctCapBlock29
import GBLinnikPureDir11OctCapBlock30
import GBLinnikPureDir11OctCapBlock31
import GBLinnikPureDir11OctCapBlock32
import GBLinnikPureDir11OctCapBlock33
import GBLinnikPureDir11OctCapBlock34
import GBLinnikPureDir11OctCapBlock35
import GBLinnikPureDir11OctCapBlock36
import GBLinnikPureDir11OctCapBlock37
import GBLinnikPureDir11OctCapBlock38
import GBLinnikPureDir11OctCapBlock39
import GBLinnikPureDir11OctCapBlock40
import GBLinnikPureDir11OctCapBlock41
import GBLinnikPureDir11OctCapBlock42
import GBLinnikPureDir11OctCapBlock43
import GBLinnikPureDir11OctCapBlock44
import GBLinnikPureDir11OctCapBlock45
import GBLinnikPureDir11OctCapBlock46
import GBLinnikPureDir11OctCapBlock47
import GBLinnikPureDir11OctCapBlock48
import GBLinnikPureDir11OctCapBlock49
import GBLinnikPureDir11OctCapBlock50
import GBLinnikPureDir11OctCapBlock51
import GBLinnikPureDir11OctCapBlock52
import GBLinnikPureDir11OctCapBlock53
import GBLinnikPureDir11OctCapBlock54
import GBLinnikPureDir11OctCapBlock55
import GBLinnikPureDir11OctCapBlock56
import GBLinnikPureDir11OctCapBlock57
import GBLinnikPureDir11OctCapBlock58
import GBLinnikPureDir11OctCapBlock59
import GBLinnikPureDir11OctCapBlock60
import GBLinnikPureDir11OctCapBlock61
import GBLinnikPureDir11OctCapBlock62
import GBLinnikPureDir11OctCapBlock63
open GBLinnikTransfer GBLinnikGateFree GBLinnikGateFree.Octant
namespace GBLinnikPureDir7.Wide11Oct
set_option maxHeartbeats 0
set_option maxRecDepth 50000

lemma hpq : (p:ℝ)^2+(q:ℝ)^2=1 := by norm_num [p,q]
theorem fixed_caps : ∀ j : Fin (2^(11+1)), octantWeightUsing p q (t/3) 512 Ttree j.val ≤ readPow W1 j := by
  apply caps_of_blocks
  intro s
  have h : s.val=0 ∨ s.val=1 ∨ s.val=2 ∨ s.val=3 ∨ s.val=4 ∨ s.val=5 ∨ s.val=6 ∨ s.val=7 ∨ s.val=8 ∨ s.val=9 ∨ s.val=10 ∨ s.val=11 ∨ s.val=12 ∨ s.val=13 ∨ s.val=14 ∨ s.val=15 ∨ s.val=16 ∨ s.val=17 ∨ s.val=18 ∨ s.val=19 ∨ s.val=20 ∨ s.val=21 ∨ s.val=22 ∨ s.val=23 ∨ s.val=24 ∨ s.val=25 ∨ s.val=26 ∨ s.val=27 ∨ s.val=28 ∨ s.val=29 ∨ s.val=30 ∨ s.val=31 ∨ s.val=32 ∨ s.val=33 ∨ s.val=34 ∨ s.val=35 ∨ s.val=36 ∨ s.val=37 ∨ s.val=38 ∨ s.val=39 ∨ s.val=40 ∨ s.val=41 ∨ s.val=42 ∨ s.val=43 ∨ s.val=44 ∨ s.val=45 ∨ s.val=46 ∨ s.val=47 ∨ s.val=48 ∨ s.val=49 ∨ s.val=50 ∨ s.val=51 ∨ s.val=52 ∨ s.val=53 ∨ s.val=54 ∨ s.val=55 ∨ s.val=56 ∨ s.val=57 ∨ s.val=58 ∨ s.val=59 ∨ s.val=60 ∨ s.val=61 ∨ s.val=62 ∨ s.val=63 := by omega
  rcases h with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> rw [e]
  · exact wideCapBlock00
  · exact wideCapBlock01
  · exact wideCapBlock02
  · exact wideCapBlock03
  · exact wideCapBlock04
  · exact wideCapBlock05
  · exact wideCapBlock06
  · exact wideCapBlock07
  · exact wideCapBlock08
  · exact wideCapBlock09
  · exact wideCapBlock10
  · exact wideCapBlock11
  · exact wideCapBlock12
  · exact wideCapBlock13
  · exact wideCapBlock14
  · exact wideCapBlock15
  · exact wideCapBlock16
  · exact wideCapBlock17
  · exact wideCapBlock18
  · exact wideCapBlock19
  · exact wideCapBlock20
  · exact wideCapBlock21
  · exact wideCapBlock22
  · exact wideCapBlock23
  · exact wideCapBlock24
  · exact wideCapBlock25
  · exact wideCapBlock26
  · exact wideCapBlock27
  · exact wideCapBlock28
  · exact wideCapBlock29
  · exact wideCapBlock30
  · exact wideCapBlock31
  · exact wideCapBlock32
  · exact wideCapBlock33
  · exact wideCapBlock34
  · exact wideCapBlock35
  · exact wideCapBlock36
  · exact wideCapBlock37
  · exact wideCapBlock38
  · exact wideCapBlock39
  · exact wideCapBlock40
  · exact wideCapBlock41
  · exact wideCapBlock42
  · exact wideCapBlock43
  · exact wideCapBlock44
  · exact wideCapBlock45
  · exact wideCapBlock46
  · exact wideCapBlock47
  · exact wideCapBlock48
  · exact wideCapBlock49
  · exact wideCapBlock50
  · exact wideCapBlock51
  · exact wideCapBlock52
  · exact wideCapBlock53
  · exact wideCapBlock54
  · exact wideCapBlock55
  · exact wideCapBlock56
  · exact wideCapBlock57
  · exact wideCapBlock58
  · exact wideCapBlock59
  · exact wideCapBlock60
  · exact wideCapBlock61
  · exact wideCapBlock62
  · exact wideCapBlock63

lemma caps : cap 11 p q (t/3) W1 ∧ cap 11 p q (2*t/3) W2 ∧ cap 11 p q t W3 := by
  have h1 : cap 11 p q (t/3) W1 :=
    cap_of_octant (by decide) (by decide) hpq (by norm_num [t]) (by norm_num [t]) tree4096_sound fixed_caps
  have h2 : cap 11 p q (2*t/3) W2 := by
    rw [show 2*t/3 = (((1+1:ℕ):ℚ)*(t/3)) by norm_num [t]]
    exact cap_pow h1 lenW1 1
  have h3 : cap 11 p q t W3 := by
    rw [show t = (((2+1:ℕ):ℚ)*(t/3)) by norm_num [t]]
    exact cap_pow h1 lenW1 2
  exact ⟨h1,h2,h3⟩
lemma Mlen : M.length=54 := by decide +kernel

lemma mNat (k : Fin 54) :
    beta*lambdaNum^(58+k.val) ≤ (M.getD k.val 0)*lambdaDen^(58+k.val) := by
  have hM : k.val < M.length := by rw [Mlen]; exact k.isLt
  have hR : k.val < (List.range 54).length := by simpa using k.isLt
  have hZ : k.val < (List.zipWith (fun i m => decide (beta * lambdaNum^(58+i) ≤ m * lambdaDen^(58+i))) (List.range 54) M).length := by simp [List.length_zipWith,hM,hR]
  have h := List.all_eq_true.mp hMAll
    ((List.zipWith (fun i m => decide (beta * lambdaNum^(58+i) ≤ m * lambdaDen^(58+i))) (List.range 54) M)[k.val])
    (List.getElem_mem hZ)
  rw [List.getElem_zipWith,List.getElem_range] at h
  simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hM] using of_decide_eq_true h

lemma Q_le_beta : Q ≤ beta := by
  unfold Q mu
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hmd).mpr
  have h := (Nat.cast_le (α:=ℝ)).mpr hCoeff
  simpa only [Nat.cast_mul,mul_comm] using h

theorem allMoments (k : Fin 54) :
    GBLinnikGateFree.moment p q t (82+k.val) ≤ (M.getD k.val 0 : ℝ) := by
  have h := cwMoment (58+k.val) caps.1 caps.2.1 caps.2.2
  have hdim : 58+k.val+n0 = 82+k.val := by have hn : n0=24 := rfl; omega
  rw [hdim] at h
  refine h.trans ((mul_le_mul_of_nonneg_left Q_le_beta (pow_nonneg hlam _)).trans ?_)
  unfold lam
  rw [div_pow,div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos hld _)).mpr
  have hh := (Nat.cast_le (α:=ℝ)).mpr (mNat k)
  simpa only [Nat.cast_mul,Nat.cast_pow,mul_comm,mul_assoc,mul_left_comm] using hh

end GBLinnikPureDir7.Wide11Oct
#print axioms GBLinnikPureDir7.Wide11Oct.allMoments
