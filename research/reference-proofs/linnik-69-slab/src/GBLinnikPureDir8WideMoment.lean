import GBLinnikPureDir8WideBridge
import GBLinnikPureDir8WideCapBlock00
import GBLinnikPureDir8WideCapBlock01
import GBLinnikPureDir8WideCapBlock02
import GBLinnikPureDir8WideCapBlock03
import GBLinnikPureDir8WideCapBlock04
import GBLinnikPureDir8WideCapBlock05
import GBLinnikPureDir8WideCapBlock06
import GBLinnikPureDir8WideCapBlock07
import GBLinnikPureDir8WideCapBlock08
import GBLinnikPureDir8WideCapBlock09
import GBLinnikPureDir8WideCapBlock10
import GBLinnikPureDir8WideCapBlock11
import GBLinnikPureDir8WideCapBlock12
import GBLinnikPureDir8WideCapBlock13
import GBLinnikPureDir8WideCapBlock14
import GBLinnikPureDir8WideCapBlock15
import GBLinnikPureDir8WideCapBlock16
import GBLinnikPureDir8WideCapBlock17
import GBLinnikPureDir8WideCapBlock18
import GBLinnikPureDir8WideCapBlock19
import GBLinnikPureDir8WideCapBlock20
import GBLinnikPureDir8WideCapBlock21
import GBLinnikPureDir8WideCapBlock22
import GBLinnikPureDir8WideCapBlock23
import GBLinnikPureDir8WideCapBlock24
import GBLinnikPureDir8WideCapBlock25
import GBLinnikPureDir8WideCapBlock26
import GBLinnikPureDir8WideCapBlock27
import GBLinnikPureDir8WideCapBlock28
import GBLinnikPureDir8WideCapBlock29
import GBLinnikPureDir8WideCapBlock30
import GBLinnikPureDir8WideCapBlock31
namespace GBLinnikPureDir7.Wide8
open GBLinnikTransfer GBLinnikGateFree

theorem fixed_dir7_caps :
    rawCap 9 p q (t/3) W1 ∧ rawCap 9 p q (2*t/3) W2 ∧ rawCap 9 p q t W3 := by
  apply caps_of_blocks
  intro s
  have h (k : Fin 32) :
      k.val=0 ∨ k.val=1 ∨ k.val=2 ∨ k.val=3 ∨ k.val=4 ∨ k.val=5 ∨ k.val=6 ∨ k.val=7 ∨
      k.val=8 ∨ k.val=9 ∨ k.val=10 ∨ k.val=11 ∨ k.val=12 ∨ k.val=13 ∨ k.val=14 ∨ k.val=15 ∨
      k.val=16 ∨ k.val=17 ∨ k.val=18 ∨ k.val=19 ∨ k.val=20 ∨ k.val=21 ∨ k.val=22 ∨ k.val=23 ∨
      k.val=24 ∨ k.val=25 ∨ k.val=26 ∨ k.val=27 ∨ k.val=28 ∨ k.val=29 ∨ k.val=30 ∨ k.val=31 := by omega
  rcases h s with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> rw [e]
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


lemma hpq : (p:ℝ)^2+(q:ℝ)^2=1 := by norm_num [p,q]

lemma caps : cap 9 p q (t/3) W1 ∧ cap 9 p q (2*t/3) W2 ∧ cap 9 p q t W3 := by
  obtain ⟨h1,h2,h3⟩ := fixed_dir7_caps
  exact ⟨cap_fp_sound (by decide) hpq (by norm_num [t]) (by norm_num [t]) h1,
    cap_fp_sound (by decide) hpq (by norm_num [t]) (by norm_num [t]) h2,
    cap_fp_sound (by decide) hpq (by norm_num [t]) (by norm_num [t]) h3⟩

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

end GBLinnikPureDir7.Wide8
#print axioms GBLinnikPureDir7.Wide8.allMoments
