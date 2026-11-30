import GBLinnikPureDir9WideBridge
import GBLinnikPureDir9WideCapBlock00
import GBLinnikPureDir9WideCapBlock01
import GBLinnikPureDir9WideCapBlock02
import GBLinnikPureDir9WideCapBlock03
import GBLinnikPureDir9WideCapBlock04
import GBLinnikPureDir9WideCapBlock05
import GBLinnikPureDir9WideCapBlock06
import GBLinnikPureDir9WideCapBlock07
import GBLinnikPureDir9WideCapBlock08
import GBLinnikPureDir9WideCapBlock09
import GBLinnikPureDir9WideCapBlock10
import GBLinnikPureDir9WideCapBlock11
import GBLinnikPureDir9WideCapBlock12
import GBLinnikPureDir9WideCapBlock13
import GBLinnikPureDir9WideCapBlock14
import GBLinnikPureDir9WideCapBlock15
import GBLinnikPureDir9WideCapBlock16
import GBLinnikPureDir9WideCapBlock17
import GBLinnikPureDir9WideCapBlock18
import GBLinnikPureDir9WideCapBlock19
import GBLinnikPureDir9WideCapBlock20
import GBLinnikPureDir9WideCapBlock21
import GBLinnikPureDir9WideCapBlock22
import GBLinnikPureDir9WideCapBlock23
import GBLinnikPureDir9WideCapBlock24
import GBLinnikPureDir9WideCapBlock25
import GBLinnikPureDir9WideCapBlock26
import GBLinnikPureDir9WideCapBlock27
import GBLinnikPureDir9WideCapBlock28
import GBLinnikPureDir9WideCapBlock29
import GBLinnikPureDir9WideCapBlock30
import GBLinnikPureDir9WideCapBlock31
namespace GBLinnikPureDir7.Wide9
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
    beta*lambdaNum^(42+k.val) ≤ (M.getD k.val 0)*lambdaDen^(42+k.val) := by
  have hM : k.val < M.length := by rw [Mlen]; exact k.isLt
  have hR : k.val < (List.range 54).length := by simpa using k.isLt
  have hZ : k.val < (List.zipWith (fun i m => decide (beta * lambdaNum^(42+i) ≤ m * lambdaDen^(42+i))) (List.range 54) M).length := by simp [List.length_zipWith,hM,hR]
  have h := List.all_eq_true.mp hMAll
    ((List.zipWith (fun i m => decide (beta * lambdaNum^(42+i) ≤ m * lambdaDen^(42+i))) (List.range 54) M)[k.val])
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
  have h := cwMoment (42+k.val) caps.1 caps.2.1 caps.2.2
  have hdim : 42+k.val+n0 = 82+k.val := by have hn : n0=40 := rfl; omega
  rw [hdim] at h
  refine h.trans ((mul_le_mul_of_nonneg_left Q_le_beta (pow_nonneg hlam _)).trans ?_)
  unfold lam
  rw [div_pow,div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos hld _)).mpr
  have hh := (Nat.cast_le (α:=ℝ)).mpr (mNat k)
  simpa only [Nat.cast_mul,Nat.cast_pow,mul_comm,mul_assoc,mul_left_comm] using hh

end GBLinnikPureDir7.Wide9
#print axioms GBLinnikPureDir7.Wide9.allMoments
