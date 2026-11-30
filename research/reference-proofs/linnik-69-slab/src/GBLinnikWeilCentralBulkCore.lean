import GBLinnikWeilCentralFirstCell
import GBLinnikWeilFastExp
import GBLinnikWeilBracketEnclosure

open Set Finset
namespace GBLinnikWeilCentralBulk
open GBLinnikWeilCentralGrid GBLinnikWeilCentralFirstCell GBLinnikWeilTailMassNumerical
open GBLinnikWeilAtanCertificate GBLinnikWeilJointShape GBLinnikWeilBracketEnclosure
open GBLinnikWeilExponentialTail GBLinnikWeilJointIntervals GBLinnikWeilFastExp

def low (r : ℚ) : ℚ := down ((707/500)*(GBLinnikWeilFastExp.bounds (-piHi*r/2)).1)
def x (k : ℕ) : ℚ := k*(3/50)
def p (k i : ℕ) : ℚ := max (mesh (i+1)-x k) (x (k+1)-mesh i)
def q (k i : ℕ) : ℚ := x (k+1)+mesh (i+1)
def cLo (k : ℕ) : ℚ :=
  down ((∑ i ∈ range 36, D i*(L i*(low (p k i)+low (q k i))))/(2*piHi))
def wLo (k : ℕ) : ℚ := down (wMin ((x (k+1))*V))
def damp (k : ℕ) : ℚ := [1414212,1298429,1212636,1150094,1105150,1073235,1050783,1035101,
    1024206,1016665,1011460,1007874][k]?.getD 1000000 / 1000000
def gHi (k : ℕ) : ℚ := up (2*(GBLinnikWeilFastExp.bounds (-piLo*x k/2)).2/damp k)

theorem low_spec {U : ℝ} (hU : 0 ≤ U) {r : ℚ}
    (hr : 0 ≤ r) (he : |-piHi*r/2| ≤ 32) : (low r:ℝ) ≤ maxJoint U (r:ℝ) := by
  have hrR : 0 ≤ (r:ℝ) := by exact_mod_cast hr
  have hAt := (GBLinnikWeilFastExp.bounds_spec he).1
  have hMon : Real.exp (((-piHi*r/2:ℚ):ℝ)) ≤ Real.exp (-Real.pi*(r:ℝ)/2) := by
    apply Real.exp_le_exp.mpr
    push_cast
    have h := mul_le_mul_of_nonneg_right piH hrR
    linarith
  have h := mul_le_mul_of_nonneg_left (hAt.trans hMon) (show 0 ≤ (707/500:ℝ) by norm_num)
  have hrnd := (Rat.cast_le (K:=ℝ)).mpr (down_le ((707/500)*
    (GBLinnikWeilFastExp.bounds (-piHi*r/2)).1))
  push_cast at hrnd
  exact hrnd.trans (h.trans (joint0_lower hU hrR))

theorem static_L {i : ℕ} (hi : i < 36) {s : ℝ}
    (hs : s ∈ Icc (mesh i:ℝ) (mesh (i+1):ℝ)) : (L i:ℝ) ≤ W s := by
  obtain ⟨hr,hr',hex,hend,_,_,_,_,_,_,_⟩ := safe_all i (mem_range.mpr hi)
  have hLw := (Rat.cast_le (K:=ℝ)).mpr (fromR_le (wMin (mesh (i+1)*V)))
  have hwm := wMin_spec hr hr' hex
  have heq : ((mesh (i+1)*V:ℚ):ℝ)/(V:ℝ) = (mesh (i+1):ℝ) := by
    rw [Rat.cast_mul]
    exact mul_div_cancel_right₀ _ (by norm_num [V])
  rw [heq] at hwm
  have hend' : (mesh (i+1):ℝ) ≤ 3*Real.pi/(V:ℝ) := by
    apply (le_div_iff₀ (by norm_num [V])).2
    have h := (Rat.cast_le (K:=ℝ)).mpr hend
    push_cast at h
    linarith only [h,piL]
  have hm (j : ℕ) : 0 ≤ (mesh j:ℝ) := by
    have h := mesh_mono (Nat.zero_le j)
    norm_num [mesh] at h ⊢
    linarith
  exact (hLw.trans hwm).trans (GBLinnikMinorWeilCos.weilHatWidth_first_lobe _ (by norm_num [V])
    ⟨(hm i).trans hs.1,hs.2.trans hend'⟩ ⟨hm (i+1),hend'⟩ hs.2)

def pairOK (k i : ℕ) : Prop :=
  0 ≤ p k i ∧ |-piHi*p k i/2| ≤ 32 ∧ 0 ≤ low (p k i) ∧
  0 ≤ q k i ∧ |-piHi*q k i/2| ≤ 32 ∧ 0 ≤ low (q k i)
instance (k i : ℕ) : Decidable (pairOK k i) := by unfold pairOK; infer_instance

def rowOK (k : ℕ) : Prop :=
  let a := x k
  let b := x (k+1)
  let ar := -piLo*a/2
  let dr := -2*piHi*a
  0 ≤ a ∧ 2*a^2 ≤ 1 ∧
  |ar| ≤ 32 ∧ |dr| ≤ 32 ∧ 0 < damp k ∧ (damp k)^2 ≤ 1+(GBLinnikWeilFastExp.bounds dr).1 ∧
  0 ≤ b*V ∧ b*V ≤ 10 ∧ (b*V < piLo ∨ piHi < b*V) ∧ b*V ≤ 3*piLo ∧
  0 ≤ cLo k ∧ gHi k-(21/100)*wLo k ≤ (128/125)*cLo k
instance (k : ℕ) : Decidable (rowOK k) := by unfold rowOK; infer_instance

theorem conv_spec {U t : ℝ} (hU : 0 ≤ U) {k : ℕ}
    (ha : 0 ≤ x k) (ht : t ∈ Icc (x k:ℝ) (x (k+1):ℝ))
    (hh : ∀ i ∈ range 36, pairOK k i) (hc : 0 ≤ cLo k) :
    (cLo k:ℝ) ≤ conv U t := by
  have haR : 0 ≤ (x k:ℝ) := by exact_mod_cast ha
  have hn : (cLo k:ℝ)*(2*Real.pi) ≤
      ∑ i ∈ range 36, (D i:ℝ)*((L i:ℝ)*((low (p k i):ℝ)+(low (q k i):ℝ))) := by
    have hcR : 0 ≤ (cLo k:ℝ) := by exact_mod_cast hc
    have hπ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left piH (by norm_num : 0≤(2:ℝ))) hcR
    refine hπ.trans ?_
    apply (le_div_iff₀ (by norm_num [piHi])).1
    have hr := (Rat.cast_le (K:=ℝ)).mpr (down_le
      ((∑ i ∈ range 36, D i*(L i*(low (p k i)+low (q k i))))/(2*piHi)))
    push_cast at hr
    exact hr
  refine ((le_div_iff₀ (by positivity)).2 hn).trans ?_
  apply iv_data_cell hU haR ht (x:=fun i => (mesh i:ℝ))
    mesh_mono (by norm_num [mesh]) (fun i => (L i:ℝ)) (fun i => (low (p k i):ℝ))
      (fun i => (low (q k i):ℝ)) (fun i => (D i:ℝ))
  · intro i hi
    exact_mod_cast (safe_all i (mem_range.mpr hi)).2.2.2.2.2.2.2.2.1
  · intro i hi; exact_mod_cast (hh i (mem_range.mpr hi)).2.2.1
  · intro i hi; exact_mod_cast (hh i (mem_range.mpr hi)).2.2.2.2.2
  · intro i hi s hs; exact static_L hi hs
  · intro i hi
    obtain ⟨h₁,h₂,_,_,_,_⟩ := hh i (mem_range.mpr hi)
    simpa only [p,Rat.cast_max,Rat.cast_sub] using low_spec hU h₁ h₂
  · intro i hi
    obtain ⟨_,_,_,h₁,h₂,_⟩ := hh i (mem_range.mpr hi)
    simpa only [q,Rat.cast_add] using low_spec hU h₁ h₂
  · intro i hi
    simp [D]

theorem row_spec {U t : ℝ} (hU : 0 ≤ U) {k : ℕ}
    (ht : t ∈ Icc (x k:ℝ) (x (k+1):ℝ)) (hr : rowOK k) (hp : ∀ i ∈ range 36, pairOK k i) :
    G U t ≤ (21/100:ℝ)*W t + (128/125:ℝ)*conv U t := by
  obtain ⟨ha,hs,hA,hD,hd,hds,hb,hb',hex,hbend,hc,hcheck⟩ := hr
  have haR : 0 ≤ (x k:ℝ) := by exact_mod_cast ha
  have hsR : 2*(x k:ℝ)^2 ≤ 1 := by exact_mod_cast hs
  have hdR : 0 < (damp k:ℝ) := by exact_mod_cast hd
  have hA' := (GBLinnikWeilFastExp.bounds_spec hA).2
  have hD' := (GBLinnikWeilFastExp.bounds_spec hD).1
  have hds' := (Rat.cast_le (K:=ℝ)).mpr hds
  push_cast at hA' hD' hds'
  have hDen := denominator_enclosure haR piH hD' hdR.le hds'
  have hAeq : -(piLo:ℝ)*(x k:ℝ)/2 = -((piLo:ℝ)/2*(x k:ℝ)) := by ring
  rw [hAeq] at hA'
  have hNum := numerator_enclosure (b:=0) haR (aL:=0) (aH:=0) (by simp) (by simp) piL
    (by simpa only [sub_zero,neg_mul] using hA')
    (by simpa only [add_zero,neg_mul] using hA')
  have hNum' : num (Real.pi/2) (x k:ℝ) ≤
      2 * ((GBLinnikWeilFastExp.bounds (-piLo*x k/2)).2:ℝ) := by
    simpa [two_mul] using hNum
  have hG := max_joint_small hU haR hsR hNum' hdR hDen
  have hg := (Rat.cast_le (K:=ℝ)).mpr
    (le_up (2*(GBLinnikWeilFastExp.bounds (-piLo*x k/2)).2/damp k))
  push_cast at hg
  have hw := wMin_spec hb hb' hex
  have he : ((x (k+1)*V:ℚ):ℝ)/(V:ℝ) = (x (k+1):ℝ) := by
    rw [Rat.cast_mul]
    exact mul_div_cancel_right₀ _ (by norm_num [V])
  rw [he] at hw
  have hw' : (wLo k:ℝ) ≤ W (x (k+1):ℝ) :=
    ((Rat.cast_le (K:=ℝ)).mpr (down_le (wMin (x (k+1)*V)))).trans hw
  have hbend' : (x (k+1):ℝ) ≤ 3*Real.pi/(V:ℝ) := by
    apply (le_div_iff₀ (by norm_num [V])).2
    have h := (Rat.cast_le (K:=ℝ)).mpr hbend
    push_cast at h
    linarith only [h,piL]
  have hcheck' := (Rat.cast_le (K:=ℝ)).mpr hcheck
  push_cast at hcheck'
  exact cell_majorant hU haR ht (by norm_num) (by norm_num) (hG.trans hg)
    (conv_spec hU ha ht hp hc) (lower_w_at_right_endpoint haR ht hbend' hw') hcheck'

#print axioms row_spec
end GBLinnikWeilCentralBulk
