import GBLinnikWeilCentralGrid
import GBLinnikWeilExpCertificate
open Set Finset MeasureTheory
namespace GBLinnikWeilCentralFirstCell
open GBLinnikWeilCentralGrid GBLinnikWeilJointShape GBLinnikWeilEndpoint GBLinnikWeilOrdinate
open GBLinnikWeilTailMassNumerical GBLinnikWeilAtanCertificate
open GBLinnikWeilExpCertificate

def mesh : ℕ → ℚ := fun i => i*((471/50)/36)/V
def fromR (q : ℚ) : ℚ := (⌊100000000*q⌋:ℤ)/100000000
def lowerJoint (r : ℚ) : ℚ :=
  fromR ((707/500)*(GBLinnikWeilExpCertificate.bounds (-piHi*r/2) 12 4).1)
def A : ℚ := 0
def B : ℚ := 3/50
def L (i : ℕ) : ℚ := fromR (wMin ((mesh (i+1))*V))
def P (i : ℕ) : ℚ := lowerJoint (max (mesh (i+1)-A) (B-mesh i))
def N (i : ℕ) : ℚ := lowerJoint (B+mesh (i+1))
def D (i : ℕ) : ℚ := mesh (i+1)-mesh i

theorem fromR_le (q : ℚ) : fromR q ≤ q := by
  unfold fromR
  exact (div_le_iff₀ (by norm_num)).2 (by rw [mul_comm]; exact Int.floor_le _)

theorem joint0_lower {U T : ℝ} (hU : 0 ≤ U) (hT : 0 ≤ T) :
    (707/500:ℝ)*Real.exp (-Real.pi*T/2) ≤ maxJoint U T := by
  have hR : (707/500:ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have harg : 0 ≤ Real.pi*T := mul_nonneg Real.pi_pos.le hT
  have hC : Real.cosh (Real.pi*T) ≤ Real.exp (Real.pi*T) := by
    rw [Real.cosh_eq]
    have h := Real.exp_le_exp.mpr (show -(Real.pi*T) ≤ Real.pi*T by linarith)
    linarith
  have h : Real.sqrt 2 * Real.exp (-Real.pi*T/2) ≤ Real.sqrt (2/Real.cosh (Real.pi*T)) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
    have hh : (↑(2:ℕ):ℝ)*(-Real.pi*T/2) = -(Real.pi*T) := by norm_num; ring
    rw [hh,Real.exp_neg]
    simpa [div_eq_mul_inv] using div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
      (Real.cosh_pos _) hC
  apply (mul_le_mul_of_nonneg_right hR (Real.exp_nonneg _)).trans
  apply h.trans
  have hm := joint_le_maxJoint (U:=U) (u:=0) (T:=T) le_rfl hU
  simpa [joint,jointLog] using hm

theorem lowerJoint_spec {U : ℝ} (hU : 0 ≤ U) {r : ℚ}
    (hr : 0 ≤ r) (he : |-piHi*r/2| ≤ 4) : (lowerJoint r:ℝ) ≤ maxJoint U (r:ℝ) := by
  have hrR : 0 ≤ (r:ℝ) := by exact_mod_cast hr
  have hAt := (GBLinnikWeilExpCertificate.bounds_spec
    (m:=4) (n:=12) (by decide) he (by decide)).1
  have hMon : Real.exp (((-piHi*r/2:ℚ):ℝ)) ≤ Real.exp (-Real.pi*(r:ℝ)/2) := by
    apply Real.exp_le_exp.mpr
    push_cast
    have h := mul_le_mul_of_nonneg_right piH hrR
    linarith
  have h := mul_le_mul_of_nonneg_left (hAt.trans hMon) (show 0 ≤ (707/500:ℝ) by norm_num)
  have hrnd := (Rat.cast_le (K:=ℝ)).mpr (fromR_le ((707/500)*
    (GBLinnikWeilExpCertificate.bounds (-piHi*r/2) 12 4).1))
  have h' := h.trans (joint0_lower hU hrR)
  push_cast at hrnd
  exact hrnd.trans h'
  
theorem zero_upper {U : ℝ} (hU : 0 ≤ U) : maxJoint U 0 ≤ (283/200:ℝ) := by
  apply csSup_le (s:=joint 0 '' Icc 0 U) ⟨joint 0 0,⟨0,⟨le_rfl,hU⟩,rfl⟩⟩
  rintro z ⟨u,hu,rfl⟩
  unfold joint jointLog
  simp only [zero_mul,mul_zero,Real.cosh_zero,Real.log_one,div_one,zero_sub]
  have hL : 0 ≤ Real.log (1+u^2) := Real.log_nonneg (by nlinarith [sq_nonneg u])
  have he : Real.exp (-(1/4*Real.log (1+u^2))) ≤ 1 := by
    calc
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hr : Real.sqrt 2 ≤ (283/200:ℝ) := (Real.sqrt_le_iff).2 (by norm_num)
  exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) he).trans hr

def safe (i : ℕ) : Prop :=
  let r := mesh (i+1)*V
  let tp := max (mesh (i+1)-A) (B-mesh i)
  let tn := B + mesh (i+1)
  0 ≤ r ∧ r ≤ 10 ∧ (r < piLo ∨ piHi < r) ∧
    mesh (i+1)*V ≤ 3*piLo ∧ 0 ≤ tp ∧ |-piHi*tp/2| ≤ 4 ∧
    0 ≤ tn ∧ |-piHi*tn/2| ≤ 4 ∧ 0 ≤ L i ∧ 0 ≤ P i ∧ 0 ≤ N i

instance (i : ℕ) : Decidable (safe i) := by unfold safe; infer_instance

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem safe_all : ∀ i ∈ range 36, safe i := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sum_checked : (638/1000:ℚ)*(2*piHi) ≤ ∑ i ∈ range 36, D i*(L i*(P i+N i)) := by
  decide +kernel

theorem mesh_mono : Monotone (fun i => (mesh i:ℝ)) := by
  intro i j hij
  unfold mesh
  push_cast
  gcongr; norm_num [V]

theorem first_conv {U T : ℝ} (hU : 0 ≤ U) (hT : T ∈ Icc (0:ℝ) (3/50)) :
    (638/1000:ℝ) ≤ conv U T := by
  have hd : (638/1000:ℝ)*(2*Real.pi) ≤
      (∑ i ∈ range 36, (D i:ℝ)*((L i:ℝ)*((P i:ℝ)+(N i:ℝ)))) := by
    have hπ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left piH (show 0 ≤ (2:ℝ) by norm_num))
      (show 0 ≤ (638/1000:ℝ) by norm_num)
    have h := (Rat.cast_le (K:=ℝ)).mpr sum_checked
    push_cast at h
    exact hπ.trans h
  refine ((le_div_iff₀ (by positivity)).2 hd).trans ?_
  have hT' : T ∈ Icc (A:ℝ) (B:ℝ) := by simpa [A,B] using hT
  apply iv_data_cell hU (by norm_num [A]) hT' (x:=fun i => (mesh i:ℝ))
    mesh_mono (by norm_num [mesh]) (fun i => (L i:ℝ)) (fun i => (P i:ℝ))
      (fun i => (N i:ℝ)) (fun i => (D i:ℝ))
  · intro i hi
    exact_mod_cast (safe_all i (mem_range.mpr hi)).2.2.2.2.2.2.2.2.1
  · intro i hi
    exact_mod_cast (safe_all i (mem_range.mpr hi)).2.2.2.2.2.2.2.2.2.1
  · intro i hi
    exact_mod_cast (safe_all i (mem_range.mpr hi)).2.2.2.2.2.2.2.2.2.2
  · intro i hi s hs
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
    apply (hLw.trans hwm).trans
    apply GBLinnikMinorWeilCos.weilHatWidth_first_lobe _ (by norm_num [V]) _ _ hs.2
    · exact ⟨(hm i).trans hs.1, hs.2.trans hend'⟩
    · exact ⟨hm (i+1),hend'⟩
  · intro i hi
    obtain ⟨_,_,_,_,hp,he,_,_,_,_,_⟩ := safe_all i (mem_range.mpr hi)
    simpa only [P, Rat.cast_max,Rat.cast_sub] using lowerJoint_spec hU hp he
  · intro i hi
    obtain ⟨_,_,_,_,_,_,hp,he,_,_,_⟩ := safe_all i (mem_range.mpr hi)
    simpa only [N,Rat.cast_add] using lowerJoint_spec hU hp he
  · intro i hi
    simp [D]

theorem W_at_first_b : (3634/1000:ℝ) ≤ W (3/50) := by
  let r : ℚ := (3/50)*V
  have hh := wMin_spec (r:=r) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hr : (r:ℝ)/(V:ℝ) = 3/50 := by norm_num [r,V]
  rw [hr] at hh
  have H := ((Rat.cast_le (K:=ℝ)).mpr (show (3634/1000:ℚ) ≤ wMin r by decide +kernel)).trans hh
  push_cast at H
  exact H

theorem actual_first_cell {U T : ℝ} (hU : 0 ≤ U) (hT : T ∈ Icc (0:ℝ) (3/50)) :
    G U T ≤ (21/100:ℝ)*W T + (128/125:ℝ)*conv U T := by
  apply cell_majorant hU (by norm_num) hT (by norm_num) (by norm_num)
    (zero_upper hU) (first_conv hU hT)
    (lower_w_at_right_endpoint (by norm_num) hT (by
      apply (le_div_iff₀ (by norm_num [V])).2
      have h := piL
      norm_num [V,piLo] at h ⊢
      linarith) W_at_first_b)
  norm_num

#print axioms actual_first_cell
#print axioms joint0_lower
#print axioms lowerJoint_spec
#print axioms zero_upper
end GBLinnikWeilCentralFirstCell
