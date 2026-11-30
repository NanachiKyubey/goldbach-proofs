import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundLinearProfiles
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundCentre
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundKernelCentre
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem shiftedProfileA_wf (a : RatQ) (i : ℕ) : (shiftedProfileA a i).WF := by
  unfold shiftedProfileA; split <;> apply RatQ.add_wf
theorem shiftedProfileB_wf (b : RatQ) (i : ℕ) : (shiftedProfileB b i).WF := by
  unfold shiftedProfileB; split <;> apply RatQ.add_wf

private theorem profile_log_upper_small {i : ℕ} (h1 : 1 ≤ i) (h4 : i ≤ 4) :
    logPosHi18 (2^i) (2^i-1) ≤ 2 * SW18 := by
  interval_cases i <;> decide +kernel

private theorem scale_frac {i : ℕ} (hi : i ≠ 0) :
    linearProfileScale i = (((2^i : ℕ) : ℝ)-1) / ((2^i : ℕ) : ℝ) := by
  simp only [linearProfileScale,hi,↓reduceIte,Nat.cast_pow,Nat.cast_ofNat,one_div_pow]
  field_simp

structure LinearProfileBounds (a b : RatQ) (i N : ℕ) : Prop where
  a_pos : 0 < (shiftedProfileA a i).val
  b_one : 1 ≤ (shiftedProfileB b i).val
  b_hi : (shiftedProfileB b i).val ≤ 10001
  lower : (shiftedProfileA a i).val ≤ Real.log (profileLinearM N i)
  upper : Real.log (profileLinearM N i) ≤ (shiftedProfileB b i).val
  norm : linearProfileScale i ^ 2 * (Real.log (N : ℝ) / (shiftedProfileB b i).val) ≤
    ((shiftedProfileNorm a i).to18Hi.toNat : ℝ)/(S18N : ℝ)

private theorem profile_num_ne {q : RatQ} (h : 0 < q.val) : q.num ≠ 0 := by
  intro hz; simp [RatQ.val,hz] at h

private theorem shiftedProfileNorm_bound {a : RatQ} {i : ℕ} (hi : i ≠ 0)
    (ha : a.WF) (ha0 : 0 < a.val) (hap : 0 < (shiftedProfileA a i).val) :
    linearProfileScale i ^ 2 * (a.val / min a.val (shiftedProfileA a i).val) ≤
      ((shiftedProfileNorm a i).to18Hi.toNat : ℝ)/(S18N:ℝ) := by
  let p := 2^i
  have hp2 : 2 ≤ p := Nat.le_self_pow (by omega) 2
  have hsv : linearProfileScale i = ((p:ℝ)-1)/(p:ℝ) := scale_frac hi
  let sc : RatQ := ⟨(p:ℤ)-1,p⟩
  have hsw : sc.WF := by change 0 < p; omega
  have hsc : sc.val = linearProfileScale i := by simp [sc,RatQ.val,hsv]
  let aP := shiftedProfileA a i
  have haw := shiftedProfileA_wf a i
  have hmin := RatQ.min_wf a aP ha haw
  have hmv : (a.min aP).val = min a.val aP.val := RatQ.min_val ha haw
  have hmvpos : 0 < (a.min aP).val := by rw [hmv]; exact lt_min ha0 hap
  have hnorm : (shiftedProfileNorm a i).val = linearProfileScale i^2 * (a.val / min a.val aP.val) := by
    simp only [shiftedProfileNorm,hi,↓reduceIte]
    rw [RatQ.div_val (RatQ.mul_wf _ _) hmin (profile_num_ne hmvpos),RatQ.mul_val (RatQ.mul_wf _ _) ha,RatQ.mul_val hsw hsw,hsc,hmv]; ring
  have hnwf : (shiftedProfileNorm a i).WF := by simp only [shiftedProfileNorm,hi,↓reduceIte]; apply RatQ.div_wf
  have hround' := RatQ.le_to18Hi hnwf
  have hz : ((shiftedProfileNorm a i).to18Hi : ℝ) ≤ ((shiftedProfileNorm a i).to18Hi.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat _
  rw [S18N_real_eq]
  apply le_trans _ (hround'.trans (div_le_div_of_nonneg_right hz SW18_real_pos.le))
  rw [hnorm]

private theorem profile_toNatHi_upper (q : RatQ) (hw : q.WF) :
    q.val ≤ (q.to18Hi.toNat:ℝ)/(S18N:ℝ) := by
  rw [S18N_real_eq]
  exact (RatQ.le_to18Hi hw).trans (div_le_div_of_nonneg_right
    (by exact_mod_cast Int.self_le_toNat q.to18Hi) SW18_real_pos.le)

private theorem profileNorm_zero_bound (a : RatQ) :
    1 ≤ ((shiftedProfileNorm a 0).to18Hi.toNat:ℝ)/(S18N:ℝ) := by
  let q : RatQ := ⟨1,1⟩
  have he : shiftedProfileNorm a 0 = q := rfl
  rw [he]
  have hw : q.WF := by change 0 < (1:ℕ); decide
  have hvq : q.val = 1 := by norm_num [q,RatQ.val]
  have h := profile_toNatHi_upper q hw
  rwa [hvq] at h

private theorem profile_zero_a (a : RatQ) (ha : a.WF) {i : ℕ} (h0 : i = 0) :
    (shiftedProfileA a i).val = a.val + 1/1000 := by
  let d : RatQ := ⟨1,1000⟩
  have hd : d.WF := by change 0 < (1000:ℕ); decide
  have hv : d.val = (1/1000:ℝ) := by norm_num [d,RatQ.val]
  unfold shiftedProfileA; rw [ite_eq_left h0,RatQ.add_val ha hd,hv]

private theorem profile_zero_b (b : RatQ) (hb : b.WF) {i : ℕ} (h0 : i = 0) :
    (shiftedProfileB b i).val = b.val + 1/1000 := by
  let d : RatQ := ⟨1,1000⟩
  have hd : d.WF := by change 0 < (1000:ℕ); decide
  have hv : d.val = (1/1000:ℝ) := by norm_num [d,RatQ.val]
  unfold shiftedProfileB; rw [ite_eq_left h0,RatQ.add_val hb hd,hv]

private theorem profile_zero_log {N : ℕ} (hN : 2 ≤ N) :
    Real.log (profileLinearM N 0) = Real.log N + 1/1000 := by
  have hnr : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [profileLinearM,show linearProfileScale 0 = 1 from rfl,one_mul,
      Real.log_mul hnr.ne' (Real.exp_pos _).ne',Real.log_exp]

private theorem profile_zero_assemble {a b : RatQ} {i N : ℕ} (ha42 : 42 ≤ a.val) (hb10 : b.val ≤ 10000)
    (haL : a.val ≤ Real.log N) (hLb : Real.log N ≤ b.val)
    (ha0 : (shiftedProfileA a i).val = a.val + 1/1000)
    (hb0 : (shiftedProfileB b i).val = b.val + 1/1000)
    (hM : Real.log (profileLinearM N i) = Real.log N + 1/1000)
    (he : linearProfileScale i = 1)
    (hn : 1 ≤ ((shiftedProfileNorm a i).to18Hi.toNat : ℝ)/(S18N:ℝ)) :
    LinearProfileBounds a b i N := by
  refine ⟨by linarith only [ha0,ha42],by linarith only [hb0,hLb,haL,ha42],by linarith only [hb0,hb10],
    by linarith only [ha0,hM,haL],by linarith only [hb0,hM,hLb],?_⟩
  apply le_trans _ hn
  rw [he,one_pow,one_mul,div_le_one (by linarith only [hb0,hLb,haL,ha42])]
  linarith only [hb0,hLb]

private theorem linearProfileBounds_zero {a b : RatQ} {N : ℕ}
    (ha : a.WF) (hb : b.WF) (ha42 : 42 ≤ a.val) (hb10 : b.val ≤ 10000)
    (hN : 2 ≤ N) (haL : a.val ≤ Real.log N) (hLb : Real.log N ≤ b.val) :
    LinearProfileBounds a b 0 N :=
  profile_zero_assemble ha42 hb10 haL hLb (profile_zero_a a ha rfl) (profile_zero_b b hb rfl)
    (profile_zero_log hN) rfl (profileNorm_zero_bound a)

private theorem linearProfileBounds_pos {a b : RatQ} {i N : ℕ} (hi : i ≤ 4)
    (h0 : i ≠ 0) (ha : a.WF) (hb : b.WF) (ha42 : 42 ≤ a.val) (hb10 : b.val ≤ 10000)
    (hN : 2 ≤ N) (haL : a.val ≤ Real.log N) (hLb : Real.log N ≤ b.val) :
    LinearProfileBounds a b i N := by
  let δ : RatQ := ⟨1,1000⟩
  have hd : δ.WF := by change 0 < (1000 : ℕ); decide
  have hv : δ.val = (1/1000 : ℝ) := by norm_num [δ,RatQ.val]
  have hnr : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs := linearProfileScale_pos i
  have hM : Real.log (profileLinearM N i) = Real.log N + (1/1000 : ℝ) + Real.log (linearProfileScale i) := by
    rw [profileLinearM,Real.log_mul (mul_pos hs hnr).ne' (Real.exp_pos _).ne', Real.log_mul hs.ne' hnr.ne',Real.log_exp]; ring
  let p := 2^i
  have hp2 : 2 ≤ p := by dsimp [p]; exact Nat.le_self_pow (by omega) 2
  have hp16 : p ≤ 16 := by dsimp [p]; exact Nat.pow_le_pow_right (by decide) hi
  have hp : (0:ℝ) < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hpm : ((p-1 : ℕ) : ℝ) = (p:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hp' : (0 : ℝ) < (p:ℝ)-1 := by
    have hpr : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp2
    linarith
  let lo : RatQ := ⟨-logPosHi18 p (p-1),SW18_NAT⟩
  let up : RatQ := ⟨-logPosLo18 p (p-1),SW18_NAT⟩
  have hlw : lo.WF := by change 0 < (1000000000000000000 : ℕ); decide
  have huw : up.WF := by change 0 < (1000000000000000000 : ℕ); decide
  have hsv : linearProfileScale i = ((p:ℝ)-1)/(p:ℝ) := scale_frac h0
  have hlog : Real.log (linearProfileScale i) = -Real.log ((p:ℝ)/((p-1:ℕ):ℝ)) := by
    rw [hsv,hpm,Real.log_div hp'.ne' hp.ne',Real.log_div hp.ne' hp'.ne']; ring
  have hlarge : p < (p-1)*2^200 := by
    have h1 : 1 ≤ p-1 := by omega
    have h2 := Nat.mul_le_mul_right (2^200) h1
    omega
  have hls := logPosHi18_sound (num:=p) (den:=p-1) (by omega) (by omega) hlarge
  have hus := logPosLo18_sound (num:=p) (den:=p-1) (by omega) (by omega) hlarge
  have hlv : lo.val = -(logPosHi18 p (p-1) : ℝ)/(SW18:ℝ) := by simp [lo,RatQ.val,SW18,SW18_NAT]
  have huv : up.val = -(logPosLo18 p (p-1) : ℝ)/(SW18:ℝ) := by simp [up,RatQ.val,SW18,SW18_NAT]
  have hl : lo.val ≤ Real.log (linearProfileScale i) := by rw [hlv,hlog,neg_div]; linarith
  have hu : Real.log (linearProfileScale i) ≤ up.val := by rw [huv,hlog,neg_div]; linarith
  have hsmall : (-2:ℝ) ≤ lo.val := by
    have hh : (logPosHi18 p (p-1) : ℝ) ≤ 2*(SW18:ℝ) := by exact_mod_cast profile_log_upper_small (by omega : 1 ≤ i) hi
    rw [hlv,le_div_iff₀ SW18_real_pos]; linarith
  have hup : up.val ≤ 0 := by rw [huv]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by exact_mod_cast logPosLo18_nonneg p (p-1))) SW18_real_pos.le
  have haP : (shiftedProfileA a i).val = (a.val + 1/1000) + lo.val := by
    simp only [shiftedProfileA,h0,↓reduceIte]; rw [RatQ.add_val (RatQ.add_wf _ _) hlw,RatQ.add_val ha hd,hv]
  have hbP : (shiftedProfileB b i).val = (b.val + 1/1000) + up.val := by
    simp only [shiftedProfileB,h0,↓reduceIte]; rw [RatQ.add_val (RatQ.add_wf _ _) huw,RatQ.add_val hb hd,hv]
  have hap : 0 < (shiftedProfileA a i).val := by linarith
  have hbp : 1 ≤ (shiftedProfileB b i).val := by linarith
  refine ⟨hap,hbp,by linarith,by linarith,by linarith,?_⟩
  apply le_trans _ (shiftedProfileNorm_bound h0 ha (by linarith) hap)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [div_le_iff₀ (by linarith),mul_comm]
  apply linearProfile_log_ratio hap (by linarith) haL (shift := 1/1000+Real.log (linearProfileScale i)) <;> linarith

theorem linearProfileBounds {a b : RatQ} {i N : ℕ} (hi : i ≤ 4)
    (ha : a.WF) (hb : b.WF) (ha42 : 42 ≤ a.val) (hb10 : b.val ≤ 10000)
    (hN : 2 ≤ N) (haL : a.val ≤ Real.log N) (hLb : Real.log N ≤ b.val) :
    LinearProfileBounds a b i N := by
  by_cases hz : i = 0
  · subst i; exact linearProfileBounds_zero ha hb ha42 hb10 hN haL hLb
  · exact linearProfileBounds_pos hi hz ha hb ha42 hb10 hN haL hLb

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
