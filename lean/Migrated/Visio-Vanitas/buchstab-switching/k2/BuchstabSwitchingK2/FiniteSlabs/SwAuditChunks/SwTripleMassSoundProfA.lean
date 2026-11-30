import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundTableA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundStripsA

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of `evalProfileFast`, `evalCellProfs` & `groupCentreFromProfs` (`SwTripleMassSoundProf`)

Imports ONLY `SwTripleMassSoundTableA` and `SwTripleMassSoundStripsA`, parameterized on an
abstract `rt : RTable` satisfying `RRevOrdered` + `RTableRowSteps` + `RTableQuadEnvSteps`.

Sections:
1. Analytic envelopes (`quadB0Env`, `quadB1Env`, `keptQuadEnv`, `keptEnv`, `RTableQuadEnvSteps`),
   monotonicity, `keptBoundNat18` specialization, and inner `s`-sum reduction.
2. Pointer zipper invariants (`rowAtRev_drop_eq`, `RevPtrOk`, `RevPtrSpOk`, `FwdPtrOk`)
   and per-`q`-bin bounds (`diagS_sound`, `offS_sound`).
3. Outer `loopJ` induction (`evalProfileFast_sound`).
4. Per-group sharp centre extraction (`groupSharpFromProf_sound`,
   `evalCellProfs_groupCentreFromProfs_sound_of_rtable`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

noncomputable section

private lemma ratQ_num_ne_zero_of_pos {q : RatQ} (hq : 0 < q.val) : q.num ≠ 0 := by
  intro h0
  unfold RatQ.val at hq
  rw [h0] at hq
  simp at hq

private lemma ratQ_to18Lo_sound {q : RatQ} (hq : q.WF) :
    (q.to18Lo : ℝ) / (SW18 : ℝ) ≤ q.val := by
  unfold RatQ.to18Lo RatQ.val
  have hne : q.den ≠ 0 := hq.ne'
  simp only [beq_iff_eq, hne, ↓reduceIte]
  have hd : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr hq
  have hS : (0 : ℝ) < (SW18 : ℝ) := by unfold SW18; positivity
  rw [div_le_div_iff₀ hS hd]
  have hdZ : (0 : ℤ) < (q.den : ℤ) := Int.natCast_pos.mpr hq
  have hfl : ((q.num * SW18) / (q.den : ℤ)) * (q.den : ℤ) ≤ q.num * SW18 :=
    Int.ediv_mul_le (q.num * SW18) hdZ.ne'
  have hflR : (((q.num * SW18) / (q.den : ℤ) : ℤ) : ℝ) * (q.den : ℝ) ≤ (q.num : ℝ) * (SW18 : ℝ) := by
    exact_mod_cast hfl
  linarith

private lemma ratQ_to18Hi_sound {q : RatQ} (hq : q.WF) :
    q.val ≤ (q.to18Hi : ℝ) / (SW18 : ℝ) := by
  unfold RatQ.to18Hi RatQ.val
  have hne : q.den ≠ 0 := hq.ne'
  simp only [beq_iff_eq, hne, ↓reduceIte]
  have hd : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr hq
  have hS : (0 : ℝ) < (SW18 : ℝ) := by unfold SW18; positivity
  rw [div_le_div_iff₀ hd hS]
  have hdZ : (0 : ℤ) < (q.den : ℤ) := Int.natCast_pos.mpr hq
  have hce : q.num * SW18 ≤ ceilDiv (q.num * SW18) (q.den : ℤ) * (q.den : ℤ) := by
    unfold ceilDiv
    cases hqn : q.num * SW18 with
    | ofNat nn =>
      obtain ⟨dd, hdd⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
      rw [hdd]
      change (nn : ℤ) ≤ (((nn + dd) / (dd + 1)) : ℤ) * ((dd + 1 : ℕ) : ℤ)
      have hdiv : nn ≤ ((nn + dd) / (dd + 1)) * (dd + 1) := by
        have h1 := Nat.div_add_mod (nn + dd) (dd + 1)
        have h2 := Nat.mod_lt (nn + dd) (Nat.succ_pos dd)
        lia
      exact_mod_cast hdiv
    | negSucc nn =>
      have h1 := Int.ediv_mul_le (-(Int.negSucc nn)) hdZ.ne'
      lia
  have hceR : (q.num : ℝ) * (SW18 : ℝ) ≤ ((ceilDiv (q.num * SW18) (q.den : ℤ) : ℤ) : ℝ) * (q.den : ℝ) := by
    exact_mod_cast hce
  linarith

/-! ## Section 1: Analytic Envelopes, `RTableQuadEnvSteps`, and Inner `s`-Sum Reduction -/

/-- Analytic `.quad` leading envelope bounded by `stepRRowQuad`'s `b0 = p1.2 - p2.1`. -/
def quadB0Env (r : ℝ) : ℝ :=
  (nppMainHi 1 r + nppErr 1 r) - max 0 (nppMainLo 2 r - nppErr 2 r)

/-- Analytic `.quad` `1/b` correction envelope bounded by `stepRRowQuad`'s `b1I`. -/
def quadB1Env (r : ℝ) : ℝ :=
  ((nppMainHi 3 r + nppErr 3 r) - max 0 (nppMainLo 2 r - nppErr 2 r)) +
  ((nppMainHi 4 r + nppErr 4 r) - max 0 (nppMainLo 3 r - nppErr 3 r)) / 2 +
  ((nppMainHi 5 r + nppErr 5 r) - max 0 (nppMainLo 4 r - nppErr 4 r)) / 3 +
  ((nppMainHi 6 r + nppErr 6 r) - max 0 (nppMainLo 5 r - nppErr 5 r)) / 4

/-- Combined `.quad` kept-moment analytic envelope at parameter `b` and cutoff `r`. -/
def keptQuadEnv (b r : ℝ) : ℝ :=
  quadB0Env r + (1 / b) * quadB1Env r

/-- Unified kept-moment analytic envelope for `.linear` (`klExact`) and `.quad` (`keptQuadEnv`). -/
def keptEnv (isLin : Bool) (b r : ℝ) : ℝ :=
  if isLin then klExact r else keptQuadEnv b r

/-- Analytic-envelope strengthening of `pk0_step` / `pk1_step` in `.quad` mode (`isLin = false`),
    directly proved from `normPrimePowerNat18_sound` (`hp1..hp6`). -/
structure RTableQuadEnvSteps (fsiR kStart kCur : ℕ) (revRows : List RRow) : Prop where
  pk0_env : ∀ k, kStart ≤ k → k ≤ kCur →
    let p := rowAtRev kCur revRows (k - 1); let r := rowAtRev kCur revRows k
    let rLo : ℝ := ((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)
    p.pk0 ≤ r.pk0 ∧ binSurrMass fsiR k * quadB0Env rLo ≤ ((r.pk0 - p.pk0 : ℕ) : ℝ) / (S18N : ℝ)
  pk1_env : ∀ k, kStart ≤ k → k ≤ kCur →
    let p := rowAtRev kCur revRows (k - 1); let r := rowAtRev kCur revRows k
    let rLo : ℝ := ((k - 1 : ℕ) : ℝ) / (fsiR : ℝ)
    p.pk1Pos ≤ r.pk1Pos ∧ p.pk1Neg ≤ r.pk1Neg ∧
    binSurrMass fsiR k * quadB1Env rLo ≤
      (((r.pk1Pos - p.pk1Pos : ℕ) : ℝ) - ((r.pk1Neg - p.pk1Neg : ℕ) : ℝ)) / (S18N : ℝ)

private lemma nat_telescope_Ioc_prof {f : ℕ → ℕ} {k1 k2 : ℕ}
    (hk12 : k1 ≤ k2) (hmono : ∀ m, k1 < m → m ≤ k2 → f (m - 1) ≤ f m) :
    f k1 ≤ f k2 ∧ f k2 - f k1 = ∑ m ∈ Finset.Ioc k1 k2, (f m - f (m - 1)) := by
  induction k2 with
  | zero =>
    have : k1 = 0 := by lia
    subst this; simp
  | succ m ih =>
    by_cases heq : k1 = m + 1
    · subst heq; simp
    · have hk1m : k1 ≤ m := by lia
      have hprev := ih hk1m (fun j hj1 hj2 => hmono j hj1 (by lia))
      have hstep : f m ≤ f (m + 1) := hmono (m + 1) (by lia) le_rfl
      have hIoc : Finset.Ioc k1 (m + 1) = insert (m + 1) (Finset.Ioc k1 m) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; lia
      rw [hIoc, Finset.sum_insert (by simp), Nat.add_sub_cancel]
      refine ⟨hprev.1.trans hstep, ?_⟩
      lia

theorem RTableQuadEnvSteps.range_sums {fsiR kStart kCur : ℕ} {revRows : List RRow}
    (h : RTableQuadEnvSteps fsiR kStart kCur revRows)
    {k1 k2 : ℕ} (hk1 : kStart - 1 ≤ k1) (hk12 : k1 ≤ k2) (hk2 : k2 ≤ kCur) :
    let r1 := rowAtRev kCur revRows k1; let r2 := rowAtRev kCur revRows k2
    let rLo : ℕ → ℝ := fun m => ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)
    ∑ m ∈ Finset.Ioc k1 k2, binSurrMass fsiR m * quadB0Env (rLo m) ≤
      ((r2.pk0 - r1.pk0 : ℕ) : ℝ) / (S18N : ℝ) ∧
    ∑ m ∈ Finset.Ioc k1 k2, binSurrMass fsiR m * quadB1Env (rLo m) ≤
      (((r2.pk1Pos - r1.pk1Pos : ℕ) : ℝ) - ((r2.pk1Neg - r1.pk1Neg : ℕ) : ℝ)) / (S18N : ℝ) := by
  have hpk0 := (nat_telescope_Ioc_prof (f := fun m => (rowAtRev kCur revRows m).pk0) hk12
    (fun m hm1 hm2 => (h.pk0_env m (by lia) (hm2.trans hk2)).1)).2
  have hpk1P := (nat_telescope_Ioc_prof (f := fun m => (rowAtRev kCur revRows m).pk1Pos) hk12
    (fun m hm1 hm2 => (h.pk1_env m (by lia) (hm2.trans hk2)).1)).2
  have hpk1N := (nat_telescope_Ioc_prof (f := fun m => (rowAtRev kCur revRows m).pk1Neg) hk12
    (fun m hm1 hm2 => (h.pk1_env m (by lia) (hm2.trans hk2)).2.1)).2
  refine ⟨?_, ?_⟩
  · rw [hpk0, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun m hm =>
      (h.pk0_env m (by simp only [Finset.mem_Ioc] at hm; lia) (by simp only [Finset.mem_Ioc] at hm; lia)).2
  · rw [hpk1P, hpk1N, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_le_sum fun m hm =>
      (h.pk1_env m (by simp only [Finset.mem_Ioc] at hm; lia) (by simp only [Finset.mem_Ioc] at hm; lia)).2.2

private lemma ratQ_to18Hi_toNat_sound {q : RatQ} (hq : q.WF) (hnn : 0 ≤ q.val) :
    q.val ≤ (q.to18Hi.toNat : ℝ) / (S18N : ℝ) := by
  have h1 := RatQ.le_to18Hi hq
  have h0 : (0 : ℤ) ≤ q.to18Hi := by
    have : (0 : ℝ) ≤ (q.to18Hi : ℝ) / (SW18 : ℝ) := hnn.trans h1
    have h2 : (0 : ℝ) ≤ (q.to18Hi : ℝ) := (div_nonneg_iff.mp this).elim (fun h => h.1)
      (fun h => absurd h.2 (not_le.mpr SW18_real_pos))
    exact_mod_cast h2
  rw [S18N_real_eq, show (q.to18Hi.toNat : ℝ) = (q.to18Hi : ℝ) by exact_mod_cast Int.toNat_of_nonneg h0]
  exact h1

private lemma ratQ_to18Lo_toNat_sound {q : RatQ} (hq : q.WF) (hnn : 0 ≤ q.val) :
    (q.to18Lo.toNat : ℝ) / (S18N : ℝ) ≤ q.val := by
  by_cases h0 : (0 : ℤ) ≤ q.to18Lo
  · rw [S18N_real_eq, show (q.to18Lo.toNat : ℝ) = (q.to18Lo : ℝ) by exact_mod_cast Int.toNat_of_nonneg h0]
    exact RatQ.to18Lo_le hq
  · have hzero : q.to18Lo.toNat = 0 := Int.toNat_eq_zero.mpr (by lia)
    rw [hzero, Nat.cast_zero, zero_div]; exact hnn

private lemma nppErr_anti (k : ℕ) {r t : ℝ} (hr8 : 8 ≤ r) (hrt : r ≤ t) :
    nppErr k t ≤ nppErr k r := by
  unfold nppErr
  have h1 : t * Real.exp (-t / 2) ≤ r * Real.exp (-r / 2) := by
    have h := mul_exp_neg_le_of_ge (r0 := r) (r := t) (c := 1 / 2) (by norm_num) (by linarith) hrt
    have he1 : -(1 / 2 * t) = -t / 2 := by ring
    have he2 : -(1 / 2 * r) = -r / 2 := by ring
    rwa [he1, he2] at h
  have h2 : Real.exp (-(((k + 1 : ℕ) : ℝ) * (t - 8))) ≤ Real.exp (-(((k + 1 : ℕ) : ℝ) * (r - 8))) :=
    Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity])
  have hc : 0 ≤ ((4 * k + 1 : ℕ) : ℝ) / ((25 * (2 * k + 1) : ℕ) : ℝ) := by positivity
  have hm1 := mul_le_mul_of_nonneg_left h1 hc
  simp only [mul_assoc] at hm1 ⊢
  linarith

private lemma nppMainLo_anti (k : ℕ) {r t : ℝ} (hr0 : 0 < r) (hrt : r ≤ t) :
    nppMainLo k t ≤ nppMainLo k r := by
  unfold nppMainLo
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hd : 0 < ((k + 1 : ℕ) : ℝ) * r := mul_pos hk hr0
  have hdle : ((k + 1 : ℕ) : ℝ) * r ≤ ((k + 1 : ℕ) : ℝ) * t := mul_le_mul_of_nonneg_left hrt hk.le
  have h1 : 1 / (((k + 1 : ℕ) : ℝ) * t) ≤ 1 / (((k + 1 : ℕ) : ℝ) * r) :=
    one_div_le_one_div_of_le hd hdle
  have h2 : 1 / (((k + 1 : ℕ) : ℝ) * t) ^ 2 ≤ 1 / (((k + 1 : ℕ) : ℝ) * r) ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hd 2) (pow_le_pow_left₀ hd.le hdle 2)
  have h3 : 2 / (((k + 1 : ℕ) : ℝ) * t) ^ 3 ≤ 2 / (((k + 1 : ℕ) : ℝ) * r) ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hd 3) (pow_le_pow_left₀ hd.le hdle 3)
  have h4 : 6 / (((k + 1 : ℕ) : ℝ) * t) ^ 4 ≤ 6 / (((k + 1 : ℕ) : ℝ) * r) ^ 4 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hd 4) (pow_le_pow_left₀ hd.le hdle 4)
  linarith

private lemma nppLoPos_sub_le (k : ℕ) {r t : ℝ} (hr8 : 8 ≤ r) (hrt : r ≤ t) :
    max 0 (nppMainLo k r - nppErr k r) - max 0 (nppMainLo k t - nppErr k t) ≤
      nppMainLo k r - nppMainLo k t := by
  have hm := nppMainLo_anti k (by linarith) hrt
  have he := nppErr_anti k hr8 hrt
  by_cases h : nppMainLo k r - nppErr k r ≤ 0
  · rw [max_eq_left h]
    have : 0 ≤ max 0 (nppMainLo k t - nppErr k t) := le_max_left _ _
    linarith
  · push Not at h
    rw [max_eq_right h.le]
    have : nppMainLo k t - nppErr k t ≤ max 0 (nppMainLo k t - nppErr k t) := le_max_right _ _
    linarith

theorem keptQuadEnv_le_quadKeptExact {b r : ℝ} (hb : 0 < b) :
    keptQuadEnv b r ≤ quadKeptExact b r := by
  have h2 : -(max 0 (nppMainLo 2 r - nppErr 2 r)) ≤ -(nppMainLo 2 r - nppErr 2 r) := neg_le_neg (le_max_right _ _)
  have h3 : -(max 0 (nppMainLo 3 r - nppErr 3 r)) ≤ -(nppMainLo 3 r - nppErr 3 r) := neg_le_neg (le_max_right _ _)
  have h4 : -(max 0 (nppMainLo 4 r - nppErr 4 r)) ≤ -(nppMainLo 4 r - nppErr 4 r) := neg_le_neg (le_max_right _ _)
  have h5 : -(max 0 (nppMainLo 5 r - nppErr 5 r)) ≤ -(nppMainLo 5 r - nppErr 5 r) := neg_le_neg (le_max_right _ _)
  have hsub : quadB1Env r ≤
      ((nppMainHi 3 r - nppMainLo 2 r) + (nppMainHi 4 r - nppMainLo 3 r) / 2 +
       (nppMainHi 5 r - nppMainLo 4 r) / 3 + (nppMainHi 6 r - nppMainLo 5 r) / 4) +
      ((nppErr 3 r + nppErr 2 r) + (nppErr 4 r + nppErr 3 r) / 2 +
       (nppErr 5 r + nppErr 4 r) / 3 + (nppErr 6 r + nppErr 5 r) / 4) := by
    unfold quadB1Env; linarith
  have hm := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 1 / b by positivity)
  simp only [mul_add, one_div_mul_eq_div] at hm
  unfold keptQuadEnv quadB0Env quadKeptExact
  rw [one_div_mul_eq_div]
  simp only [add_div] at hm ⊢
  linarith

theorem keptQuadEnv_anti {b r t : ℝ} (hb1 : 1 ≤ b) (hr8 : 8 ≤ r) (hrt : r ≤ t) :
    keptQuadEnv b t ≤ keptQuadEnv b r := by
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := by linarith
  have hb0 : 0 < b := by linarith
  have hinv_le1 : 1 / b ≤ 1 := (div_le_one hb0).mpr hb1
  have hinv_nn : 0 ≤ 1 / b := by positivity
  have hl2 := nppLoPos_sub_le 2 hr8 hrt
  have hl3 := nppLoPos_sub_le 3 hr8 hrt
  have hl4 := nppLoPos_sub_le 4 hr8 hrt
  have hl5 := nppLoPos_sub_le 5 hr8 hrt
  have he1 := nppErr_anti 1 hr8 hrt
  have he3 := nppErr_anti 3 hr8 hrt
  have he4 := nppErr_anti 4 hr8 hrt
  have he5 := nppErr_anti 5 hr8 hrt
  have he6 := nppErr_anti 6 hr8 hrt
  have hb0_le : quadB0Env t - quadB0Env r ≤ (nppMainHi 1 t - nppMainHi 1 r) + (nppMainLo 2 r - nppMainLo 2 t) := by
    unfold quadB0Env; linarith
  have hb1_le : quadB1Env t - quadB1Env r ≤
      (nppMainHi 3 t - nppMainHi 3 r) + (nppMainLo 2 r - nppMainLo 2 t) +
      ((nppMainHi 4 t - nppMainHi 4 r) + (nppMainLo 3 r - nppMainLo 3 t)) / 2 +
      ((nppMainHi 5 t - nppMainHi 5 r) + (nppMainLo 4 r - nppMainLo 4 t)) / 3 +
      ((nppMainHi 6 t - nppMainHi 6 r) + (nppMainLo 5 r - nppMainLo 5 t)) / 4 := by
    unfold quadB1Env; linarith
  have hmul := mul_le_mul_of_nonneg_left hb1_le hinv_nn
  have hcomb : keptQuadEnv b t - keptQuadEnv b r ≤
      (nppMainHi 1 t - nppMainHi 1 r) + (nppMainLo 2 r - nppMainLo 2 t) +
      (1 / b) * ((nppMainHi 3 t - nppMainHi 3 r) + (nppMainLo 2 r - nppMainLo 2 t) +
        ((nppMainHi 4 t - nppMainHi 4 r) + (nppMainLo 3 r - nppMainLo 3 t)) / 2 +
        ((nppMainHi 5 t - nppMainHi 5 r) + (nppMainLo 4 r - nppMainLo 4 t)) / 3 +
        ((nppMainHi 6 t - nppMainHi 6 r) + (nppMainLo 5 r - nppMainLo 5 t)) / 4) := by
    unfold keptQuadEnv; linarith
  have halg :
      (nppMainHi 1 t - nppMainHi 1 r) + (nppMainLo 2 r - nppMainLo 2 t) +
      (1 / b) * ((nppMainHi 3 t - nppMainHi 3 r) + (nppMainLo 2 r - nppMainLo 2 t) +
        ((nppMainHi 4 t - nppMainHi 4 r) + (nppMainLo 3 r - nppMainLo 3 t)) / 2 +
        ((nppMainHi 5 t - nppMainHi 5 r) + (nppMainLo 4 r - nppMainLo 4 t)) / 3 +
        ((nppMainHi 6 t - nppMainHi 6 r) + (nppMainLo 5 r - nppMainLo 5 t)) / 4) =
      ((1 / 2 - 1 / 3 : ℝ) + (1 / b) * ((1 / 4 - 1 / 3) + (1 / 5 - 1 / 4) / 2 + (1 / 6 - 1 / 5) / 3 + (1 / 7 - 1 / 6) / 4)) * (1 / t - 1 / r) +
      ((1 / 4 - 1 / 9 : ℝ) + (1 / b) * ((1 / 16 - 1 / 9) + (1 / 25 - 1 / 16) / 2 + (1 / 36 - 1 / 25) / 3 + (1 / 49 - 1 / 36) / 4)) * (1 / t ^ 2 - 1 / r ^ 2) +
      ((2 / 8 - 2 / 27 : ℝ) + (1 / b) * ((2 / 64 - 2 / 27) + (2 / 125 - 2 / 64) / 2 + (2 / 216 - 2 / 125) / 3 + (2 / 343 - 2 / 216) / 4)) * (1 / t ^ 3 - 1 / r ^ 3) +
      ((8 / 16 - 6 / 81 : ℝ) + (1 / b) * ((8 / 256 - 6 / 81) + (8 / 625 - 6 / 256) / 2 + (8 / 1296 - 6 / 625) / 3 + (8 / 2401 - 6 / 1296) / 4)) * (1 / t ^ 4 - 1 / r ^ 4) := by
    unfold nppMainHi nppMainLo; norm_num; field_simp [hr0.ne', ht0.ne', hb0.ne']; ring
  rw [halg] at hcomb
  have hd1 : 1 / t - 1 / r ≤ 0 := sub_nonpos.mpr (one_div_le_one_div_of_le hr0 hrt)
  have hd2 : 1 / t ^ 2 - 1 / r ^ 2 ≤ 0 := sub_nonpos.mpr (one_div_le_one_div_of_le (pow_pos hr0 2) (pow_le_pow_left₀ hr0.le hrt 2))
  have hd3 : 1 / t ^ 3 - 1 / r ^ 3 ≤ 0 := sub_nonpos.mpr (one_div_le_one_div_of_le (pow_pos hr0 3) (pow_le_pow_left₀ hr0.le hrt 3))
  have hd4 : 1 / t ^ 4 - 1 / r ^ 4 ≤ 0 := sub_nonpos.mpr (one_div_le_one_div_of_le (pow_pos hr0 4) (pow_le_pow_left₀ hr0.le hrt 4))
  have ha1 : 0 ≤ (1 / 2 - 1 / 3 : ℝ) + (1 / b) * ((1 / 4 - 1 / 3) + (1 / 5 - 1 / 4) / 2 + (1 / 6 - 1 / 5) / 3 + (1 / 7 - 1 / 6) / 4) := by linarith
  have ha2 : 0 ≤ (1 / 4 - 1 / 9 : ℝ) + (1 / b) * ((1 / 16 - 1 / 9) + (1 / 25 - 1 / 16) / 2 + (1 / 36 - 1 / 25) / 3 + (1 / 49 - 1 / 36) / 4) := by linarith
  have ha3 : 0 ≤ (2 / 8 - 2 / 27 : ℝ) + (1 / b) * ((2 / 64 - 2 / 27) + (2 / 125 - 2 / 64) / 2 + (2 / 216 - 2 / 125) / 3 + (2 / 343 - 2 / 216) / 4) := by linarith
  have ha4 : 0 ≤ (8 / 16 - 6 / 81 : ℝ) + (1 / b) * ((8 / 256 - 6 / 81) + (8 / 625 - 6 / 256) / 2 + (8 / 1296 - 6 / 625) / 3 + (8 / 2401 - 6 / 1296) / 4) := by linarith
  have hm1 := mul_nonpos_of_nonneg_of_nonpos ha1 hd1
  have hm2 := mul_nonpos_of_nonneg_of_nonpos ha2 hd2
  have hm3 := mul_nonpos_of_nonneg_of_nonpos ha3 hd3
  have hm4 := mul_nonpos_of_nonneg_of_nonpos ha4 hd4
  linarith

theorem keptEnv_anti (isLin : Bool) {b r t : ℝ} (hb1 : 1 ≤ b) (hr8 : 8 ≤ r) (hrt : r ≤ t) :
    keptEnv isLin b t ≤ keptEnv isLin b r := by
  unfold keptEnv; cases isLin
  · exact keptQuadEnv_anti hb1 hr8 hrt
  · exact klExact_antitone hr8 hrt

theorem keptEnv_le_keptBoundNat18 (isLin : Bool) {bQ uMin : RatQ}
    (hb : bQ.WF) (hb1 : 1 ≤ bQ.val) (huW : uMin.WF) (hu8 : 8 ≤ uMin.val)
    {u : ℝ} (hu : uMin.val ≤ u) {uLo18 : ℕ} (huLo_pos : 0 < uLo18)
    (huLo : (uLo18 : ℝ) / (S18N : ℝ) ≤ u) :
    let A : QuadCoeff4 := if isLin then ⟨⟨1, 2⟩, ⟨1, 4⟩, ⟨13, 40⟩, ⟨0, 1⟩⟩ else quadRatCoeffs bQ
    let Ai : QuadCoeff4Nat := ⟨A.a1.to18Hi.toNat, A.a2.to18Hi.toNat, A.a3.to18Hi.toNat, A.a4.to18Hi.toNat⟩
    let ce18 := if isLin then 0 else (quadCeQ bQ).to18Hi.toNat
    let c2_18 := if isLin then 0 else quadC2Hi18 bQ uMin
    let eHalfUmin := (expNegHi18 uMin.num.toNat (2 * uMin.den)).toNat
    let ceUmin18 := if isLin then 0 else mulHiN ce18 (mulHiN uMin.to18Hi.toNat eHalfUmin)
    let c2E2Umin18 := if isLin then 0 else
      let uM8 := uMin.sub (RatQ.ofNat 8)
      let e2U := if uM8.isNonneg then (expNegHi18 (2 * uM8.num.toNat) uM8.den).toNat else S18N
      mulHiN c2_18 e2U
    let expAtUmin18 :=
      if isLin then
        mulHiN (uMin.div (RatQ.ofNat 15)).to18Hi.toNat eHalfUmin +
        8000000 * (expNegHi18 (2 * uMin.num.toNat) uMin.den).toNat
      else
        ceUmin18 + c2E2Umin18
    keptEnv isLin bQ.val u ≤ (keptBoundNat18 Ai isLin expAtUmin18 uLo18 : ℝ) / (S18N : ℝ) := by
  intro A Ai ce18 c2_18 eHalfUmin ceUmin18 c2E2Umin18 expAtUmin18
  have hS := S18N_real_pos
  have huMin_num_nn : (0 : ℤ) ≤ uMin.num := by
    have h0 : 0 ≤ uMin.val := by linarith
    unfold RatQ.val at h0
    have h1 : (0 : ℝ) ≤ (uMin.num : ℝ) := (div_nonneg_iff.mp h0).elim (fun h => h.1)
      (fun h => absurd h.2 (not_le.mpr (Nat.cast_pos.mpr huW)))
    exact_mod_cast h1
  have huMin_eq : (uMin.num.toNat : ℝ) / (uMin.den : ℝ) = uMin.val := by
    unfold RatQ.val; congr 1; exact_mod_cast Int.toNat_of_nonneg huMin_num_nn
  have heHalf : Real.exp (-uMin.val / 2) ≤ (eHalfUmin : ℝ) / (S18N : ℝ) := by
    dsimp [eHalfUmin]
    have h := expNegHi18_toNat_sound uMin.num.toNat (Nat.mul_pos (show 0 < 2 by decide) huW)
    have harg : -((uMin.num.toNat : ℝ) / ((2 * uMin.den : ℕ) : ℝ)) = -uMin.val / 2 := by
      rw [← huMin_eq]; push_cast; ring
    rwa [harg] at h
  have hue_le : u * Real.exp (-u / 2) ≤ uMin.val * Real.exp (-uMin.val / 2) := by
    have h := mul_exp_neg_le_of_ge (r0 := uMin.val) (r := u) (c := 1 / 2) (by norm_num) (by linarith) hu
    have he1 : -(1 / 2 * u) = -u / 2 := by ring
    have he2 : -(1 / 2 * uMin.val) = -uMin.val / 2 := by ring
    rwa [he1, he2] at h
  cases isLin with
  | true =>
    unfold keptEnv klExact
    have ha1 : (1 / 2 : ℝ) ≤ (Ai.a1Hi : ℝ) / (S18N : ℝ) := by
      have hv : (⟨1, 2⟩ : RatQ).val = 1 / 2 := by unfold RatQ.val; norm_num
      dsimp [Ai, A]; rw [← hv]; exact ratQ_to18Hi_toNat_sound (by unfold RatQ.WF; decide) (by rw [hv]; norm_num)
    have ha2 : (1 / 4 : ℝ) ≤ (Ai.a2Hi : ℝ) / (S18N : ℝ) := by
      have hv : (⟨1, 4⟩ : RatQ).val = 1 / 4 := by unfold RatQ.val; norm_num
      dsimp [Ai, A]; rw [← hv]; exact ratQ_to18Hi_toNat_sound (by unfold RatQ.WF; decide) (by rw [hv]; norm_num)
    have ha3 : (13 / 40 : ℝ) ≤ (Ai.a3Hi : ℝ) / (S18N : ℝ) := by
      have hv : (⟨13, 40⟩ : RatQ).val = 13 / 40 := by unfold RatQ.val; norm_num
      dsimp [Ai, A]; rw [← hv]; exact ratQ_to18Hi_toNat_sound (by unfold RatQ.WF; decide) (by rw [hv]; norm_num)
    have hexp_bd : u / 15 * Real.exp (-u / 2) + 8000000 * Real.exp (-(2 * u)) ≤
        (expAtUmin18 : ℝ) / (S18N : ℝ) := by
      have hdiv_v : (uMin.div (RatQ.ofNat 15)).val = uMin.val / 15 := by
        rw [RatQ.div_val huW (RatQ.ofNat_wf 15) (by unfold RatQ.ofNat; decide), RatQ.ofNat_val]; norm_num
      have h15 : uMin.val / 15 ≤ ((uMin.div (RatQ.ofNat 15)).to18Hi.toNat : ℝ) / (S18N : ℝ) := by
        rw [← hdiv_v]; exact ratQ_to18Hi_toNat_sound (RatQ.div_wf _ _) (by rw [hdiv_v]; linarith)
      have he15 : u / 15 * Real.exp (-u / 2) ≤
          (mulHiN (uMin.div (RatQ.ofNat 15)).to18Hi.toNat eHalfUmin : ℝ) / (S18N : ℝ) := by
        have hm := mulHiN_sound (by linarith) (Real.exp_pos _).le h15 heHalf
        have : u / 15 * Real.exp (-u / 2) ≤ uMin.val / 15 * Real.exp (-uMin.val / 2) := by linarith
        exact this.trans hm
      have he2u : 8000000 * Real.exp (-(2 * u)) ≤
          ((8000000 * (expNegHi18 (2 * uMin.num.toNat) uMin.den).toNat : ℕ) : ℝ) / (S18N : ℝ) := by
        have hexp := expNegHi18_toNat_sound (2 * uMin.num.toNat) huW
        have harg : -(((2 * uMin.num.toNat : ℕ) : ℝ) / (uMin.den : ℝ)) = -(2 * uMin.val) := by
          rw [← huMin_eq]; push_cast; ring
        rw [harg] at hexp
        have hle := (Real.exp_le_exp.mpr (by linarith : -(2 * u) ≤ -(2 * uMin.val))).trans hexp
        push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hle (by norm_num)
      dsimp only [expAtUmin18]; simp only [↓reduceIte]; push_cast at he2u ⊢; rw [add_div]; linarith
    have hkb := keptBoundNat18_sound (Ai := Ai) (isLin := true)
      (a1 := 1 / 2) (a2 := 1 / 4) (a3 := 13 / 40) (a4 := 0)
      (expAtUmin := u / 15 * Real.exp (-u / 2) + 8000000 * Real.exp (-(2 * u)))
      (by norm_num) (by norm_num) (by norm_num) le_rfl
      ha1 ha2 ha3 (by positivity) hexp_bd huLo_pos huLo
    refine le_trans (le_of_eq ?_) hkb
    simp only [↓reduceIte, add_zero]; ring
  | false =>
    unfold keptEnv; simp only [Bool.false_eq_true, ↓reduceIte]
    have hb_pos : 0 < bQ.val := by linarith
    have hA_wf := quadRatCoeffs_vals hb hb_pos
    have hA_pos := quadRatCoeffs_pos hb hb1
    have hCe := quadCeQ_val hb hb_pos
    have hCe_nn : 0 ≤ (quadCeQ bQ).val := by rw [hCe.2]; positivity
    have h1 := (keptQuadEnv_le_quadKeptExact (r := u) hb_pos).trans_eq (quadKeptExact_eq_rat_add_err (u := u) hb hb_pos (by linarith))
    have hC2 := quadC2Hi18_sound hb hb_pos huW hu8 hu
    have hce_le : (quadCeQ bQ).val * u * Real.exp (-u / 2) ≤ (ceUmin18 : ℝ) / (S18N : ℝ) := by
      dsimp only [ceUmin18, ce18]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hce1 := ratQ_to18Hi_toNat_sound hCe.1 hCe_nn
      have huM1 := ratQ_to18Hi_toNat_sound huW (by linarith)
      have hprod1 := mulHiN_sound (by linarith) (Real.exp_pos _).le huM1 heHalf
      have hprod2 := mulHiN_sound hCe_nn (by positivity) hce1 hprod1
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hue_le hCe_nn).trans hprod2
    have hc2_le : Real.exp (-(2 * (u - 8))) * ((quadC2Hi18 bQ uMin : ℝ) / (S18N : ℝ)) ≤
        (c2E2Umin18 : ℝ) / (S18N : ℝ) := by
      dsimp only [c2E2Umin18, c2_18]; simp only [Bool.false_eq_true, ↓reduceIte]
      set uM8 := uMin.sub (RatQ.ofNat 8)
      have he2U : Real.exp (-(2 * (u - 8))) ≤
          ((if uM8.isNonneg then (expNegHi18 (2 * uM8.num.toNat) uM8.den).toNat else S18N : ℕ) : ℝ) / (S18N : ℝ) := by
        by_cases hnn : uM8.isNonneg = true
        · simp only [hnn, ↓reduceIte]
          have hsub_v : uM8.val = uMin.val - 8 := by
            rw [RatQ.sub_val huW (RatQ.ofNat_wf 8), RatQ.ofNat_val]; norm_num
          have hnum_nn : (0 : ℤ) ≤ uM8.num := (RatQ.isNonneg_iff.mp hnn).1
          have hden_pos : 0 < uM8.den := (RatQ.isNonneg_iff.mp hnn).2
          have harg : -(((2 * uM8.num.toNat : ℕ) : ℝ) / (uM8.den : ℝ)) = -(2 * (uMin.val - 8)) := by
            rw [← hsub_v]; unfold RatQ.val; push_cast
            rw [show (uM8.num.toNat : ℝ) = (uM8.num : ℝ) by exact_mod_cast Int.toNat_of_nonneg hnum_nn]; ring
          have hexp := expNegHi18_toNat_sound (2 * uM8.num.toNat) hden_pos
          rw [harg] at hexp
          exact (Real.exp_le_exp.mpr (by linarith)).trans hexp
        · simp only [hnn, Bool.false_eq_true, ↓reduceIte]; rw [div_self hS.ne']
          exact Real.exp_le_one_iff.mpr (by linarith)
      rw [mul_comm]
      exact mulHiN_sound (by positivity) (Real.exp_pos _).le le_rfl he2U
    have hexp_bd : (quadCeQ bQ).val * u * Real.exp (-u / 2) +
        Real.exp (-(2 * (u - 8))) * ((quadC2Hi18 bQ uMin : ℝ) / (S18N : ℝ)) ≤
        (expAtUmin18 : ℝ) / (S18N : ℝ) := by
      dsimp only [expAtUmin18]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; rw [add_div]; linarith
    have ha1 : A.a1.val ≤ (Ai.a1Hi : ℝ) / (S18N : ℝ) := by dsimp only [Ai, A]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ratQ_to18Hi_toNat_sound hA_wf.1 hA_pos.1.le
    have ha2 : A.a2.val ≤ (Ai.a2Hi : ℝ) / (S18N : ℝ) := by dsimp only [Ai, A]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ratQ_to18Hi_toNat_sound hA_wf.2.1 hA_pos.2.1.le
    have ha3 : A.a3.val ≤ (Ai.a3Hi : ℝ) / (S18N : ℝ) := by dsimp only [Ai, A]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ratQ_to18Hi_toNat_sound hA_wf.2.2.1 hA_pos.2.2.1.le
    have ha4 : A.a4.val ≤ (Ai.a4Hi : ℝ) / (S18N : ℝ) := by dsimp only [Ai, A]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ratQ_to18Hi_toNat_sound hA_wf.2.2.2.1 hA_pos.2.2.2.le
    have hkb := keptBoundNat18_sound (Ai := Ai) (isLin := false)
      (a1 := A.a1.val) (a2 := A.a2.val) (a3 := A.a3.val) (a4 := A.a4.val)
      (expAtUmin := (quadCeQ bQ).val * u * Real.exp (-u / 2) +
        Real.exp (-(2 * (u - 8))) * ((quadC2Hi18 bQ uMin : ℝ) / (S18N : ℝ)))
      hA_pos.1.le hA_pos.2.1.le hA_pos.2.2.1.le hA_pos.2.2.2.le
      ha1 ha2 ha3 ha4 hexp_bd huLo_pos huLo
    have hC2_mul := mul_le_mul_of_nonneg_left hC2 (Real.exp_pos (-(2 * (u - 8)))).le
    have hA_eq : A = quadRatCoeffs bQ := rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hA_eq] at hkb
    linarith only [h1, hkb, hC2_mul]

/-! ### 1.3 Inner `s`-Sum Reduction (`inner_s_sum_quad_le`, `inner_s_sum_lin_le`) -/

theorem inner_s_sum_quad_le (hGRH : CitedPremises.UpstreamGRHPremise)
    {N r : ℕ} {X b rLo : ℝ}
    (hX_pos : 0 < X) (hLb : Real.log (N : ℝ) ≤ b) (hH4 : harmonicSum 4 ≤ b)
    (hrLo8 : 8 ≤ rLo) (hrLo_lt : Real.exp rLo < (r : ℝ)) (hr_le_X : (r : ℝ) ≤ X)
    {P : Finset ℕ} (hP : ∀ s ∈ P, s.Prime ∧ r < s ∧ (s : ℝ) ≤ X) :
    let t := Real.log X
    (1 / (b * X)) * ∑ s ∈ P, quadMajorant 4 (Real.log (N : ℝ)) ((s : ℝ) / X) ≤
      keptQuadEnv b t -
        max 0 ((1 - harmonicSum 4 / b) *
          (Real.exp (-(2 * (t - rLo))) * normPrimePowerReal 1 rLo -
           Real.exp (-(3 * (t - rLo))) * normPrimePowerReal 2 rLo)) := by
  intro t
  have hH4_val : harmonicSum 4 = 25 / 12 := by
    unfold harmonicSum
    have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    norm_num
  have hb_pos : 0 < b := by linarith
  have ht_ge : rLo ≤ t := by
    have hlt : Real.exp rLo < X := hrLo_lt.trans_le hr_le_X
    have := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp] at this; exact this.le
  have ht8 : 8 ≤ t := hrLo8.trans ht_ge
  have h1 : (1 / (b * X)) * ∑ s ∈ P, quadMajorant 4 (Real.log (N : ℝ)) ((s : ℝ) / X) ≤
      (1 / X) * ∑ s ∈ P, quadMajorant 4 b ((s : ℝ) / X) / b := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs' := hP s hs
    have hu0 : 0 ≤ (s : ℝ) / X := by positivity
    have hu1 : (s : ℝ) / X ≤ 1 := (div_le_one hX_pos).mpr hs'.2.2
    have hmo := quadMajorant_mono_L 4 hLb hu0 hu1
    have hrew : 1 / (b * X) * quadMajorant 4 (Real.log (N : ℝ)) ((s : ℝ) / X) =
        (1 / X) * (quadMajorant 4 (Real.log (N : ℝ)) ((s : ℝ) / X) / b) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmo hb_pos.le) (by positivity)
  refine h1.trans ?_
  set P_all := (Finset.Icc 2 (Nat.floor X)).filter Nat.Prime
  set P_lo := (Finset.Icc 2 (Nat.floor (Real.exp rLo))).filter Nat.Prime
  have hsub_all : P ⊆ P_all := by
    intro s hs; have hs' := hP s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs'.1.two_le, Nat.le_floor hs'.2.2⟩, hs'.1⟩
  have hsub_lo : P_lo ⊆ P_all := by
    intro p hp
    simp only [P_lo, P_all, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (hrLo_lt.le.trans hr_le_X))⟩, hp.2⟩
  have hdisj : Disjoint P P_lo := Finset.disjoint_left.mpr fun s hs hlo => by
    have hs' := hP s hs
    simp only [P_lo, Finset.mem_filter, Finset.mem_Icc] at hlo
    have h1 : (s : ℝ) ≤ Real.exp rLo := (Nat.cast_le.mpr hlo.1.2).trans (Nat.floor_le (Real.exp_pos _).le)
    have h2 : (r : ℝ) < (s : ℝ) := Nat.cast_lt.mpr hs'.2.1
    linarith
  have hterm_nn : ∀ p ∈ P_all, 0 ≤ quadMajorant 4 b ((p : ℝ) / X) / b := by
    intro p hp
    simp only [P_all, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_le : (p : ℝ) ≤ X := (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le hX_pos.le)
    have hu0 : 0 ≤ (p : ℝ) / X := by positivity
    have hu1 : (p : ℝ) / X ≤ 1 := (div_le_one hX_pos).mpr hp_le
    have hlb := quadMajorant_lower_bound 4 hb_pos hu0 hu1
    have hnn : 0 ≤ ((p : ℝ) / X) * (1 - (p : ℝ) / X) * (1 - harmonicSum 4 / b) :=
      mul_nonneg (mul_nonneg hu0 (by linarith)) (sub_nonneg.mpr ((div_le_one hb_pos).mpr hH4))
    exact hnn.trans hlb
  have hsum_split : (1 / X) * ∑ s ∈ P, quadMajorant 4 b ((s : ℝ) / X) / b ≤
      (1 / X) * ∑ p ∈ P_all, quadMajorant 4 b ((p : ℝ) / X) / b -
      (1 / X) * ∑ p ∈ P_lo, quadMajorant 4 b ((p : ℝ) / X) / b := by
    have hsub_u : P ∪ P_lo ⊆ P_all := Finset.union_subset hsub_all hsub_lo
    have hu_le := Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun p hp _ => hterm_nn p hp)
    rw [Finset.sum_union hdisj] at hu_le
    have hm := mul_le_mul_of_nonneg_left hu_le (by positivity : 0 ≤ 1 / X)
    rw [mul_add] at hm; linarith
  have hkept_eq : (1 / X) * ∑ p ∈ P_all, quadMajorant 4 b ((p : ℝ) / X) / b =
      (normPrimePowerReal 1 t - normPrimePowerReal 2 t) +
      (1 / b) * ((normPrimePowerReal 3 t - normPrimePowerReal 2 t) +
                 (normPrimePowerReal 4 t - normPrimePowerReal 3 t) / 2 +
                 (normPrimePowerReal 5 t - normPrimePowerReal 4 t) / 3 +
                 (normPrimePowerReal 6 t - normPrimePowerReal 5 t) / 4) := by
    have hexp_k : ∀ k : ℕ, normPrimePowerReal k t = ∑ p ∈ P_all, (1 / X) * ((p : ℝ) / X) ^ k := by
      intro k; unfold normPrimePowerReal; dsimp [t, P_all]
      rw [Real.exp_log hX_pos, Real.exp_nat_mul, Real.exp_log hX_pos, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [div_pow]; field_simp [hX_pos.ne']; ring
    rw [hexp_k 1, hexp_k 2, hexp_k 3, hexp_k 4, hexp_k 5, hexp_k 6]
    have hpt : ∀ p ∈ P_all,
        (1 / X) * (quadMajorant 4 b ((p : ℝ) / X) / b) =
        ((1 / X) * ((p : ℝ) / X) ^ 1 - (1 / X) * ((p : ℝ) / X) ^ 2) +
        (1 / b) * (((1 / X) * ((p : ℝ) / X) ^ 3 - (1 / X) * ((p : ℝ) / X) ^ 2) +
          ((1 / X) * ((p : ℝ) / X) ^ 4 - (1 / X) * ((p : ℝ) / X) ^ 3) / 2 +
          ((1 / X) * ((p : ℝ) / X) ^ 5 - (1 / X) * ((p : ℝ) / X) ^ 4) / 3 +
          ((1 / X) * ((p : ℝ) / X) ^ 6 - (1 / X) * ((p : ℝ) / X) ^ 5) / 4) := by
      intro p _
      unfold quadMajorant
      have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
      rw [hIcc]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
      push_cast; field_simp [hb_pos.ne', hX_pos.ne']; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  have hkept_le : (1 / X) * ∑ p ∈ P_all, quadMajorant 4 b ((p : ℝ) / X) / b ≤ keptQuadEnv b t := by
    rw [hkept_eq]
    have hb1 := normPrimePowerReal_bounds hGRH (k := 1) (by decide) (by decide) ht8
    have hb3 := normPrimePowerReal_bounds hGRH (k := 3) (by decide) (by decide) ht8
    have hb4 := normPrimePowerReal_bounds hGRH (k := 4) (by decide) (by decide) ht8
    have hb5 := normPrimePowerReal_bounds hGRH (k := 5) (by decide) (by decide) ht8
    have hb6 := normPrimePowerReal_bounds hGRH (k := 6) (by decide) (by decide) ht8
    have hnn_npp : ∀ k : ℕ, 0 ≤ normPrimePowerReal k t := fun k => by
      unfold normPrimePowerReal; exact div_nonneg (Finset.sum_nonneg fun p _ => by positivity) (Real.exp_pos _).le
    have hlo : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → max 0 (nppMainLo k t - nppErr k t) ≤ normPrimePowerReal k t := by
      intro k hk1 hk6
      exact max_le (hnn_npp k) (normPrimePowerReal_bounds hGRH hk1 hk6 ht8).1
    have hlo2 := hlo 2 (by decide) (by decide)
    have hlo3 := hlo 3 (by decide) (by decide)
    have hlo4 := hlo 4 (by decide) (by decide)
    have hlo5 := hlo 5 (by decide) (by decide)
    have hsub : (normPrimePowerReal 3 t - normPrimePowerReal 2 t) +
        (normPrimePowerReal 4 t - normPrimePowerReal 3 t) / 2 +
        (normPrimePowerReal 5 t - normPrimePowerReal 4 t) / 3 +
        (normPrimePowerReal 6 t - normPrimePowerReal 5 t) / 4 ≤ quadB1Env t := by
      unfold quadB1Env; linarith [hb3.2, hb4.2, hb5.2, hb6.2, hlo2, hlo3, hlo4, hlo5]
    have h0 : normPrimePowerReal 1 t - normPrimePowerReal 2 t ≤ quadB0Env t := by
      unfold quadB0Env; linarith [hb1.2, hlo2]
    have hm := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 1 / b by positivity)
    unfold keptQuadEnv; linarith
  have hrem_ge :
      max 0 ((1 - harmonicSum 4 / b) *
        (Real.exp (-(2 * (t - rLo))) * normPrimePowerReal 1 rLo -
         Real.exp (-(3 * (t - rLo))) * normPrimePowerReal 2 rLo)) ≤
      (1 / X) * ∑ p ∈ P_lo, quadMajorant 4 b ((p : ℝ) / X) / b := by
    refine max_le (mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp => hterm_nn p (hsub_lo hp))) ?_
    have hpt : ∀ p ∈ P_lo,
        ((p : ℝ) / X) * (1 - (p : ℝ) / X) * (1 - harmonicSum 4 / b) ≤
          quadMajorant 4 b ((p : ℝ) / X) / b := by
      intro p hp
      simp only [P_lo, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_le : (p : ℝ) ≤ X := ((Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le (Real.exp_pos _).le)).trans (hrLo_lt.le.trans hr_le_X)
      exact quadMajorant_lower_bound 4 hb_pos (by positivity) ((div_le_one hX_pos).mpr hp_le)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity))
    unfold normPrimePowerReal; dsimp [t, P_lo]
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
    have h2 : Real.exp (-(2 * (Real.log X - rLo))) / Real.exp (2 * rLo) = 1 / X ^ 2 := by
      rw [← Real.exp_sub, show -(2 * (Real.log X - rLo)) - 2 * rLo = -(2 * Real.log X) by ring,
          Real.exp_neg, show 2 * Real.log X = ((2 : ℕ) : ℝ) * Real.log X by norm_num, Real.exp_nat_mul, Real.exp_log hX_pos, one_div]
    have h3 : Real.exp (-(3 * (Real.log X - rLo))) / Real.exp (3 * rLo) = 1 / X ^ 3 := by
      rw [← Real.exp_sub, show -(3 * (Real.log X - rLo)) - 3 * rLo = -(3 * Real.log X) by ring,
          Real.exp_neg, show 3 * Real.log X = ((3 : ℕ) : ℝ) * Real.log X by norm_num, Real.exp_nat_mul, Real.exp_log hX_pos, one_div]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h2' : Real.exp (-(2 * (Real.log X - rLo))) * ((p : ℝ) ^ 1 / Real.exp (2 * rLo)) = (p : ℝ) / X ^ 2 := by
      rw [show Real.exp (-(2 * (Real.log X - rLo))) * ((p : ℝ) ^ 1 / Real.exp (2 * rLo)) =
          (p : ℝ) * (Real.exp (-(2 * (Real.log X - rLo))) / Real.exp (2 * rLo)) by ring, h2]; ring
    have h3' : Real.exp (-(3 * (Real.log X - rLo))) * ((p : ℝ) ^ 2 / Real.exp (3 * rLo)) = (p : ℝ) ^ 2 / X ^ 3 := by
      rw [show Real.exp (-(3 * (Real.log X - rLo))) * ((p : ℝ) ^ 2 / Real.exp (3 * rLo)) =
          (p : ℝ) ^ 2 * (Real.exp (-(3 * (Real.log X - rLo))) / Real.exp (3 * rLo)) by ring, h3]; ring
    rw [h2', h3']
    field_simp [hX_pos.ne']
  linarith

theorem inner_s_sum_lin_le (hGRH : CitedPremises.UpstreamGRHPremise)
    {r : ℕ} {X rLo : ℝ}
    (hX_pos : 0 < X) (hrLo8 : 8 ≤ rLo) (hrLo_lt : Real.exp rLo < (r : ℝ)) (hr_le_X : (r : ℝ) ≤ X)
    {P : Finset ℕ} (hP : ∀ s ∈ P, s.Prime ∧ r < s ∧ (s : ℝ) ≤ X) :
    let t := Real.log X
    (1 / X ^ 2) * ∑ s ∈ P, (s : ℝ) ≤
      klExact t - Real.exp (-(2 * (t - rLo))) * normPrimePowerReal 1 rLo := by
  intro t
  have ht_ge : rLo ≤ t := by
    have hlt : Real.exp rLo < X := hrLo_lt.trans_le hr_le_X
    have := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp] at this; exact this.le
  have ht8 : 8 ≤ t := hrLo8.trans ht_ge
  set P_all := (Finset.Icc 2 (Nat.floor X)).filter Nat.Prime
  set P_lo := (Finset.Icc 2 (Nat.floor (Real.exp rLo))).filter Nat.Prime
  have hsub_all : P ⊆ P_all := by
    intro s hs; have hs' := hP s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs'.1.two_le, Nat.le_floor hs'.2.2⟩, hs'.1⟩
  have hsub_lo : P_lo ⊆ P_all := by
    intro p hp
    simp only [P_lo, P_all, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (hrLo_lt.le.trans hr_le_X))⟩, hp.2⟩
  have hdisj : Disjoint P P_lo := Finset.disjoint_left.mpr fun s hs hlo => by
    have hs' := hP s hs
    simp only [P_lo, Finset.mem_filter, Finset.mem_Icc] at hlo
    have h1 : (s : ℝ) ≤ Real.exp rLo := (Nat.cast_le.mpr hlo.1.2).trans (Nat.floor_le (Real.exp_pos _).le)
    have h2 : (r : ℝ) < (s : ℝ) := Nat.cast_lt.mpr hs'.2.1
    linarith
  have hsum_split : (1 / X ^ 2) * ∑ s ∈ P, (s : ℝ) ≤
      (1 / X ^ 2) * ∑ p ∈ P_all, (p : ℝ) - (1 / X ^ 2) * ∑ p ∈ P_lo, (p : ℝ) := by
    have hu := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsub_all hsub_lo)
      (fun p _ _ => (Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ)))
    rw [Finset.sum_union hdisj] at hu
    have hm := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1 / X ^ 2)
    rw [mul_add] at hm; linarith
  have hall_eq : (1 / X ^ 2) * ∑ p ∈ P_all, (p : ℝ) = normPrimePowerReal 1 t := by
    unfold normPrimePowerReal; dsimp [t, P_all]
    rw [Real.exp_log hX_pos, show (2 : ℝ) * Real.log X = ((2 : ℕ) : ℝ) * Real.log X by norm_num,
        Real.exp_nat_mul, Real.exp_log hX_pos]
    simp_rw [pow_one]; rw [one_div_mul_eq_div]
  have hlo_eq : (1 / X ^ 2) * ∑ p ∈ P_lo, (p : ℝ) = Real.exp (-(2 * (t - rLo))) * normPrimePowerReal 1 rLo := by
    unfold normPrimePowerReal; dsimp [t, P_lo]
    simp_rw [pow_one]
    have h2 : Real.exp (-(2 * (Real.log X - rLo))) / Real.exp (2 * rLo) = 1 / X ^ 2 := by
      rw [← Real.exp_sub, show -(2 * (Real.log X - rLo)) - 2 * rLo = -(2 * Real.log X) by ring,
          Real.exp_neg, show 2 * Real.log X = ((2 : ℕ) : ℝ) * Real.log X by norm_num, Real.exp_nat_mul, Real.exp_log hX_pos, one_div]
    rw [← h2]; ring
  have hkl := (normPrimePowerReal_one_lin_bounds hGRH ht8).2
  linarith


theorem inner_s_sum_quad_le_prefix (hGRH : CitedPremises.UpstreamGRHPremise)
    {N r : ℕ} {X b rLo : ℝ}
    (hX_pos : 0 < X) (hLb : Real.log (N : ℝ) ≤ b) (hH4 : harmonicSum 4 ≤ b)
    (hrLo8 : 8 ≤ rLo) (hrLo_lt : Real.exp rLo < (r : ℝ)) (hr_le_X : (r : ℝ) ≤ X)
    {P : Finset ℕ} (hP : ∀ s ∈ P, s.Prime ∧ r < s ∧ (s : ℝ) ≤ X) :
    let t := Real.log X
    (1 / (b * X)) * ∑ s ∈ P, quadMajorant 4 (Real.log (N : ℝ)) ((s : ℝ) / X) ≤
      keptQuadEnv b t -
        (1 / Real.exp t) * ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp rLo))).filter Nat.Prime,
          quadMajorant 4 b ((p : ℝ) / Real.exp t) / b := by
  intro t
  have hH4_val : harmonicSum 4 = 25 / 12 := by
    unfold harmonicSum
    have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    norm_num
  have hb_pos : 0 < b := by linarith
  have ht_ge : rLo ≤ t := by
    have hlt : Real.exp rLo < X := hrLo_lt.trans_le hr_le_X
    have := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp] at this; exact this.le
  have ht8 : 8 ≤ t := hrLo8.trans ht_ge
  have hexp_t : Real.exp t = X := Real.exp_log hX_pos
  rw [hexp_t]
  have h1 : (1 / (b * X)) * ∑ s ∈ P, quadMajorant 4 (Real.log (N : ℝ)) ((s : ℝ) / X) ≤
      (1 / X) * ∑ s ∈ P, quadMajorant 4 b ((s : ℝ) / X) / b := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs' := hP s hs
    have hmo := quadMajorant_mono_L 4 hLb (by positivity) ((div_le_one hX_pos).mpr hs'.2.2)
    have hrew : 1 / (b * X) * quadMajorant 4 (Real.log (N : ℝ)) ((s : ℝ) / X) =
        (1 / X) * (quadMajorant 4 (Real.log (N : ℝ)) ((s : ℝ) / X) / b) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmo hb_pos.le) (by positivity)
  refine h1.trans ?_
  set P_all := (Finset.Icc 2 (Nat.floor X)).filter Nat.Prime
  set P_lo := (Finset.Icc 2 (Nat.floor (Real.exp rLo))).filter Nat.Prime
  have hsub_all : P ⊆ P_all := by
    intro s hs; have hs' := hP s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs'.1.two_le, Nat.le_floor hs'.2.2⟩, hs'.1⟩
  have hsub_lo : P_lo ⊆ P_all := by
    intro p hp; simp only [P_lo, P_all, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (hrLo_lt.le.trans hr_le_X))⟩, hp.2⟩
  have hdisj : Disjoint P P_lo := Finset.disjoint_left.mpr fun s hs hlo => by
    have hs' := hP s hs; simp only [P_lo, Finset.mem_filter, Finset.mem_Icc] at hlo
    have h1 : (s : ℝ) ≤ Real.exp rLo := (Nat.cast_le.mpr hlo.1.2).trans (Nat.floor_le (Real.exp_pos _).le)
    have h2 : (r : ℝ) < (s : ℝ) := Nat.cast_lt.mpr hs'.2.1
    linarith
  have hterm_nn : ∀ p ∈ P_all, 0 ≤ quadMajorant 4 b ((p : ℝ) / X) / b := by
    intro p hp; simp only [P_all, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_le : (p : ℝ) ≤ X := (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le hX_pos.le)
    have hlb := quadMajorant_lower_bound 4 hb_pos (by positivity) ((div_le_one hX_pos).mpr hp_le)
    have hnn : 0 ≤ ((p : ℝ) / X) * (1 - (p : ℝ) / X) * (1 - harmonicSum 4 / b) :=
      mul_nonneg (mul_nonneg (by positivity) (by have := (div_le_one hX_pos).mpr hp_le; linarith))
        (sub_nonneg.mpr ((div_le_one hb_pos).mpr hH4))
    exact hnn.trans hlb
  have hsum_split : (1 / X) * ∑ s ∈ P, quadMajorant 4 b ((s : ℝ) / X) / b ≤
      (1 / X) * ∑ p ∈ P_all, quadMajorant 4 b ((p : ℝ) / X) / b -
      (1 / X) * ∑ p ∈ P_lo, quadMajorant 4 b ((p : ℝ) / X) / b := by
    have hu_le := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsub_all hsub_lo) (fun p hp _ => hterm_nn p hp)
    rw [Finset.sum_union hdisj] at hu_le
    have hm := mul_le_mul_of_nonneg_left hu_le (by positivity : 0 ≤ 1 / X)
    rw [mul_add] at hm; linarith
  have hkept_eq : (1 / X) * ∑ p ∈ P_all, quadMajorant 4 b ((p : ℝ) / X) / b =
      (normPrimePowerReal 1 t - normPrimePowerReal 2 t) +
      (1 / b) * ((normPrimePowerReal 3 t - normPrimePowerReal 2 t) +
                 (normPrimePowerReal 4 t - normPrimePowerReal 3 t) / 2 +
                 (normPrimePowerReal 5 t - normPrimePowerReal 4 t) / 3 +
                 (normPrimePowerReal 6 t - normPrimePowerReal 5 t) / 4) := by
    have hexp_k : ∀ k : ℕ, normPrimePowerReal k t = ∑ p ∈ P_all, (1 / X) * ((p : ℝ) / X) ^ k := by
      intro k; unfold normPrimePowerReal; dsimp [t, P_all]
      rw [Real.exp_log hX_pos, Real.exp_nat_mul, Real.exp_log hX_pos, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [div_pow]; field_simp [hX_pos.ne']; ring
    rw [hexp_k 1, hexp_k 2, hexp_k 3, hexp_k 4, hexp_k 5, hexp_k 6]
    have hpt : ∀ p ∈ P_all,
        (1 / X) * (quadMajorant 4 b ((p : ℝ) / X) / b) =
        ((1 / X) * ((p : ℝ) / X) ^ 1 - (1 / X) * ((p : ℝ) / X) ^ 2) +
        (1 / b) * (((1 / X) * ((p : ℝ) / X) ^ 3 - (1 / X) * ((p : ℝ) / X) ^ 2) +
          ((1 / X) * ((p : ℝ) / X) ^ 4 - (1 / X) * ((p : ℝ) / X) ^ 3) / 2 +
          ((1 / X) * ((p : ℝ) / X) ^ 5 - (1 / X) * ((p : ℝ) / X) ^ 4) / 3 +
          ((1 / X) * ((p : ℝ) / X) ^ 6 - (1 / X) * ((p : ℝ) / X) ^ 5) / 4) := by
      intro p _; unfold quadMajorant
      have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
      rw [hIcc]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
      push_cast; field_simp [hb_pos.ne', hX_pos.ne']; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  have hkept_le : (1 / X) * ∑ p ∈ P_all, quadMajorant 4 b ((p : ℝ) / X) / b ≤ keptQuadEnv b t := by
    rw [hkept_eq]
    have hb1 := normPrimePowerReal_bounds hGRH (k := 1) (by decide) (by decide) ht8
    have hb3 := normPrimePowerReal_bounds hGRH (k := 3) (by decide) (by decide) ht8
    have hb4 := normPrimePowerReal_bounds hGRH (k := 4) (by decide) (by decide) ht8
    have hb5 := normPrimePowerReal_bounds hGRH (k := 5) (by decide) (by decide) ht8
    have hb6 := normPrimePowerReal_bounds hGRH (k := 6) (by decide) (by decide) ht8
    have hnn_npp : ∀ k : ℕ, 0 ≤ normPrimePowerReal k t := fun k => by
      unfold normPrimePowerReal; exact div_nonneg (Finset.sum_nonneg fun p _ => by positivity) (Real.exp_pos _).le
    have hlo : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → max 0 (nppMainLo k t - nppErr k t) ≤ normPrimePowerReal k t := by
      intro k hk1 hk6; exact max_le (hnn_npp k) (normPrimePowerReal_bounds hGRH hk1 hk6 ht8).1
    have hlo2 := hlo 2 (by decide) (by decide)
    have hlo3 := hlo 3 (by decide) (by decide)
    have hlo4 := hlo 4 (by decide) (by decide)
    have hlo5 := hlo 5 (by decide) (by decide)
    have hsub : (normPrimePowerReal 3 t - normPrimePowerReal 2 t) +
        (normPrimePowerReal 4 t - normPrimePowerReal 3 t) / 2 +
        (normPrimePowerReal 5 t - normPrimePowerReal 4 t) / 3 +
        (normPrimePowerReal 6 t - normPrimePowerReal 5 t) / 4 ≤ quadB1Env t := by
      unfold quadB1Env; linarith [hb3.2, hb4.2, hb5.2, hb6.2, hlo2, hlo3, hlo4, hlo5]
    have h0 : normPrimePowerReal 1 t - normPrimePowerReal 2 t ≤ quadB0Env t := by
      unfold quadB0Env; linarith [hb1.2, hlo2]
    have hm := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 1 / b by positivity)
    unfold keptQuadEnv; linarith
  linarith

/-! ## Section 2: Pointer Zipper Invariants & Per-`q`-Bin Bounds (`diagS_sound`, `offS_sound`) -/

/-! ### 2.1 Localization & Pointer Zipper Lemmas -/

theorem rowAtRev_drop_eq {kStart kLim kEnd : ℕ} {revRows : List RRow}
    (hord : RRevOrdered kStart kEnd revRows) (hkLim : kLim ≤ kEnd)
    {k : ℕ} (hk1 : kStart - 1 ≤ k) (hk2 : k ≤ kLim) :
    rowAtRev kLim (revRows.drop (kEnd - kLim)) k = rowAtRev kEnd revRows k := by
  unfold rowAtRev
  have hi1 : kLim - k < (revRows.drop (kEnd - kLim)).length := by
    rw [List.length_drop, hord.1]; lia
  have hi2 : kEnd - k < revRows.length := by rw [hord.1]; lia
  rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2, List.getElem_drop]
  congr 1; lia

/-- Invariant for descending zipper pointers (`pMax`, `pBlk1`, `pBlk0`) on `rt.revRows`. -/
def RevPtrOk (kStart kEnd : ℕ) (revRows : List RRow) (p : List RRow) (bound : ℕ) : Prop :=
  ∃ d, p = revRows.drop d ∧ d ≤ revRows.length ∧
    (kStart - 1 ≤ bound → d < revRows.length ∧ bound ≤ kEnd - d)

lemma RevPtrOk.init {kStart kEnd : ℕ} {revRows : List RRow}
    (hord : RRevOrdered kStart kEnd revRows) :
    RevPtrOk kStart kEnd revRows revRows kEnd :=
  ⟨0, by simp, Nat.zero_le _, fun _ => ⟨by rw [hord.1]; lia, by lia⟩⟩

lemma RevPtrOk.mono {kStart kEnd : ℕ} {revRows p : List RRow} {b1 b2 : ℕ}
    (h : RevPtrOk kStart kEnd revRows p b2) (hle : b1 ≤ b2) :
    RevPtrOk kStart kEnd revRows p b1 := by
  obtain ⟨d, hp, hdl, hb⟩ := h
  exact ⟨d, hp, hdl, fun h1 => let ⟨hd, hle2⟩ := hb (h1.trans hle); ⟨hd, hle.trans hle2⟩⟩

private lemma seekRev_drop_lt_start {kStart kEnd : ℕ} {revRows : List RRow}
    (hord : RRevOrdered kStart kEnd revRows) (hsk : kStart - 1 ≤ kEnd) {d target : ℕ}
    (hdl : d ≤ revRows.length) (ht : target < kStart - 1) :
    seekRev target (revRows.drop d) = [] := by
  have hmain : ∀ n d, d ≤ revRows.length → revRows.length - d = n →
      seekRev target (revRows.drop d) = [] := by
    intro n
    induction n with
    | zero =>
      intro d hdl h0
      have heq : d = revRows.length := by lia
      rw [heq, List.drop_length]; rfl
    | succ n' ih =>
      intro d hdl hn
      have hd : d < revRows.length := by lia
      rw [List.drop_eq_getElem_cons hd]
      unfold seekRev
      have hk : revRows[d].k = kEnd - d := hord.2 d hd
      have hnot : ¬ revRows[d].k ≤ target := by rw [hk]; have := hord.1; lia
      simp only [hnot, ↓reduceIte]
      exact ih (d + 1) (by lia) (by lia)
  exact hmain (revRows.length - d) d hdl rfl

lemma RevPtrOk.seek {kStart kEnd : ℕ} {revRows p : List RRow} {bound target : ℕ}
    (hord : RRevOrdered kStart kEnd revRows) (hsk : kStart - 1 ≤ kEnd)
    (h : RevPtrOk kStart kEnd revRows p bound) (ht : target ≤ bound) :
    RevPtrOk kStart kEnd revRows (seekRev target p) target ∧
    (kStart - 1 ≤ target → headRow (seekRev target p) = rowAtRev kEnd revRows target) := by
  obtain ⟨d, rfl, hdl, hb⟩ := h
  by_cases hge : kStart - 1 ≤ target
  · obtain ⟨hd, hle⟩ := hb (hge.trans ht)
    have hs := seekRev_drop_spec hord hd hge (ht.trans hle)
    refine ⟨⟨kEnd - target, hs.1, by rw [hord.1]; lia, fun _ => ⟨by rw [hord.1]; lia, by lia⟩⟩, fun _ => hs.2⟩
  · push Not at hge
    have hemp := seekRev_drop_lt_start hord hsk hdl hge
    refine ⟨⟨revRows.length, by rw [hemp, List.drop_length], le_rfl, fun h1 => absurd h1 (not_le.mpr hge)⟩,
            fun h1 => absurd h1 (not_le.mpr hge)⟩

/-- Invariant for the split pointer `pSp`, which may sit below `target` once `ksplit` clamps to `k0`. -/
def RevPtrSpOk (_kStart kEnd : ℕ) (revRows : List RRow) (p : List RRow) (minBound : ℕ) : Prop :=
  ∃ d, p = revRows.drop d ∧ d < revRows.length ∧ minBound ≤ kEnd - d

lemma RevPtrSpOk.init {kStart kEnd : ℕ} {revRows : List RRow}
    (hord : RRevOrdered kStart kEnd revRows) {minBound : ℕ} (hmb : minBound ≤ kEnd) :
    RevPtrSpOk kStart kEnd revRows revRows minBound :=
  ⟨0, by simp, by rw [hord.1]; lia, by lia⟩

lemma RevPtrSpOk.mono {kStart kEnd : ℕ} {revRows p : List RRow} {b1 b2 : ℕ}
    (h : RevPtrSpOk kStart kEnd revRows p b2) (hle : b1 ≤ b2) :
    RevPtrSpOk kStart kEnd revRows p b1 := by
  obtain ⟨d, hp, hd, hle2⟩ := h
  exact ⟨d, hp, hd, hle.trans hle2⟩

lemma RevPtrSpOk.seek {kStart kEnd : ℕ} {revRows p : List RRow} {minBound minBound' target : ℕ}
    (hord : RRevOrdered kStart kEnd revRows) (hsk : kStart - 1 ≤ kEnd)
    (h : RevPtrSpOk kStart kEnd revRows p minBound)
    (ht1 : kStart - 1 ≤ target) (hmb' : minBound' ≤ target) (hmb_le : minBound' ≤ minBound) :
    RevPtrSpOk kStart kEnd revRows (seekRev target p) minBound' ∧
    (target ≤ minBound → headRow (seekRev target p) = rowAtRev kEnd revRows target) ∧
    ∃ kSp, kStart - 1 ≤ kSp ∧ kSp ≤ target ∧ headRow (seekRev target p) = rowAtRev kEnd revRows kSp := by
  obtain ⟨d, rfl, hd, hle⟩ := h
  by_cases ht_le : target ≤ kEnd - d
  · have hs := seekRev_drop_spec hord hd ht1 ht_le
    refine ⟨⟨kEnd - target, hs.1, by rw [hord.1]; lia, by lia⟩,
            fun _ => hs.2, ⟨target, ht1, le_rfl, hs.2⟩⟩
  · push Not at ht_le
    rw [List.drop_eq_getElem_cons hd]
    unfold seekRev
    have hk : revRows[d].k = kEnd - d := hord.2 d hd
    have hcond : revRows[d].k ≤ target := by lia
    simp only [hcond, ↓reduceIte]
    rw [← List.drop_eq_getElem_cons hd]
    have hhead : headRow (revRows.drop d) = rowAtRev kEnd revRows (kEnd - d) := by
      rw [List.drop_eq_getElem_cons hd]; unfold headRow rowAtRev
      have hidx : kEnd - (kEnd - d) = d := by have := hord.1; lia
      rw [hidx, List.getD_eq_getElem _ _ hd]
    refine ⟨⟨d, rfl, hd, hmb_le.trans hle⟩,
            fun htm => absurd (htm.trans hle) (not_le.mpr ht_le),
            ⟨kEnd - d, by have := hord.1; lia, ht_le.le, hhead⟩⟩

/-- Invariant for the ascending `k0` pointer `pK0` on `rt.fwdRows = rt.revRows.reverse`. -/
def FwdPtrOk (kStart _kEnd : ℕ) (revRows : List RRow) (p : List RRow) (bound : ℕ) : Prop :=
  ∃ d, p = revRows.reverse.drop d ∧ d < revRows.reverse.length ∧ kStart - 1 + d ≤ bound

lemma FwdPtrOk.init {kStart kEnd yfR : ℕ} {revRows : List RRow}
    (hord : RRevOrdered kStart kEnd revRows) (hkStart : 1 ≤ kStart) (hsk : kStart - 1 ≤ kEnd)
    (hyf : yfR ≤ kEnd) :
    FwdPtrOk kStart kEnd revRows (seekFwd yfR revRows.reverse) (max (kStart - 1) yfR) ∧
    (kStart - 1 ≤ yfR → headRow (seekFwd yfR revRows.reverse) = rowAtRev kEnd revRows yfR) := by
  have hrev_len : revRows.reverse.length = kEnd - (kStart - 1) + 1 := by simp [hord.1]
  by_cases hge : kStart - 1 ≤ yfR
  · have hs := seekFwd_drop_spec hord hkStart hsk (d := 0) (by lia) (by lia) hyf
    simp only [List.drop_zero] at hs
    refine ⟨⟨yfR - (kStart - 1), hs.1, by lia, by lia⟩, fun _ => hs.2⟩
  · push Not at hge
    have h0 : 0 < revRows.reverse.length := by lia
    have hhead_k : revRows.reverse[0].k = kStart - 1 := by
      rw [List.getElem_reverse h0, hord.2]; have := hord.1; lia
    have hseek : seekFwd yfR revRows.reverse = revRows.reverse := by
      have hcons := List.drop_eq_getElem_cons h0
      rw [List.drop_zero] at hcons
      conv_lhs => rw [hcons]
      unfold seekFwd
      have hcond : yfR ≤ revRows.reverse[0].k := by lia
      simp only [hcond, ↓reduceIte, ← hcons]
    refine ⟨⟨0, by simp [hseek], h0, by lia⟩, fun h1 => absurd h1 (not_le.mpr hge)⟩

lemma FwdPtrOk.seek {kStart kEnd : ℕ} {revRows p : List RRow} {bound target : ℕ}
    (hord : RRevOrdered kStart kEnd revRows) (hkStart : 1 ≤ kStart) (hsk : kStart - 1 ≤ kEnd)
    (h : FwdPtrOk kStart kEnd revRows p bound) (hbt : bound ≤ target) (ht : target ≤ kEnd) :
    FwdPtrOk kStart kEnd revRows (seekFwd target p) target ∧
    headRow (seekFwd target p) = rowAtRev kEnd revRows target := by
  obtain ⟨d, rfl, hd, hle⟩ := h
  have hs := seekFwd_drop_spec hord hkStart hsk hd (hle.trans hbt) ht
  have hrev_len : revRows.reverse.length = kEnd - (kStart - 1) + 1 := by simp [hord.1]
  exact ⟨⟨target - (kStart - 1), hs.1, by lia, by lia⟩, hs.2⟩

/-! ### 2.2 Same-Bin Diagonal Soundness (`diagS_sound`, `j > yf`) -/

private lemma sum_ordered_pairs_inv_le (S : Finset ℕ) :
    ∑ q ∈ S, ∑ r ∈ S.filter (fun r => q < r), (1 : ℝ) / ((q : ℝ) * (r : ℝ)) ≤
      (1 / 2 : ℝ) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ 2 := by
  have hsq : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ 2 =
      ∑ q ∈ S, ∑ r ∈ S, (1 : ℝ) / ((q : ℝ) * (r : ℝ)) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hsplit : ∑ q ∈ S, ∑ r ∈ S, (1 : ℝ) / ((q : ℝ) * (r : ℝ)) =
      (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * (p : ℝ))) +
      2 * ∑ q ∈ S, ∑ r ∈ S.filter (fun r => q < r), (1 : ℝ) / ((q : ℝ) * (r : ℝ)) := by
    have hpart : ∀ q ∈ S,
        ∑ r ∈ S, (1 : ℝ) / ((q : ℝ) * (r : ℝ)) =
        (1 : ℝ) / ((q : ℝ) * (q : ℝ)) +
        (∑ r ∈ S.filter (fun r => q < r), (1 : ℝ) / ((q : ℝ) * (r : ℝ))) +
        (∑ r ∈ S.filter (fun r => r < q), (1 : ℝ) / ((q : ℝ) * (r : ℝ))) := by
      intro q hq
      have hu : S = insert q (S.filter (fun r => q < r) ∪ S.filter (fun r => r < q)) := by
        ext r; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hr; rcases lt_trichotomy q r with hlt | rfl | hgt
          · exact Or.inr (Or.inl ⟨hr, hlt⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hr, hgt⟩)
        · rintro (rfl | ⟨hr, _⟩ | ⟨hr, _⟩) <;> assumption
      have hdisj : Disjoint (S.filter (fun r => q < r)) (S.filter (fun r => r < q)) :=
        Finset.disjoint_filter.mpr fun r _ h1 h2 => lt_asymm h1 h2
      have hni : q ∉ S.filter (fun r => q < r) ∪ S.filter (fun r => r < q) := by
        simp only [Finset.mem_union, Finset.mem_filter]; intro h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact lt_irrefl q h
      conv_lhs => rw [hu]
      rw [Finset.sum_insert hni, Finset.sum_union hdisj]; ring
    rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hswap : ∑ q ∈ S, ∑ r ∈ S.filter (fun r => r < q), (1 : ℝ) / ((q : ℝ) * (r : ℝ)) =
        ∑ r ∈ S, ∑ q ∈ S.filter (fun q => r < q), (1 : ℝ) / ((r : ℝ) * (q : ℝ)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> ring
    rw [hswap]; ring
  have hdiag_nn : 0 ≤ ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * (p : ℝ)) := Finset.sum_nonneg fun p _ => by positivity
  linarith

/-! ### 2.2 Precomputed Profile Constants Bundle (`ProfPrecompValid`) -/

/-- Bundled soundness invariants for all loop-invariant constants precomputed at the top of
    `evalProfileFast`. Passing this bundle keeps every per-bin soundness theorem (`diagS_sound`,
    `kept1_sound`, `kept2_sound`, `offS_sound`) flat and completely free of `let`-telescope `whnf` blowup. -/
structure ProfPrecompValid (isLin : Bool) (fsiQ fsiR kStart rScaleNat zf yfR : ℕ)
    (aQ bQ zQ yQ : RatQ)
    (invBHi invBLo : ℕ) (Ai : QuadCoeff4Nat) (cs : Poly7Iv)
    (ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi t1_yf tail_yf : ℕ)
    (xs0Lo xs0Hi stepXsLo stepXsHi : ℤ) : Prop where
  invBHi_ge : 1 / bQ.val ≤ (invBHi : ℝ) / (S18N : ℝ)
  invBLo_le : (invBLo : ℝ) / (S18N : ℝ) ≤ 1 / bQ.val
  keptBound_le : ∀ {u : ℝ} {uLo18 : ℕ}, yQ.val ≤ u → 0 < uLo18 → (uLo18 : ℝ) / (S18N : ℝ) ≤ u →
    keptEnv isLin bQ.val u ≤ (keptBoundNat18 Ai isLin expAtUmin18 uLo18 : ℝ) / (S18N : ℝ)
  poly_bound : ∃ c0 c1 c2 c3 c4 c5 c6 : ℝ,
    cs.c0.Mem c0 ∧ cs.c1.Mem c1 ∧ cs.c2.Mem c2 ∧ cs.c3.Mem c3 ∧
    cs.c4.Mem c4 ∧ cs.c5.Mem c5 ∧ cs.c6.Mem c6 ∧
    ∀ {j : ℕ}, zf + 1 ≤ j →
      let aSubR := aQ.val - (j : ℝ) / (fsiQ : ℝ)
      let dj : ℤ := .ofNat (j - zf - 1)
      let xsIv : IntIv := ⟨xs0Lo - dj * stepXsHi, xs0Hi - dj * stepXsLo⟩
      ∃ x : ℝ, xsIv.Mem x ∧
        ∀ m : ℕ, kStart ≤ m → yQ.val ≤ aSubR - (m : ℝ) / (fsiR : ℝ) →
          aSubR - (m : ℝ) / (fsiR : ℝ) ≤ aQ.val - zQ.val - yQ.val →
          let u := aSubR - (m : ℝ) / (fsiR : ℝ)
          let t := ((m - kStart : ℕ) : ℝ) / ((fsiR * rScaleNat : ℕ) : ℝ)
          (if isLin then (1 / 2 : ℝ) / u + (1 / 4 : ℝ) / u ^ 2 + (13 / 40 : ℝ) / u ^ 3
           else let A := quadRatCoeffs bQ
                A.a1.val / u + A.a2.val / u ^ 2 + A.a3.val / u ^ 3 + A.a4.val / u ^ 4) ≤
            c0 + c1 * (x - t) + c2 * (x - t) ^ 2 + c3 * (x - t) ^ 3 +
            c4 * (x - t) ^ 4 + c5 * (x - t) ^ 5 + c6 * (x - t) ^ 6
  linExp_le : isLin = true → ∀ {u : ℝ}, yQ.val ≤ u →
    u / 15 * Real.exp (-u / 2) + 8000000 * Real.exp (-(2 * u)) ≤ (expAtUmin18 : ℝ) / (S18N : ℝ)
  quadCe_le : isLin = false → (quadCeQ bQ).val ≤ (ce18 : ℝ) / (S18N : ℝ)
  quadCeUmin_le : isLin = false → ∀ {u : ℝ}, yQ.val ≤ u →
    (quadCeQ bQ).val * u * Real.exp (-u / 2) ≤ (ceUmin18 : ℝ) / (S18N : ℝ)
  quadC2_le : isLin = false → ∀ {u : ℝ}, yQ.val ≤ u →
    Real.exp (-(2 * (u - 8))) * ((quadC2Hi18 bQ yQ : ℝ) / (S18N : ℝ)) ≤ (c2E2Umin18 : ℝ) / (S18N : ℝ)
  h4fLo_le : isLin = false → (h4fLo : ℝ) / (S18N : ℝ) ≤ 1 - harmonicSum 4 / bQ.val
  h4fHi_ge : isLin = false → 1 - harmonicSum 4 / bQ.val ≤ (h4fHi : ℝ) / (S18N : ℝ)
  t1_yf_ge : let kA0_yf := max (yfR + 1) (19 * fsiR + 1)
    let rA0 : ℝ := ((kA0_yf - 1 : ℕ) : ℝ) / (fsiR : ℝ)
    (3 * rA0 + 6) * Real.exp (-(rA0 / 2)) ≤ (t1_yf : ℝ) / (S18N : ℝ)
  tail_yf_ge : let kA0_yf := max (yfR + 1) (19 * fsiR + 1)
    let rA0 : ℝ := ((kA0_yf - 1 : ℕ) : ℝ) / (fsiR : ℝ)
    6 / (rA0 * Real.exp rA0) ≤ (tail_yf : ℝ) / (S18N : ℝ)

lemma profPrecompValid_mk {isLin : Bool} {fsiQ fsiR kStart rScaleNat zf yfR : ℕ}
    {aQ bQ zQ yQ : RatQ}
    (hfsiQ : 0 < fsiQ) (hfsiR : 0 < fsiR) (hrScale_pos : 0 < rScaleNat)
    (haW : aQ.WF) (hbW : bQ.WF) (hzW : zQ.WF) (hyW : yQ.WF)
    (hb1 : 1 ≤ bQ.val) (hbH4 : isLin = false → harmonicSum 4 ≤ bQ.val) (hy8 : 8 ≤ yQ.val) :
    let uMin := yQ
    let uMax0 := (aQ.sub zQ).sub yQ
    let uMax := if RatQ.lt uMin uMax0 then uMax0 else uMin.add ⟨1, 1⟩
    let u0 := (uMin.add uMax).div (RatQ.ofNat 2)
    let invB := (RatQ.ofNat 1).div bQ
    let invBHi := invB.to18Hi.toNat
    let invBLo := invB.to18Lo.toNat
    let A : QuadCoeff4 := if isLin then ⟨⟨1, 2⟩, ⟨1, 4⟩, ⟨13, 40⟩, ⟨0, 1⟩⟩ else quadRatCoeffs bQ
    let Ai : QuadCoeff4Nat := ⟨A.a1.to18Hi.toNat, A.a2.to18Hi.toNat, A.a3.to18Hi.toNat, A.a4.to18Hi.toNat⟩
    let rScale := RatQ.ofNat rScaleNat
    let rRef : RatQ := ⟨(kStart : ℤ), fsiR⟩
    let cs := poly7Coeffs A isLin uMin uMax rScale
    let ce18 := if isLin then 0 else (quadCeQ bQ).to18Hi.toNat
    let c2_18 := if isLin then 0 else quadC2Hi18 bQ uMin
    let eHalfUmin := (expNegHi18 uMin.num.toNat (2 * uMin.den)).toNat
    let ceUmin18 := if isLin then 0 else mulHiN ce18 (mulHiN uMin.to18Hi.toNat eHalfUmin)
    let c2E2Umin18 := if isLin then 0 else
      let uM8 := uMin.sub (RatQ.ofNat 8)
      let e2U := if uM8.isNonneg then (expNegHi18 (2 * uM8.num.toNat) uM8.den).toNat else S18N
      mulHiN c2_18 e2U
    let expAtUmin18 := if isLin then
        mulHiN (uMin.div (RatQ.ofNat 15)).to18Hi.toNat eHalfUmin +
        8000000 * (expNegHi18 (2 * uMin.num.toNat) uMin.den).toNat
      else ceUmin18 + c2E2Umin18
    let h4fQ := (RatQ.ofNat 1).sub ((⟨25, 12⟩ : RatQ).mul invB)
    let h4fLo := if h4fQ.isNonneg then h4fQ.to18Lo.toNat else 0
    let h4fHi := if h4fQ.isNonneg then h4fQ.to18Hi.toNat else 0
    let kA0_yf := max (yfR + 1) (19 * fsiR + 1)
    let rA0_yf : RatQ := ⟨(kA0_yf - 1 : ℤ), fsiR⟩
    let t1_yf := mulHiN (((RatQ.ofNat 3).mul rA0_yf).add (RatQ.ofNat 6)).to18Hi.toNat
                        (expNegHi18 rA0_yf.num.toNat (2 * rA0_yf.den)).toNat
    let tail_yf := mulHiN ((RatQ.ofNat 6).div rA0_yf).to18Hi.toNat
                          (expNegHi18 rA0_yf.num.toNat rA0_yf.den).toNat
    let qh0 : RatQ := ⟨(zf + 1 : ℤ), fsiQ⟩
    let xs0Q := (((aQ.sub qh0).sub rRef).sub u0).div rScale
    let xs0Lo : ℤ := xs0Q.to18Lo
    let xs0Hi : ℤ := xs0Q.to18Hi
    let xsStepDen := fsiQ * rScaleNat
    let stepXsLo : ℤ := .ofNat (S18N / xsStepDen)
    let stepXsHi : ℤ := .ofNat (ceilDivN S18N xsStepDen)
    ProfPrecompValid isLin fsiQ fsiR kStart rScaleNat zf yfR aQ bQ zQ yQ
      invBHi invBLo Ai cs ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi t1_yf tail_yf
      xs0Lo xs0Hi stepXsLo stepXsHi := by
  intro uMin uMax0 uMax u0 invB invBHi invBLo A Ai rScale rRef cs ce18 c2_18 eHalfUmin ceUmin18
    c2E2Umin18 expAtUmin18 h4fQ h4fLo h4fHi kA0_yf rA0_yf t1_yf tail_yf qh0 xs0Q xs0Lo xs0Hi
    xsStepDen stepXsLo stepXsHi
  have hS := S18N_real_pos
  have hfsiQR : (0 : ℝ) < (fsiQ : ℝ) := Nat.cast_pos.mpr hfsiQ
  have hfsiRR : (0 : ℝ) < (fsiR : ℝ) := Nat.cast_pos.mpr hfsiR
  have hrScaleR : (0 : ℝ) < (rScaleNat : ℝ) := Nat.cast_pos.mpr hrScale_pos
  have hb_pos : 0 < bQ.val := by linarith
  have hinvW : invB.WF := RatQ.div_wf _ _
  have hinvV : invB.val = 1 / bQ.val := by
    dsimp [invB]; rw [RatQ.div_val (RatQ.ofNat_wf 1) hbW (ratQ_num_ne_zero_of_pos hb_pos), RatQ.ofNat_val]; norm_num
  have huMin_num_nn : (0 : ℤ) ≤ uMin.num := by
    have h0 : 0 ≤ uMin.val := by linarith
    unfold RatQ.val at h0
    exact_mod_cast (div_nonneg_iff.mp h0).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr (Nat.cast_pos.mpr hyW)))
  have huMin_eq : (uMin.num.toNat : ℝ) / (uMin.den : ℝ) = uMin.val := by
    unfold RatQ.val; congr 1; exact_mod_cast Int.toNat_of_nonneg huMin_num_nn
  have heHalf : Real.exp (-uMin.val / 2) ≤ (eHalfUmin : ℝ) / (S18N : ℝ) := by
    dsimp [eHalfUmin]
    have h := expNegHi18_toNat_sound uMin.num.toNat (Nat.mul_pos (show 0 < 2 by decide) hyW)
    have harg : -((uMin.num.toNat : ℝ) / ((2 * uMin.den : ℕ) : ℝ)) = -uMin.val / 2 := by
      rw [← huMin_eq]; push_cast; ring
    rwa [harg] at h
  have hH4_eq : harmonicSum 4 = 25 / 12 := by
    unfold harmonicSum; rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]; norm_num
  have hh4fQ_wf : h4fQ.WF := RatQ.sub_wf _ _
  have hh4fQ_val : h4fQ.val = 1 - harmonicSum 4 / bQ.val := by
    dsimp [h4fQ]; rw [RatQ.sub_val (RatQ.ofNat_wf 1) (RatQ.mul_wf _ _),
      RatQ.mul_val (by unfold RatQ.WF; decide) hinvW, hinvV, RatQ.ofNat_val, hH4_eq]
    unfold RatQ.val; push_cast; ring
  have hrA0W : rA0_yf.WF := hfsiR
  have hrA0V : rA0_yf.val = ((kA0_yf - 1 : ℕ) : ℝ) / (fsiR : ℝ) := by
    dsimp [rA0_yf]; unfold RatQ.val; dsimp only; rw [Nat.cast_sub (by dsimp [kA0_yf]; lia)]; push_cast; rfl
  have hrA0_pos : 0 < rA0_yf.val := by
    rw [hrA0V]; exact div_pos (by exact_mod_cast (show 0 < kA0_yf - 1 by dsimp [kA0_yf]; lia)) hfsiRR
  have hrA0_num_nn : (0 : ℤ) ≤ rA0_yf.num := by dsimp [rA0_yf]; lia
  have hrA0_eq : (rA0_yf.num.toNat : ℝ) / (rA0_yf.den : ℝ) = rA0_yf.val := by
    unfold RatQ.val; congr 1; exact_mod_cast Int.toNat_of_nonneg hrA0_num_nn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hinvV]; exact ratQ_to18Hi_toNat_sound hinvW (by rw [hinvV]; positivity)
  · rw [← hinvV]; exact ratQ_to18Lo_toNat_sound hinvW (by rw [hinvV]; positivity)
  · intro u uLo18 hu huPos huLo
    exact keptEnv_le_keptBoundNat18 isLin hbW hb1 hyW hy8 hu huPos huLo
  · -- `poly_bound`
    have huMax0W : uMax0.WF := RatQ.sub_wf _ _
    have huMaxW : uMax.WF := by dsimp [uMax]; split_ifs; exact huMax0W; exact RatQ.add_wf _ _
    have huMax0V : uMax0.val = aQ.val - zQ.val - yQ.val := by
      dsimp [uMax0]; rw [RatQ.sub_val (RatQ.sub_wf _ _) hyW, RatQ.sub_val haW hzW]
    have h1Q : (⟨1, 1⟩ : RatQ).val = 1 := by unfold RatQ.val; norm_num
    have huMin_le_uMax : uMin.val ≤ uMax.val := by
      dsimp [uMax]; split_ifs with hlt
      · exact ((RatQ.lt_iff hyW huMax0W).mp hlt).le
      · rw [RatQ.add_val hyW (by unfold RatQ.WF; decide), h1Q]; linarith
    have huMax0_le_uMax : uMax0.val ≤ uMax.val := by
      dsimp [uMax]; split_ifs with hlt
      · exact le_rfl
      · have hge : uMax0.val ≤ uMin.val := not_lt.mp (fun h => hlt ((RatQ.lt_iff hyW huMax0W).mpr h))
        rw [RatQ.add_val hyW (by unfold RatQ.WF; decide), h1Q]; linarith
    have hu0V : u0.val = (uMin.val + uMax.val) / 2 := by
      dsimp [u0]; rw [RatQ.div_val (RatQ.add_wf _ _) (RatQ.ofNat_wf 2) (by unfold RatQ.ofNat; decide),
        RatQ.add_val hyW huMaxW, RatQ.ofNat_val]; push_cast; rfl
    have hrScaleW : rScale.WF := RatQ.ofNat_wf rScaleNat
    have hrScaleV : rScale.val = (rScaleNat : ℝ) := by dsimp [rScale]; rw [RatQ.ofNat_val]
    have hrRefW : rRef.WF := hfsiR
    have hrRefV : rRef.val = (kStart : ℝ) / (fsiR : ℝ) := by dsimp [rRef]; unfold RatQ.val; rfl
    have hqh0W : qh0.WF := hfsiQ
    have hqh0V : qh0.val = ((zf + 1 : ℕ) : ℝ) / (fsiQ : ℝ) := by
      dsimp [qh0]; unfold RatQ.val; dsimp only; push_cast; rfl
    have hxs0V : xs0Q.val = ((aQ.val - qh0.val) - rRef.val - u0.val) / rScale.val := by
      dsimp [xs0Q]
      rw [RatQ.div_val (RatQ.sub_wf _ _) hrScaleW (ratQ_num_ne_zero_of_pos (by rw [hrScaleV]; exact hrScaleR)),
          RatQ.sub_val (RatQ.sub_wf _ _) (RatQ.div_wf _ _),
          RatQ.sub_val (RatQ.sub_wf _ _) hrRefW, RatQ.sub_val haW hqh0W]
    have hAwf_pos : A.a1.WF ∧ A.a2.WF ∧ A.a3.WF ∧ A.a4.WF ∧
        0 ≤ A.a1.val ∧ 0 ≤ A.a2.val ∧ 0 ≤ A.a3.val ∧ 0 ≤ A.a4.val := by
      cases isLin with
      | true =>
        dsimp [A]; refine ⟨by unfold RatQ.WF; decide, by unfold RatQ.WF; decide, by unfold RatQ.WF; decide,
          by unfold RatQ.WF; decide, ?_, ?_, ?_, ?_⟩ <;> (unfold RatQ.val; norm_num)
      | false =>
        dsimp [A]; have hw := quadRatCoeffs_vals hbW hb_pos; have hp := quadRatCoeffs_pos hbW hb1
        exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hpoly_pt⟩ :=
      poly7Coeffs_sound hAwf_pos.1 hAwf_pos.2.1 hAwf_pos.2.2.1 hAwf_pos.2.2.2.1
        hAwf_pos.2.2.2.2.1 hAwf_pos.2.2.2.2.2.1 hAwf_pos.2.2.2.2.2.2.1 hAwf_pos.2.2.2.2.2.2.2
        hyW huMaxW hrScaleW (by linarith) huMin_le_uMax (by rw [hrScaleV]; exact hrScaleR)
    refine ⟨c0, c1, c2, c3, c4, c5, c6, hc0, hc1, hc2, hc3, hc4, hc5, hc6, ?_⟩
    intro j hj
    set aSubR : ℝ := aQ.val - (j : ℝ) / (fsiQ : ℝ)
    set dj : ℤ := .ofNat (j - zf - 1)
    set xsIv : IntIv := ⟨xs0Lo - dj * stepXsHi, xs0Hi - dj * stepXsLo⟩
    set xR : ℝ := (aSubR - rRef.val - u0.val) / rScale.val
    refine ⟨xR, ?_, ?_⟩
    · have hxR_eq : xR = xs0Q.val - ((j - zf - 1 : ℕ) : ℝ) / ((xsStepDen : ℕ) : ℝ) := by
        dsimp [xR, aSubR, xsStepDen]; rw [hxs0V, hqh0V, hrScaleV]
        have hsub_j : ((j - zf - 1 : ℕ) : ℝ) = (j : ℝ) - ((zf + 1 : ℕ) : ℝ) := by
          rw [Nat.sub_sub, Nat.cast_sub hj]
        rw [hsub_j]; push_cast; field_simp [hfsiQR.ne', hrScaleR.ne']; ring
      have hxs0W : xs0Q.WF := RatQ.div_wf _ _
      have hlo0 : (xs0Lo : ℝ) / (S18N : ℝ) ≤ xs0Q.val := by
        dsimp [xs0Lo]; rw [S18N_real_eq]; exact ratQ_to18Lo_sound hxs0W
      have hhi0 : xs0Q.val ≤ (xs0Hi : ℝ) / (S18N : ℝ) := by
        dsimp [xs0Hi]; rw [S18N_real_eq]; exact ratQ_to18Hi_sound hxs0W
      have hden_pos : 0 < xsStepDen := Nat.mul_pos hfsiQ hrScale_pos
      have hstepLo : (stepXsLo : ℝ) / (S18N : ℝ) ≤ 1 / (xsStepDen : ℝ) := by
        dsimp [stepXsLo]
        have h1 := div_le_div_of_nonneg_right (floorDivN_le S18N hden_pos) hS.le
        refine h1.trans (le_of_eq ?_); field_simp [hS.ne', (Nat.cast_pos.mpr hden_pos).ne']
      have hstepHi : 1 / (xsStepDen : ℝ) ≤ (stepXsHi : ℝ) / (S18N : ℝ) := by
        dsimp [stepXsHi]; push_cast
        have h1 := div_le_div_of_nonneg_right (le_ceilDivN S18N hden_pos) hS.le
        refine le_trans (le_of_eq ?_) h1; field_simp [hS.ne', (Nat.cast_pos.mpr hden_pos).ne']
      have hdj_nn : (0 : ℝ) ≤ (dj : ℝ) := by dsimp [dj]; positivity
      have hdj_eq : (dj : ℝ) = ((j - zf - 1 : ℕ) : ℝ) := by dsimp [dj]; rfl
      unfold IntIv.Mem; dsimp only [xsIv]; rw [S18N_real_eq] at *
      constructor
      · rw [hxR_eq, ← hdj_eq]; push_cast; rw [sub_div, mul_div_assoc]
        have hm := mul_le_mul_of_nonneg_left hstepHi hdj_nn; rw [mul_one_div] at hm; linarith
      · rw [hxR_eq, ← hdj_eq]; push_cast; rw [sub_div, mul_div_assoc]
        have hm := mul_le_mul_of_nonneg_left hstepLo hdj_nn; rw [mul_one_div] at hm; linarith
    · intro m hm hulo huhi
      set u := aSubR - (m : ℝ) / (fsiR : ℝ)
      set t := ((m - kStart : ℕ) : ℝ) / ((fsiR * rScaleNat : ℕ) : ℝ)
      have hu_eq : u = (uMin.val + uMax.val) / 2 + rScale.val * (xR - t) := by
        dsimp [u, xR, t]; rw [hu0V, hrRefV, hrScaleV, Nat.cast_sub hm]; push_cast
        field_simp [hfsiRR.ne', hrScaleR.ne']; ring
      have hp := hpoly_pt u xR t hulo (by linarith) hu_eq
      cases isLin with
      | true =>
        simp only [↓reduceIte, add_zero] at hp ⊢
        have h1 : A.a1.val = 1 / 2 := by dsimp [A]; unfold RatQ.val; norm_num
        have h2 : A.a2.val = 1 / 4 := by dsimp [A]; unfold RatQ.val; norm_num
        have h3 : A.a3.val = 13 / 40 := by dsimp [A]; unfold RatQ.val; norm_num
        rwa [h1, h2, h3] at hp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
        exact hp
  · -- `linExp_le`
    intro hlin u hu
    subst hlin
    have hue_le : u * Real.exp (-u / 2) ≤ uMin.val * Real.exp (-uMin.val / 2) := by
      have h := mul_exp_neg_le_of_ge (r0 := uMin.val) (r := u) (c := 1 / 2) (by norm_num) (by linarith) hu
      have he1 : -(1 / 2 * u) = -u / 2 := by ring
      have he2 : -(1 / 2 * uMin.val) = -uMin.val / 2 := by ring
      rwa [he1, he2] at h
    have hdiv_v : (uMin.div (RatQ.ofNat 15)).val = uMin.val / 15 := by
      rw [RatQ.div_val hyW (RatQ.ofNat_wf 15) (by unfold RatQ.ofNat; decide), RatQ.ofNat_val]; push_cast; rfl
    have h15 : uMin.val / 15 ≤ ((uMin.div (RatQ.ofNat 15)).to18Hi.toNat : ℝ) / (S18N : ℝ) := by
      rw [← hdiv_v]; exact ratQ_to18Hi_toNat_sound (RatQ.div_wf _ _) (by rw [hdiv_v]; linarith)
    have he15 : u / 15 * Real.exp (-u / 2) ≤
        (mulHiN (uMin.div (RatQ.ofNat 15)).to18Hi.toNat eHalfUmin : ℝ) / (S18N : ℝ) := by
      have hm := mulHiN_sound (by linarith) (Real.exp_pos _).le h15 heHalf
      have : u / 15 * Real.exp (-u / 2) ≤ uMin.val / 15 * Real.exp (-uMin.val / 2) := by linarith
      exact this.trans hm
    have he2u : 8000000 * Real.exp (-(2 * u)) ≤
        ((8000000 * (expNegHi18 (2 * uMin.num.toNat) uMin.den).toNat : ℕ) : ℝ) / (S18N : ℝ) := by
      have hexp := expNegHi18_toNat_sound (2 * uMin.num.toNat) hyW
      have harg : -(((2 * uMin.num.toNat : ℕ) : ℝ) / (uMin.den : ℝ)) = -(2 * uMin.val) := by
        rw [← huMin_eq]; push_cast; ring
      rw [harg] at hexp
      have hle := (Real.exp_le_exp.mpr (by linarith : -(2 * u) ≤ -(2 * uMin.val))).trans hexp
      push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hle (by norm_num)
    dsimp only [expAtUmin18]; simp only [↓reduceIte]; push_cast at he2u ⊢; rw [add_div]; linarith
  · -- `quadCe_le`
    intro hf; subst hf
    have hCe := quadCeQ_val hbW hb_pos
    dsimp only [ce18]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ratQ_to18Hi_toNat_sound hCe.1 (by rw [hCe.2]; positivity)
  · -- `quadCeUmin_le`
    intro hf u hu; subst hf
    have hCe := quadCeQ_val hbW hb_pos
    have hCe_nn : 0 ≤ (quadCeQ bQ).val := by rw [hCe.2]; positivity
    have hce1 := ratQ_to18Hi_toNat_sound hCe.1 hCe_nn
    have huM1 := ratQ_to18Hi_toNat_sound hyW (by linarith)
    have hprod1 := mulHiN_sound (by linarith) (Real.exp_pos _).le huM1 heHalf
    have hue_le : u * Real.exp (-u / 2) ≤ uMin.val * Real.exp (-uMin.val / 2) := by
      have h := mul_exp_neg_le_of_ge (r0 := uMin.val) (r := u) (c := 1 / 2) (by norm_num) (by linarith) hu
      have he1 : -(1 / 2 * u) = -u / 2 := by ring
      have he2 : -(1 / 2 * uMin.val) = -uMin.val / 2 := by ring
      rwa [he1, he2] at h
    dsimp only [ceUmin18, ce18]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hue_le hCe_nn).trans (mulHiN_sound hCe_nn (by positivity) hce1 hprod1)
  · -- `quadC2_le`
    intro hf u hu; subst hf
    dsimp only [c2E2Umin18, c2_18]; simp only [Bool.false_eq_true, ↓reduceIte]
    set uM8 := uMin.sub (RatQ.ofNat 8)
    have he2U : Real.exp (-(2 * (u - 8))) ≤
        ((if uM8.isNonneg then (expNegHi18 (2 * uM8.num.toNat) uM8.den).toNat else S18N : ℕ) : ℝ) / (S18N : ℝ) := by
      by_cases hnn : uM8.isNonneg = true
      · simp only [hnn, ↓reduceIte]
        have hsub_v : uM8.val = uMin.val - 8 := by
          rw [RatQ.sub_val hyW (RatQ.ofNat_wf 8), RatQ.ofNat_val]; push_cast; rfl
        have hnum_nn : (0 : ℤ) ≤ uM8.num := (RatQ.isNonneg_iff.mp hnn).1
        have hden_pos : 0 < uM8.den := (RatQ.isNonneg_iff.mp hnn).2
        have harg : -(((2 * uM8.num.toNat : ℕ) : ℝ) / (uM8.den : ℝ)) = -(2 * (uMin.val - 8)) := by
          rw [← hsub_v]; unfold RatQ.val; push_cast
          rw [show (uM8.num.toNat : ℝ) = (uM8.num : ℝ) by exact_mod_cast Int.toNat_of_nonneg hnum_nn]; ring
        have hexp := expNegHi18_toNat_sound (2 * uM8.num.toNat) hden_pos
        rw [harg] at hexp; exact (Real.exp_le_exp.mpr (by linarith)).trans hexp
      · simp only [hnn, Bool.false_eq_true, ↓reduceIte]; rw [div_self hS.ne']
        exact Real.exp_le_one_iff.mpr (by linarith)
    rw [mul_comm]
    exact mulHiN_sound (by positivity) (Real.exp_pos _).le le_rfl he2U
  · -- `h4fLo_le`
    intro hf
    have hnn : 0 ≤ 1 - harmonicSum 4 / bQ.val := by rw [sub_nonneg, div_le_one hb_pos]; exact hbH4 hf
    have hqnn : h4fQ.isNonneg = true := RatQ.isNonneg_iff.mpr ⟨by
      have h1 : 0 ≤ h4fQ.val := by rw [hh4fQ_val]; exact hnn
      unfold RatQ.val at h1
      exact_mod_cast (div_nonneg_iff.mp h1).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr (Nat.cast_pos.mpr hh4fQ_wf))),
      hh4fQ_wf⟩
    dsimp only [h4fLo]; simp only [hqnn, ↓reduceIte]; rw [← hh4fQ_val]
    exact ratQ_to18Lo_toNat_sound hh4fQ_wf (by rw [hh4fQ_val]; exact hnn)
  · -- `h4fHi_ge`
    intro hf
    have hnn : 0 ≤ 1 - harmonicSum 4 / bQ.val := by rw [sub_nonneg, div_le_one hb_pos]; exact hbH4 hf
    have hqnn : h4fQ.isNonneg = true := RatQ.isNonneg_iff.mpr ⟨by
      have h1 : 0 ≤ h4fQ.val := by rw [hh4fQ_val]; exact hnn
      unfold RatQ.val at h1
      exact_mod_cast (div_nonneg_iff.mp h1).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr (Nat.cast_pos.mpr hh4fQ_wf))),
      hh4fQ_wf⟩
    dsimp only [h4fHi]; simp only [hqnn, ↓reduceIte]; rw [← hh4fQ_val]
    exact ratQ_to18Hi_toNat_sound hh4fQ_wf (by rw [hh4fQ_val]; exact hnn)
  · -- `t1_yf_ge`
    dsimp only [t1_yf]
    have h36W : (((RatQ.ofNat 3).mul rA0_yf).add (RatQ.ofNat 6)).WF := RatQ.add_wf _ _
    have h36V : (((RatQ.ofNat 3).mul rA0_yf).add (RatQ.ofNat 6)).val = 3 * rA0_yf.val + 6 := by
      rw [RatQ.add_val (RatQ.mul_wf _ _) (RatQ.ofNat_wf 6), RatQ.mul_val (RatQ.ofNat_wf 3) hrA0W,
          RatQ.ofNat_val, RatQ.ofNat_val]; norm_num
    have h36 := ratQ_to18Hi_toNat_sound h36W (by rw [h36V]; linarith)
    rw [h36V] at h36
    have he := expNegHi18_toNat_sound rA0_yf.num.toNat (Nat.mul_pos (show 0 < 2 by decide) hrA0W)
    have harg : -((rA0_yf.num.toNat : ℝ) / ((2 * rA0_yf.den : ℕ) : ℝ)) = -(rA0_yf.val / 2) := by
      rw [← hrA0_eq]; push_cast; ring
    rw [harg] at he
    rw [← hrA0V]; exact mulHiN_sound (by linarith) (Real.exp_pos _).le h36 he
  · -- `tail_yf_ge`
    dsimp only [tail_yf]
    have h6W : ((RatQ.ofNat 6).div rA0_yf).WF := RatQ.div_wf _ _
    have h6V : ((RatQ.ofNat 6).div rA0_yf).val = 6 / rA0_yf.val := by
      rw [RatQ.div_val (RatQ.ofNat_wf 6) hrA0W (ratQ_num_ne_zero_of_pos hrA0_pos), RatQ.ofNat_val]; norm_num
    have h6 := ratQ_to18Hi_toNat_sound h6W (by rw [h6V]; positivity)
    rw [h6V] at h6
    have he := expNegHi18_toNat_sound rA0_yf.num.toNat hrA0W
    have harg : -((rA0_yf.num.toNat : ℝ) / (rA0_yf.den : ℝ)) = -rA0_yf.val := by rw [hrA0_eq]
    rw [harg] at he
    have hrew : 6 / (rA0_yf.val * Real.exp rA0_yf.val) = (6 / rA0_yf.val) * Real.exp (-rA0_yf.val) := by
      rw [Real.exp_neg]; ring
    rw [← hrA0V, hrew]; exact mulHiN_sound (by positivity) (Real.exp_pos _).le h6 he

/-! ### 2.3 Diagonal Same-Bin Soundness (`diagS_sound`) -/

theorem diagS_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {isLin : Bool} {fsiQ j mQHi expAtUmin18 : ℕ} {Ai : QuadCoeff4Nat}
    {aQ bQ uMin : RatQ}
    (hfsiQ : 0 < fsiQ) (hq128 : fsiQ ∣ 128)
    (haW : aQ.WF) (hbW : bQ.WF) (hb1 : 1 ≤ bQ.val)
    (hbH4 : isLin = false → harmonicSum 4 ≤ bQ.val) (hb10k : bQ.val ≤ 10001)
    (_huW : uMin.WF) (hu8 : 8 ≤ uMin.val)
    (hj_ge : uMin.val ≤ ((j - 1 : ℕ) : ℝ) / (fsiQ : ℝ)) (hj2 : 2 ≤ j)
    (hmQHi : binSurrMass fsiQ j ≤ (mQHi : ℝ) / (S18N : ℝ))
    (hkeptBd : ∀ {u : ℝ} {uLo18 : ℕ}, uMin.val ≤ u → 0 < uLo18 → (uLo18 : ℝ) / (S18N : ℝ) ≤ u →
      keptEnv isLin bQ.val u ≤ (keptBoundNat18 Ai isLin expAtUmin18 uLo18 : ℝ) / (S18N : ℝ))
    {M : ℝ} (hM_pos : 0 < M) (haM : aQ.val ≤ Real.log M) (hMb : Real.log M ≤ bQ.val)
    {perQR : ℕ → ℕ → ℝ} (hper_nn : ∀ q r, 0 ≤ perQR q r)
    (hper_le : ∀ q ∈ swBinPrimes fsiQ j, ∀ r ∈ swBinPrimes fsiQ j, q < r →
      (M < (q : ℝ) * (r : ℝ) * (r : ℝ) → perQR q r = 0) ∧
      ((q : ℝ) * (r : ℝ) * (r : ℝ) ≤ M →
        let t := Real.log (M / ((q : ℝ) * (r : ℝ)))
        let ql : RatQ := ⟨(j - 1 : ℤ), fsiQ⟩
        perQR q r ≤ keptEnv isLin bQ.val t -
          if isLin then Real.exp (-(2 * (t - ql.val))) * normPrimePowerReal 1 ql.val
          else (1 / Real.exp t) *
            ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp ql.val))).filter Nat.Prime,
              quadMajorant 4 bQ.val ((p : ℝ) / Real.exp t) / bQ.val)) :
    let diagS : ℕ :=
      if 3 * (j - 1) * bQ.den < bQ.num.toNat * fsiQ then
        let ql : RatQ := ⟨(j - 1 : ℤ), fsiQ⟩
        let qh : RatQ := ⟨(j : ℤ), fsiQ⟩
        let aSub := aQ.sub (qh.mul (RatQ.ofNat 2))
        let uLoD := if RatQ.le ql aSub then aSub else ql
        let uHiD := bQ.sub (ql.mul (RatQ.ofNat 2))
        let keptD := keptBoundNat18 Ai isLin expAtUmin18 uLoD.to18Lo.toNat
        let remD :=
          if isLin then
            let diff := uHiD.sub ql
            if diff.isNonneg then mulLoN (primeMomentFloor18 ql).toNat (expNegLo18 (2 * diff.num.toNat) diff.den).toNat
            else 0
          else (betaPrefixLower18 ql uLoD uHiD bQ 4).toNat
        let diffD := keptD - remD
        let qDiagBound := if j ≤ 19 * fsiQ then mQHi else (harmonicsHi18 ql qh).toNat
        ceilDivN (qDiagBound * diffD) (2 * S18N)
      else 0
    ∑ q ∈ swBinPrimes fsiQ j, ∑ r ∈ (swBinPrimes fsiQ j).filter (fun r => q < r),
      (1 : ℝ) / ((q : ℝ) * (r : ℝ)) * perQR q r ≤
      binPrimeMass fsiQ j * ((diagS : ℝ) / (S18N : ℝ)) := by
  intro diagS
  have hS := S18N_real_pos
  have hfsiQR : (0 : ℝ) < (fsiQ : ℝ) := Nat.cast_pos.mpr hfsiQ
  set ql : RatQ := ⟨(j - 1 : ℤ), fsiQ⟩
  set qh : RatQ := ⟨(j : ℤ), fsiQ⟩
  have hqlW : ql.WF := hfsiQ
  have hqhW : qh.WF := hfsiQ
  have hqlV : ql.val = ((j - 1 : ℕ) : ℝ) / (fsiQ : ℝ) := by
    dsimp [ql]; unfold RatQ.val; dsimp only; rw [Nat.cast_sub (by lia)]; push_cast; rfl
  have hqhV : qh.val = (j : ℝ) / (fsiQ : ℝ) := by dsimp [qh]; unfold RatQ.val; rfl
  have hql8 : 8 ≤ ql.val := by rw [hqlV]; exact hu8.trans hj_ge
  have hb_num_nn : (0 : ℤ) ≤ bQ.num := by
    have h0 : 0 ≤ bQ.val := by linarith
    unfold RatQ.val at h0
    exact_mod_cast (div_nonneg_iff.mp h0).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr (Nat.cast_pos.mpr hbW)))
  have hb_eq : (bQ.num.toNat : ℝ) / (bQ.den : ℝ) = bQ.val := by
    unfold RatQ.val; congr 1; exact_mod_cast Int.toNat_of_nonneg hb_num_nn
  by_cases h3 : 3 * (j - 1) * bQ.den < bQ.num.toNat * fsiQ
  · have h3_real : 3 * ql.val < bQ.val := by
      rw [hqlV, ← hb_eq, mul_div_assoc', div_lt_div_iff₀ hfsiQR (Nat.cast_pos.mpr hbW)]
      exact_mod_cast h3
    set aSub := aQ.sub (qh.mul (RatQ.ofNat 2))
    set uLoD := if RatQ.le ql aSub then aSub else ql
    set uHiD := bQ.sub (ql.mul (RatQ.ofNat 2))
    set keptD := keptBoundNat18 Ai isLin expAtUmin18 uLoD.to18Lo.toNat
    set remD :=
      if isLin then
        let diff := uHiD.sub ql
        if diff.isNonneg then mulLoN (primeMomentFloor18 ql).toNat (expNegLo18 (2 * diff.num.toNat) diff.den).toNat
        else 0
      else (betaPrefixLower18 ql uLoD uHiD bQ 4).toNat
    set diffD := keptD - remD
    set qDiagBound := if j ≤ 19 * fsiQ then mQHi else (harmonicsHi18 ql qh).toNat
    have haSubW : aSub.WF := RatQ.sub_wf _ _
    have haSubV : aSub.val = aQ.val - 2 * qh.val := by
      dsimp [aSub]; rw [RatQ.sub_val haW (RatQ.mul_wf _ _), RatQ.mul_val hqhW (RatQ.ofNat_wf 2), RatQ.ofNat_val]; ring
    have huLoDW : uLoD.WF := by dsimp [uLoD]; split_ifs; exact haSubW; exact hqlW
    have huLoDV : uLoD.val = max ql.val aSub.val := by
      dsimp [uLoD]; split_ifs with hle
      · rw [max_eq_right ((RatQ.le_iff hqlW haSubW).mp hle)]
      · rw [max_eq_left (le_of_not_ge fun h => hle ((RatQ.le_iff hqlW haSubW).mpr h))]
    have huHiDW : uHiD.WF := RatQ.sub_wf _ _
    have huHiDV : uHiD.val = bQ.val - 2 * ql.val := by
      dsimp [uHiD]; rw [RatQ.sub_val hbW (RatQ.mul_wf _ _), RatQ.mul_val hqlW (RatQ.ofNat_wf 2), RatQ.ofNat_val]; ring
    have huLoD_ge8 : 8 ≤ uLoD.val := by rw [huLoDV]; exact hql8.trans (le_max_left _ _)
    have huLoD_ge_uMin : uMin.val ≤ uLoD.val := by
      rw [huLoDV]; exact (by rw [hqlV]; exact hj_ge : uMin.val ≤ ql.val).trans (le_max_left _ _)
    have huLo18_pos : 0 < uLoD.to18Lo.toNat := by
      have h1 := ratQ_to18Lo_sound huLoDW
      have h2 : (7 : ℝ) < (uLoD.to18Lo : ℝ) / (SW18 : ℝ) := by
        unfold RatQ.to18Lo
        have hne : uLoD.den ≠ 0 := huLoDW.ne'
        simp only [beq_iff_eq, hne, ↓reduceIte]
        have hlt : (uLoD.num * SW18 : ℤ) < ((uLoD.num * SW18) / (uLoD.den : ℤ) + 1) * (uLoD.den : ℤ) := by
          have hd : (0 : ℤ) < (uLoD.den : ℤ) := Int.natCast_pos.mpr huLoDW
          have := Int.mul_ediv_add_emod (uLoD.num * SW18) (uLoD.den : ℤ)
          have := Int.emod_lt_of_pos (uLoD.num * SW18) hd; lia
        have hltR : (uLoD.num : ℝ) * (SW18 : ℝ) < ((((uLoD.num * SW18) / (uLoD.den : ℤ) : ℤ) : ℝ) + 1) * (uLoD.den : ℝ) := by
          exact_mod_cast hlt
        have hdR : (0 : ℝ) < (uLoD.den : ℝ) := Nat.cast_pos.mpr huLoDW
        have hval : (uLoD.num : ℝ) = uLoD.val * (uLoD.den : ℝ) := by unfold RatQ.val; field_simp [hdR.ne']
        rw [hval] at hltR
        have hS18 : (1 : ℝ) / (SW18 : ℝ) < 1 := by unfold SW18; norm_num
        have hdiv : uLoD.val - 1 / (SW18 : ℝ) < (((uLoD.num * SW18) / (uLoD.den : ℤ) : ℤ) : ℝ) / (SW18 : ℝ) := by
          rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ SW18_real_pos]; nlinarith only [hltR, hdR, SW18_real_pos]
        linarith
      have hpos : (0 : ℝ) < (uLoD.to18Lo : ℝ) := (div_pos_iff_of_pos_right SW18_real_pos).mp (by linarith)
      have hposZ : (0 : ℤ) < uLoD.to18Lo := by exact_mod_cast hpos
      lia
    have hkeptD_ge : keptEnv isLin bQ.val uLoD.val ≤ (keptD : ℝ) / (S18N : ℝ) :=
      hkeptBd huLoD_ge_uMin huLo18_pos (ratQ_to18Lo_toNat_sound huLoDW (by linarith))
    have hpt_le : ∀ q ∈ swBinPrimes fsiQ j, ∀ r ∈ (swBinPrimes fsiQ j).filter (fun r => q < r),
        perQR q r ≤ (diffD : ℝ) / (S18N : ℝ) := by
      intro q hq r hr
      have hr' := Finset.mem_filter.mp hr
      by_cases hgt : M < (q : ℝ) * (r : ℝ) * (r : ℝ)
      · rw [(hper_le q hq r hr'.1 hr'.2).1 hgt]; positivity
      · push Not at hgt
        have hper := (hper_le q hq r hr'.1 hr'.2).2 hgt
        set t := Real.log (M / ((q : ℝ) * (r : ℝ)))
        have hmem : ∀ p ∈ swBinPrimes fsiQ j, Real.exp ql.val < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp qh.val := by
          intro p hp; unfold swBinPrimes at hp
          have hj_not : ¬ j ≤ 1 := by lia
          simp only [hj_not, ↓reduceIte, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hp
          rw [hqlV, hqhV]
          exact ⟨hp.2.2.2, (Nat.cast_le.mpr hp.1).trans (Nat.floor_le (Real.exp_pos _).le)⟩
        have hq_bd := hmem q hq; have hr_bd := hmem r hr'.1
        have hq_pos : (0 : ℝ) < (q : ℝ) := (Real.exp_pos _).trans hq_bd.1
        have hr_pos : (0 : ℝ) < (r : ℝ) := (Real.exp_pos _).trans hr_bd.1
        have ht_ge_ql : ql.val ≤ t := by
          have hr_le : (r : ℝ) ≤ M / ((q : ℝ) * (r : ℝ)) := (le_div_iff₀ (mul_pos hq_pos hr_pos)).mpr (by nlinarith)
          have hlog := Real.log_lt_log (Real.exp_pos _) (hr_bd.1.trans_le hr_le)
          rw [Real.log_exp] at hlog; exact hlog.le
        have ht_ge_aSub : aSub.val ≤ t := by
          have hlog_qr : Real.log ((q : ℝ) * (r : ℝ)) ≤ 2 * qh.val := by
            rw [Real.log_mul hq_pos.ne' hr_pos.ne']
            have h1 := (Real.log_le_log hq_pos hq_bd.2).trans_eq (Real.log_exp _)
            have h2 := (Real.log_le_log hr_pos hr_bd.2).trans_eq (Real.log_exp _)
            linarith
          have ht_eq : t = Real.log M - Real.log ((q : ℝ) * (r : ℝ)) :=
            Real.log_div hM_pos.ne' (mul_pos hq_pos hr_pos).ne'
          rw [haSubV, ht_eq]; linarith
        have ht_ge_uLoD : uLoD.val ≤ t := by rw [huLoDV]; exact max_le ht_ge_ql ht_ge_aSub
        have ht_le_uHiD : t ≤ uHiD.val := by
          have hlog_qr : 2 * ql.val < Real.log ((q : ℝ) * (r : ℝ)) := by
            rw [Real.log_mul hq_pos.ne' hr_pos.ne']
            have h1 := (Real.log_exp _).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hq_bd.1)
            have h2 := (Real.log_exp _).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hr_bd.1)
            linarith
          have ht_eq : t = Real.log M - Real.log ((q : ℝ) * (r : ℝ)) :=
            Real.log_div hM_pos.ne' (mul_pos hq_pos hr_pos).ne'
          rw [huHiDV, ht_eq]; linarith
        have hkept_le : keptEnv isLin bQ.val t ≤ (keptD : ℝ) / (S18N : ℝ) :=
          (keptEnv_anti isLin hb1 huLoD_ge8 ht_ge_uLoD).trans hkeptD_ge
        have hrem_le : (remD : ℝ) / (S18N : ℝ) ≤
            (if isLin then Real.exp (-(2 * (t - ql.val))) * normPrimePowerReal 1 ql.val
             else (1 / Real.exp t) *
               ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp ql.val))).filter Nat.Prime,
                 quadMajorant 4 bQ.val ((p : ℝ) / Real.exp t) / bQ.val) := by
          cases isLin with
          | true =>
            dsimp only [remD]; simp only [↓reduceIte]
            set diff := uHiD.sub ql
            by_cases hnn : diff.isNonneg = true
            · simp only [hnn, ↓reduceIte]
              have hdiffW : diff.WF := RatQ.sub_wf _ _
              have hdiffV : diff.val = uHiD.val - ql.val := RatQ.sub_val huHiDW hqlW
              have hnum_nn : (0 : ℤ) ≤ diff.num := (RatQ.isNonneg_iff.mp hnn).1
              have hdiff_eq : (diff.num.toNat : ℝ) / (diff.den : ℝ) = diff.val := by
                unfold RatQ.val; congr 1; exact_mod_cast Int.toNat_of_nonneg hnum_nn
              have hpm := primeMomentFloor18_sound hGRH hqlW hql8
              have hpm' : ((primeMomentFloor18 ql).toNat : ℝ) / (S18N : ℝ) ≤ normPrimePowerReal 1 ql.val := by
                rw [S18N_real_eq, show ((primeMomentFloor18 ql).toNat : ℝ) = (primeMomentFloor18 ql : ℝ) by
                  exact_mod_cast Int.toNat_of_nonneg hpm.1]
                exact hpm.2
              have hsmall : 2 * diff.num.toNat ≤ 1000000 * diff.den := by
                have hle : diff.val ≤ 10001 := by rw [hdiffV, huHiDV]; linarith
                have hlt : (diff.num.toNat : ℝ) ≤ 10001 * (diff.den : ℝ) := by
                  rwa [← hdiff_eq, div_le_iff₀ (Nat.cast_pos.mpr hdiffW)] at hle
                have hltN : diff.num.toNat ≤ 10001 * diff.den := by exact_mod_cast hlt
                lia
              have hexp := expNegLo18_toNat_sound hdiffW hsmall
              have harg : -(((2 * diff.num.toNat : ℕ) : ℝ) / (diff.den : ℝ)) = -(2 * diff.val) := by
                rw [← hdiff_eq]; push_cast; ring
              rw [harg] at hexp
              have hexp_le : ((expNegLo18 (2 * diff.num.toNat) diff.den).toNat : ℝ) / (S18N : ℝ) ≤
                  Real.exp (-(2 * (t - ql.val))) :=
                hexp.trans (Real.exp_le_exp.mpr (by rw [hdiffV]; linarith))
              rw [mul_comm (Real.exp _)]
              exact mulLoN_sound hpm' hexp_le
            · simp only [hnn, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div]
              exact mul_nonneg (Real.exp_pos _).le (by unfold normPrimePowerReal; positivity)
          | false =>
            dsimp only [remD]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hH4 := hbH4 rfl
            have hbp := betaPrefixLower18_sound hGRH hqlW hql8 huLoDW huHiDW hbW (by linarith)
              (by rw [huLoDV]; exact le_max_left _ _) (by rw [huHiDV]; linarith)
              ht_ge_uLoD ht_le_uHiD le_rfl hH4
            rw [S18N_real_eq, show ((betaPrefixLower18 ql uLoD uHiD bQ 4).toNat : ℝ) = (betaPrefixLower18 ql uLoD uHiD bQ 4 : ℝ) by
              exact_mod_cast Int.toNat_of_nonneg hbp.1]
            exact hbp.2
        have hdiff_real : perQR q r ≤ (keptD : ℝ) / (S18N : ℝ) - (remD : ℝ) / (S18N : ℝ) := by linarith
        have hrem_le_kept : remD ≤ keptD := by
          have hnn := hper_nn q r
          have h1 : (remD : ℝ) / (S18N : ℝ) ≤ (keptD : ℝ) / (S18N : ℝ) := by linarith
          have h2 : (remD : ℝ) ≤ (keptD : ℝ) := by rwa [div_le_div_iff_of_pos_right hS] at h1
          exact_mod_cast h2
        dsimp only [diffD]; rw [Nat.cast_sub hrem_le_kept, sub_div]; exact hdiff_real
    have hsum_le : ∑ q ∈ swBinPrimes fsiQ j, ∑ r ∈ (swBinPrimes fsiQ j).filter (fun r => q < r),
        (1 : ℝ) / ((q : ℝ) * (r : ℝ)) * perQR q r ≤
        (1 / 2 : ℝ) * (binPrimeMass fsiQ j) ^ 2 * ((diffD : ℝ) / (S18N : ℝ)) := by
      have h1 : ∑ q ∈ swBinPrimes fsiQ j, ∑ r ∈ (swBinPrimes fsiQ j).filter (fun r => q < r),
          (1 : ℝ) / ((q : ℝ) * (r : ℝ)) * perQR q r ≤
          (∑ q ∈ swBinPrimes fsiQ j, ∑ r ∈ (swBinPrimes fsiQ j).filter (fun r => q < r),
            (1 : ℝ) / ((q : ℝ) * (r : ℝ))) * ((diffD : ℝ) / (S18N : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun q hq => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hpt_le q hq r hr) (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right (sum_ordered_pairs_inv_le (swBinPrimes fsiQ j)) (by positivity))
    have hqb : binPrimeMass fsiQ j ≤ (qDiagBound : ℝ) / (S18N : ℝ) := by
      dsimp [qDiagBound]
      by_cases h19 : j ≤ 19 * fsiQ
      · simp only [h19, ↓reduceIte]
        have hj4 : 4 * fsiQ < j := by
          have h8 : (8 : ℝ) * (fsiQ : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by
            have := (le_div_iff₀ hfsiQR).mp (hu8.trans hj_ge); linarith
          have h8N : 8 * fsiQ ≤ j - 1 := by exact_mod_cast h8
          lia
        exact (binPrimeMass_le_binSurrMass_of_le hfsiQ hq128 hj4 h19).trans hmQHi
      · simp only [h19, ↓reduceIte]
        have hql19 : (19 : ℝ) ≤ ql.val := by
          rw [hqlV, le_div_iff₀ hfsiQR]; exact_mod_cast (show 19 * fsiQ ≤ j - 1 by lia)
        have hql_pos : ql.isPos = true := RatQ.isPos_iff.mpr ⟨by dsimp [ql]; lia, hqlW⟩
        have hqh_pos : qh.isPos = true := RatQ.isPos_iff.mpr ⟨by dsimp [qh]; lia, hqhW⟩
        have hle_qh : ql.val ≤ qh.val := by
          rw [hqlV, hqhV]; exact div_le_div_of_nonneg_right (by exact_mod_cast (show j - 1 ≤ j by lia)) hfsiQR.le
        have hlt200 : qh.val < ql.val * ((2 ^ 200 : ℕ) : ℝ) := by
          have hstep : qh.val ≤ ql.val + 1 := by
            rw [hqlV, hqhV, Nat.cast_sub (by lia)]; field_simp [hfsiQR.ne']; push_cast
            linarith [show (1 : ℝ) ≤ (fsiQ : ℝ) by exact_mod_cast hfsiQ]
          have h200 : (2 : ℝ) ≤ ((2 ^ 200 : ℕ) : ℝ) := by norm_num
          nlinarith only [hstep, hql19, h200]
        have hhar := sum_inv_primes_Ioc_le_harmonicsHi18 hGRH hql_pos hqh_pos (by linarith) hle_qh hlt200
        have hbin_le : binPrimeMass fsiQ j ≤ sumInvPrimesIoc ql.val qh.val := by
          unfold binPrimeMass sumInvPrimesIoc; simp_rw [one_div]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => by positivity)
          unfold swBinPrimes at hp
          have hj_not : ¬ j ≤ 1 := by lia
          simp only [hj_not, ↓reduceIte, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hp
          rw [hqlV, hqhV]
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.2.1.two_le, hp.1⟩, hp.2.1, hp.2.2.2⟩
        have hhar_nn : (0 : ℤ) ≤ harmonicsHi18 ql qh := by
          have h0 : 0 ≤ binPrimeMass fsiQ j := Finset.sum_nonneg fun p _ => by positivity
          have h1 : (0 : ℝ) ≤ (harmonicsHi18 ql qh : ℝ) / (SW18 : ℝ) := h0.trans (hbin_le.trans hhar)
          exact_mod_cast (div_nonneg_iff.mp h1).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr SW18_real_pos))
        rw [S18N_real_eq, show ((harmonicsHi18 ql qh).toNat : ℝ) = (harmonicsHi18 ql qh : ℝ) by
          exact_mod_cast Int.toNat_of_nonneg hhar_nn]
        exact hbin_le.trans hhar
    have hdiag_ge : (1 / 2 : ℝ) * ((qDiagBound : ℝ) / (S18N : ℝ)) * ((diffD : ℝ) / (S18N : ℝ)) ≤
        (diagS : ℝ) / (S18N : ℝ) := by
      dsimp [diagS]; simp only [h3, ↓reduceIte]
      have hc := div_le_div_of_nonneg_right (le_ceilDivN (qDiagBound * diffD) (Nat.mul_pos (show 0 < 2 by decide) S18N_pos)) hS.le
      refine le_trans (le_of_eq ?_) hc; push_cast; field_simp [hS.ne']
    have hbm_nn : 0 ≤ binPrimeMass fsiQ j := Finset.sum_nonneg fun p _ => by positivity
    calc ∑ q ∈ swBinPrimes fsiQ j, ∑ r ∈ (swBinPrimes fsiQ j).filter (fun r => q < r),
          (1 : ℝ) / ((q : ℝ) * (r : ℝ)) * perQR q r
        ≤ (1 / 2 : ℝ) * (binPrimeMass fsiQ j) ^ 2 * ((diffD : ℝ) / (S18N : ℝ)) := hsum_le
      _ = binPrimeMass fsiQ j * ((1 / 2 : ℝ) * binPrimeMass fsiQ j * ((diffD : ℝ) / (S18N : ℝ))) := by ring
      _ ≤ binPrimeMass fsiQ j * ((1 / 2 : ℝ) * ((qDiagBound : ℝ) / (S18N : ℝ)) * ((diffD : ℝ) / (S18N : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqb (by norm_num)) (by positivity)) hbm_nn
      _ ≤ binPrimeMass fsiQ j * ((diagS : ℝ) / (S18N : ℝ)) := mul_le_mul_of_nonneg_left hdiag_ge hbm_nn
  · push Not at h3
    have h3_real : bQ.val ≤ 3 * ql.val := by
      rw [hqlV, ← hb_eq, mul_div_assoc', div_le_div_iff₀ (Nat.cast_pos.mpr hbW) hfsiQR]
      exact_mod_cast h3
    have hzero : ∑ q ∈ swBinPrimes fsiQ j, ∑ r ∈ (swBinPrimes fsiQ j).filter (fun r => q < r),
        (1 : ℝ) / ((q : ℝ) * (r : ℝ)) * perQR q r = 0 := by
      refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun r hr => ?_
      have hr' := Finset.mem_filter.mp hr
      have hgt : M < (q : ℝ) * (r : ℝ) * (r : ℝ) := by
        have hmem : ∀ p ∈ swBinPrimes fsiQ j, Real.exp ql.val < (p : ℝ) := by
          intro p hp; unfold swBinPrimes at hp
          have hj_not : ¬ j ≤ 1 := by lia
          simp only [hj_not, ↓reduceIte, Finset.mem_filter] at hp
          rw [hqlV]; exact hp.2.2.2
        have h1 := hmem q hq; have h2 := hmem r hr'.1
        have he3 : Real.exp (3 * ql.val) = Real.exp ql.val * Real.exp ql.val * Real.exp ql.val := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hM_le : M ≤ Real.exp (3 * ql.val) := by
          rw [← Real.exp_log hM_pos]; exact Real.exp_le_exp.mpr (hMb.trans h3_real)
        have hlt : Real.exp ql.val * Real.exp ql.val * Real.exp ql.val < (q : ℝ) * (r : ℝ) * (r : ℝ) := by
          have he_pos : 0 < Real.exp ql.val := Real.exp_pos _
          have h12 : Real.exp ql.val * Real.exp ql.val < (q : ℝ) * (r : ℝ) := mul_lt_mul'' h1 h2 he_pos.le he_pos.le
          exact mul_lt_mul'' h12 h2 (mul_pos he_pos he_pos).le he_pos.le
        linarith
      rw [(hper_le q hq r hr'.1 hr'.2).1 hgt, mul_zero]
    rw [hzero]; exact mul_nonneg (Finset.sum_nonneg fun p _ => by positivity) (by positivity)

/-! ## Section 2b: Off-Diagonal Bin Soundness (`kept1_sound`, `kept2_sound`, `offS_sound`) -/

lemma keptEnv_nonneg {isLin : Bool} {b r : ℝ} (hb1 : 1 ≤ b) (hbH4 : isLin = false → harmonicSum 4 ≤ b)
    (hr8 : 8 ≤ r) : 0 ≤ keptEnv isLin b r := by
  have hr0 : 0 < r := by linarith
  cases isLin with
  | true =>
    unfold keptEnv klExact; simp only [↓reduceIte]; positivity
  | false =>
    unfold keptEnv; simp only [Bool.false_eq_true, ↓reduceIte]
    have hH4 := hbH4 rfl
    have hmax_le : ∀ k : ℕ, max 0 (nppMainLo k r - nppErr k r) ≤ nppMainLo k r := by
      intro k; refine max_le ?_ ?_
      · unfold nppMainLo; positivity
      · have he : 0 ≤ nppErr k r := by unfold nppErr; positivity
        linarith
    have h1 := hmax_le 2; have h2 := hmax_le 3; have h3 := hmax_le 4; have h4 := hmax_le 5
    have he_nn : ∀ k, 0 ≤ nppErr k r := fun k => by unfold nppErr; positivity
    have he1 := he_nn 1; have he3 := he_nn 3; have he4 := he_nn 4; have he5 := he_nn 5; have he6 := he_nn 6
    have hhi_lb : ∀ k : ℕ, 1 / (((k : ℝ) + 1) * r) ≤ nppMainHi k r := by
      intro k; unfold nppMainHi; push_cast
      have : 0 ≤ 1 / (((k : ℝ) + 1) ^ 2 * r ^ 2) + 2 / (((k : ℝ) + 1) ^ 3 * r ^ 3) +
          6 / (((k : ℝ) + 1) ^ 4 * r ^ 4) + 24 / (((k : ℝ) + 1) ^ 5 * r ^ 5) +
          120 / (((k : ℝ) + 1) ^ 6 * r ^ 6) + 720 / (((k : ℝ) + 1) ^ 7 * r ^ 7) := by positivity
      have hnonneg : ∀ a b : ℝ, 0 ≤ b → a ≤ a + b := fun _ _ hb => le_add_of_nonneg_right hb
      repeat (first | apply le_add_of_nonneg_right; positivity | apply le_trans _ (le_add_of_nonneg_right (by positivity)))
    have hlo_ub : ∀ k : ℕ, 2 ≤ k → nppMainLo k r ≤ 1 / (((k : ℝ) + 1) * r) + 1 / (4 * r ^ 2) := by
      intro k hk; unfold nppMainLo; push_cast; simp only [mul_pow]
      have hk3 : (3 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show 3 ≤ k + 1 by lia)
      have hr2 : 0 < r ^ 2 := by positivity
      have hk2 : (9 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      have h2' : 1 / (((k : ℝ) + 1) ^ 2 * r ^ 2) ≤ 1 / (9 * r ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      have h3' : 2 / (((k : ℝ) + 1) ^ 3 * r ^ 3) ≤ 2 / (216 * r ^ 2) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        have hk3' : (27 : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := by
          have : ((k : ℝ) + 1) ^ 3 = ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) := by ring
          rw [this]; nlinarith
        have hr3' : 8 * r ^ 2 ≤ r ^ 3 := by
          have : r ^ 3 = r ^ 2 * r := by ring
          rw [this]; nlinarith
        nlinarith
      have h4' : 6 / (((k : ℝ) + 1) ^ 4 * r ^ 4) ≤ 6 / (5184 * r ^ 2) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        have hk4' : (81 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := by
          have : ((k : ℝ) + 1) ^ 4 = (((k : ℝ) + 1) ^ 2) ^ 2 := by ring
          rw [this]; nlinarith
        have hr4' : 64 * r ^ 2 ≤ r ^ 4 := by
          have h64 : (64 : ℝ) ≤ r ^ 2 := by nlinarith
          have : r ^ 4 = r ^ 2 * r ^ 2 := by ring
          rw [this]; nlinarith
        nlinarith
      have hnum : 1 / (9 * r ^ 2) + 2 / (216 * r ^ 2) + 6 / (5184 * r ^ 2) ≤ 1 / (4 * r ^ 2) := by
        have : 1 / (9 * r ^ 2) + 2 / (216 * r ^ 2) + 6 / (5184 * r ^ 2) =
            (1 / 9 + 2 / 216 + 6 / 5184) / r ^ 2 := by ring
        rw [this, show 1 / (4 * r ^ 2) = (1 / 4 : ℝ) / r ^ 2 by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hr2.le
      linarith
    have hb0_tight : 1 / (6 * r) - 1 / (4 * r ^ 2) ≤ quadB0Env r := by
      have hhi1 := hhi_lb 1; have hlo2 := hlo_ub 2 (by decide)
      unfold quadB0Env; push_cast at hhi1 hlo2
      have : 1 / ((1 + 1 : ℝ) * r) - 1 / ((2 + 1 : ℝ) * r) = 1 / (6 * r) := by ring
      linarith
    have hb1_tight : -(1 / (7 * r) + 1 / (r ^ 2)) ≤ quadB1Env r := by
      have hhi3 := hhi_lb 3; have hhi4 := hhi_lb 4; have hhi5 := hhi_lb 5; have hhi6 := hhi_lb 6
      have hlo2 := hlo_ub 2 (by decide); have hlo3 := hlo_ub 3 (by decide)
      have hlo4 := hlo_ub 4 (by decide); have hlo5 := hlo_ub 5 (by decide)
      push_cast at hhi3 hhi4 hhi5 hhi6 hlo2 hlo3 hlo4 hlo5
      unfold quadB1Env
      have hlin : (1 / ((3 + 1 : ℝ) * r) - 1 / ((2 + 1 : ℝ) * r)) +
          (1 / ((4 + 1 : ℝ) * r) - 1 / ((3 + 1 : ℝ) * r)) / 2 +
          (1 / ((5 + 1 : ℝ) * r) - 1 / ((4 + 1 : ℝ) * r)) / 3 +
          (1 / ((6 + 1 : ℝ) * r) - 1 / ((5 + 1 : ℝ) * r)) / 4 = -(316 / 2520 : ℝ) / r := by
        norm_num; field_simp [hr0.ne']; ring
      have hquad : -(1 / (4 * r ^ 2)) - (1 / (4 * r ^ 2)) / 2 - (1 / (4 * r ^ 2)) / 3 - (1 / (4 * r ^ 2)) / 4 =
          -(25 / 48 : ℝ) / r ^ 2 := by ring
      have hcmp1 : -(1 / (7 * r)) ≤ -(316 / 2520 : ℝ) / r := by
        rw [show -(1 / (7 * r)) = (-(1 / 7 : ℝ)) / r by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hr0.le
      have hcmp2 : -(1 / r ^ 2) ≤ -(25 / 48 : ℝ) / r ^ 2 := by
        rw [show -(1 / r ^ 2) = (-1 : ℝ) / r ^ 2 by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    have hb2 : (2 : ℝ) ≤ b := by
      have : harmonicSum 4 = 25 / 12 := by
        unfold harmonicSum; rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]; norm_num
      linarith
    have hinv_b : 1 / b ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hb2
    have hneg_b : -(1 / 2 : ℝ) * (1 / (7 * r) + 1 / r ^ 2) ≤ (1 / b) * (-(1 / (7 * r) + 1 / r ^ 2)) := by
      have hpos : 0 ≤ 1 / (7 * r) + 1 / r ^ 2 := by positivity
      nlinarith only [hinv_b, hpos]
    have hmul_b : (1 / b) * (-(1 / (7 * r) + 1 / r ^ 2)) ≤ (1 / b) * quadB1Env r :=
      mul_le_mul_of_nonneg_left hb1_tight (by positivity)
    have hfinal : 0 ≤ (1 / (6 * r) - 1 / (4 * r ^ 2)) - (1 / 2 : ℝ) * (1 / (7 * r) + 1 / r ^ 2) := by
      have heq : (1 / (6 * r) - 1 / (4 * r ^ 2)) - (1 / 2 : ℝ) * (1 / (7 * r) + 1 / r ^ 2) =
          (16 * r - 126) / (168 * r ^ 2) := by
        have hr2ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0.ne'
        field_simp [hr0.ne', hr2ne]; ring
      rw [heq]; exact div_nonneg (by linarith) (by positivity)
    unfold keptQuadEnv; linarith

lemma rem_le_keptEnv (hGRH : CitedPremises.UpstreamGRHPremise)
    {isLin : Bool} {b rLo t : ℝ} (hb1 : 1 ≤ b) (hbH4 : isLin = false → harmonicSum 4 ≤ b)
    (hr8 : 8 ≤ rLo) (hrt : rLo ≤ t) :
    (if isLin then Real.exp (-(2 * (t - rLo))) * normPrimePowerReal 1 rLo
     else (1 - harmonicSum 4 / b) *
       (Real.exp (-(2 * (t - rLo))) * normPrimePowerReal 1 rLo -
        Real.exp (-(3 * (t - rLo))) * normPrimePowerReal 2 rLo)) ≤
    keptEnv isLin b t := by
  have ht8 : 8 ≤ t := hr8.trans hrt
  set X := Real.exp t
  have hX_pos : 0 < X := Real.exp_pos t
  set P_all := (Finset.Icc 2 (Nat.floor X)).filter Nat.Prime
  set P_lo := (Finset.Icc 2 (Nat.floor (Real.exp rLo))).filter Nat.Prime
  have hsub_lo : P_lo ⊆ P_all := fun p hp => by
    simp only [P_lo, P_all, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (Real.exp_le_exp.mpr hrt))⟩, hp.2⟩
  have h2 : Real.exp (-(2 * (t - rLo))) / Real.exp (2 * rLo) = 1 / X ^ 2 := by
    rw [← Real.exp_sub, show -(2 * (t - rLo)) - 2 * rLo = -(2 * t) by ring, Real.exp_neg,
        show 2 * t = ((2 : ℕ) : ℝ) * t by norm_num, Real.exp_nat_mul, one_div]
  cases isLin with
  | true =>
    simp only [keptEnv, ↓reduceIte]
    have hlo_eq : Real.exp (-(2 * (t - rLo))) * normPrimePowerReal 1 rLo = (1 / X ^ 2) * ∑ p ∈ P_lo, (p : ℝ) := by
      unfold normPrimePowerReal; dsimp [P_lo]; simp_rw [pow_one]; rw [← h2]; ring
    have hall_eq : (1 / X ^ 2) * ∑ p ∈ P_all, (p : ℝ) = normPrimePowerReal 1 t := by
      unfold normPrimePowerReal; dsimp [P_all, X]
      rw [show (2 : ℝ) * t = ((2 : ℕ) : ℝ) * t by norm_num, Real.exp_nat_mul]
      simp_rw [pow_one]; rw [one_div_mul_eq_div]
    have hsum : (1 / X ^ 2) * ∑ p ∈ P_lo, (p : ℝ) ≤ (1 / X ^ 2) * ∑ p ∈ P_all, (p : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_lo fun _ _ _ => by positivity) (by positivity)
    rw [hlo_eq]; exact (hsum.trans_eq hall_eq).trans (normPrimePowerReal_one_lin_bounds hGRH ht8).2
  | false =>
    simp only [keptEnv, Bool.false_eq_true, ↓reduceIte]
    have hH4 := hbH4 rfl
    have hb_pos : 0 < b := by linarith
    have h3 : Real.exp (-(3 * (t - rLo))) / Real.exp (3 * rLo) = 1 / X ^ 3 := by
      rw [← Real.exp_sub, show -(3 * (t - rLo)) - 3 * rLo = -(3 * t) by ring, Real.exp_neg,
          show 3 * t = ((3 : ℕ) : ℝ) * t by norm_num, Real.exp_nat_mul, one_div]
    have hterm_nn : ∀ p ∈ P_all, 0 ≤ quadMajorant 4 b ((p : ℝ) / X) / b := fun p hp => by
      simp only [P_all, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_le : (p : ℝ) ≤ X := (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le hX_pos.le)
      have hu0 : 0 ≤ (p : ℝ) / X := by positivity
      have hu1 : (p : ℝ) / X ≤ 1 := (div_le_one hX_pos).mpr hp_le
      have hlb := quadMajorant_lower_bound 4 hb_pos hu0 hu1
      exact (mul_nonneg (mul_nonneg hu0 (by linarith)) (sub_nonneg.mpr ((div_le_one hb_pos).mpr hH4))).trans hlb
    have hrem_le_Plo : (1 - harmonicSum 4 / b) * (Real.exp (-(2 * (t - rLo))) * normPrimePowerReal 1 rLo -
        Real.exp (-(3 * (t - rLo))) * normPrimePowerReal 2 rLo) ≤
        (1 / X) * ∑ p ∈ P_lo, quadMajorant 4 b ((p : ℝ) / X) / b := by
      have hpt : ∀ p ∈ P_lo, ((p : ℝ) / X) * (1 - (p : ℝ) / X) * (1 - harmonicSum 4 / b) ≤
          quadMajorant 4 b ((p : ℝ) / X) / b := fun p hp => by
        simp only [P_lo, Finset.mem_filter, Finset.mem_Icc] at hp
        have hp_le : (p : ℝ) ≤ X := ((Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le (Real.exp_pos _).le)).trans (Real.exp_le_exp.mpr hrt)
        exact quadMajorant_lower_bound 4 hb_pos (by positivity) ((div_le_one hX_pos).mpr hp_le)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity))
      unfold normPrimePowerReal; dsimp [P_lo]
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h2' : Real.exp (-(2 * (t - rLo))) * ((p : ℝ) ^ 1 / Real.exp (2 * rLo)) = (p : ℝ) / X ^ 2 := by
        rw [show Real.exp (-(2 * (t - rLo))) * ((p : ℝ) ^ 1 / Real.exp (2 * rLo)) =
              (p : ℝ) * (Real.exp (-(2 * (t - rLo))) / Real.exp (2 * rLo)) by ring, h2]; ring
      have h3' : Real.exp (-(3 * (t - rLo))) * ((p : ℝ) ^ 2 / Real.exp (3 * rLo)) = (p : ℝ) ^ 2 / X ^ 3 := by
        rw [show Real.exp (-(3 * (t - rLo))) * ((p : ℝ) ^ 2 / Real.exp (3 * rLo)) =
              (p : ℝ) ^ 2 * (Real.exp (-(3 * (t - rLo))) / Real.exp (3 * rLo)) by ring, h3]; ring
      rw [h2', h3']; field_simp [hX_pos.ne']
    have hPlo_le_Pall : (1 / X) * ∑ p ∈ P_lo, quadMajorant 4 b ((p : ℝ) / X) / b ≤
        (1 / X) * ∑ p ∈ P_all, quadMajorant 4 b ((p : ℝ) / X) / b :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_lo fun p hp _ => hterm_nn p hp) (by positivity)
    have hkept_eq : (1 / X) * ∑ p ∈ P_all, quadMajorant 4 b ((p : ℝ) / X) / b =
        (normPrimePowerReal 1 t - normPrimePowerReal 2 t) +
        (1 / b) * ((normPrimePowerReal 3 t - normPrimePowerReal 2 t) +
                   (normPrimePowerReal 4 t - normPrimePowerReal 3 t) / 2 +
                   (normPrimePowerReal 5 t - normPrimePowerReal 4 t) / 3 +
                   (normPrimePowerReal 6 t - normPrimePowerReal 5 t) / 4) := by
      have hexp_k : ∀ k : ℕ, normPrimePowerReal k t = ∑ p ∈ P_all, (1 / X) * ((p : ℝ) / X) ^ k := by
        intro k; unfold normPrimePowerReal; dsimp [P_all, X]
        rw [Real.exp_nat_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [div_pow]; field_simp [hX_pos.ne']; ring
      rw [hexp_k 1, hexp_k 2, hexp_k 3, hexp_k 4, hexp_k 5, hexp_k 6]
      have hpt : ∀ p ∈ P_all,
          (1 / X) * (quadMajorant 4 b ((p : ℝ) / X) / b) =
          ((1 / X) * ((p : ℝ) / X) ^ 1 - (1 / X) * ((p : ℝ) / X) ^ 2) +
          (1 / b) * (((1 / X) * ((p : ℝ) / X) ^ 3 - (1 / X) * ((p : ℝ) / X) ^ 2) +
            ((1 / X) * ((p : ℝ) / X) ^ 4 - (1 / X) * ((p : ℝ) / X) ^ 3) / 2 +
            ((1 / X) * ((p : ℝ) / X) ^ 5 - (1 / X) * ((p : ℝ) / X) ^ 4) / 3 +
            ((1 / X) * ((p : ℝ) / X) ^ 6 - (1 / X) * ((p : ℝ) / X) ^ 5) / 4) := by
        intro p _; unfold quadMajorant
        have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
        rw [hIcc]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
        push_cast; field_simp [hb_pos.ne', hX_pos.ne']; ring
      rw [Finset.mul_sum, Finset.sum_congr rfl hpt]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    have hkept_le : (1 / X) * ∑ p ∈ P_all, quadMajorant 4 b ((p : ℝ) / X) / b ≤ keptQuadEnv b t := by
      rw [hkept_eq]
      have hb1' := normPrimePowerReal_bounds hGRH (k := 1) (by decide) (by decide) ht8
      have hb3' := normPrimePowerReal_bounds hGRH (k := 3) (by decide) (by decide) ht8
      have hb4' := normPrimePowerReal_bounds hGRH (k := 4) (by decide) (by decide) ht8
      have hb5' := normPrimePowerReal_bounds hGRH (k := 5) (by decide) (by decide) ht8
      have hb6' := normPrimePowerReal_bounds hGRH (k := 6) (by decide) (by decide) ht8
      have hnn_npp : ∀ k : ℕ, 0 ≤ normPrimePowerReal k t := fun k => by
        unfold normPrimePowerReal; exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Real.exp_pos _).le
      have hlo : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → max 0 (nppMainLo k t - nppErr k t) ≤ normPrimePowerReal k t :=
        fun k hk1 hk6 => max_le (hnn_npp k) (normPrimePowerReal_bounds hGRH hk1 hk6 ht8).1
      have hlo2 := hlo 2 (by decide) (by decide); have hlo3 := hlo 3 (by decide) (by decide)
      have hlo4 := hlo 4 (by decide) (by decide); have hlo5 := hlo 5 (by decide) (by decide)
      have hsub : (normPrimePowerReal 3 t - normPrimePowerReal 2 t) +
          (normPrimePowerReal 4 t - normPrimePowerReal 3 t) / 2 +
          (normPrimePowerReal 5 t - normPrimePowerReal 4 t) / 3 +
          (normPrimePowerReal 6 t - normPrimePowerReal 5 t) / 4 ≤ quadB1Env t := by
        unfold quadB1Env; linarith [hb3'.2, hb4'.2, hb5'.2, hb6'.2, hlo2, hlo3, hlo4, hlo5]
      have h0 : normPrimePowerReal 1 t - normPrimePowerReal 2 t ≤ quadB0Env t := by
        unfold quadB0Env; linarith [hb1'.2, hlo2]
      have hm := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 1 / b by positivity)
      unfold keptQuadEnv; linarith
    exact (hrem_le_Plo.trans hPlo_le_Pall).trans hkept_le

lemma kept1_sound {fsiR kStart tDen kLim kSp ksplit kmax invBHi invBLo : ℕ}
    {isLin : Bool} {revRows : List RRow} {bQ : RatQ}
    (hSteps : RTableRowSteps fsiR kStart tDen isLin kLim revRows)
    (hQuadEnv : isLin = false → RTableQuadEnvSteps fsiR kStart kLim revRows)
    (hfsiR : 0 < fsiR) (hkStart8 : 8 * fsiR + 1 ≤ kStart)
    (hb1 : 1 ≤ bQ.val) (hbH4 : isLin = false → harmonicSum 4 ≤ bQ.val)
    (hinvHi : 1 / bQ.val ≤ (invBHi : ℝ) / (S18N : ℝ))
    (hinvLo : (invBLo : ℝ) / (S18N : ℝ) ≤ 1 / bQ.val)
    (hkSp1 : kStart - 1 ≤ kSp) (hkSp2 : kSp ≤ ksplit - 1) (hks_le : ksplit ≤ kmax) (hkmax : kmax ≤ kLim) :
    let rowMax := rowAtRev kLim revRows kmax
    let rowSp := rowAtRev kLim revRows kSp
    let kept1 : ℕ :=
      if isLin then rowMax.pk0 - rowSp.pk0
      else
        let d0 := rowMax.pk0 - rowSp.pk0
        let d1P := rowMax.pk1Pos - rowSp.pk1Pos
        let d1N := rowMax.pk1Neg - rowSp.pk1Neg
        if d1N ≤ d1P then d0 + mulHiN (d1P - d1N) invBHi
        else d0 - mulLoN (d1N - d1P) invBLo
    ∑ m ∈ Finset.Ioc (ksplit - 1) kmax,
      binSurrMass fsiR m * keptEnv isLin bQ.val (((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)) ≤
      (kept1 : ℝ) / (S18N : ℝ) := by
  intro rowMax rowSp kept1
  have hS := S18N_real_pos
  have hfsiRR : (0 : ℝ) < (fsiR : ℝ) := Nat.cast_pos.mpr hfsiR
  have hsub : Finset.Ioc (ksplit - 1) kmax ⊆ Finset.Ioc kSp kmax := fun m hm => by
    simp only [Finset.mem_Ioc] at hm ⊢; lia
  have hnn : ∀ m ∈ Finset.Ioc kSp kmax,
      0 ≤ binSurrMass fsiR m * keptEnv isLin bQ.val (((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)) := by
    intro m hm; have hm' := Finset.mem_Ioc.mp hm
    have hr8 : (8 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ) := by
      rw [le_div_iff₀ hfsiRR]; exact_mod_cast (show 8 * fsiR ≤ m - 1 by lia)
    exact mul_nonneg (binSurrMass_nonneg (by lia)) (keptEnv_nonneg hb1 hbH4 hr8)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => hnn m hm).trans ?_
  have hkSp_max : kSp ≤ kmax := by lia
  cases isLin with
  | true =>
    have hpk0 := (hSteps.range_sums hkSp1 hkSp_max hkmax).2.2.2.2.2.2.2.1
    simp only [↓reduceIte] at hpk0
    simpa only [keptEnv, kept1, ↓reduceIte] using hpk0
  | false =>
    have hQE := (hQuadEnv rfl).range_sums hkSp1 hkSp_max hkmax
    have hsum_eq : ∑ m ∈ Finset.Ioc kSp kmax,
        binSurrMass fsiR m * keptEnv false bQ.val (((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)) =
        (∑ m ∈ Finset.Ioc kSp kmax, binSurrMass fsiR m * quadB0Env (((m - 1 : ℕ) : ℝ) / (fsiR : ℝ))) +
        (1 / bQ.val) * (∑ m ∈ Finset.Ioc kSp kmax, binSurrMass fsiR m * quadB1Env (((m - 1 : ℕ) : ℝ) / (fsiR : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold keptEnv keptQuadEnv; simp only [Bool.false_eq_true, ↓reduceIte]; ring
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ioc kSp kmax,
        binSurrMass fsiR m * keptEnv false bQ.val (((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)) :=
      Finset.sum_nonneg hnn
    rw [hsum_eq] at hsum_nn ⊢
    set d0 := rowMax.pk0 - rowSp.pk0
    set d1P := rowMax.pk1Pos - rowSp.pk1Pos
    set d1N := rowMax.pk1Neg - rowSp.pk1Neg
    have hB0 : ∑ m ∈ Finset.Ioc kSp kmax, binSurrMass fsiR m * quadB0Env (((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)) ≤
        (d0 : ℝ) / (S18N : ℝ) := hQE.1
    have hB1 : ∑ m ∈ Finset.Ioc kSp kmax, binSurrMass fsiR m * quadB1Env (((m - 1 : ℕ) : ℝ) / (fsiR : ℝ)) ≤
        ((d1P : ℝ) - (d1N : ℝ)) / (S18N : ℝ) := hQE.2
    have hmulB1 : (1 / bQ.val) * (∑ m ∈ Finset.Ioc kSp kmax, binSurrMass fsiR m * quadB1Env (((m - 1 : ℕ) : ℝ) / (fsiR : ℝ))) ≤
        (1 / bQ.val) * (((d1P : ℝ) - (d1N : ℝ)) / (S18N : ℝ)) :=
      mul_le_mul_of_nonneg_left hB1 (by positivity)
    dsimp only [kept1]; simp only [Bool.false_eq_true, ↓reduceIte]
    change _ ≤ ((if d1N ≤ d1P then d0 + mulHiN (d1P - d1N) invBHi else d0 - mulLoN (d1N - d1P) invBLo : ℕ) : ℝ) / (S18N : ℝ)
    by_cases hle : d1N ≤ d1P
    · simp only [hle, ↓reduceIte]
      have hdiff_eq : ((d1P : ℝ) - (d1N : ℝ)) / (S18N : ℝ) = ((d1P - d1N : ℕ) : ℝ) / (S18N : ℝ) := by
        rw [Nat.cast_sub hle]
      have hm := mulHiN_sound (by positivity) (by positivity) (le_refl (((d1P - d1N : ℕ) : ℝ) / (S18N : ℝ))) hinvHi
      have hm' : (1 / bQ.val) * (((d1P : ℝ) - (d1N : ℝ)) / (S18N : ℝ)) ≤ (mulHiN (d1P - d1N) invBHi : ℝ) / (S18N : ℝ) := by
        rw [hdiff_eq, mul_comm]; exact hm
      push_cast; rw [add_div]; linarith
    · simp only [hle, ↓reduceIte]
      have hlt : d1P ≤ d1N := by lia
      have hdiff_eq : ((d1P : ℝ) - (d1N : ℝ)) / (S18N : ℝ) = -(((d1N - d1P : ℕ) : ℝ) / (S18N : ℝ)) := by
        rw [Nat.cast_sub hlt]; ring
      have hml := mulLoN_sound (le_refl (((d1N - d1P : ℕ) : ℝ) / (S18N : ℝ))) hinvLo
      have hml' : (1 / bQ.val) * (((d1P : ℝ) - (d1N : ℝ)) / (S18N : ℝ)) ≤ -((mulLoN (d1N - d1P) invBLo : ℝ) / (S18N : ℝ)) := by
        rw [hdiff_eq]; linarith [show ((d1N - d1P : ℕ) : ℝ) / (S18N : ℝ) * (1 / bQ.val) =
          (1 / bQ.val) * (((d1N - d1P : ℕ) : ℝ) / (S18N : ℝ)) by ring]
      have hd0_ge : mulLoN (d1N - d1P) invBLo ≤ d0 := by
        have h1 : (mulLoN (d1N - d1P) invBLo : ℝ) / (S18N : ℝ) ≤ (d0 : ℝ) / (S18N : ℝ) := by linarith
        have h2 : (mulLoN (d1N - d1P) invBLo : ℝ) ≤ (d0 : ℝ) := by rwa [div_le_div_iff_of_pos_right hS] at h1
        exact_mod_cast h2
      rw [Nat.cast_sub hd0_ge, sub_div]; linarith

set_option maxHeartbeats 2000000 in
lemma kept2_sound {isLin : Bool} {fsiQ fsiR kStart rScaleNat kLim zf yfR j k0 ksplit : ℕ}
    {invBHi invBLo ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi t1_yf tail_yf exp1 : ℕ}
    {xs0Lo xs0Hi stepXsLo stepXsHi : ℤ}
    {Ai : QuadCoeff4Nat} {cs : Poly7Iv} {revRows : List RRow} {aQ bQ zQ yQ : RatQ}
    (hPre : ProfPrecompValid isLin fsiQ fsiR kStart rScaleNat zf yfR aQ bQ zQ yQ
      invBHi invBLo Ai cs ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi t1_yf tail_yf
      xs0Lo xs0Hi stepXsLo stepXsHi)
    (hSteps : RTableRowSteps fsiR kStart (fsiR * rScaleNat) isLin kLim revRows)
    (hfsiQ : 0 < fsiQ) (hfsiR : 0 < fsiR)
    (haW : aQ.WF) (hbW : bQ.WF) (hyW : yQ.WF)
    (hb1 : 1 ≤ bQ.val) (hy8 : 8 ≤ yQ.val)
    (hzf : (zf : ℝ) / (fsiQ : ℝ) = zQ.val) (hyfR : (yfR : ℝ) / (fsiR : ℝ) = yQ.val)
    (hj_ge : zf + 1 ≤ j) (hk0_yf : yfR + 1 ≤ k0)
    (hk0_start : kStart ≤ k0) (hk0_sp : k0 < ksplit) (hsp_lim : ksplit - 1 ≤ kLim)
    (hkStart_ge2 : 2 ≤ kStart)
    (hksplit_bd : ∀ m, k0 ≤ m → m ≤ ksplit - 1 →
      ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ) + (m : ℝ) / (fsiR : ℝ) ≤ aQ.val - (j : ℝ) / (fsiQ : ℝ))
    (hexp1 : isLin = false →
      Real.exp (-((aQ.val - (j : ℝ) / (fsiQ : ℝ)) - (kStart : ℝ) / (fsiR : ℝ)) / 2) ≤ (exp1 : ℝ) / (S18N : ℝ)) :
    let dj : ℤ := .ofNat (j - zf - 1)
    let xsIv : IntIv := ⟨xs0Lo - dj * stepXsHi, xs0Hi - dj * stepXsLo⟩
    let row0 := rowAtRev kLim revRows (k0 - 1)
    let rowSp := rowAtRev kLim revRows (ksplit - 1)
    let polySum := evalPoly7Diff cs xsIv rowSp.pmH row0.pmH rowSp.pmL row0.pmL
    let dPm0 := rowSp.pmH.p0 - row0.pmH.p0
    let aSubNum : ℤ := aQ.num * (fsiQ : ℤ) - (j * aQ.den : ℕ)
    let aDenF := aQ.den * fsiQ
    let kept2 : ℕ :=
      if isLin then (polySum + .ofNat (mulHiN expAtUmin18 dPm0)).toNat
      else
        let sE0 := rowSp.pe0 - row0.pe0
        let sE1 := rowSp.pe1 - row0.pe1
        let tE1Co := mulHiN ceUmin18 dPm0
        let tE1 := match aSubNum with
          | .negSucc _ => 0
          | .ofNat aN =>
            let aSubHi18 := ceilDivN (aN * S18N) aDenF
            let prod1 := mulHiN aSubHi18 sE0
            let tE1Ex := if sE1 < prod1 then mulHiN (mulHiN ce18 exp1) (prod1 - sE1) else 0
            min tE1Ex tE1Co
        let tE2 := mulHiN c2E2Umin18 dPm0
        (polySum + .ofNat (tE1 + tE2)).toNat
    ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
      binSurrMass fsiR m * keptEnv isLin bQ.val ((aQ.val - (j : ℝ) / (fsiQ : ℝ)) - (m : ℝ) / (fsiR : ℝ)) ≤
      (kept2 : ℝ) / (S18N : ℝ) := by
  intro dj xsIv row0 rowSp polySum dPm0 aSubNum aDenF kept2
  have hS := S18N_real_pos
  have hfsiQR : (0 : ℝ) < (fsiQ : ℝ) := Nat.cast_pos.mpr hfsiQ
  have hfsiRR : (0 : ℝ) < (fsiR : ℝ) := Nat.cast_pos.mpr hfsiR
  have hb_pos : 0 < bQ.val := by linarith
  set aSubR : ℝ := aQ.val - (j : ℝ) / (fsiQ : ℝ)
  set tR : ℕ → ℝ := fun m => ((m - kStart : ℕ) : ℝ) / ((fsiR * rScaleNat : ℕ) : ℝ)
  have hrs := hSteps.range_sums (by lia : kStart - 1 ≤ k0 - 1) (by lia : k0 - 1 ≤ ksplit - 1) hsp_lim
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hpoly_all⟩ := hPre.poly_bound
  obtain ⟨xR, hxMem, hpoly_m⟩ := hpoly_all hj_ge
  have hu_bounds : ∀ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
      yQ.val ≤ aSubR - (m : ℝ) / (fsiR : ℝ) ∧ aSubR - (m : ℝ) / (fsiR : ℝ) ≤ aQ.val - zQ.val - yQ.val := by
    intro m hm; have hm' := Finset.mem_Ioc.mp hm
    have hm_lo := hksplit_bd m (by lia) hm'.2
    have hm_ge_y : yQ.val ≤ ((m - 1 : ℕ) : ℝ) / (fsiR : ℝ) := by
      rw [← hyfR]; exact div_le_div_of_nonneg_right (by exact_mod_cast (show yfR ≤ m - 1 by lia)) hfsiRR.le
    have hm_ge_y2 : yQ.val ≤ (m : ℝ) / (fsiR : ℝ) := by
      rw [← hyfR]; exact div_le_div_of_nonneg_right (by exact_mod_cast (show yfR ≤ m by lia)) hfsiRR.le
    have hj_ge_z : zQ.val ≤ (j : ℝ) / (fsiQ : ℝ) := by
      rw [← hzf]; exact div_le_div_of_nonneg_right (by exact_mod_cast (show zf ≤ j by lia)) hfsiQR.le
    exact ⟨by linarith, by linarith⟩
  have hpoly_sum : ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
      binSurrMass fsiR m *
        (if isLin then (1 / 2 : ℝ) / (aSubR - (m : ℝ) / (fsiR : ℝ)) +
            (1 / 4 : ℝ) / (aSubR - (m : ℝ) / (fsiR : ℝ)) ^ 2 +
            (13 / 40 : ℝ) / (aSubR - (m : ℝ) / (fsiR : ℝ)) ^ 3
         else let A := quadRatCoeffs bQ
              A.a1.val / (aSubR - (m : ℝ) / (fsiR : ℝ)) + A.a2.val / (aSubR - (m : ℝ) / (fsiR : ℝ)) ^ 2 +
              A.a3.val / (aSubR - (m : ℝ) / (fsiR : ℝ)) ^ 3 + A.a4.val / (aSubR - (m : ℝ) / (fsiR : ℝ)) ^ 4) ≤
      (polySum : ℝ) / (S18N : ℝ) := by
    have h1 : ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
        binSurrMass fsiR m *
          (if isLin then (1 / 2 : ℝ) / (aSubR - (m : ℝ) / (fsiR : ℝ)) +
              (1 / 4 : ℝ) / (aSubR - (m : ℝ) / (fsiR : ℝ)) ^ 2 +
              (13 / 40 : ℝ) / (aSubR - (m : ℝ) / (fsiR : ℝ)) ^ 3
           else let A := quadRatCoeffs bQ
                A.a1.val / (aSubR - (m : ℝ) / (fsiR : ℝ)) + A.a2.val / (aSubR - (m : ℝ) / (fsiR : ℝ)) ^ 2 +
                A.a3.val / (aSubR - (m : ℝ) / (fsiR : ℝ)) ^ 3 + A.a4.val / (aSubR - (m : ℝ) / (fsiR : ℝ)) ^ 4) ≤
        ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
          binSurrMass fsiR m * (c0 + c1 * (xR - tR m) + c2 * (xR - tR m) ^ 2 + c3 * (xR - tR m) ^ 3 +
            c4 * (xR - tR m) ^ 4 + c5 * (xR - tR m) ^ 5 + c6 * (xR - tR m) ^ 6) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm' := Finset.mem_Ioc.mp hm; have hub := hu_bounds m hm
      exact mul_le_mul_of_nonneg_left (hpoly_m m (by lia) hub.1 hub.2) (binSurrMass_nonneg (by lia))
    have h2 := evalPoly7Diff_sum_le hc0 hc1 hc2 hc3 hc4 hc5 hc6 hxMem
      (w := fun m => binSurrMass fsiR m) (t := tR)
      (fun m hm => binSurrMass_nonneg (by have := (Finset.mem_Ioc.mp hm).1; lia))
      (fun m _ => by dsimp [tR]; positivity)
      hrs.1 hrs.2.1 hrs.2.2.1 hrs.2.2.2.1 hrs.2.2.2.2.1 hrs.2.2.2.2.2.1 hrs.2.2.2.2.2.2.1
    exact h1.trans h2
  have hdPm0_ge : ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1), binSurrMass fsiR m ≤ (dPm0 : ℝ) / (S18N : ℝ) := hrs.1.2
  have hsum_w_nn : 0 ≤ ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1), binSurrMass fsiR m :=
    Finset.sum_nonneg fun m hm => binSurrMass_nonneg (by have := (Finset.mem_Ioc.mp hm).1; lia)
  cases isLin with
  | true =>
    have hexp_sum : ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
        binSurrMass fsiR m * ((aSubR - (m : ℝ) / (fsiR : ℝ)) / 15 * Real.exp (-(aSubR - (m : ℝ) / (fsiR : ℝ)) / 2) +
          8000000 * Real.exp (-(2 * (aSubR - (m : ℝ) / (fsiR : ℝ))))) ≤
        (mulHiN expAtUmin18 dPm0 : ℝ) / (S18N : ℝ) := by
      have h1 : ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
          binSurrMass fsiR m * ((aSubR - (m : ℝ) / (fsiR : ℝ)) / 15 * Real.exp (-(aSubR - (m : ℝ) / (fsiR : ℝ)) / 2) +
            8000000 * Real.exp (-(2 * (aSubR - (m : ℝ) / (fsiR : ℝ))))) ≤
          ((expAtUmin18 : ℝ) / (S18N : ℝ)) * ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1), binSurrMass fsiR m := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm => ?_
        rw [mul_comm (binSurrMass fsiR m)]
        exact mul_le_mul_of_nonneg_right (hPre.linExp_le rfl (hu_bounds m hm).1)
          (binSurrMass_nonneg (by have := (Finset.mem_Ioc.mp hm).1; lia))
      exact h1.trans (mulHiN_sound (by positivity) hsum_w_nn le_rfl hdPm0_ge)
    have hsplit : ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
        binSurrMass fsiR m * keptEnv true bQ.val (aSubR - (m : ℝ) / (fsiR : ℝ)) =
        (∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
          binSurrMass fsiR m * ((1 / 2 : ℝ) / (aSubR - (m : ℝ) / (fsiR : ℝ)) +
            (1 / 4 : ℝ) / (aSubR - (m : ℝ) / (fsiR : ℝ)) ^ 2 +
            (13 / 40 : ℝ) / (aSubR - (m : ℝ) / (fsiR : ℝ)) ^ 3)) +
        ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
          binSurrMass fsiR m * ((aSubR - (m : ℝ) / (fsiR : ℝ)) / 15 * Real.exp (-(aSubR - (m : ℝ) / (fsiR : ℝ)) / 2) +
            8000000 * Real.exp (-(2 * (aSubR - (m : ℝ) / (fsiR : ℝ))))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold keptEnv klExact; simp only [↓reduceIte]
      rw [show -(2 * (aSubR - (m : ℝ) / (fsiR : ℝ))) = -2 * (aSubR - (m : ℝ) / (fsiR : ℝ)) by ring]
      simp only [div_div]; ring
    simp only [↓reduceIte] at hpoly_sum
    have htot : ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
        binSurrMass fsiR m * keptEnv true bQ.val (aSubR - (m : ℝ) / (fsiR : ℝ)) ≤
        ((polySum + Int.ofNat (mulHiN expAtUmin18 dPm0) : ℤ) : ℝ) / (S18N : ℝ) := by
      rw [hsplit]; simp only [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_natCast, add_div]
      linarith only [hpoly_sum, hexp_sum]
    dsimp only [kept2]; simp only [↓reduceIte]
    exact htot.trans (div_le_div_of_nonneg_right (by exact_mod_cast Int.self_le_toNat _) hS.le)
  | false =>
    have hCe := quadCeQ_val hbW hb_pos
    have hCe_nn : 0 ≤ (quadCeQ bQ).val := by rw [hCe.2]; positivity
    set sE0 := rowSp.pe0 - row0.pe0
    set sE1 := rowSp.pe1 - row0.pe1
    set tE1Co := mulHiN ceUmin18 dPm0
    set tE1 := match aSubNum with
      | .negSucc _ => 0
      | .ofNat aN =>
        let aSubHi18 := ceilDivN (aN * S18N) aDenF
        let prod1 := mulHiN aSubHi18 sE0
        let tE1Ex := if sE1 < prod1 then mulHiN (mulHiN ce18 exp1) (prod1 - sE1) else 0
        min tE1Ex tE1Co
    set tE2 := mulHiN c2E2Umin18 dPm0
    have hce_sum_co : ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
        binSurrMass fsiR m * ((quadCeQ bQ).val * (aSubR - (m : ℝ) / (fsiR : ℝ)) * Real.exp (-(aSubR - (m : ℝ) / (fsiR : ℝ)) / 2)) ≤
        (tE1Co : ℝ) / (S18N : ℝ) := by
      have h1 : ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
          binSurrMass fsiR m * ((quadCeQ bQ).val * (aSubR - (m : ℝ) / (fsiR : ℝ)) * Real.exp (-(aSubR - (m : ℝ) / (fsiR : ℝ)) / 2)) ≤
          ((ceUmin18 : ℝ) / (S18N : ℝ)) * ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1), binSurrMass fsiR m := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm => ?_
        rw [mul_comm (binSurrMass fsiR m)]
        exact mul_le_mul_of_nonneg_right (hPre.quadCeUmin_le rfl (hu_bounds m hm).1)
          (binSurrMass_nonneg (by have := (Finset.mem_Ioc.mp hm).1; lia))
      exact h1.trans (mulHiN_sound (by positivity) hsum_w_nn le_rfl hdPm0_ge)
    have haSub_pos : 0 < aSubR := by
      have hk0_mem : k0 ∈ Finset.Ioc (k0 - 1) (ksplit - 1) := Finset.mem_Ioc.mpr ⟨by lia, by lia⟩
      have hu := (hu_bounds k0 hk0_mem).1
      linarith [show (0 : ℝ) ≤ (k0 : ℝ) / (fsiR : ℝ) by positivity]
    have haSubNum_eq : (aSubNum : ℝ) / (aDenF : ℝ) = aSubR := by
      dsimp [aSubNum, aDenF, aSubR]; unfold RatQ.val; push_cast
      field_simp [(Nat.cast_pos.mpr haW).ne', hfsiQR.ne']
    have haSubNum_nn : (0 : ℤ) ≤ aSubNum := by
      have haDenF_pos : (0 : ℝ) < (aDenF : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos haW hfsiQ)
      have h2 := haSub_pos.le; rw [← haSubNum_eq] at h2
      exact_mod_cast (div_nonneg_iff.mp h2).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr haDenF_pos))
    have hce_sum : ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
        binSurrMass fsiR m * ((quadCeQ bQ).val * (aSubR - (m : ℝ) / (fsiR : ℝ)) * Real.exp (-(aSubR - (m : ℝ) / (fsiR : ℝ)) / 2)) ≤
        (tE1 : ℝ) / (S18N : ℝ) := by
      cases hEq : aSubNum with
      | negSucc _ => exfalso; have hneg := hEq ▸ haSubNum_nn; lia
      | ofNat aN =>
        dsimp only [tE1]; rw [hEq]
        set aSubHi18 := ceilDivN (aN * S18N) aDenF
        set prod1 := mulHiN aSubHi18 sE0
        set tE1Ex := if sE1 < prod1 then mulHiN (mulHiN ce18 exp1) (prod1 - sE1) else 0
        rw [Nat.cast_min, ← min_div_div_right hS.le]; refine le_min ?_ hce_sum_co
        have hpe := hrs.2.2.2.2.2.2.2.2 rfl
        have hpe0 : ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
            binSurrMass fsiR m * Real.exp (((m : ℝ) / (fsiR : ℝ) - (kStart : ℝ) / (fsiR : ℝ)) / 2) ≤ (sE0 : ℝ) / (S18N : ℝ) := hpe.2.1
        have hpe1 : (sE1 : ℝ) / (S18N : ℝ) ≤ ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
            binSurrMass fsiR m * ((m : ℝ) / (fsiR : ℝ)) * Real.exp (((m : ℝ) / (fsiR : ℝ) - (kStart : ℝ) / (fsiR : ℝ)) / 2) := hpe.2.2
        have haSub_le : aSubR ≤ (aSubHi18 : ℝ) / (S18N : ℝ) := by
          rw [← haSubNum_eq, hEq]
          have haDenF_pos : 0 < aDenF := Nat.mul_pos haW hfsiQ
          have hc := div_le_div_of_nonneg_right (le_ceilDivN (aN * S18N) haDenF_pos) hS.le
          refine le_trans (le_of_eq ?_) hc; simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hS.ne', (Nat.cast_pos.mpr haDenF_pos).ne']
        have hrew : ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
            binSurrMass fsiR m * ((quadCeQ bQ).val * (aSubR - (m : ℝ) / (fsiR : ℝ)) * Real.exp (-(aSubR - (m : ℝ) / (fsiR : ℝ)) / 2)) =
            ((quadCeQ bQ).val * Real.exp (-(aSubR - (kStart : ℝ) / (fsiR : ℝ)) / 2)) *
            (aSubR * (∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1), binSurrMass fsiR m * Real.exp (((m : ℝ) / (fsiR : ℝ) - (kStart : ℝ) / (fsiR : ℝ)) / 2)) -
              ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1), binSurrMass fsiR m * ((m : ℝ) / (fsiR : ℝ)) * Real.exp (((m : ℝ) / (fsiR : ℝ) - (kStart : ℝ) / (fsiR : ℝ)) / 2)) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hexp_sp : Real.exp (-(aSubR - (m : ℝ) / (fsiR : ℝ)) / 2) =
              Real.exp (-(aSubR - (kStart : ℝ) / (fsiR : ℝ)) / 2) * Real.exp (((m : ℝ) / (fsiR : ℝ) - (kStart : ℝ) / (fsiR : ℝ)) / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_sp]; ring
        rw [hrew]
        have hpe0_nn : 0 ≤ ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
            binSurrMass fsiR m * Real.exp (((m : ℝ) / (fsiR : ℝ) - (kStart : ℝ) / (fsiR : ℝ)) / 2) :=
          Finset.sum_nonneg fun m hm => mul_nonneg (binSurrMass_nonneg (by have := (Finset.mem_Ioc.mp hm).1; lia)) (Real.exp_pos _).le
        have hprod1_ge := mulHiN_sound haSub_pos.le hpe0_nn haSub_le hpe0
        have hdiff_le : aSubR * (∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
            binSurrMass fsiR m * Real.exp (((m : ℝ) / (fsiR : ℝ) - (kStart : ℝ) / (fsiR : ℝ)) / 2)) -
            ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1), binSurrMass fsiR m * ((m : ℝ) / (fsiR : ℝ)) * Real.exp (((m : ℝ) / (fsiR : ℝ) - (kStart : ℝ) / (fsiR : ℝ)) / 2) ≤
            ((prod1 : ℝ) - (sE1 : ℝ)) / (S18N : ℝ) := by rw [sub_div]; linarith
        by_cases hlt : sE1 < prod1
        · have hlt' : sE1 < mulHiN (ceilDivN (aN * S18N) aDenF) sE0 := hlt
          simp only [hlt', ↓reduceIte]
          have hfac := mulHiN_sound hCe_nn (Real.exp_pos _).le (hPre.quadCe_le rfl) (hexp1 rfl)
          have hdiff_eq : ((prod1 : ℝ) - (sE1 : ℝ)) / (S18N : ℝ) = ((prod1 - sE1 : ℕ) : ℝ) / (S18N : ℝ) := by
            rw [Nat.cast_sub hlt.le]
          have hexp_nn : 0 ≤ (quadCeQ bQ).val * Real.exp (-(aSubR - (kStart : ℝ) / (fsiR : ℝ)) / 2) :=
            mul_nonneg hCe_nn (Real.exp_pos _).le
          have hstep1 := mul_le_mul_of_nonneg_left hdiff_le hexp_nn
          rw [hdiff_eq] at hstep1
          exact hstep1.trans (mulHiN_sound hexp_nn (by positivity) hfac le_rfl)
        · have hlt' : ¬ sE1 < mulHiN (ceilDivN (aN * S18N) aDenF) sE0 := hlt
          simp only [hlt', ↓reduceIte, Nat.cast_zero, zero_div]
          have hnp : ((prod1 : ℝ) - (sE1 : ℝ)) / (S18N : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr (by lia))) hS.le
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hCe_nn (Real.exp_pos _).le) (hdiff_le.trans hnp)
    have hc2_sum : ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
        binSurrMass fsiR m * (Real.exp (-(2 * ((aSubR - (m : ℝ) / (fsiR : ℝ)) - 8))) * ((quadC2Hi18 bQ yQ : ℝ) / (S18N : ℝ))) ≤
        (tE2 : ℝ) / (S18N : ℝ) := by
      have h1 : ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
          binSurrMass fsiR m * (Real.exp (-(2 * ((aSubR - (m : ℝ) / (fsiR : ℝ)) - 8))) * ((quadC2Hi18 bQ yQ : ℝ) / (S18N : ℝ))) ≤
          ((c2E2Umin18 : ℝ) / (S18N : ℝ)) * ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1), binSurrMass fsiR m := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm => ?_
        rw [mul_comm (binSurrMass fsiR m)]
        exact mul_le_mul_of_nonneg_right (hPre.quadC2_le rfl (hu_bounds m hm).1)
          (binSurrMass_nonneg (by have := (Finset.mem_Ioc.mp hm).1; lia))
      exact h1.trans (mulHiN_sound (by positivity) hsum_w_nn le_rfl hdPm0_ge)
    generalize hAq : quadRatCoeffs bQ = Aq at hpoly_sum
    simp only [Bool.false_eq_true, ↓reduceIte] at hpoly_sum
    have hpt_all : ∀ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
        let u := aSubR - (m : ℝ) / (fsiR : ℝ)
        keptEnv false bQ.val u ≤
          (Aq.a1.val / u + Aq.a2.val / u ^ 2 + Aq.a3.val / u ^ 3 + Aq.a4.val / u ^ 4) +
          (quadCeQ bQ).val * u * Real.exp (-u / 2) +
          Real.exp (-(2 * (u - 8))) * ((quadC2Hi18 bQ yQ : ℝ) / (S18N : ℝ)) := by
      intro m hm u
      have hu := (hu_bounds m hm).1
      unfold keptEnv; simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := (keptQuadEnv_le_quadKeptExact (r := u) hb_pos).trans_eq
        (quadKeptExact_eq_rat_add_err (u := u) hbW hb_pos (by linarith))
      rw [hAq] at h1
      have hC2 := quadC2Hi18_sound hbW hb_pos hyW hy8 hu
      have hmC2 := mul_le_mul_of_nonneg_left hC2 (Real.exp_pos (-(2 * (u - 8)))).le
      linarith
    have hsum_le : ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
        binSurrMass fsiR m * keptEnv false bQ.val (aSubR - (m : ℝ) / (fsiR : ℝ)) ≤
        (∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
          binSurrMass fsiR m * (Aq.a1.val / (aSubR - (m : ℝ) / (fsiR : ℝ)) + Aq.a2.val / (aSubR - (m : ℝ) / (fsiR : ℝ)) ^ 2 +
            Aq.a3.val / (aSubR - (m : ℝ) / (fsiR : ℝ)) ^ 3 + Aq.a4.val / (aSubR - (m : ℝ) / (fsiR : ℝ)) ^ 4)) +
        (∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
          binSurrMass fsiR m * ((quadCeQ bQ).val * (aSubR - (m : ℝ) / (fsiR : ℝ)) * Real.exp (-(aSubR - (m : ℝ) / (fsiR : ℝ)) / 2))) +
        ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
          binSurrMass fsiR m * (Real.exp (-(2 * ((aSubR - (m : ℝ) / (fsiR : ℝ)) - 8))) * ((quadC2Hi18 bQ yQ : ℝ) / (S18N : ℝ))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m hm => ?_
      have hbm : 0 ≤ binSurrMass fsiR m := binSurrMass_nonneg (by
        have hm1 : k0 - 1 < m := (Finset.mem_Ioc.mp hm).1
        exact Nat.le_trans hkStart_ge2 (Nat.le_trans hk0_start (Nat.le_of_pred_lt hm1)))
      linarith only [mul_le_mul_of_nonneg_left (hpt_all m hm) hbm]
    have htot : ∑ m ∈ Finset.Ioc (k0 - 1) (ksplit - 1),
        binSurrMass fsiR m * keptEnv false bQ.val (aSubR - (m : ℝ) / (fsiR : ℝ)) ≤
        ((polySum + Int.ofNat (tE1 + tE2) : ℤ) : ℝ) / (S18N : ℝ) := by
      simp only [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_natCast, Nat.cast_add, add_div]
      linarith only [hsum_le, hpoly_sum, hce_sum, hc2_sum]
    dsimp only [kept2]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact htot.trans (div_le_div_of_nonneg_right (by exact_mod_cast Int.self_le_toNat _) hS.le)


end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
