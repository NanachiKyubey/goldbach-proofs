import BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwBinValidSound
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomSoundCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Switched Group Decomposition Core (`SwDecompCore.lean`)

Layer 1 of the switched analytic decomposition bridge:
1. Exact `P_R` deletion-contraction rescaling (`P_R`, `computeVolLo28_sound_mul_PR`,
   `checkSwNormCert28_sound_div_PR`).
2. `checkMissConsec_sound` and `headBlockFor_spec` (via `swBinOf` exact `decide` + `SwBinFullValid`).
3. `rosserSubsetWeight` invariance under same-cost permutations and non-member filtering, plus
   `rosserSubsetWeight_cost_le` and `momMassR`/`momDegR` tail-permutation invariance.
4. Unconditional `|N - m|` character expansion (`indicator_natAbs_sub_eq_char_sum`),
   `mixed_tail_head_regrouping_natAbs`, and `swRosserEval` nonnegativity / Rosser majorization.
5. `P_R` deletion-contraction bounds for both count and log-degree moments (`nonprinc_count_deletion_le`,
   `nonprinc_log_deletion_le`), matching `momMassR - P_head` and `momDegR / stepInv` with zero slack loss.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators Classical Topology
open Complex MeasureTheory Set Filter

noncomputable section

/-! ## Section 1: Exact `P_R` Deletion-Contraction Rescaling -/

/-- Exact folded-head deletion-contraction factor `∏_{p ∈ E_h, p ∣ N} (1 - 1 / (p - 1))`. -/
def P_R (E_h : Finset ℕ) (N : ℕ) : ℝ :=
  ∏ p ∈ E_h.filter (· ∣ N), (1 - (1 : ℝ) / ((p : ℝ) - 1))

theorem P_R_empty (N : ℕ) : P_R ∅ N = 1 := by
  simp [P_R]

theorem P_R_pos {E_h : Finset ℕ} (hE : ∀ p ∈ E_h, 3 ≤ p) (N : ℕ) : 0 < P_R E_h N := by
  unfold P_R
  refine Finset.prod_pos fun p hp => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE p (Finset.mem_filter.mp hp).1
  have hlt : (1 : ℝ) / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

private lemma prod_one_sub_inv_le_one (D : Finset ℕ) (hD : ∀ p ∈ D, 3 ≤ p) :
    ∏ p ∈ D, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ 1 := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hD a (Finset.mem_insert_self a s)
    have ha_nn : 0 ≤ 1 - (1 : ℝ) / ((a : ℝ) - 1) := by
      have : (1 : ℝ) / ((a : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have ha_le1 : 1 - (1 : ℝ) / ((a : ℝ) - 1) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / ((a : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      linarith
    have hs_nn : 0 ≤ ∏ p ∈ s, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
      Finset.prod_nonneg fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hD p (Finset.mem_insert_of_mem hp)
        have : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
    have hs_le := ih fun p hp => hD p (Finset.mem_insert_of_mem hp)
    nlinarith only [ha_nn, ha_le1, hs_nn, hs_le]

theorem P_R_le_one {E_h : Finset ℕ} (hE : ∀ p ∈ E_h, 3 ≤ p) (N : ℕ) : P_R E_h N ≤ 1 :=
  prod_one_sub_inv_le_one _ fun p hp => hE p (Finset.mem_filter.mp hp).1

theorem binPrimes_pairwiseDisjoint_of_pos (stepInv : ℕ) (hsi : 0 < stepInv) (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint (swBinPrimes stepInv) := by
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  have hlt_disj : ∀ a b : ℕ, a < b → Disjoint (swBinPrimes stepInv a) (swBinPrimes stepInv b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [swBinPrimes, Finset.mem_filter, Finset.mem_range] at h1 h2
    by_cases ha0 : a = 0
    · subst ha0
      have hp_le : (p : ℝ) ≤ 1 := by
        have hfl := Nat.floor_le (Real.exp_pos ((0 : ℕ) / (stepInv : ℝ))).le
        have := (Nat.cast_le (α := ℝ)).mpr (Nat.lt_succ_iff.mp h1.1)
        simp only [Nat.cast_zero, zero_div, Real.exp_zero] at hfl this
        exact this.trans hfl
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1.2.2.1
      linarith
    · have hb_gt1 : ¬ b ≤ 1 := by lia
      have hp_le : (p : ℝ) ≤ Real.exp ((a : ℝ) / (stepInv : ℝ)) :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp h1.1)).trans (Nat.floor_le (Real.exp_pos _).le)
      have hp_gt : Real.exp (((b - 1 : ℕ) : ℝ) / (stepInv : ℝ)) < (p : ℝ) := by
        simpa [hb_gt1] using h2.2.2.2
      have hmono : Real.exp ((a : ℝ) / (stepInv : ℝ)) ≤ Real.exp (((b - 1 : ℕ) : ℝ) / (stepInv : ℝ)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast (by lia : a ≤ b - 1)) hsiR.le)
      linarith
  intro j₁ _ j₂ _ hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hlt_disj j₁ j₂ hlt
  · exact (hlt_disj j₂ j₁ hlt).symm

/-- `computeVolLo28` lower-bounds the FULL product over all odd primes `≤ Z`, and therefore
    lower-bounds `P_R E_h N * sieveVolume N Z` for any set `E_h` of odd primes `≤ Z`! -/
theorem computeVolLo28_sound_mul_PR {stepInv zBin N : ℕ} {binOf : ℕ → SwBin18} {E_h : Finset ℕ}
    (hsi : 0 < stepInv) (heven : Even N)
    (hvalid : ∀ j ∈ Finset.Icc 1 zBin, SwBin18Valid stepInv j (binOf j))
    (hEh : ∀ p ∈ E_h, p.Prime ∧ 3 ≤ p ∧ (p : ℝ) ≤ Real.exp ((zBin : ℝ) / (stepInv : ℝ))) :
    (computeVolLo28 binOf zBin : ℝ) / (SW28 : ℝ) ≤
      P_R E_h N * sieveVolume N (Real.exp ((zBin : ℝ) / (stepInv : ℝ))) := by
  have hloop : ∀ (f j : ℕ) (acc : ℤ), 0 ≤ acc →
      (∀ k ∈ Finset.Ico j (j + f), SwBin18Valid stepInv k (binOf k)) →
      (computeVolLo28.loop binOf f j acc : ℝ) / (SW28 : ℝ) ≤
        ((acc : ℝ) / (SW28 : ℝ)) *
          ∏ k ∈ Finset.Ico j (j + f), ∏ p ∈ swBinPrimes stepInv k, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
    intro f
    induction f with
    | zero => intro j acc _ _; simp [computeVolLo28.loop]
    | succ f ih =>
      intro j acc hacc hv
      unfold computeVolLo28.loop
      have hjv := hv j (Finset.mem_Ico.mpr ⟨le_rfl, by lia⟩)
      have hnext_nn : 0 ≤ (acc * (binOf j).survLo28) / SW28 :=
        Int.ediv_nonneg (mul_nonneg hacc hjv.survLo_pos.le) SW28_pos.le
      have hrec := ih (j + 1) ((acc * (binOf j).survLo28) / SW28) hnext_nn
        (fun k hk => hv k (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; lia,
          by have := (Finset.mem_Ico.mp hk).2; lia⟩))
      have hstep : (((acc * (binOf j).survLo28) / SW28 : ℤ) : ℝ) / (SW28 : ℝ) ≤
          ((acc : ℝ) / (SW28 : ℝ)) * ∏ p ∈ swBinPrimes stepInv j, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
        have hed : (((acc * (binOf j).survLo28) / SW28 : ℤ) : ℝ) ≤
            ((acc * (binOf j).survLo28 : ℤ) : ℝ) / (SW28 : ℝ) := by
          rw [le_div_iff₀ SW28_real_pos]
          have h1 := Int.mul_ediv_add_emod (acc * (binOf j).survLo28) SW28
          have h2 : 0 ≤ (acc * (binOf j).survLo28) % SW28 := Int.emod_nonneg _ SW28_pos.ne'
          have h3 : ((acc * (binOf j).survLo28) / SW28) * SW28 ≤ acc * (binOf j).survLo28 := by
            rw [Int.mul_comm] at h1; lia
          exact_mod_cast h3
        push_cast at hed
        calc (((acc * (binOf j).survLo28) / SW28 : ℤ) : ℝ) / (SW28 : ℝ)
            ≤ ((acc : ℝ) * ((binOf j).survLo28 : ℝ) / (SW28 : ℝ)) / (SW28 : ℝ) :=
              div_le_div_of_nonneg_right hed SW28_real_pos.le
          _ = ((acc : ℝ) / (SW28 : ℝ)) * (((binOf j).survLo28 : ℝ) / (SW28 : ℝ)) := by ring
          _ ≤ ((acc : ℝ) / (SW28 : ℝ)) * ∏ p ∈ swBinPrimes stepInv j, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hjv.survLo_le (div_nonneg (by exact_mod_cast hacc) SW28_real_pos.le)
      have hprod_nn : 0 ≤ ∏ k ∈ Finset.Ico (j + 1) (j + 1 + f),
          ∏ p ∈ swBinPrimes stepInv k, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
        Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun p hp => by
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
          have : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith
      refine hrec.trans ((mul_le_mul_of_nonneg_right hstep hprod_nn).trans (le_of_eq ?_))
      rw [mul_assoc]
      congr 1
      rw [show j + 1 + f = j + (f + 1) by lia]
      exact (Finset.prod_eq_prod_Ico_succ_bot (by lia : j < j + (f + 1)) _).symm
  have h1 := hloop zBin 1 SW28 SW28_pos.le (fun k hk => hvalid k (by
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; lia))
  rw [div_self SW28_real_pos.ne', one_mul,
    show Finset.Ico 1 (1 + zBin) = Finset.Icc 1 zBin by ext k; simp; lia] at h1
  rw [← Finset.prod_biUnion (binPrimes_pairwiseDisjoint_of_pos stepInv hsi (Finset.Icc 1 zBin))] at h1
  rw [← oddPrimes_Ioc_eq_biUnion_swBinPrimes hsi (Nat.zero_le zBin)] at h1
  simp only [↓reduceIte] at h1
  refine h1.trans ?_
  set Z := Real.exp ((zBin : ℝ) / (stepInv : ℝ))
  set S_all := (Finset.range (Nat.floor Z + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ (2 : ℝ) < (p : ℝ))
  set S_nd := (Finset.range (Nat.floor Z + 1)).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ N)
  set S_h := E_h.filter (· ∣ N)
  have hdisj : Disjoint S_h S_nd := Finset.disjoint_left.mpr fun p h1 h2 =>
    (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hsub : S_h ∪ S_nd ⊆ S_all := by
    intro p hp
    simp only [S_h, S_nd, S_all, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hp ⊢
    rcases hp with ⟨hpE, _⟩ | ⟨hlt, hpr, hnd⟩
    · obtain ⟨hpr, hp3, hpZ⟩ := hEh p hpE
      exact ⟨Nat.lt_succ_iff.mpr (Nat.le_floor hpZ), hpr, hp3, by exact_mod_cast (by lia : 2 < p)⟩
    · have hp2 : p ≠ 2 := fun h => hnd (h ▸ even_iff_two_dvd.mp heven)
      have hp3 : 3 ≤ p := by have := hpr.two_le; lia
      exact ⟨hlt, hpr, hp3, by exact_mod_cast (by lia : 2 < p)⟩
  rw [← Finset.prod_sdiff hsub]
  have hdiff_le1 : ∏ p ∈ S_all \ (S_h ∪ S_nd), (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ 1 :=
    prod_one_sub_inv_le_one _ fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.2.1
  have hu_nn : 0 ≤ ∏ p ∈ S_h ∪ S_nd, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
    Finset.prod_nonneg fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (hsub hp)).2.2.1
      have : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
  have hmul_le :
      (∏ p ∈ S_all \ (S_h ∪ S_nd), (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
        (∏ p ∈ S_h ∪ S_nd, (1 - (1 : ℝ) / ((p : ℝ) - 1))) ≤
      1 * (∏ p ∈ S_h ∪ S_nd, (1 - (1 : ℝ) / ((p : ℝ) - 1))) :=
    mul_le_mul_of_nonneg_right hdiff_le1 hu_nn
  rw [one_mul] at hmul_le
  refine hmul_le.trans (le_of_eq ?_)
  rw [Finset.prod_union hdisj]; rfl

private lemma sum_Icc_half_pow_local (K : ℕ) :
    ∑ i ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ i = ((2 ^ K - 1 : ℕ) : ℝ) / ((2 ^ K : ℕ) : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    rw [hIcc, Finset.sum_insert (by simp), ih]
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num)
    have h2 : 1 ≤ 2 ^ (K + 1) := Nat.one_le_pow (K + 1) 2 (by norm_num)
    rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_pow, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
    rw [pow_succ, one_div_pow]
    field_simp [h2K]; ring

/-- Generalization of `checkSwNormCert28_sound` replacing `sieveVolume N Z` by
    `P_R E_h N * sieveVolume N Z`, cancelling `P_R` from folded-head deletion contraction
    with zero slack loss. -/
theorem checkSwNormCert28_sound_div_PR {c : FiniteCellCert} {v28 : ℤ} {N : ℕ} {Z : ℝ} {E_h : Finset ℕ}
    (hchk : checkSwNormCert28 c v28 = true)
    (heven : Even N) (hN_pos : 0 < N)
    (ha2 : 2 ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hJ4 : c.mode = .quad → c.primeLogSteps ≤ 4 ∧ harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hE3 : ∀ p ∈ E_h, 3 ≤ p)
    (hv : (v28 : ℝ) / (SW28 : ℝ) ≤ P_R E_h N * sieveVolume N Z) :
    SciHi.MemUpper (swMellinNorm c N Z / P_R E_h N) c.swNormSci := by
  unfold checkSwNormCert28 at hchk
  by_cases hbad : c.aDen = 0 ∨ c.bDen = 0 ∨ v28 ≤ 0
  · have hb : (c.aDen == 0 || c.bDen == 0 || bleInt v28 0) = true := by
      rcases hbad with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [h3]
    simp only [hb, ↓reduceIte] at hchk; exact absurd hchk Bool.false_ne_true
  · push Not at hbad
    rcases hbad with ⟨haDen_ne, hbDen_ne, hv28_pos⟩
    have haDen_pos : 0 < c.aDen := Nat.pos_of_ne_zero haDen_ne
    have hbDen_pos : 0 < c.bDen := Nat.pos_of_ne_zero hbDen_ne
    have hb_fl : (c.aDen == 0 || c.bDen == 0 || bleInt v28 0) = false := by
      simp [beq_false_of_ne haDen_ne, beq_false_of_ne hbDen_ne, decide_eq_false (by lia : ¬ v28 ≤ 0)]
    simp only [hb_fl, Bool.false_eq_true, ↓reduceIte] at hchk
    set aQ : RatQ := ⟨c.aNum, c.aDen⟩
    set bQ : RatQ := ⟨c.bNum, c.bDen⟩
    set vQ : RatQ := ⟨v28, SW28_NAT⟩
    have haQ_wf : aQ.WF := haDen_pos
    have hbQ_wf : bQ.WF := hbDen_pos
    have hvQ_wf : vQ.WF := show 0 < SW28_NAT by unfold SW28_NAT; positivity
    have hvQ_val : vQ.val = (v28 : ℝ) / (SW28 : ℝ) := by
      unfold vQ RatQ.val; rw [← SW28_NAT_eq, Int.cast_natCast]
    have hv_pos : 0 < (v28 : ℝ) / (SW28 : ℝ) := div_pos (by exact_mod_cast hv28_pos) SW28_real_pos
    have haQ_val : aQ.val = (c.aNum : ℝ) / (c.aDen : ℝ) := by simp [aQ, RatQ.val]
    have hbQ_val : bQ.val = (c.bNum : ℝ) / (c.bDen : ℝ) := by simp [bQ, RatQ.val]
    have hL_pos : 0 < Real.log (N : ℝ) := by linarith
    have hbQ_num_pos : 0 < bQ.num := by
      have : (0 : ℝ) < bQ.val := by rw [hbQ_val]; linarith
      have : (0 : ℝ) < (bQ.num : ℝ) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hbDen_pos)).mp this
      exact_mod_cast this
    have hlog_div_sqrt : Real.log (N : ℝ) / Real.sqrt (N : ℝ) ≤ aQ.val * Real.exp (-aQ.val / 2) := by
      have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hsq : Real.sqrt (N : ℝ) = Real.exp (Real.log (N : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hNR]; ring_nf
      rw [hsq, div_eq_mul_inv, ← Real.exp_neg, show -(Real.log (N : ℝ) / 2) = -Real.log (N : ℝ) / 2 by ring, haQ_val]
      exact log_mul_exp_neg_half_antitone ha2 hlo
    have hPR_pos : 0 < P_R E_h N := P_R_pos hE3 N
    have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
    have hinvV : 1 / (P_R E_h N * sieveVolume N Z) ≤ 1 / ((v28 : ℝ) / (SW28 : ℝ)) :=
      one_div_le_one_div_of_le hv_pos hv
    cases hmode : c.mode with
    | quad =>
      simp only [hmode] at hchk
      set normQ := (((RatQ.ofNat 6).mul aQ).mul (betaLogMellinBoundQ bQ c.primeLogSteps)).div vQ
      by_cases hnp : normQ.isPos = false
      · simp only [hnp, Bool.not_false, ↓reduceIte] at hchk; exact absurd hchk Bool.false_ne_true
      · have hnp_t : normQ.isPos = true := Bool.eq_true_of_not_eq_false hnp
        simp only [hnp_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        have hsci := checkSwRatExpNegLeSci_sound hchk
        obtain ⟨hnum_pos, _⟩ := RatQ.isPos_iff.mp hnp_t
        have hnum_cast : ((normQ.num.toNat : ℕ) : ℝ) = (normQ.num : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
        have hbm := betaLogMellinBoundQ_val hbQ_wf hbQ_num_pos c.primeLogSteps
        have hnormQ_val : normQ.val =
            (6 * aQ.val * betaLogMellinBound bQ.val c.primeLogSteps) / ((v28 : ℝ) / (SW28 : ℝ)) := by
          dsimp [normQ]
          rw [RatQ.div_val (RatQ.mul_wf _ _) hvQ_wf (by dsimp [vQ]; lia),
            RatQ.mul_val (RatQ.mul_wf _ _) hbm.1, RatQ.mul_val (RatQ.ofNat_wf 6) haQ_wf,
            RatQ.ofNat_val, Nat.cast_ofNat, hbm.2, hvQ_val]
        have hbm_pos : 0 < betaLogMellinBound bQ.val c.primeLogSteps := by
          have hpos := RatQ.isPos_val hnp_t
          rw [hnormQ_val] at hpos
          have ha_pos : 0 < 6 * aQ.val := by rw [haQ_val]; linarith
          nlinarith only [(div_pos_iff_of_pos_right hv_pos).mp hpos, ha_pos]
        obtain ⟨hK4, hHK⟩ := hJ4 hmode
        have hbm_mono : betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps ≤
            betaLogMellinBound bQ.val c.primeLogSteps :=
          betaLogMellinBound_mono_L hK4 hL_pos hHK (hbQ_val.symm ▸ hhi)
        have hle : swMellinNorm c N Z / P_R E_h N ≤
            ((normQ.num.toNat : ℝ) / (normQ.den : ℝ)) * Real.exp (-((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ))) := by
          rw [hnum_cast, show (normQ.num : ℝ) / (normQ.den : ℝ) = normQ.val from rfl, hnormQ_val]
          unfold swMellinNorm; rw [hmode]
          have hexp_eq : -((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ)) = -aQ.val / 2 := by
            rw [haQ_val]; push_cast; ring
          rw [hexp_eq]
          have h1 : 6 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) *
              betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps ≤
              6 * (aQ.val * Real.exp (-aQ.val / 2)) * betaLogMellinBound bQ.val c.primeLogSteps := by
            have h0 : 0 ≤ Real.log (N : ℝ) / Real.sqrt (N : ℝ) := div_nonneg hL_pos.le (Real.sqrt_nonneg _)
            calc 6 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) * betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps
                ≤ 6 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) * betaLogMellinBound bQ.val c.primeLogSteps :=
                  mul_le_mul_of_nonneg_left hbm_mono (by positivity)
              _ ≤ 6 * (aQ.val * Real.exp (-aQ.val / 2)) * betaLogMellinBound bQ.val c.primeLogSteps :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_div_sqrt (by norm_num)) hbm_pos.le
          have hrhs_nn : 0 ≤ 6 * (aQ.val * Real.exp (-aQ.val / 2)) * betaLogMellinBound bQ.val c.primeLogSteps := by
            have : 0 < aQ.val := by rw [haQ_val]; linarith
            positivity
          calc (6 * Real.log (N : ℝ) * betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps) /
                (Real.sqrt (N : ℝ) * sieveVolume N Z) / P_R E_h N
              = (6 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) *
                  betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps) * (1 / (P_R E_h N * sieveVolume N Z)) := by ring
            _ ≤ (6 * (aQ.val * Real.exp (-aQ.val / 2)) * betaLogMellinBound bQ.val c.primeLogSteps) *
                  (1 / (P_R E_h N * sieveVolume N Z)) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ (6 * (aQ.val * Real.exp (-aQ.val / 2)) * betaLogMellinBound bQ.val c.primeLogSteps) *
                  (1 / ((v28 : ℝ) / (SW28 : ℝ))) := mul_le_mul_of_nonneg_left hinvV hrhs_nn
            _ = _ := by ring
        exact ⟨hsci.1, hle.trans hsci.2⟩
    | linear =>
      simp only [hmode] at hchk
      set log2LoQ : RatQ := ⟨(LOG2_LO22 : ℤ), SW_PREC⟩
      set tick := log2LoQ.div bQ
      set geom : RatQ := ⟨((2 ^ c.primeLogSteps - 1 : ℕ) : ℤ), 2 ^ c.primeLogSteps⟩
      set mScale := (RatQ.ofNat 1).sub (tick.mul geom)
      set normQ := (((RatQ.ofNat 2).mul aQ).mul mScale).div vQ
      by_cases hnp : normQ.isPos = false
      · simp only [hnp, Bool.not_false, ↓reduceIte] at hchk; exact absurd hchk Bool.false_ne_true
      · have hnp_t : normQ.isPos = true := Bool.eq_true_of_not_eq_false hnp
        simp only [hnp_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        have hsci := checkSwRatExpNegLeSci_sound hchk
        obtain ⟨hnum_pos, _⟩ := RatQ.isPos_iff.mp hnp_t
        have hnum_cast : ((normQ.num.toNat : ℕ) : ℝ) = (normQ.num : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
        have hlog2_wf : log2LoQ.WF := SW_PREC_pos
        have hgeom_wf : geom.WF := pow_pos two_pos _
        have hmScale_val : mScale.val =
            1 - (((LOG2_LO22 : ℝ) / (SW_PREC : ℝ)) / bQ.val) *
              ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i := by
          dsimp [mScale, tick]
          rw [RatQ.sub_val (RatQ.ofNat_wf 1) (RatQ.mul_wf _ _),
            RatQ.mul_val (RatQ.div_wf _ _) hgeom_wf,
            RatQ.div_val hlog2_wf hbQ_wf hbQ_num_pos.ne',
            RatQ.ofNat_val, Nat.cast_one, sum_Icc_half_pow_local]
          simp [log2LoQ, geom, RatQ.val]
        have hnormQ_val : normQ.val = (2 * aQ.val * mScale.val) / ((v28 : ℝ) / (SW28 : ℝ)) := by
          dsimp [normQ]
          rw [RatQ.div_val (RatQ.mul_wf _ _) hvQ_wf (by dsimp [vQ]; lia),
            RatQ.mul_val (RatQ.mul_wf _ _) (RatQ.sub_wf _ _),
            RatQ.mul_val (RatQ.ofNat_wf 2) haQ_wf, RatQ.ofNat_val, Nat.cast_ofNat, hvQ_val]
        have hmScale_pos : 0 < mScale.val := by
          have hpos := RatQ.isPos_val hnp_t
          rw [hnormQ_val] at hpos
          have ha_pos : 0 < 2 * aQ.val := by rw [haQ_val]; linarith
          nlinarith only [(div_pos_iff_of_pos_right hv_pos).mp hpos, ha_pos]
        have hlin_le : ∑ i ∈ Finset.range (c.primeLogSteps + 1),
            linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i ≤ mScale.val := by
          have h := linearMellinScale_le_of_bounds c.primeLogSteps hL_pos (hbQ_val.symm ▸ hhi)
            (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) LOG2_LO22_sound
          rw [hmScale_val]
          have hrew : (1 - (c.primeLogSteps : ℝ) * ((LOG2_LO22 : ℝ) / (SW_PREC : ℝ) / bQ.val)) * 1 +
              ∑ i ∈ Finset.Icc 1 c.primeLogSteps,
                ((LOG2_LO22 : ℝ) / (SW_PREC : ℝ) / bQ.val) * (1 - (1 / 2 : ℝ) ^ i) =
              1 - ((LOG2_LO22 : ℝ) / (SW_PREC : ℝ) / bQ.val) *
                ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i := by
            set α := (LOG2_LO22 : ℝ) / (SW_PREC : ℝ) / bQ.val
            have hsum : ∑ i ∈ Finset.Icc 1 c.primeLogSteps, α * (1 - (1 / 2 : ℝ) ^ i) =
                (c.primeLogSteps : ℝ) * α - α * ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i := by
              have hcard : ((Finset.Icc 1 c.primeLogSteps).card : ℝ) = (c.primeLogSteps : ℝ) := by simp
              calc ∑ i ∈ Finset.Icc 1 c.primeLogSteps, α * (1 - (1 / 2 : ℝ) ^ i)
                  = ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (α - α * (1 / 2 : ℝ) ^ i) :=
                    Finset.sum_congr rfl fun _ _ => by ring
                _ = (∑ _i ∈ Finset.Icc 1 c.primeLogSteps, α) -
                      ∑ i ∈ Finset.Icc 1 c.primeLogSteps, α * (1 / 2 : ℝ) ^ i := Finset.sum_sub_distrib _ _
                _ = (c.primeLogSteps : ℝ) * α - α * ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i := by
                    rw [Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
            linarith
          linarith
        have hle : swMellinNorm c N Z / P_R E_h N ≤
            ((normQ.num.toNat : ℝ) / (normQ.den : ℝ)) * Real.exp (-((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ))) := by
          rw [hnum_cast, show (normQ.num : ℝ) / (normQ.den : ℝ) = normQ.val from rfl, hnormQ_val]
          unfold swMellinNorm; rw [hmode]
          have hexp_eq : -((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ)) = -aQ.val / 2 := by
            rw [haQ_val]; push_cast; ring
          rw [hexp_eq]
          have h1 : 2 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) *
              (∑ i ∈ Finset.range (c.primeLogSteps + 1),
                linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i) ≤
              2 * (aQ.val * Real.exp (-aQ.val / 2)) * mScale.val := by
            have h0 : 0 ≤ Real.log (N : ℝ) / Real.sqrt (N : ℝ) := div_nonneg hL_pos.le (Real.sqrt_nonneg _)
            calc _ ≤ 2 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) * mScale.val :=
                  mul_le_mul_of_nonneg_left hlin_le (by positivity)
              _ ≤ 2 * (aQ.val * Real.exp (-aQ.val / 2)) * mScale.val :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_div_sqrt (by norm_num)) hmScale_pos.le
          have hrhs_nn : 0 ≤ 2 * (aQ.val * Real.exp (-aQ.val / 2)) * mScale.val := by
            have : 0 < aQ.val := by rw [haQ_val]; linarith
            positivity
          calc (2 * Real.log (N : ℝ) *
                (∑ i ∈ Finset.range (c.primeLogSteps + 1),
                  linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i)) /
                (Real.sqrt (N : ℝ) * sieveVolume N Z) / P_R E_h N
              = (2 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) *
                  (∑ i ∈ Finset.range (c.primeLogSteps + 1),
                    linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i)) *
                  (1 / (P_R E_h N * sieveVolume N Z)) := by ring
            _ ≤ (2 * (aQ.val * Real.exp (-aQ.val / 2)) * mScale.val) * (1 / (P_R E_h N * sieveVolume N Z)) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ (2 * (aQ.val * Real.exp (-aQ.val / 2)) * mScale.val) * (1 / ((v28 : ℝ) / (SW28 : ℝ))) :=
                mul_le_mul_of_nonneg_left hinvV hrhs_nn
            _ = _ := by ring
        exact ⟨hsci.1, hle.trans hsci.2⟩

/-! ## Section 2: `checkMissConsec_sound` and `headBlockFor_spec` -/

theorem isSmallPrime_of_prime {n : ℕ} (hp : n.Prime) : isSmallPrime n = true := by
  unfold isSmallPrime
  have hn2 : ¬ n < 2 := by have := hp.two_le; lia
  simp only [hn2, ↓reduceIte]
  by_cases h2 : n = 2
  · simp [h2]
  · have hodd : ¬ n % 2 = 0 := by
      intro hev
      have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero hev
      rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd with rfl
      exact h2 rfl
    simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hodd]
    have hgo : ∀ (f d : ℕ), 3 ≤ d → Nat.sqrt n < d + f → isSmallPrime.go n (f + 1) d = true := by
      intro f
      induction f with
      | zero =>
        intro d _ hgt
        unfold isSmallPrime.go
        have hdd : d * d > n := by
          have hsq := Nat.lt_succ_sqrt n
          have hle : Nat.sqrt n + 1 ≤ d := by lia
          have hmul := Nat.mul_le_mul hle hle
          nlinarith only [hsq, hmul]
        simp [hdd]
      | succ f ih =>
        intro d hd3 hgt
        unfold isSmallPrime.go
        by_cases hdd : d * d > n
        · simp [hdd]
        · simp only [hdd, ↓reduceIte]
          have hnd : ¬ n % d = 0 := by
            intro hmod
            have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
            rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
            · lia
            · nlinarith only [hd3, hdd]
          simp only [beq_false_of_ne hnd, Bool.false_eq_true, ↓reduceIte]
          exact ih (d + 2) (by lia) (by lia)
    exact hgo (Nat.sqrt n) 3 (by lia) (by lia)

private lemma swPow10Int_go_le (fuel : ℕ) (base acc : ℤ) (e : ℕ)
    (hb : 1 ≤ base) (ha : 0 < acc) :
    0 < swPow10Int.go fuel base acc e ∧ swPow10Int.go fuel base acc e ≤ acc * base ^ e := by
  induction fuel generalizing base acc e with
  | zero =>
    unfold swPow10Int.go
    have hpow : (1 : ℤ) ≤ base ^ e := one_le_pow₀ hb
    exact ⟨ha, by nlinarith only [ha, hpow]⟩
  | succ f ih =>
    unfold swPow10Int.go
    by_cases h0 : e = 0
    · subst h0; simp [ha]
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      have hb2 : 1 ≤ base * base := by nlinarith only [hb]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        have hrec := ih (base * base) (acc * base) (e / 2) hb2 (mul_pos ha (by lia))
        refine ⟨hrec.1, hrec.2.trans (le_of_eq ?_)⟩
        have heq : e = 2 * (e / 2) + 1 := by lia
        conv_rhs => rw [heq]
        rw [pow_add, pow_one, pow_mul, mul_pow]; ring
      · simp only [beq_false_of_ne hodd, Bool.false_eq_true, ↓reduceIte]
        have hrec := ih (base * base) acc (e / 2) hb2 ha
        refine ⟨hrec.1, hrec.2.trans (le_of_eq ?_)⟩
        have heq : e = 2 * (e / 2) := by lia
        conv_rhs => rw [heq]
        rw [pow_mul, sq]

private lemma swDownFloor_exp_ge : ∀ (f : ℕ) (m e : ℤ), e ≤ (swDownFloor f m e).2
  | 0, _, _ => le_rfl
  | f + 1, m, e => by
    unfold swDownFloor
    split_ifs
    · exact (by lia : e ≤ e + 1).trans (swDownFloor_exp_ge f (m / 10) (e + 1))
    · exact le_rfl

private lemma swSquareLo_exp_ge : ∀ (k : ℕ) (m e B : ℤ), 0 ≤ B → -B ≤ e →
    -(B * (2 : ℤ) ^ k) ≤ (swSquareLo k m e).2
  | 0, _, _, _, _, he => by simpa [swSquareLo] using he
  | k + 1, m, e, B, hB, he => by
    unfold swSquareLo
    have hdf := swDownFloor_exp_ge 64 (m * m) (2 * e)
    generalize swDownFloor 64 (m * m) (2 * e) = p at hdf ⊢
    have hrec := swSquareLo_exp_ge k p.1 p.2 (2 * B) (by lia) (by lia)
    have hpow : B * (2 : ℤ) ^ (k + 1) = (2 * B) * (2 : ℤ) ^ k := by ring
    rwa [hpow]

private lemma swExpHalvings_le : ∀ (f num den2k k : ℕ),
    16 * num ≤ den2k * 2 ^ (16 - k) → k ≤ 16 →
    swExpHalvings f num den2k k ≤ 16
  | 0, _, _, k, _, hk => by unfold swExpHalvings; exact hk
  | f + 1, num, den2k, k, h16, hk => by
    unfold swExpHalvings
    by_cases hstop : 16 * num ≤ den2k
    · simp only [Nat.ble_eq.mpr hstop, ↓reduceIte]; exact hk
    · have hfl : Nat.ble (16 * num) den2k = false := by
        rw [Bool.eq_false_iff]; intro h; exact hstop (Nat.ble_eq.mp h)
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      have hk_lt : k < 16 := by
        by_contra hge
        have hkeq : 16 - k = 0 := by lia
        rw [hkeq, pow_zero, mul_one] at h16
        exact hstop h16
      refine swExpHalvings_le f num (2 * den2k) (k + 1) ?_ (by lia)
      have hpow : 2 ^ (16 - k) = 2 * 2 ^ (16 - (k + 1)) := by
        have : 16 - k = (16 - (k + 1)) + 1 := by lia
        rw [this, pow_succ]; ring
      rw [hpow] at h16
      have heq : den2k * (2 * 2 ^ (16 - (k + 1))) = 2 * den2k * 2 ^ (16 - (k + 1)) := by ring
      rwa [← heq]

theorem expFloorNatLo_le_floor {num den : ℕ} (hden : 0 < den) (h16 : 16 * num ≤ den * 2 ^ 16) :
    expFloorNatLo num den ≤ Nat.floor (Real.exp ((num : ℝ) / (den : ℝ))) := by
  unfold expFloorNatLo
  have h1 := swExpPosLo20_sound num hden
  dsimp only at h1
  set v := expPosLo18 num den
  by_cases hv : v ≤ 0
  · simp [bleInt_eq, hv]
  · simp only [bleInt_eq, decide_eq_false hv, Bool.false_eq_true, ↓reduceIte]
    have hv_pos : 0 < v := by lia
    have he_ge : -((22 : ℤ) * 2 ^ 16) ≤ (swExpPosLo20 num den).2 := by
      unfold swExpPosLo20
      simp only [beq_false_of_ne hden.ne', Bool.false_eq_true, ↓reduceIte]
      by_cases hnum : num = 0
      · simp [hnum]
      · simp only [beq_false_of_ne hnum, Bool.false_eq_true, ↓reduceIte]
        set k := swExpHalvings 64 num den 0
        have hk : k ≤ 16 := swExpHalvings_le 64 num den 0 h16 (by lia)
        have hsq := swSquareLo_exp_ge k (swExpTaylorLo 16 1 num (den * 2 ^ k) SW_PREC SW_PREC : ℤ) (-22) 22 (by norm_num) le_rfl
        have hpow : (2 : ℤ) ^ k ≤ 2 ^ 16 := pow_le_pow_right₀ (by norm_num) hk
        nlinarith only [hsq, hpow]
    have hv_le : (v : ℝ) / (SW18 : ℝ) ≤ Real.exp ((num : ℝ) / (den : ℝ)) := by
      have hdiv_le : (v : ℝ) / (SW18 : ℝ) ≤
          ((swExpPosLo20 num den).1 : ℝ) * (10 : ℝ) ^ (swExpPosLo20 num den).2 := by
        dsimp [v, expPosLo18]
        set m := (swExpPosLo20 num den).1
        set e := (swExpPosLo20 num den).2
        have hS18 : (SW18 : ℝ) = (10 : ℝ) ^ (18 : ℤ) := by rw [SW18_real_eq_pow]; norm_num
        by_cases hsh : 0 ≤ e + 18
        · simp only [bleInt_eq, decide_eq_true hsh, ↓reduceIte]
          have hpow := (swPow10Int_go_le 64 10 1 (e + 18).toNat (by norm_num) (by norm_num)).2
          rw [one_mul] at hpow
          have hpowR : (swPow10Int (e + 18).toNat : ℝ) ≤ (10 : ℝ) ^ (e + 18).toNat := by
            exact_mod_cast hpow
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1.1.le
          have heq : ((e + 18).toNat : ℤ) - 18 = e := by lia
          calc ((m * swPow10Int (e + 18).toNat : ℤ) : ℝ) / (SW18 : ℝ)
              = (m : ℝ) * (swPow10Int (e + 18).toNat : ℝ) / (10 : ℝ) ^ (18 : ℤ) := by
                push_cast; rw [hS18]
            _ ≤ (m : ℝ) * (10 : ℝ) ^ (e + 18).toNat / (10 : ℝ) ^ (18 : ℤ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpowR hm_nn) (by positivity)
            _ = (m : ℝ) * ((10 : ℝ) ^ ((e + 18).toNat : ℤ) / (10 : ℝ) ^ (18 : ℤ)) := by
                rw [zpow_natCast]; ring
            _ = (m : ℝ) * (10 : ℝ) ^ e := by
                rw [← zpow_sub₀ (by norm_num : (10 : ℝ) ≠ 0), heq]
        · simp only [bleInt_eq, decide_eq_false hsh, Bool.false_eq_true, ↓reduceIte]
          have hlt64 : (-(e + 18)).toNat < 2 ^ 64 := by
            have : (22 : ℤ) * 2 ^ 16 < 2 ^ 63 := by norm_num
            lia
          have hd_pos : (0 : ℤ) < swPow10Int (-(e + 18)).toNat := swPow10Int_pos hlt64
          have hd_real : (swPow10Int (-(e + 18)).toNat : ℝ) = (10 : ℝ) ^ (-(e + 18)).toNat :=
            swPow10Int_real hlt64
          have hed : ((m / swPow10Int (-(e + 18)).toNat : ℤ) : ℝ) ≤
              (m : ℝ) / (swPow10Int (-(e + 18)).toNat : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast hd_pos)]
            have hdiv := Int.mul_ediv_add_emod m (swPow10Int (-(e + 18)).toNat)
            have hmod : 0 ≤ m % swPow10Int (-(e + 18)).toNat := Int.emod_nonneg _ hd_pos.ne'
            have hle : (m / swPow10Int (-(e + 18)).toNat) * swPow10Int (-(e + 18)).toNat ≤ m := by
              rw [Int.mul_comm] at hdiv; lia
            exact_mod_cast hle
          have heq : -(((-(e + 18)).toNat : ℤ) + 18) = e := by lia
          calc ((m / swPow10Int (-(e + 18)).toNat : ℤ) : ℝ) / (SW18 : ℝ)
              ≤ ((m : ℝ) / (10 : ℝ) ^ (-(e + 18)).toNat) / (10 : ℝ) ^ (18 : ℤ) := by
                rw [← hd_real, ← hS18]; exact div_le_div_of_nonneg_right hed SW18_real_pos.le
            _ = (m : ℝ) / ((10 : ℝ) ^ (((-(e + 18)).toNat : ℤ) + 18)) := by
                rw [zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0), zpow_natCast, div_div]
            _ = (m : ℝ) * (10 : ℝ) ^ e := by
                rw [div_eq_mul_inv, ← zpow_neg, heq]
      exact hdiv_le.trans h1.2
    have hq_le : ((v / SW18).toNat : ℝ) ≤ (v : ℝ) / (SW18 : ℝ) := by
      have hnn : 0 ≤ v / SW18 := Int.ediv_nonneg hv_pos.le SW18_pos.le
      rw [show ((v / SW18).toNat : ℝ) = ((v / SW18 : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg hnn]
      rw [le_div_iff₀ SW18_real_pos]
      have hdiv := Int.mul_ediv_add_emod v SW18
      have hmod : 0 ≤ v % SW18 := Int.emod_nonneg v SW18_pos.ne'
      have hle : (v / SW18) * SW18 ≤ v := by rw [Int.mul_comm] at hdiv; lia
      exact_mod_cast hle
    exact Nat.le_floor (hq_le.trans hv_le)

private lemma checkNoPrimeInRange_go_sound (hi : ℕ) (allow : List ℕ) :
    ∀ (f n : ℕ), checkNoPrimeInRange.go hi allow f n = true →
      ∀ q, n ≤ q → q < n + f → q < hi → q.Prime → q ∈ allow
  | 0, _, _, _, h1, h2, _, _ => by lia
  | f + 1, n, h, q, h1, h2, h3, hpr => by
    unfold checkNoPrimeInRange.go at h
    have hn_lt : ¬ hi ≤ n := by lia
    simp only [hn_lt, ↓reduceIte] at h
    by_cases hqn : q = n
    · subst hqn
      have hsp := isSmallPrime_of_prime hpr
      simp only [hsp, Bool.true_and] at h
      cases hcon : allow.contains q with
      | true => exact List.mem_of_elem_eq_true hcon
      | false => simp only [hcon, Bool.not_false, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
    · cases hbad : (isSmallPrime n && !allow.contains n) with
      | true => simp only [hbad, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
      | false =>
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
        exact checkNoPrimeInRange_go_sound hi allow f (n + 1) h q (by lia) (by lia) h3 hpr

theorem checkMissConsec_sound {zBin stepInv : ℕ} {mp : List ℕ}
    (hsi : 0 < stepInv) (hz16 : 16 * zBin ≤ stepInv * 2 ^ 16)
    (hchk : checkMissConsec zBin stepInv mp = true) :
    mp ≠ [] →
    ∀ q : ℕ, q.Prime → 3 ≤ q → Real.exp ((zBin : ℝ) / (stepInv : ℝ)) < (q : ℝ) →
      q < mp.getLast! → q ∈ mp.dropLast := by
  intro hne q hpr _ hq_gt hq_lt
  unfold checkMissConsec at hchk
  cases hrev : mp.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hne
  | cons last revInit =>
    simp only [hrev] at hchk
    have hmp_eq : mp = revInit.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa using this
    have hlast : mp.getLast! = last := by
      rw [hmp_eq, List.getLast!_eq_getLast?_getD, List.getLast?_append_of_ne_nil _ (by simp)]
      simp
    have hdrop : mp.dropLast = revInit.reverse := by
      rw [hmp_eq, List.dropLast_append_of_ne_nil (by simp)]
      simp
    rw [hlast] at hq_lt
    rw [hdrop]
    have hlo_le : expFloorNatLo zBin stepInv + 1 ≤ q := by
      have hf1 := expFloorNatLo_le_floor hsi hz16
      have hf2 : Nat.floor (Real.exp ((zBin : ℝ) / (stepInv : ℝ))) < q :=
        (Nat.floor_lt (Real.exp_pos _).le).mpr hq_gt
      lia
    unfold checkNoPrimeInRange at hchk
    have hlt_lo : ¬ last ≤ expFloorNatLo zBin stepInv + 1 := by lia
    simp only [hlt_lo, ↓reduceIte] at hchk
    exact checkNoPrimeInRange_go_sound last revInit.reverse (last - (expFloorNatLo zBin stepInv + 1))
      (expFloorNatLo zBin stepInv + 1) hchk q hlo_le (by lia) hq_lt hpr

/-! ### Exact `headBlockFor` Specification via `swBinOf` + `SwBinFullValid` -/

private def headBinsSmallList (si h : ℕ) : List (ℕ × ℕ) :=
  ((List.range h).map fun idx => (swBinOf si (idx + 1)).small.map (fun p => (p, idx + 1))).flatten

private def headBinsExactCheck (si h : ℕ) : Bool :=
  (List.range h).all fun idx =>
    let b := swBinOf si (idx + 1)
    (b.exactCount == b.small.length) && (b.exactCount > 0 || b.restCountSci.mant == 0)

private theorem headBlock_16_47_match :
    headBinsSmallList 16 62 == headBlockFor 16 47 && headBinsExactCheck 16 62 = true := by decide
private theorem headBlock_8_47_match :
    headBinsSmallList 8 31 == headBlockFor 8 47 && headBinsExactCheck 8 31 = true := by decide
private theorem headBlock_8_19_match :
    headBinsSmallList 8 24 == headBlockFor 8 19 && headBinsExactCheck 8 24 = true := by decide

private lemma swBinPrimes_eq_small_of_exact {si j : ℕ} {b : SwBin18}
    (hv : SwBinFullValid si j b)
    (heq : b.exactCount = b.small.length)
    (hor : 0 < b.exactCount ∨ b.restCountSci.mant = 0) :
    swBinPrimes si j = b.small.toFinset := by
  have hsub : b.small.toFinset ⊆ swBinPrimes si j := fun p hp =>
    hv.binValid.small_sub p (List.mem_toFinset.mp hp)
  rcases hor with hpos | hm0
  · have hcard := hv.exactCount_eq hpos
    have hlen : b.small.toFinset.card = b.small.length := List.toFinset_card_of_nodup hv.binValid.small_nodup
    exact (Finset.eq_of_subset_of_card_le hsub (by lia)).symm
  · have hrc := hv.restCount_ge
    have hval0 : b.restCountSci.val = 0 := by simp [SwSci18.val, hm0]
    rw [hval0] at hrc
    have hcard0 : (swBinPrimes si j \ b.small.toFinset).card = 0 := by
      have : ((swBinPrimes si j \ b.small.toFinset).card : ℝ) ≤ 0 := hrc
      have h0 : (swBinPrimes si j \ b.small.toFinset).card ≤ 0 := by exact_mod_cast this
      lia
    have hsd : swBinPrimes si j \ b.small.toFinset = ∅ := Finset.card_eq_zero.mp hcard0
    exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hsd) hsub

private def checkSortedCostsBool : List (ℕ × ℕ) → Bool
  | [] => true
  | (_, cost) :: rest => rest.all (fun q => Nat.ble q.2 cost) && checkSortedCostsBool rest

private theorem sortedCosts_of_bool : ∀ l : List (ℕ × ℕ), checkSortedCostsBool l = true → SortedCosts l
  | [], _ => .nil
  | (p, cost) :: rest, h => by
    simp only [checkSortedCostsBool, Bool.and_eq_true] at h
    exact .cons (fun q hq => Nat.ble_eq.mp (List.all_eq_true.mp h.1 q hq)) (sortedCosts_of_bool rest h.2)

private theorem headBlock_16_47_sorted_b : checkSortedCostsBool (headBlockFor 16 47).reverse = true := by decide
private theorem headBlock_8_47_sorted_b : checkSortedCostsBool (headBlockFor 8 47).reverse = true := by decide
private theorem headBlock_8_19_sorted_b : checkSortedCostsBool (headBlockFor 8 19).reverse = true := by decide

/-- Exact correspondence between `headBlockFor si fp` and `swBinPrimes si 1 .. headBinsFor si fp`. -/
theorem headBlockFor_spec {si fp : ℕ}
    (hBins : ∀ j ∈ Finset.Icc 1 (headBinsFor si fp), SwBinFullValid si j (swBinOf si j)) :
    let blk := headBlockFor si fp
    let h := headBinsFor si fp
    (blk.map Prod.fst).Nodup ∧
    SortedCosts blk.reverse ∧
    (∀ x ∈ blk, x.1.Prime ∧ 3 ≤ x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ h ∧ x.1 ∈ swBinPrimes si x.2) ∧
    (blk.map Prod.fst).toFinset = (Finset.Icc 1 h).biUnion (swBinPrimes si) := by
  have haux : ∀ (si' h' : ℕ) (blk' : List (ℕ × ℕ)),
      headBinsSmallList si' h' == blk' && headBinsExactCheck si' h' = true →
      (∀ j ∈ Finset.Icc 1 h', SwBinFullValid si' j (swBinOf si' j)) →
      (∀ x ∈ blk', x.1.Prime ∧ 3 ≤ x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ h' ∧ x.1 ∈ swBinPrimes si' x.2) ∧
      (blk'.map Prod.fst).toFinset = (Finset.Icc 1 h').biUnion (swBinPrimes si') := by
    intro si' h' blk' hm hB
    rw [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨hlist_eq, hexact⟩ := hm
    have hbin_eq : ∀ j ∈ Finset.Icc 1 h', swBinPrimes si' j = (swBinOf si' j).small.toFinset := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      have hex := List.all_eq_true.mp hexact (j - 1) (List.mem_range.mpr (by lia))
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hex
      have hj_eq : j - 1 + 1 = j := by lia
      rw [hj_eq] at hex
      exact swBinPrimes_eq_small_of_exact (hB j hj) hex.1 hex.2
    have hmem : ∀ x ∈ blk', x.1.Prime ∧ 3 ≤ x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ h' ∧ x.1 ∈ swBinPrimes si' x.2 := by
      intro x hx
      rw [← hlist_eq] at hx
      obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hxl
      have hidx_lt := List.mem_range.mp hidx
      have hp_bin : p ∈ swBinPrimes si' (idx + 1) :=
        (hB (idx + 1) (Finset.mem_Icc.mpr ⟨by lia, by lia⟩)).binValid.small_sub p hp
      have hpf := Finset.mem_filter.mp hp_bin
      exact ⟨hpf.2.1, hpf.2.2.1, by lia, by lia, hp_bin⟩
    have hfin_eq : (blk'.map Prod.fst).toFinset = (Finset.Icc 1 h').biUnion (swBinPrimes si') := by
      ext p
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hm' := hmem x hx
        exact ⟨x.2, ⟨hm'.2.2.1, hm'.2.2.2.1⟩, hm'.2.2.2.2⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, hp⟩
        rw [hbin_eq j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩), List.mem_toFinset] at hp
        refine ⟨(p, j), ?_, rfl⟩
        rw [← hlist_eq]
        exact List.mem_flatten.mpr ⟨(swBinOf si' j).small.map (fun q => (q, j)),
          List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by lia), by
            have hj_eq : j - 1 + 1 = j := by lia
            simp only [hj_eq]⟩,
          List.mem_map.mpr ⟨p, hp, rfl⟩⟩
    exact ⟨hmem, hfin_eq⟩
  by_cases h1 : si = 16 ∧ fp = 47
  · rcases h1 with ⟨rfl, rfl⟩
    have hspec := haux 16 62 (headBlockFor 16 47) headBlock_16_47_match hBins
    have hnd : ((headBlockFor 16 47).map Prod.fst).Nodup := by simp [headBlockFor]
    exact ⟨hnd, sortedCosts_of_bool _ headBlock_16_47_sorted_b, hspec.1, hspec.2⟩
  · by_cases h2 : si = 8 ∧ fp = 47
    · rcases h2 with ⟨rfl, rfl⟩
      have hspec := haux 8 31 (headBlockFor 8 47) headBlock_8_47_match hBins
      have hnd : ((headBlockFor 8 47).map Prod.fst).Nodup := by simp [headBlockFor]
      exact ⟨hnd, sortedCosts_of_bool _ headBlock_8_47_sorted_b, hspec.1, hspec.2⟩
    · by_cases h3 : si = 8 ∧ fp = 19
      · rcases h3 with ⟨rfl, rfl⟩
        have hspec := haux 8 24 (headBlockFor 8 19) headBlock_8_19_match hBins
        have hnd : ((headBlockFor 8 19).map Prod.fst).Nodup := by simp [headBlockFor]
        exact ⟨hnd, sortedCosts_of_bool _ headBlock_8_19_sorted_b, hspec.1, hspec.2⟩
      · have h1b : (si == 16 && fp == 47) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; tauto
        have h2b : (si == 8 && fp == 47) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; tauto
        have h3b : (si == 8 && fp == 19) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; tauto
        have hblk : headBlockFor si fp = [] := by unfold headBlockFor; simp [h1b, h2b, h3b]
        have hh : headBinsFor si fp = 0 := by unfold headBinsFor; simp [h1b, h2b, h3b]
        simp only [hblk, hh, List.map_nil, List.reverse_nil, List.nodup_nil,
          List.not_mem_nil, false_implies, implies_true, List.toFinset_nil, true_and]
        exact ⟨.nil, by simp⟩

/-! ## Section 3: Rosser Weight Permutation, Filtering & Cost-Sum Lemmas -/

/-- Swapping equal-cost adjacent elements anywhere inside a list preserves `rosserSubsetWeight`. -/
theorem rosserSubsetWeight_perm_block (side : Bool) (cap cost : ℕ) :
    ∀ {B₁ B₂ : List (ℕ × ℕ)}, B₁.Perm B₂ → (B₁.map Prod.fst).Nodup →
      (∀ x ∈ B₁, x.2 = cost) →
      ∀ (rest : List (ℕ × ℕ)) (D : Finset ℕ),
        rosserSubsetWeight side cap (B₁ ++ rest) D = rosserSubsetWeight side cap (B₂ ++ rest) D := by
  intro B₁ B₂ hperm
  induction hperm generalizing side cap with
  | nil => intro _ _ _ _; rfl
  | @cons x l₁ l₂ hp ih =>
    intro hnd hcost rest D
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hc_rest : ∀ y ∈ l₁, y.2 = cost := fun y hy => hcost y (List.mem_cons_of_mem x hy)
    rcases x with ⟨p, c⟩
    cases side with
    | false =>
      simp only [List.cons_append, rosserSubsetWeight]
      split_ifs
      · rw [ih true (cap - c) hnd.2 hc_rest rest (D.erase p)]
      · rfl
      · rw [ih false cap hnd.2 hc_rest rest D]
    | true =>
      simp only [List.cons_append, rosserSubsetWeight]
      split_ifs
      · rw [ih false (cap - c) hnd.2 hc_rest rest (D.erase p)]
      · rfl
      · rw [ih true cap hnd.2 hc_rest rest D]
  | @swap x y l =>
    intro hnd hcost rest D
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases x with ⟨p₁, c₁⟩
    rcases y with ⟨p₂, c₂⟩
    have hc1 : c₁ = cost := hcost (p₁, c₁) (by simp)
    have hc2 : c₂ = cost := hcost (p₂, c₂) (by simp)
    subst hc1 hc2
    simp only [List.cons_append]
    exact (rosserSubsetWeight_swap_same_cost side cap (Ne.symm hnd.1.1) (l ++ rest) D).symm
  | @trans l₁ l₂ l₃ hp12 hp23 ih12 ih23 =>
    intro hnd hcost rest D
    have hnd2 : (l₂.map Prod.fst).Nodup := (hp12.map Prod.fst).nodup_iff.mp hnd
    have hc2 : ∀ x ∈ l₂, x.2 = cost := fun x hx => hcost x (hp12.symm.subset hx)
    exact (ih12 side cap hnd hcost rest D).trans (ih23 side cap hnd2 hc2 rest D)

/-- Replacing each bin's prime list in `momTailR` by any same-finset `Nodup` list preserves
    `rosserSubsetWeight` identically! -/
theorem rosserSubsetWeight_momTailR_congr (P₁ P₂ : ℕ → List ℕ) (h : ℕ) :
    ∀ (n : ℕ) (side : Bool) (cap : ℕ) (H : List (ℕ × ℕ)) (D : Finset ℕ),
      (∀ j, h < j → j ≤ h + n → (P₁ j).Nodup ∧ (P₂ j).Nodup ∧ (P₁ j).toFinset = (P₂ j).toFinset) →
      rosserSubsetWeight side cap (momTailR P₁ h n ++ H) D =
        rosserSubsetWeight side cap (momTailR P₂ h n ++ H) D
  | 0, _, _, _, _, _ => rfl
  | n + 1, side, cap, H, D, hP => by
    simp only [momTailR, List.append_assoc]
    have hj := hP (h + n + 1) (by lia) (by lia)
    have hperm_j : (P₁ (h + n + 1)).Perm (P₂ (h + n + 1)) :=
      (List.perm_ext_iff_of_nodup hj.1 hj.2.1).mpr fun x => by
        rw [← List.mem_toFinset, ← List.mem_toFinset, hj.2.2]
    have hperm_map : ((P₁ (h + n + 1)).map (fun ℓ => (ℓ, h + n + 1))).Perm
        ((P₂ (h + n + 1)).map (fun ℓ => (ℓ, h + n + 1))) := hperm_j.map _
    have hnd_map : (((P₁ (h + n + 1)).map (fun ℓ => (ℓ, h + n + 1))).map Prod.fst).Nodup := by
      rw [List.map_map]; change (List.map id (P₁ (h + n + 1))).Nodup; rw [List.map_id]; exact hj.1
    have hstep1 := rosserSubsetWeight_perm_block side cap (h + n + 1) hperm_map hnd_map
      (fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl)
      (momTailR P₁ h n ++ H) D
    rw [hstep1]
    -- Now induct down `B₂ := (P₂ (h + n + 1)).map (·, h + n + 1)`
    have ih_tail : ∀ s k E,
        rosserSubsetWeight s k (momTailR P₁ h n ++ H) E =
        rosserSubsetWeight s k (momTailR P₂ h n ++ H) E := fun s k E =>
      rosserSubsetWeight_momTailR_congr P₁ P₂ h n s k H E
        fun j hj1 hj2 => hP j hj1 (by lia)
    have hlift : ∀ (B : List (ℕ × ℕ)) (s : Bool) (k : ℕ) (E : Finset ℕ),
        rosserSubsetWeight s k (B ++ (momTailR P₁ h n ++ H)) E =
        rosserSubsetWeight s k (B ++ (momTailR P₂ h n ++ H)) E := by
      intro B
      induction B with
      | nil => exact ih_tail
      | cons hd tl ihB =>
        intro s k E
        rcases hd with ⟨p, c⟩
        cases s <;> simp only [List.cons_append, rosserSubsetWeight] <;> split_ifs
        · rw [ihB true (k - c) (E.erase p)]
        · rfl
        · rw [ihB false k E]
        · rw [ihB false (k - c) (E.erase p)]
        · rfl
        · rw [ihB true k E]
    exact hlift _ side cap D

/-- Filtering out primes not belonging to `D` leaves `rosserSubsetWeight` invariant. -/
theorem rosserSubsetWeight_filter_pred (side : Bool) (cap : ℕ) (primes : List (ℕ × ℕ))
    (pred : ℕ × ℕ → Bool) {D : Finset ℕ} (hD : ∀ x ∈ primes, x.1 ∈ D → pred x = true) :
    rosserSubsetWeight side cap (primes.filter pred) D = rosserSubsetWeight side cap primes D := by
  induction primes generalizing side cap D with
  | nil => simp [rosserSubsetWeight]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    have hD_rest : ∀ x ∈ rest, x.1 ∈ D → pred x = true :=
      fun x hx => hD x (List.mem_cons_of_mem _ hx)
    by_cases hp_pred : pred (p, cost) = true
    · simp only [List.filter_cons, hp_pred, ↓reduceIte]
      cases side with
      | false =>
        simp only [rosserSubsetWeight]
        split_ifs with hp hc
        · rw [ih true (cap - cost) fun x hx hxe => hD_rest x hx (Finset.mem_of_mem_erase hxe)]
        · rfl
        · exact ih false cap hD_rest
      | true =>
        simp only [rosserSubsetWeight]
        split_ifs with hp hc
        · rw [ih false (cap - cost) fun x hx hxe => hD_rest x hx (Finset.mem_of_mem_erase hxe)]
        · rfl
        · exact ih true cap hD_rest
    · have hp_not : p ∉ D := fun hpD => hp_pred (hD (p, cost) (by simp) hpD)
      have hp_fl : pred (p, cost) = false := Bool.eq_false_iff.mpr hp_pred
      simp only [List.filter_cons, hp_fl, Bool.false_eq_true, ↓reduceIte]
      cases side <;> simp only [rosserSubsetWeight, hp_not, ↓reduceIte] <;> exact ih _ _ hD_rest

/-- Whenever `rosserSubsetWeight side cap primes D ≠ 0`, the total cost of `D` is `≤ cap`. -/
theorem rosserSubsetWeight_cost_le : ∀ (primes : List (ℕ × ℕ)) (side : Bool) (cap : ℕ) (D : Finset ℕ),
    (primes.map Prod.fst).Nodup → D ⊆ (primes.map Prod.fst).toFinset →
    rosserSubsetWeight side cap primes D ≠ 0 →
    ∑ ℓ ∈ D, (primes.lookup ℓ).getD 0 ≤ cap
  | [], _, _, D, _, hD, _ => by
    have hD0 : D = ∅ := Finset.subset_empty.mp (by simpa using hD)
    subst hD0; simp
  | (p, cost) :: rest, side, cap, D, hnd, hD, hne => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hp_not_rest : p ∉ (rest.map Prod.fst).toFinset := by simpa using hnd.1
    have hlk_ne : ∀ ℓ ∈ D, ℓ ≠ p → (((p, cost) :: rest).lookup ℓ).getD 0 = (rest.lookup ℓ).getD 0 := by
      intro ℓ _ hne_p
      simp [List.lookup, beq_false_of_ne hne_p]
    by_cases hpD : p ∈ D
    · have hsub_er : D.erase p ⊆ (rest.map Prod.fst).toFinset := by
        intro x hx
        obtain ⟨hxp, hxD⟩ := Finset.mem_erase.mp hx
        have := hD hxD
        simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at this
        exact this.resolve_left hxp
      have hsum_split : ∑ ℓ ∈ D, (((p, cost) :: rest).lookup ℓ).getD 0 =
          cost + ∑ ℓ ∈ D.erase p, (rest.lookup ℓ).getD 0 := by
        rw [← Finset.add_sum_erase _ _ hpD]
        have hlk_p : (((p, cost) :: rest).lookup p).getD 0 = cost := by simp [List.lookup]
        rw [hlk_p]
        congr 1
        refine Finset.sum_congr rfl fun ℓ hℓ =>
          hlk_ne ℓ (Finset.mem_of_mem_erase hℓ) (Finset.ne_of_mem_erase hℓ)
      rw [hsum_split]
      cases side with
      | false =>
        simp only [rosserSubsetWeight, hpD, ↓reduceIte] at hne
        split_ifs at hne with hc
        · have hne' : rosserSubsetWeight true (cap - cost) rest (D.erase p) ≠ 0 := by
            intro h0; rw [h0, neg_zero] at hne; exact hne rfl
          have hrec := rosserSubsetWeight_cost_le rest true (cap - cost) (D.erase p) hnd.2 hsub_er hne'
          lia
        · exact absurd rfl hne
      | true =>
        simp only [rosserSubsetWeight, hpD, ↓reduceIte] at hne
        split_ifs at hne with hc
        · have hne' : rosserSubsetWeight false (cap - cost) rest (D.erase p) ≠ 0 := by
            intro h0; rw [h0, neg_zero] at hne; exact hne rfl
          have hrec := rosserSubsetWeight_cost_le rest false (cap - cost) (D.erase p) hnd.2 hsub_er hne'
          lia
        · exact absurd rfl hne
    · have hsub_rest : D ⊆ (rest.map Prod.fst).toFinset := by
        intro x hx
        have := hD hx
        simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at this
        exact this.resolve_left (fun h => hpD (h ▸ hx))
      have hsum_eq : ∑ ℓ ∈ D, (((p, cost) :: rest).lookup ℓ).getD 0 =
          ∑ ℓ ∈ D, (rest.lookup ℓ).getD 0 :=
        Finset.sum_congr rfl fun ℓ hℓ => hlk_ne ℓ hℓ (fun h => hpD (h ▸ hℓ))
      rw [hsum_eq]
      cases side <;> simp only [rosserSubsetWeight, hpD, ↓reduceIte] at hne <;>
        exact rosserSubsetWeight_cost_le rest _ cap D hnd.2 hsub_rest hne

/-- `momMassR` is invariant under in-bin permutations of `P`. -/
theorem momMassR_perm_tail (prim : Bool) (σ : ℝ) (P₁ P₂ : ℕ → List ℕ) (h n : ℕ)
    (H : List (ℕ × ℕ)) (s : Bool) (k : ℕ)
    (hP : ∀ j, h < j → j ≤ h + n → (P₁ j).Nodup ∧ (P₂ j).Nodup ∧ (P₁ j).toFinset = (P₂ j).toFinset) :
    momMassR prim σ (momTailR P₁ h n) H s k = momMassR prim σ (momTailR P₂ h n) H s k := by
  have hfin : ((momTailR P₁ h n).map Prod.fst).toFinset = ((momTailR P₂ h n).map Prod.fst).toFinset := by
    induction n with
    | zero => simp [momTailR]
    | succ m ih =>
      simp only [momTailR, List.map_append, List.toFinset_append, List.map_map]
      have hm := hP (h + m + 1) (by lia) (by lia)
      have h1 : (List.map (Prod.fst ∘ fun ℓ => (ℓ, h + m + 1)) (P₁ (h + m + 1))).toFinset = (P₁ (h + m + 1)).toFinset := by
        have : (Prod.fst ∘ fun ℓ : ℕ => (ℓ, h + m + 1)) = id := rfl
        rw [this, List.map_id]
      have h2 : (List.map (Prod.fst ∘ fun ℓ => (ℓ, h + m + 1)) (P₂ (h + m + 1))).toFinset = (P₂ (h + m + 1)).toFinset := by
        have : (Prod.fst ∘ fun ℓ : ℕ => (ℓ, h + m + 1)) = id := rfl
        rw [this, List.map_id]
      rw [h1, h2, hm.2.2, ih fun j hj1 hj2 => hP j hj1 (by lia)]
  unfold momMassR
  rw [hfin]
  refine Finset.sum_congr rfl fun D_t _ => Finset.sum_congr rfl fun U_h _ => ?_
  congr 2
  unfold upperConductorCoeff
  refine Finset.sum_congr rfl fun D_h _ => ?_
  dsimp only
  rw [rosserSubsetWeight_momTailR_congr P₁ P₂ h n s k H (D_t ∪ D_h) hP]

/-- `momDegR` is invariant under in-bin permutations of `P` (when bins are pairwise disjoint). -/
theorem momDegR_perm_tail (prim : Bool) (σ : ℝ) (P₁ P₂ : ℕ → List ℕ) (h n : ℕ)
    (H : List (ℕ × ℕ)) (s : Bool) (k : ℕ)
    (hP : ∀ j, h < j → j ≤ h + n → (P₁ j).Nodup ∧ (P₂ j).Nodup ∧ (P₁ j).toFinset = (P₂ j).toFinset) :
    momDegR prim σ (momTailR P₁ h n) H s k = momDegR prim σ (momTailR P₂ h n) H s k := by
  have hfin : ∀ m ≤ n, ((momTailR P₁ h m).map Prod.fst).toFinset = ((momTailR P₂ h m).map Prod.fst).toFinset := by
    intro m hm
    induction m with
    | zero => simp [momTailR]
    | succ m ih =>
      simp only [momTailR, List.map_append, List.toFinset_append, List.map_map]
      have hjm := hP (h + m + 1) (by lia) (by lia)
      have h1 : (List.map (Prod.fst ∘ fun ℓ => (ℓ, h + m + 1)) (P₁ (h + m + 1))).toFinset = (P₁ (h + m + 1)).toFinset := by
        have : (Prod.fst ∘ fun ℓ : ℕ => (ℓ, h + m + 1)) = id := rfl
        rw [this, List.map_id]
      have h2 : (List.map (Prod.fst ∘ fun ℓ => (ℓ, h + m + 1)) (P₂ (h + m + 1))).toFinset = (P₂ (h + m + 1)).toFinset := by
        have : (Prod.fst ∘ fun ℓ : ℕ => (ℓ, h + m + 1)) = id := rfl
        rw [this, List.map_id]
      rw [h1, h2, hjm.2.2, ih (by lia)]
  have hlk_eq : ∀ m ≤ n, ∀ ℓ : ℕ, (momTailR P₁ h m).lookup ℓ = (momTailR P₂ h m).lookup ℓ := by
    intro m hm ℓ
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [momTailR]
      have hjm := hP (h + m + 1) (by lia) (by lia)
      have hlk_blk : ∀ (L : List ℕ) (c : ℕ) (rest : List (ℕ × ℕ)),
          ((L.map (fun x => (x, c))) ++ rest).lookup ℓ =
          if ℓ ∈ L then some c else rest.lookup ℓ := by
        intro L c rest
        induction L with
        | nil => simp
        | cons a tl ihL =>
          simp only [List.map_cons, List.cons_append, List.lookup, List.mem_cons]
          by_cases ha : ℓ = a
          · subst ha; simp
          · simp [beq_false_of_ne ha, ha, ihL]
      rw [hlk_blk, hlk_blk]
      have hmem : ℓ ∈ P₁ (h + m + 1) ↔ ℓ ∈ P₂ (h + m + 1) := by
        rw [← List.mem_toFinset, ← List.mem_toFinset, hjm.2.2]
      simp only [hmem]
      split_ifs
      · rfl
      · exact ih (by lia)
  unfold momDegR
  rw [hfin n le_rfl]
  refine Finset.sum_congr rfl fun D_t _ => Finset.sum_congr rfl fun U_h _ => ?_
  have hdeg : ∑ ℓ ∈ D_t, ((((momTailR P₁ h n).lookup ℓ).getD 0 : ℕ) : ℝ) =
      ∑ ℓ ∈ D_t, ((((momTailR P₂ h n).lookup ℓ).getD 0 : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun ℓ _ => by rw [hlk_eq n le_rfl ℓ]
  rw [hdeg]
  congr 3
  unfold upperConductorCoeff
  refine Finset.sum_congr rfl fun D_h _ => ?_
  dsimp only
  rw [rosserSubsetWeight_momTailR_congr P₁ P₂ h n s k H (D_t ∪ D_h) hP]

/-! ## Section 4: Unconditional `|N - m|` Regrouping & `swRosserEval` -/

/-- Unconditional `ZMod d` Dirichlet character expansion for `d ∣ |N - m|`, valid for ALL `m : ℕ`
    (both `m ≤ N` and `m > N`, and both `Nat.Coprime m d` and `¬ Nat.Coprime m d`). -/
theorem indicator_natAbs_sub_eq_char_sum_sw {d N m : ℕ} [NeZero d] (hcopN : Nat.Coprime N d) :
    (if d ∣ Int.natAbs ((N : ℤ) - (m : ℤ)) then (1 : ℂ) else 0) =
      (1 / (Nat.totient d : ℂ)) *
        ((if Nat.Coprime m d then (1 : ℂ) else 0) +
         ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
           χ (N : ZMod d)⁻¹ * χ (m : ZMod d)) := by
  have hphi_pos : 0 < Nat.totient d := Nat.totient_pos.mpr (NeZero.pos d)
  have hphi_ne : (Nat.totient d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hphi_pos.ne'
  have hN_unit : IsUnit (N : ZMod d) := (ZMod.isUnit_iff_coprime N d).mpr hcopN
  by_cases hcopM : Nat.Coprime m d
  · have hm_unit : IsUnit (m : ZMod d) := (ZMod.isUnit_iff_coprime m d).mpr hcopM
    have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hN_unit (m : ZMod d)
    have hsplit :
        (∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ * χ (m : ZMod d)) =
        1 + ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
              χ (N : ZMod d)⁻¹ * χ (m : ZMod d) := by
      have h1 : (1 : DirichletCharacter ℂ d) (N : ZMod d)⁻¹ * (1 : DirichletCharacter ℂ d) (m : ZMod d) = 1 := by
        obtain ⟨u, hu⟩ := hN_unit
        rw [← hu, ZMod.inv_coe_unit, MulChar.one_apply (Units.isUnit u⁻¹), MulChar.one_apply hm_unit, one_mul]
      have herase : Finset.univ.erase (1 : DirichletCharacter ℂ d) =
          Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1) := by
        ext χ; simp
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ d)), h1, herase]
    have hiff : d ∣ Int.natAbs ((N : ℤ) - (m : ℤ)) ↔ (N : ZMod d) = (m : ZMod d) := by
      rw [← Int.natCast_dvd]
      have hz := ZMod.intCast_eq_intCast_iff_dvd_sub (m : ℤ) (N : ℤ) d
      simpa [eq_comm] using hz.symm
    have hsum_eq : (1 : ℂ) + ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        χ (N : ZMod d)⁻¹ * χ (m : ZMod d) =
        if (N : ZMod d) = (m : ZMod d) then (Nat.totient d : ℂ) else 0 := by
      rw [← hsplit, horth]
    have h1_eq : (if Nat.Coprime m d then (1 : ℂ) else 0) = 1 := by simp [hcopM]
    rw [h1_eq, hsum_eq]
    by_cases h2 : (N : ZMod d) = (m : ZMod d)
    · have h1 : d ∣ Int.natAbs ((N : ℤ) - (m : ℤ)) := hiff.mpr h2
      simp only [h1, h2, ↓reduceIte]; field_simp [hphi_ne]
    · have h1 : ¬ d ∣ Int.natAbs ((N : ℤ) - (m : ℤ)) := fun h => h2 (hiff.mp h)
      simp only [h1, h2, ↓reduceIte, mul_zero]
  · have hndvd : ¬ d ∣ Int.natAbs ((N : ℤ) - (m : ℤ)) := by
      intro hd
      have hzd : (d : ℤ) ∣ (N : ℤ) - (m : ℤ) := Int.natCast_dvd.mpr hd
      set g := Nat.gcd m d
      have hg_m : (g : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m d)
      have hg_d : (g : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m d)
      have hg_N : g ∣ N := Int.natCast_dvd_natCast.mp (by have := dvd_add (dvd_trans hg_d hzd) hg_m; simpa using this)
      have hg1 : g = 1 := Nat.eq_one_of_dvd_one (hcopN.gcd_eq_one ▸ Nat.dvd_gcd hg_N (Nat.gcd_dvd_right m d))
      exact hcopM hg1
    have hm_nu : ¬ IsUnit (m : ZMod d) := fun h => hcopM ((ZMod.isUnit_iff_coprime m d).mp h)
    have hsum0 : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        χ (N : ZMod d)⁻¹ * χ (m : ZMod d) = 0 :=
      Finset.sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit χ hm_nu, mul_zero]
    simp [hndvd, hcopM, hsum0]

/-- Exact `|N - m|` version of `mixed_tail_head_regrouping`, valid for ALL `q, r, s` (including
    `q * r * s > N` in `.linear`!). -/
theorem mixed_tail_head_regrouping_natAbs
    (E_t E_h : Finset ℕ)
    (hEt_pr : ∀ ℓ ∈ E_t, ℓ.Prime) (hEh_pr : ∀ ℓ ∈ E_h, ℓ.Prime)
    (hdisj : Disjoint E_t E_h)
    (w : Finset ℕ → ℝ) {N q r s : ℕ}
    (hq_pr : q.Prime)
    (hcopN_t : ∀ ℓ ∈ E_t, ¬ ℓ ∣ N) (hcopN_h : ∀ ℓ ∈ E_h, ¬ ℓ ∣ N)
    (hcop_qh : ∀ ℓ ∈ E_h, ¬ ℓ ∣ q)
    (hcop_rt : ∀ ℓ ∈ E_t, ¬ ℓ ∣ r) (hcop_rh : ∀ ℓ ∈ E_h, ¬ ℓ ∣ r)
    (hcop_st : ∀ ℓ ∈ E_t, ¬ ℓ ∣ s) (hcop_sh : ∀ ℓ ∈ E_h, ¬ ℓ ∣ s) :
    let m := q * r * s
    ((∑ D ∈ (E_t ∪ E_h).powerset, w D * (if (∏ ℓ ∈ D, ℓ) ∣ Int.natAbs ((N : ℤ) - (m : ℤ)) then (1 : ℝ) else 0) : ℝ) : ℂ) =
      ((∑ D ∈ ((E_t ∪ E_h).erase q).powerset, w D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) : ℝ) : ℂ) +
      ∑ D_t ∈ E_t.powerset, ∑ U_h ∈ E_h.powerset,
        ((upperConductorCoeff (fun D_h => w (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h U_h /
            (Nat.totient (∏ ℓ ∈ D_t, ℓ) : ℝ) : ℝ) : ℂ) *
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive),
            ∑ χ_t ∈ (if U_h = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ D_t, ℓ))).erase 1
              else Finset.univ),
              coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ)))⁻¹ *
                coprimeDirichletCharMul ψ_h χ_t (m : ZMod ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ))) := by
  intro m
  -- Reduce to `mixed_tail_head_regrouping` by picking `N' = N + k * (∏ (E_t ∪ E_h))` with `m ≤ N'`!
  set M_all := ∏ ℓ ∈ E_t ∪ E_h, ℓ
  have hMall_pos : 0 < M_all := Finset.prod_pos fun ℓ hℓ => by
    rcases Finset.mem_union.mp hℓ with ht | hh
    · exact (hEt_pr ℓ ht).pos
    · exact (hEh_pr ℓ hh).pos
  set N' := N + m * M_all
  have hmN' : m ≤ N' := by
    have : m ≤ m * M_all := Nat.le_mul_of_pos_right m hMall_pos
    lia
  have hcopN'_t : ∀ ℓ ∈ E_t, ¬ ℓ ∣ N' := fun ℓ hℓ hd => by
    have hℓM : ℓ ∣ M_all := Finset.dvd_prod_of_mem _ (Finset.mem_union_left _ hℓ)
    have hℓmM : ℓ ∣ m * M_all := dvd_mul_of_dvd_right hℓM m
    exact hcopN_t ℓ hℓ ((Nat.dvd_add_left hℓmM).mp hd)
  have hcopN'_h : ∀ ℓ ∈ E_h, ¬ ℓ ∣ N' := fun ℓ hℓ hd => by
    have hℓM : ℓ ∣ M_all := Finset.dvd_prod_of_mem _ (Finset.mem_union_right _ hℓ)
    have hℓmM : ℓ ∣ m * M_all := dvd_mul_of_dvd_right hℓM m
    exact hcopN_h ℓ hℓ ((Nat.dvd_add_left hℓmM).mp hd)
  have hmain := mixed_tail_head_regrouping E_t E_h hEt_pr hEh_pr hdisj w hq_pr hmN'
    hcopN'_t hcopN'_h hcop_qh hcop_rt hcop_rh hcop_st hcop_sh
  -- Compare LHS: for every `D ⊆ E_t ∪ E_h`, `d ∣ |N - m| ↔ d ∣ N' - m` since `d ∣ M_all`!
  have hlhs_eq :
      (∑ D ∈ (E_t ∪ E_h).powerset, w D * (if (∏ ℓ ∈ D, ℓ) ∣ Int.natAbs ((N : ℤ) - (m : ℤ)) then (1 : ℝ) else 0)) =
      (∑ D ∈ (E_t ∪ E_h).powerset, w D * (if (∏ ℓ ∈ D, ℓ) ∣ N' - m then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun D hD => ?_
    have hdM : (∏ ℓ ∈ D, ℓ) ∣ M_all := Finset.prod_dvd_prod_of_subset D (E_t ∪ E_h) id (Finset.mem_powerset.mp hD)
    have hiff : (∏ ℓ ∈ D, ℓ) ∣ Int.natAbs ((N : ℤ) - (m : ℤ)) ↔ (∏ ℓ ∈ D, ℓ) ∣ N' - m := by
      rw [← Int.natCast_dvd, ← Int.natCast_dvd_natCast, Int.ofNat_sub hmN']
      have hdiff : ((N' : ℤ) - (m : ℤ)) = ((N : ℤ) - (m : ℤ)) + (m : ℤ) * (M_all : ℤ) := by
        dsimp [N']; ring
      rw [hdiff]
      have hd_term : ((∏ ℓ ∈ D, ℓ : ℕ) : ℤ) ∣ (m : ℤ) * (M_all : ℤ) :=
        dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdM) _
      exact (dvd_add_left hd_term).symm
    simp only [hiff]
  -- Compare RHS: for every `U_h ⊆ E_h`, `D_t ⊆ E_t`, `(N' : ZMod (u_h * d_t)) = (N : ZMod (u_h * d_t))`!
  have hrhs_eq :
      ∀ D_t ∈ E_t.powerset, ∀ U_h ∈ E_h.powerset,
        (N' : ZMod ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ))) = (N : ZMod ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ))) := by
    intro D_t hDt U_h hUh
    have hdisj_sub : Disjoint U_h D_t :=
      hdisj.symm.mono (Finset.mem_powerset.mp hUh) (Finset.mem_powerset.mp hDt)
    have hprod_u : (∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ) = ∏ ℓ ∈ U_h ∪ D_t, ℓ :=
      (Finset.prod_union hdisj_sub).symm
    have hdvdM : ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ)) ∣ M_all := by
      rw [hprod_u]
      exact Finset.prod_dvd_prod_of_subset (U_h ∪ D_t) (E_t ∪ E_h) id
        (Finset.union_subset ((Finset.mem_powerset.mp hUh).trans Finset.subset_union_right)
          ((Finset.mem_powerset.mp hDt).trans Finset.subset_union_left))
    have hzero : ((m * M_all : ℕ) : ZMod ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_right hdvdM m)
    dsimp [N']; rw [Nat.cast_add, hzero, add_zero]
  rw [hlhs_eq, hmain]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun D_t hDt =>
    Finset.sum_congr rfl fun U_h hUh =>
      congrArg (_ * ·) (Finset.sum_congr rfl fun ψ_h _ =>
        Finset.sum_congr rfl fun χ_t _ =>
          congrArg (· * _) (congrArg (fun z => coprimeDirichletCharMul ψ_h χ_t z⁻¹) (hrhs_eq D_t hDt U_h hUh))))

/-- Rosser upper-sieve evaluator on `|N - m|` for a cost-sorted prime list `primesN`. -/
def swRosserEval (primesN : List (ℕ × ℕ)) (cap N m : ℕ) : ℝ :=
  ∑ D ∈ (primesN.map Prod.fst).toFinset.powerset,
    rosserSubsetWeight false cap primesN D *
      (if (∏ ℓ ∈ D, ℓ) ∣ Int.natAbs ((N : ℤ) - (m : ℤ)) then (1 : ℝ) else 0)

theorem swRosserEval_nonneg {primesN : List (ℕ × ℕ)} {cap N m : ℕ}
    (hsorted : SortedCosts primesN) (hpr : ∀ q ∈ primesN, q.1.Prime)
    (hnodup : (primesN.map Prod.fst).Nodup) :
    0 ≤ swRosserEval primesN cap N m := by
  unfold swRosserEval
  rw [← rosserDivisorSum_eq_sum_powerset (fun d => if d ∣ Int.natAbs ((N : ℤ) - (m : ℤ)) then (1 : ℝ) else 0)
    false cap primesN hnodup]
  set S_n := (primesN.map Prod.fst).toFinset.filter (fun p => p ∣ Int.natAbs ((N : ℤ) - (m : ℤ)))
  have hS : ∀ q ∈ primesN, q.1 ∈ S_n ↔ q.1 ∣ Int.natAbs ((N : ℤ) - (m : ℤ)) := fun q hq => by
    simp only [S_n, Finset.mem_filter, List.mem_toFinset, List.mem_map]
    exact ⟨fun h => h.2, fun h => ⟨⟨q, hq, rfl⟩, h⟩⟩
  have hev := rosserDivisorSum_eval_eq_rosserWeight primesN hpr hnodup
    (Int.natAbs ((N : ℤ) - (m : ℤ))) S_n hS false cap 1 (one_dvd _) (fun _ _ => Nat.coprime_one_right _)
  simp only [one_mul] at hev
  rw [hev]
  have hsand := (rosser_sandwich primesN hsorted S_n).1 cap
  have hind : (0 : ℤ) ≤ unsievedIndicator primesN S_n := by
    unfold unsievedIndicator; split_ifs <;> norm_num
  have : (0 : ℤ) ≤ rosserWeight false cap primesN S_n := hind.trans hsand
  exact_mod_cast this

theorem swRosserEval_ge_one {primesN : List (ℕ × ℕ)} {cap N m : ℕ} {zs : ℝ}
    (hmN : m < N) (hp : (N - m).Prime) (hp_gt : zs < ((N - m : ℕ) : ℝ))
    (hsorted : SortedCosts primesN) (hpr : ∀ q ∈ primesN, q.1.Prime)
    (hnodup : (primesN.map Prod.fst).Nodup) (hle : ∀ q ∈ primesN, (q.1 : ℝ) ≤ zs) :
    1 ≤ swRosserEval primesN cap N m := by
  have habs : Int.natAbs ((N : ℤ) - (m : ℤ)) = N - m := by
    rw [← Int.ofNat_sub hmN.le]; exact Int.natAbs_natCast (N - m)
  unfold swRosserEval
  simp only [habs]
  exact rosser_upper_indicator_le hp hp_gt hsorted hpr hnodup hle

/-! ## Section 5: `P_R` Deletion-Contraction Bounds for Count & Log-Degree Moments -/

/-- Degree-weighted `fullConductorSum` deletion contraction for `effInterpWeight prim σ U * headDegOf blk U`. -/
theorem effInterpWeight_deg_deletion_contraction (prim : Bool) (coeff : Finset ℕ → ℝ)
    (blk : List (ℕ × ℕ)) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    {E R : Finset ℕ} (hE : ∀ p ∈ E, 3 ≤ p) (hR : R ⊆ E) :
    (∏ p ∈ R, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
        fullConductorSum (upperConductorCoeff coeff (E \ R))
          (fun U => effInterpWeight prim σ U * headDegOf blk U) (E \ R) ≤
      fullConductorSum (upperConductorCoeff coeff E)
        (fun U => effInterpWeight prim σ U * headDegOf blk U) E := by
  refine iterate_fullConductorSum_deletions coeff
    (fun U => effInterpWeight prim σ U * headDegOf blk U)
    (fun p => 1 - (1 : ℝ) / ((p : ℝ) - 1)) E R hR ?_ ?_ ?_
  · intro p hp
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE p hp
    have hle1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    exact ⟨by linarith, sub_le_self 1 (div_nonneg zero_le_one (by linarith))⟩
  · intro u hu
    exact mul_nonneg (effInterpWeight_nonneg prim fun p hp => hE p (hu hp))
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  · intro p hpE u hu
    have hpU : p ∉ u := fun h => (Finset.notMem_erase p E) (hu h)
    have huE : ∀ ℓ ∈ u, 3 ≤ ℓ := fun ℓ hℓ => hE ℓ ((Finset.erase_subset p E) (hu hℓ))
    have hdeg_le : headDegOf blk u ≤ headDegOf blk (insert p u) := by
      unfold headDegOf
      rw [Finset.sum_insert hpU]
      linarith [Nat.cast_nonneg (α := ℝ) (headCostOf blk p)]
    have hdeg_nn : 0 ≤ headDegOf blk u := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hstep_w : (1 - (1 : ℝ) / ((p : ℝ) - 1)) * effInterpWeight prim σ u ≤
        effInterpWeight prim σ (insert p u) := by
      cases prim with
      | true =>
        rw [effInterpWeight_true_eq, effInterpWeight_true_eq, primInterpWeight_insert (hE p hpE) huE hpU]
        exact mul_le_mul_of_nonneg_right (primitive_moment_real_step (hE p hpE) hσ0 hσ1)
          (primInterpWeight_nonneg huE)
      | false =>
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE p hpE
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        rw [effInterpWeight_false_eq, effInterpWeight_false_eq,
          Finset.prod_insert hpU, Finset.prod_insert hpU,
          Real.mul_rpow hp_pos.le (Finset.prod_nonneg fun ℓ _ => Nat.cast_nonneg ℓ)]
        have hfac_ge : 1 - (1 : ℝ) / ((p : ℝ) - 1) ≤ ((p : ℝ) - 1) * (p : ℝ) ^ (-σ) := by
          have hpow : (p : ℝ) ^ (-1 : ℝ) ≤ (p : ℝ) ^ (-σ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          rw [Real.rpow_neg_one] at hpow
          have h1 : 1 - (1 : ℝ) / ((p : ℝ) - 1) ≤ ((p : ℝ) - 1) * (p : ℝ)⁻¹ := by
            have h1' : (p : ℝ) - 1 ≠ 0 := by linarith
            rw [show (1 : ℝ) - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) by field_simp [h1']; ring]
            rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hp_pos]
            nlinarith only [hpR]
          exact h1.trans (mul_le_mul_of_nonneg_left hpow (by linarith))
        calc (1 - (1 : ℝ) / ((p : ℝ) - 1)) * ((∏ ℓ ∈ u, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ u, (ℓ : ℝ)) ^ (-σ))
            ≤ (((p : ℝ) - 1) * (p : ℝ) ^ (-σ)) * ((∏ ℓ ∈ u, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ u, (ℓ : ℝ)) ^ (-σ)) :=
              mul_le_mul_of_nonneg_right hfac_ge (by
                have := effInterpWeight_nonneg false (σ := σ) huE
                rwa [effInterpWeight_false_eq] at this)
          _ = ((p : ℝ) - 1) * (∏ ℓ ∈ u, ((ℓ : ℝ) - 1)) * ((p : ℝ) ^ (-σ) * (∏ ℓ ∈ u, (ℓ : ℝ)) ^ (-σ)) := by ring
    have hw_nn : 0 ≤ effInterpWeight prim σ (insert p u) :=
      effInterpWeight_nonneg prim fun ℓ hℓ => by
        rcases Finset.mem_insert.mp hℓ with rfl | hℓu
        · exact hE ℓ hpE
        · exact huE ℓ hℓu
    calc (1 - (1 : ℝ) / ((p : ℝ) - 1)) * (effInterpWeight prim σ u * headDegOf blk u)
        = ((1 - (1 : ℝ) / ((p : ℝ) - 1)) * effInterpWeight prim σ u) * headDegOf blk u := by ring
      _ ≤ effInterpWeight prim σ (insert p u) * headDegOf blk u :=
          mul_le_mul_of_nonneg_right hstep_w hdeg_nn
      _ ≤ effInterpWeight prim σ (insert p u) * headDegOf blk (insert p u) :=
          mul_le_mul_of_nonneg_left hdeg_le hw_nn

/-- Combined `P_R` deletion-contraction bound for nonprincipal count-weighted conductor moments
    over `(E_tN, E_hN)` against `momMassR prim σ T H false cap - P_head`! -/
theorem nonprinc_count_deletion_le (prim : Bool) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (T H : List (ℕ × ℕ)) (cap N : ℕ)
    (hEh3 : ∀ x ∈ H, 3 ≤ x.1) (hdisj_TH : ∀ a ∈ T, ∀ b ∈ H, a.1 ≠ b.1) :
    let T_N := T.filter (fun l => decide (¬ l.1 ∣ N))
    let H_N := H.filter (fun l => decide (¬ l.1 ∣ N))
    let E_tN := (T_N.map Prod.fst).toFinset
    let E_hN := (H_N.map Prod.fst).toFinset
    let E_h := (H.map Prod.fst).toFinset
    let P_head := |upperConductorCoeff (fun D_h => rosserSubsetWeight false cap H D_h /
        (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h ∅|
    P_R E_h N *
      (∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
        (effInterpWeight prim σ p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-σ)) *
          |upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T_N ++ H_N) (p.1 ∪ D_h) /
              (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2|) ≤
      momMassR prim σ T H false cap - P_head := by
  intro T_N H_N E_tN E_hN E_h P_head
  set E_t := (T.map Prod.fst).toFinset
  set R := E_h.filter (· ∣ N)
  have hEh_3 : ∀ p ∈ E_h, 3 ≤ p := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp); exact hEh3 x hx
  have hEhN_eq : E_hN = E_h \ R := by
    ext p
    simp only [E_hN, H_N, E_h, R, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hnd⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, fun h => hnd h.2⟩
    · rintro ⟨⟨x, hx, rfl⟩, hnot⟩
      exact ⟨x, ⟨hx, fun hd => hnot ⟨⟨x, hx, rfl⟩, hd⟩⟩, rfl⟩
  have hEtN_sub : E_tN ⊆ E_t := fun p hp => by
    simp only [E_tN, T_N, E_t, List.mem_toFinset, List.mem_map, List.mem_filter] at hp ⊢
    rcases hp with ⟨x, ⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  have hR_sub : R ⊆ E_h := Finset.filter_subset _ _
  have hcoeff_eq : ∀ D_t ∈ E_tN.powerset, ∀ D_h ∈ E_hN.powerset,
      rosserSubsetWeight false cap (T_N ++ H_N) (D_t ∪ D_h) =
      rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) := by
    intro D_t hDt D_h hDh
    have hfilt_app : T_N ++ H_N = (T ++ H).filter (fun l => decide (¬ l.1 ∣ N)) := by
      simp [T_N, H_N, List.filter_append]
    rw [hfilt_app]
    refine rosserSubsetWeight_filter_pred false cap (T ++ H) _ fun x _ hxmem => ?_
    simp only [decide_eq_true_eq]
    rcases Finset.mem_union.mp hxmem with ht | hh
    · have h1 := Finset.mem_powerset.mp hDt ht
      simp only [E_tN, T_N, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at h1
      rcases h1 with ⟨y, ⟨_, hnd⟩, hy⟩; rwa [← hy]
    · have h1 := Finset.mem_powerset.mp hDh hh
      simp only [E_hN, H_N, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at h1
      rcases h1 with ⟨y, ⟨_, hnd⟩, hy⟩; rwa [← hy]
  -- Rewrite LHS as `D_t = ∅` (nontrivial `U_h`) + `D_t ∈ E_tN.powerset.erase ∅` (full `U_h`)
  have hsplit_lhs :
      (∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
        (effInterpWeight prim σ p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-σ)) *
          |upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T_N ++ H_N) (p.1 ∪ D_h) /
              (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2|) =
      nontrivialConductorSum
        (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (∅ ∪ D_h) /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (E_h \ R))
        (effInterpWeight prim σ) (E_h \ R) +
      ∑ D_t ∈ E_tN.powerset.erase ∅, (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) *
        fullConductorSum
          (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
            (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (E_h \ R))
          (effInterpWeight prim σ) (E_h \ R) := by
    have h0mem : ((∅ : Finset ℕ), (∅ : Finset ℕ)) ∈ E_tN.powerset ×ˢ E_hN.powerset :=
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
        Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    have hfull_eq :
        (∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
          (effInterpWeight prim σ p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-σ)) *
            |upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T_N ++ H_N) (p.1 ∪ D_h) /
                (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2|) =
        (∑ U_h ∈ E_hN.powerset.erase ∅,
          effInterpWeight prim σ U_h *
            |upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T_N ++ H_N) (∅ ∪ D_h) /
                (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN U_h|) +
        ∑ D_t ∈ E_tN.powerset.erase ∅, ∑ U_h ∈ E_hN.powerset,
          (effInterpWeight prim σ U_h * (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ)) *
            |upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T_N ++ H_N) (D_t ∪ D_h) /
                (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN U_h| := by
      have htot := Finset.add_sum_erase (E_tN.powerset ×ˢ E_hN.powerset)
        (fun p : Finset ℕ × Finset ℕ =>
          (effInterpWeight prim σ p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-σ)) *
            |upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T_N ++ H_N) (p.1 ∪ D_h) /
                (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2|) h0mem
      rw [Finset.sum_product] at htot
      rw [← Finset.add_sum_erase E_tN.powerset _ (Finset.mem_powerset.mpr (Finset.empty_subset _))] at htot
      rw [← Finset.add_sum_erase E_hN.powerset _ (Finset.mem_powerset.mpr (Finset.empty_subset _))] at htot
      simp only [Finset.prod_empty, Real.one_rpow, mul_one] at htot ⊢
      linarith
    rw [hfull_eq]
    congr 1
    · rw [← hEhN_eq]
      unfold nontrivialConductorSum
      rw [← Finset.sum_filter]
      have hfilt : E_hN.powerset.filter (fun u => u.Nonempty) = E_hN.powerset.erase ∅ := by
        ext U; simp only [Finset.mem_filter, Finset.mem_erase, Finset.nonempty_iff_ne_empty]; tauto
      rw [hfilt]
      refine Finset.sum_congr rfl fun U_h _ => ?_
      congr 2; unfold upperConductorCoeff
      refine Finset.sum_congr rfl fun D_h hDh => ?_
      dsimp only
      rw [hcoeff_eq ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _)) D_h hDh]
    · refine Finset.sum_congr rfl fun D_t hDt => ?_
      rw [← hEhN_eq]
      unfold fullConductorSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U_h _ => ?_
      have huc : upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T_N ++ H_N) (D_t ∪ D_h) /
            (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN U_h =
          upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
            (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN U_h := by
        unfold upperConductorCoeff
        refine Finset.sum_congr rfl fun D_h hDh => ?_
        dsimp only
        rw [hcoeff_eq D_t (Finset.mem_of_mem_erase hDt) D_h hDh]
      rw [huc]; ring
  rw [hsplit_lhs, mul_add]
  -- Bound the `D_t = ∅` part via `effInterpWeight_deletion_contraction`
  have h0_bd :
      P_R E_h N * nontrivialConductorSum
        (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (∅ ∪ D_h) /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (E_h \ R))
        (effInterpWeight prim σ) (E_h \ R) ≤
      nontrivialConductorSum
        (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (∅ ∪ D_h) /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h)
        (effInterpWeight prim σ) E_h :=
    effInterpWeight_deletion_contraction prim _ hσ0 hσ1 hEh_3 hR_sub
  -- Bound the `D_t ≠ ∅` part via `effInterpWeight_full_deletion_contraction` + subset `E_tN ⊆ E_t`
  have hne_bd :
      P_R E_h N * ∑ D_t ∈ E_tN.powerset.erase ∅, (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) *
        fullConductorSum
          (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
            (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (E_h \ R))
          (effInterpWeight prim σ) (E_h \ R) ≤
      ∑ D_t ∈ E_t.powerset.erase ∅, (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) *
        fullConductorSum
          (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
            (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h)
          (effInterpWeight prim σ) E_h := by
    rw [Finset.mul_sum]
    have hpt : ∀ D_t ∈ E_tN.powerset.erase ∅,
        P_R E_h N * ((∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) *
          fullConductorSum
            (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
              (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (E_h \ R))
            (effInterpWeight prim σ) (E_h \ R)) ≤
        (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) *
          fullConductorSum
            (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
              (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h)
            (effInterpWeight prim σ) E_h := fun D_t _ => by
      have hfac := effInterpWeight_full_deletion_contraction prim
        (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ))
        hσ0 hσ1 hEh_3 hR_sub
      have hdt_nn : 0 ≤ (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) :=
        Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) _
      calc P_R E_h N * ((∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) * _)
          = (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) * (P_R E_h N * _) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hfac hdt_nn
    have hsub_er : E_tN.powerset.erase ∅ ⊆ E_t.powerset.erase ∅ :=
      Finset.erase_subset_erase _ (Finset.powerset_mono.mpr hEtN_sub)
    exact (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_er fun D_t _ _ => by
      have h1 : 0 ≤ (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) :=
        Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) _
      have h2 : 0 ≤ fullConductorSum
          (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
            (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h)
          (effInterpWeight prim σ) E_h :=
        Finset.sum_nonneg fun U hU =>
          mul_nonneg (effInterpWeight_nonneg prim fun ℓ hℓ => hEh_3 ℓ (Finset.mem_powerset.mp hU hℓ)) (abs_nonneg _)
      exact mul_nonneg h1 h2)
  -- Identify RHS with `momMassR - P_head`!
  have hrhs_eq :
      nontrivialConductorSum
        (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (∅ ∪ D_h) /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h)
        (effInterpWeight prim σ) E_h +
      ∑ D_t ∈ E_t.powerset.erase ∅, (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) *
        fullConductorSum
          (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
            (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h)
          (effInterpWeight prim σ) E_h =
      momMassR prim σ T H false cap - P_head := by
    unfold momMassR
    rw [← Finset.add_sum_erase E_t.powerset _ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
    have h0_eq :
        nontrivialConductorSum
          (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (∅ ∪ D_h) /
            (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h)
          (effInterpWeight prim σ) E_h + P_head =
        ∑ U_h ∈ E_h.powerset,
          (effInterpWeight prim σ U_h * (∏ ℓ ∈ (∅ : Finset ℕ), (ℓ : ℝ)) ^ (-σ)) *
            |upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (∅ ∪ D_h) /
              (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h U_h| := by
      rw [← Finset.add_sum_erase E_h.powerset _ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
      have hw0 : effInterpWeight prim σ ∅ = 1 := by
        cases prim <;> simp [effInterpWeight, effDiagFactor, effSpaceFactor, primDiagFactor, primSpaceFactor]
      have hP_eq : P_head = |upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (∅ ∪ D_h) /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h ∅| := by
        dsimp [P_head]; congr 1; unfold upperConductorCoeff
        refine Finset.sum_congr rfl fun D_h hDh => ?_
        have hsp := rosserSubsetWeight_append_split false cap T H hdisj_TH
          (Finset.empty_subset _) (Finset.mem_powerset.mp hDh)
        have hte : ∀ L : List (ℕ × ℕ), rosserTailEval false cap L ∅ = some (false, cap, 1) := by
          intro L; induction L with
          | nil => rfl
          | cons hd tl ihL => rcases hd with ⟨p, c⟩; simp [rosserTailEval, ihL]
        dsimp only
        rw [hsp, hte T]
        simp
      have hnt_eq : nontrivialConductorSum
          (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (∅ ∪ D_h) /
            (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h)
          (effInterpWeight prim σ) E_h =
          ∑ U_h ∈ E_h.powerset.erase ∅,
            effInterpWeight prim σ U_h *
              |upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (∅ ∪ D_h) /
                (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h U_h| := by
        unfold nontrivialConductorSum
        rw [← Finset.sum_filter]
        have hfilt : E_h.powerset.filter (fun u => u.Nonempty) = E_h.powerset.erase ∅ := by
          ext U; simp only [Finset.mem_filter, Finset.mem_erase, Finset.nonempty_iff_ne_empty]; tauto
        rw [hfilt]
      simp only [Finset.prod_empty, Real.one_rpow, mul_one, hw0, one_mul, hP_eq, hnt_eq]
      ring
    have hrest_eq :
        ∑ D_t ∈ E_t.powerset.erase ∅, (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) *
          fullConductorSum
            (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
              (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h)
            (effInterpWeight prim σ) E_h =
        ∑ D_t ∈ E_t.powerset.erase ∅, ∑ U_h ∈ E_h.powerset,
          (effInterpWeight prim σ U_h * (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ)) *
            |upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
              (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h U_h| := by
      refine Finset.sum_congr rfl fun D_t _ => ?_
      unfold fullConductorSum; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U_h _ => by ring
    linarith
  linarith

/-- Combined `P_R` deletion-contraction bound for nonprincipal log-weighted conductor moments
    over `(E_tN, E_hN)` against `momDegR prim σ T H false cap / stepInv`! -/
theorem nonprinc_log_deletion_le (prim : Bool) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (T H : List (ℕ × ℕ)) (cap N stepInv : ℕ) (hsi : 0 < stepInv)
    (hEh3 : ∀ x ∈ H, 3 ≤ x.1)
    (hT_log : ∀ ℓ ∈ (T.map Prod.fst).toFinset, Real.log (ℓ : ℝ) ≤ (((T.lookup ℓ).getD 0 : ℕ) : ℝ) / (stepInv : ℝ))
    (hH_log : ∀ ℓ ∈ (H.map Prod.fst).toFinset, Real.log (ℓ : ℝ) ≤ ((headCostOf H.reverse ℓ : ℕ) : ℝ) / (stepInv : ℝ))
    (hEt_pos : ∀ x ∈ T, 0 < x.1) (hEh_pos : ∀ x ∈ H, 0 < x.1) :
    let T_N := T.filter (fun l => decide (¬ l.1 ∣ N))
    let H_N := H.filter (fun l => decide (¬ l.1 ∣ N))
    let E_tN := (T_N.map Prod.fst).toFinset
    let E_hN := (H_N.map Prod.fst).toFinset
    let E_h := (H.map Prod.fst).toFinset
    P_R E_h N *
      (∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
        (effInterpWeight prim σ p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-σ)) *
          |upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T_N ++ H_N) (p.1 ∪ D_h) /
              (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2| *
          Real.log ((((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ) : ℕ) : ℝ))) ≤
      momDegR prim σ T H false cap / (stepInv : ℝ) := by
  intro T_N H_N E_tN E_hN E_h
  set E_t := (T.map Prod.fst).toFinset
  set R := E_h.filter (· ∣ N)
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  have hEh_3 : ∀ p ∈ E_h, 3 ≤ p := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp); exact hEh3 x hx
  have hEhN_eq : E_hN = E_h \ R := by
    ext p
    simp only [E_hN, H_N, E_h, R, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hnd⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, fun h => hnd h.2⟩
    · rintro ⟨⟨x, hx, rfl⟩, hnot⟩
      exact ⟨x, ⟨hx, fun hd => hnot ⟨⟨x, hx, rfl⟩, hd⟩⟩, rfl⟩
  have hEtN_sub : E_tN ⊆ E_t := fun p hp => by
    simp only [E_tN, T_N, E_t, List.mem_toFinset, List.mem_map, List.mem_filter] at hp ⊢
    rcases hp with ⟨x, ⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  have hR_sub : R ⊆ E_h := Finset.filter_subset _ _
  have hcoeff_eq : ∀ D_t ∈ E_tN.powerset, ∀ D_h ∈ E_hN.powerset,
      rosserSubsetWeight false cap (T_N ++ H_N) (D_t ∪ D_h) =
      rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) := by
    intro D_t hDt D_h hDh
    have hfilt_app : T_N ++ H_N = (T ++ H).filter (fun l => decide (¬ l.1 ∣ N)) := by
      simp [T_N, H_N, List.filter_append]
    rw [hfilt_app]
    refine rosserSubsetWeight_filter_pred false cap (T ++ H) _ fun x _ hxmem => ?_
    simp only [decide_eq_true_eq]
    rcases Finset.mem_union.mp hxmem with ht | hh
    · have h1 := Finset.mem_powerset.mp hDt ht
      simp only [E_tN, T_N, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at h1
      rcases h1 with ⟨y, ⟨_, hnd⟩, hy⟩; rwa [← hy]
    · have h1 := Finset.mem_powerset.mp hDh hh
      simp only [E_hN, H_N, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at h1
      rcases h1 with ⟨y, ⟨_, hnd⟩, hy⟩; rwa [← hy]
  -- Pointwise bound: `log(u_h * d_t) ≤ (deg_T D_t + headDegOf H.reverse U_h) / stepInv`
  have hlog_le : ∀ D_t ∈ E_tN.powerset, ∀ U_h ∈ E_hN.powerset,
      Real.log ((((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ) : ℕ) : ℝ)) ≤
        ((∑ ℓ ∈ D_t, (((T.lookup ℓ).getD 0 : ℕ) : ℝ)) + headDegOf H.reverse U_h) / (stepInv : ℝ) := by
    intro D_t hDt U_h hUh
    have hDt_sub : D_t ⊆ E_t := (Finset.mem_powerset.mp hDt).trans hEtN_sub
    have hUh_sub : U_h ⊆ E_h := (Finset.mem_powerset.mp hUh).trans (by rw [hEhN_eq]; exact Finset.sdiff_subset)
    have hDt_pos : ∀ ℓ ∈ D_t, (ℓ : ℝ) ≠ 0 := fun ℓ hℓ => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hDt_sub hℓ))
      exact Nat.cast_ne_zero.mpr (hEt_pos x hx).ne'
    have hUh_pos : ∀ ℓ ∈ U_h, (ℓ : ℝ) ≠ 0 := fun ℓ hℓ => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hUh_sub hℓ))
      exact Nat.cast_ne_zero.mpr (hEh_pos x hx).ne'
    have hpu_ne : (∏ ℓ ∈ U_h, (ℓ : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hUh_pos
    have hpd_ne : (∏ ℓ ∈ D_t, (ℓ : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hDt_pos
    rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, Real.log_mul hpu_ne hpd_ne,
      Real.log_prod hUh_pos, Real.log_prod hDt_pos, add_div, Finset.sum_div, add_comm]
    unfold headDegOf; rw [Finset.sum_div]
    exact add_le_add
      (Finset.sum_le_sum fun ℓ hℓ => hT_log ℓ (hDt_sub hℓ))
      (Finset.sum_le_sum fun ℓ hℓ => hH_log ℓ (hUh_sub hℓ))
  have hPR_nn : 0 ≤ P_R E_h N := (P_R_pos hEh_3 N).le
  -- First replace `erase (∅, ∅)` by full product (since `(∅, ∅)` has `log 1 = 0`) and apply `hlog_le`!
  have hstep1 :
      (∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
        (effInterpWeight prim σ p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-σ)) *
          |upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T_N ++ H_N) (p.1 ∪ D_h) /
              (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2| *
          Real.log ((((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ) : ℕ) : ℝ))) ≤
      (∑ D_t ∈ E_tN.powerset, (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) *
        ((∑ ℓ ∈ D_t, (((T.lookup ℓ).getD 0 : ℕ) : ℝ)) *
            fullConductorSum (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
              (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (E_h \ R)) (effInterpWeight prim σ) (E_h \ R) +
         fullConductorSum (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
              (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (E_h \ R))
            (fun U => effInterpWeight prim σ U * headDegOf H.reverse U) (E_h \ R))) / (stepInv : ℝ) := by
    have h0mem : ((∅ : Finset ℕ), (∅ : Finset ℕ)) ∈ E_tN.powerset ×ˢ E_hN.powerset :=
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
        Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    have hadd0 := Finset.add_sum_erase (E_tN.powerset ×ˢ E_hN.powerset)
      (fun p : Finset ℕ × Finset ℕ =>
        (effInterpWeight prim σ p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-σ)) *
          |upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T_N ++ H_N) (p.1 ∪ D_h) /
              (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2| *
          Real.log ((((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ) : ℕ) : ℝ))) h0mem
    have hzero0 : Real.log ((((∏ ℓ ∈ (∅ : Finset ℕ), ℓ) * (∏ ℓ ∈ (∅ : Finset ℕ), ℓ) : ℕ) : ℝ)) = 0 := by
      simp
    simp only [hzero0, mul_zero, zero_add] at hadd0
    rw [hadd0, Finset.sum_product, Finset.sum_div]
    refine Finset.sum_le_sum fun D_t hDt => ?_
    rw [← hEhN_eq]
    unfold fullConductorSum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun U_h hUh => ?_
    have huc : upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T_N ++ H_N) (D_t ∪ D_h) /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN U_h =
        upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN U_h := by
      unfold upperConductorCoeff
      refine Finset.sum_congr rfl fun D_h hDh => ?_
      dsimp only
      rw [hcoeff_eq D_t hDt D_h hDh]
    have hw_nn : 0 ≤ (effInterpWeight prim σ U_h * (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ)) *
        |upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN U_h| :=
      mul_nonneg (mul_nonneg (effInterpWeight_nonneg prim fun ℓ hℓ =>
        hEh_3 ℓ (Finset.mem_sdiff.mp (hEhN_eq ▸ Finset.mem_powerset.mp hUh hℓ)).1)
        (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) _)) (abs_nonneg _)
    rw [huc]
    calc _ ≤ (effInterpWeight prim σ U_h * (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ)) *
            |upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
              (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN U_h| *
            (((∑ ℓ ∈ D_t, (((T.lookup ℓ).getD 0 : ℕ) : ℝ)) + headDegOf H.reverse U_h) / (stepInv : ℝ)) :=
          mul_le_mul_of_nonneg_left (hlog_le D_t hDt U_h hUh) hw_nn
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left hstep1 hPR_nn).trans ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hsiR.le
  rw [Finset.mul_sum]
  have hpt : ∀ D_t ∈ E_tN.powerset,
      P_R E_h N * ((∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) *
        ((∑ ℓ ∈ D_t, (((T.lookup ℓ).getD 0 : ℕ) : ℝ)) *
            fullConductorSum (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
              (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (E_h \ R)) (effInterpWeight prim σ) (E_h \ R) +
         fullConductorSum (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
              (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (E_h \ R))
            (fun U => effInterpWeight prim σ U * headDegOf H.reverse U) (E_h \ R))) ≤
      ∑ U_h ∈ E_h.powerset,
        (effInterpWeight prim σ U_h * (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ)) *
          |upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
            (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h U_h| *
          ((∑ ℓ ∈ D_t, (((T.lookup ℓ).getD 0 : ℕ) : ℝ)) + headDegOf H.reverse U_h) := by
    intro D_t _
    have h1 := effInterpWeight_full_deletion_contraction prim
      (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ))
      hσ0 hσ1 hEh_3 hR_sub
    have h2 := effInterpWeight_deg_deletion_contraction prim
      (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ))
      H.reverse hσ0 hσ1 hEh_3 hR_sub
    have hdt_nn : 0 ≤ (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) :=
      Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) _
    have hdeg_nn : 0 ≤ ∑ ℓ ∈ D_t, (((T.lookup ℓ).getD 0 : ℕ) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hcomb :
        P_R E_h N * ((∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) *
          ((∑ ℓ ∈ D_t, (((T.lookup ℓ).getD 0 : ℕ) : ℝ)) *
              fullConductorSum (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
                (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (E_h \ R)) (effInterpWeight prim σ) (E_h \ R) +
           fullConductorSum (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
                (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (E_h \ R))
              (fun U => effInterpWeight prim σ U * headDegOf H.reverse U) (E_h \ R))) ≤
        (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) *
          ((∑ ℓ ∈ D_t, (((T.lookup ℓ).getD 0 : ℕ) : ℝ)) *
              fullConductorSum (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
                (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h) (effInterpWeight prim σ) E_h +
           fullConductorSum (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
                (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h)
              (fun U => effInterpWeight prim σ U * headDegOf H.reverse U) E_h) := by
      have hre : P_R E_h N * ((∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) *
            ((∑ ℓ ∈ D_t, (((T.lookup ℓ).getD 0 : ℕ) : ℝ)) *
                fullConductorSum (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
                  (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (E_h \ R)) (effInterpWeight prim σ) (E_h \ R) +
             fullConductorSum (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
                  (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (E_h \ R))
                (fun U => effInterpWeight prim σ U * headDegOf H.reverse U) (E_h \ R))) =
          (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) *
            ((∑ ℓ ∈ D_t, (((T.lookup ℓ).getD 0 : ℕ) : ℝ)) *
                (P_R E_h N * fullConductorSum (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
                  (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (E_h \ R)) (effInterpWeight prim σ) (E_h \ R)) +
             P_R E_h N * fullConductorSum (upperConductorCoeff (fun D_h => rosserSubsetWeight false cap (T ++ H) (D_t ∪ D_h) /
                  (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (E_h \ R))
                (fun U => effInterpWeight prim σ U * headDegOf H.reverse U) (E_h \ R)) := by ring
      rw [hre]
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hdeg_nn) h2) hdt_nn
    refine hcomb.trans (le_of_eq ?_)
    unfold fullConductorSum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U_h _ => by ring
  unfold momDegR
  exact (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.powerset_mono.mpr hEtN_sub) fun D_t _ _ => Finset.sum_nonneg fun U_h hUh => by
      have h1 : 0 ≤ effInterpWeight prim σ U_h :=
        effInterpWeight_nonneg prim fun ℓ hℓ => hEh_3 ℓ (Finset.mem_powerset.mp hUh hℓ)
      have h2 : 0 ≤ (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) :=
        Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) _
      have h3 : 0 ≤ (∑ ℓ ∈ D_t, (((T.lookup ℓ).getD 0 : ℕ) : ℝ)) + headDegOf H.reverse U_h :=
        add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
          (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) (abs_nonneg _)) h3)

end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
