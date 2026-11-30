import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundStripsA

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pair-to-Sharp-Centre Decomposition & `groupSmoothedMass18WithF1_sound` (`SwTripleMassSoundStrips`)

Builds on `SwTripleMassSoundStripsA` (kernel bounds, `innerPrimeSum_le_moment22`,
`dblMiddleRampMass18_extra_le`, `repeats22_sound`) to prove:
- Canonical sharp centre definitions (`sharpOneMedMass`, `sharpZeroMedMass`, `groupSharpCentreMass`),
- Exact `oneMed` (both `trans > 0` cancellation and `trans = 0` with `f1` lower-ramp strip) and
  `zeroMed` pair decompositions,
- Group disjointness induction (`goPairs_and_span_spec`) and `groupSmoothedMass18WithF1_sound`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators

noncomputable section

private lemma tm_bleInt_iff {a b : ℤ} : bleInt a b = true ↔ a ≤ b := bleInt_iff

private lemma tm_bltInt_iff {a b : ℤ} : bltInt a b = true ↔ a < b := by
  cases a <;> cases b <;> unfold bltInt <;> simp <;> lia

private lemma sum_inv_le_sumInvPrimesIoc {S : Finset ℕ} {lo hi : ℝ}
    (hsub : S ⊆ (Finset.Ioc (Nat.floor (Real.exp lo)) (Nat.floor (Real.exp hi))).filter Nat.Prime) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ sumInvPrimesIoc lo hi := by
  unfold sumInvPrimesIoc
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => by positivity)
  have hp' := Finset.mem_filter.mp (hsub hp)
  have hioc := Finset.mem_Ioc.mp hp'.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp'.2.two_le, hioc.2⟩,
    hp'.2, (Nat.floor_lt (Real.exp_pos _).le).mp hioc.1⟩

private lemma tm_moment22_nonneg (hGRH : CitedPremises.UpstreamGRHPremise)
    {N : ℕ} {c : FiniteCellCert} (hN2 : 2 ≤ N) (hsi : 0 < c.stepInv) (_hbDen : 0 < c.bDen)
    (hy8 : 8 * c.stepInv ≤ c.yBin)
    (hLb : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ)) :
    let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
    let bQ : RatQ := ⟨c.bNum, c.bDen⟩
    let moment22 : ℤ := match c.mode with
      | .quad => 6 * betaMomentUpper18 yQ bQ 0 * 10000
      | .linear => 2 * primeMomentCeiling22 yQ
    (0 : ℝ) ≤ (moment22 : ℝ) / (SW22 : ℝ) := by
  intro yQ bQ moment22
  have hyQ_wf : yQ.WF := hsi
  have hy8R : (8 : ℝ) ≤ yQ.val := by
    dsimp [yQ]; unfold RatQ.val; dsimp only; rw [le_div_iff₀ (Nat.cast_pos.mpr hsi)]; exact_mod_cast hy8
  have hb_pos : 0 < bQ.val := lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (by lia : 1 < N))) hLb
  set expansion : RatQ := match c.mode with | .quad => ⟨0, 1⟩ | .linear => ⟨1, 1000⟩
  have h0 := innerPrimeSum_le_moment22 hGRH hN2 (M := 1) (by decide) hLb hK hyQ_wf hy8R (P := ∅) (by simp)
  dsimp only at h0
  simp only [Finset.sum_empty, mul_zero, Nat.cast_one, one_div_one, one_mul] at h0
  have hexp : (0 : ℝ) < bQ.val * Real.exp (2 * expansion.val) := mul_pos hb_pos (Real.exp_pos _)
  have h1 : (0 : ℝ) ≤ (bQ.val * Real.exp (2 * expansion.val)) * ((moment22 : ℝ) / (SW22 : ℝ)) := by
    refine h0.trans (le_of_eq ?_)
    dsimp only [bQ, moment22, expansion]
    cases c.mode <;> simp only [] <;> ring
  exact nonneg_of_mul_nonneg_right h1 hexp

private lemma mulHi22_zero_left (x : ℤ) : mulHi22 0 x = 0 := by
  unfold mulHi22 ceilDiv SW22; simp

private lemma tm_rampUp_bounds (a w x : ℝ) : 0 ≤ rampUp a w x ∧ rampUp a w x ≤ 1 := by
  unfold rampUp
  have h0 := rampDown_nonneg a w x
  have h1 := rampDown_le_one a w x
  constructor <;> linarith

private lemma tm_trapezoidWindow_le_one (a b wLo wHi x : ℝ) : trapezoidWindow a b wLo wHi x ≤ 1 := by
  unfold trapezoidWindow
  have h1 := tm_rampUp_bounds (a - wLo) wLo x
  have h2 := rampDown_nonneg b wHi x
  have h3 := rampDown_le_one b wHi x
  nlinarith only [h1, h2, h3]

private lemma qRemoval_nonneg_all (zs : ℝ) (q : ℕ) : 0 ≤ qRemoval zs q := by
  by_cases hq3 : 3 ≤ q
  · exact qRemoval_nonneg zs hq3
  · interval_cases q <;> unfold qRemoval <;> split_ifs <;> norm_num

/-! ## Section 5: Pair-to-Sharp-Centre Decomposition & `groupSmoothedMass18WithF1_sound` -/

/-- Sharp one-medium prime triple mass for `q ∈ (exp qLo, exp qHi]`, `exp yLo < r < s ≤ 2 * N`. -/
def sharpOneMedMass (c : FiniteCellCert) (N : ℕ) (zs qLo qHi yLo : ℝ) : ℝ :=
  let P_Q := swAllSharpPrimes qLo qHi
  let P_Y := (Finset.Ioc (Nat.floor (Real.exp yLo)) (2 * N)).filter Nat.Prime
  (1 / 2 : ℝ) * ((1 / weightNormalizer c.mode (N : ℝ)) *
    ∑ q ∈ P_Q, qRemoval zs q *
      ∑ r ∈ P_Y, ∑ s ∈ P_Y.filter (fun s => r < s), swKernelMaj c N (q * r * s))

/-- Sharp zero-medium prime triple mass for `exp yLo < q < r < s ≤ 2 * N`. -/
def sharpZeroMedMass (c : FiniteCellCert) (N : ℕ) (yLo : ℝ) : ℝ :=
  let P_Y := (Finset.Ioc (Nat.floor (Real.exp yLo)) (2 * N)).filter Nat.Prime
  (1 / weightNormalizer c.mode (N : ℝ)) *
    ∑ q ∈ P_Y, ∑ r ∈ P_Y.filter (fun r => q < r), ∑ s ∈ P_Y.filter (fun s => r < s),
      swKernelMaj c N (q * r * s)

/-- Total sharp centre mass of group `g`, matched directly by `evalCellProfs` + `groupCentreFromProfs`. -/
def groupSharpCentreMass (k : ℕ) (c : FiniteCellCert) (g : SwitchGroupCert) (N : ℕ) (zs : ℝ) : ℝ :=
  let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
  let span := groupQSpan k yQ g
  (if span.1 then sharpOneMedMass c N zs span.2.1.val span.2.2.1.val yQ.val else 0) +
  (if span.2.2.2.1 then sharpZeroMedMass c N yQ.val else 0)

/-! ### 5.1 Combinatorial Summation Partition Lemmas -/

private lemma sum_sq_split_lt_diag (S : Finset ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ r ∈ S, ∑ s ∈ S, F r s =
      ∑ r ∈ S, F r r + ∑ r ∈ S, ∑ s ∈ S.filter (fun s => r < s), (F r s + F s r) := by
  have hpart : ∀ r ∈ S, ∑ s ∈ S, F r s =
      F r r + ∑ s ∈ S.filter (fun s => r < s), F r s + ∑ s ∈ S.filter (fun s => s < r), F r s := by
    intro r hr
    have hsplit : ∀ s ∈ S, F r s =
        (if s = r then F r s else 0) + (if r < s then F r s else 0) + (if s < r then F r s else 0) := by
      intro s _
      rcases lt_trichotomy s r with hlt | heq | hgt
      · simp [hlt, ne_of_lt hlt, not_lt.mpr hlt.le]
      · simp [heq]
      · simp [hgt, ne_of_gt hgt, not_lt.mpr hgt.le]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq' S r (F r), ite_eq_left_iff.mpr (fun h => absurd hr h), ← Finset.sum_filter, ← Finset.sum_filter]
  rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hswap : ∑ r ∈ S, ∑ s ∈ S.filter (fun s => s < r), F r s =
      ∑ r ∈ S, ∑ s ∈ S.filter (fun s => r < s), F s r := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hswap, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => (Finset.sum_add_distrib).symm

private lemma sum_cube_distinct_eq_six (S : Finset ℕ) (K : ℕ → ℝ) :
    ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, (if q ≠ r ∧ q ≠ s ∧ r ≠ s then K (q * r * s) else 0) =
      6 * ∑ a ∈ S, ∑ b ∈ S.filter (fun b => a < b), ∑ c ∈ S.filter (fun c => b < c), K (a * b * c) := by
  set T : ℝ := ∑ a ∈ S, ∑ b ∈ S.filter (fun b => a < b), ∑ c ∈ S.filter (fun c => b < c), K (a * b * c)
  have hT_ite : T = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (if a < b ∧ b < c then K (a * b * c) else 0) := by
    dsimp [T]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_filter]
    by_cases hab : a < b
    · simp only [hab, true_and, ↓reduceIte]
    · simp only [hab, false_and, ↓reduceIte, Finset.sum_const_zero]
  have h6 : ∀ q r s : ℕ,
      (if q ≠ r ∧ q ≠ s ∧ r ≠ s then K (q * r * s) else 0) =
      (if q < r ∧ r < s then K (q * r * s) else 0) +
      (if q < s ∧ s < r then K (q * r * s) else 0) +
      (if r < q ∧ q < s then K (q * r * s) else 0) +
      (if r < s ∧ s < q then K (q * r * s) else 0) +
      (if s < q ∧ q < r then K (q * r * s) else 0) +
      (if s < r ∧ r < q then K (q * r * s) else 0) := by
    intro q r s
    have hT : ∀ {P : Prop} [Decidable P], P → (if P then K (q * r * s) else 0) = K (q * r * s) :=
      fun h => ite_eq_left_iff.mpr (fun hn => absurd h hn)
    have hF : ∀ {P : Prop} [Decidable P], ¬ P → (if P then K (q * r * s) else 0) = 0 :=
      fun h => ite_eq_right_iff.mpr (fun hp => absurd hp h)
    by_cases h1 : q < r ∧ r < s
    · rw [hT ⟨by lia, by lia, by lia⟩, hT h1, hF (by lia), hF (by lia), hF (by lia), hF (by lia), hF (by lia)]; ring
    · by_cases h2 : q < s ∧ s < r
      · rw [hT ⟨by lia, by lia, by lia⟩, hF h1, hT h2, hF (by lia), hF (by lia), hF (by lia), hF (by lia)]; ring
      · by_cases h3 : r < q ∧ q < s
        · rw [hT ⟨by lia, by lia, by lia⟩, hF h1, hF h2, hT h3, hF (by lia), hF (by lia), hF (by lia)]; ring
        · by_cases h4 : r < s ∧ s < q
          · rw [hT ⟨by lia, by lia, by lia⟩, hF h1, hF h2, hF h3, hT h4, hF (by lia), hF (by lia)]; ring
          · by_cases h5 : s < q ∧ q < r
            · rw [hT ⟨by lia, by lia, by lia⟩, hF h1, hF h2, hF h3, hF h4, hT h5, hF (by lia)]; ring
            · by_cases h6' : s < r ∧ r < q
              · rw [hT ⟨by lia, by lia, by lia⟩, hF h1, hF h2, hF h3, hF h4, hF h5, hT h6']; ring
              · rw [hF (by lia), hF h1, hF h2, hF h3, hF h4, hF h5, hF h6']; ring
  simp_rw [h6, Finset.sum_add_distrib]
  have h1 : ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, (if q < r ∧ r < s then K (q * r * s) else 0) = T := hT_ite.symm
  have h2 : ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, (if q < s ∧ s < r then K (q * r * s) else 0) = T := by
    rw [hT_ite]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    congr 1; rw [mul_right_comm]
  have h3 : ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, (if r < q ∧ q < s then K (q * r * s) else 0) = T := by
    rw [hT_ite, Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => ?_
    congr 1; rw [mul_comm q r]
  have h4 : ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, (if r < s ∧ s < q then K (q * r * s) else 0) = T := by
    rw [hT_ite, Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => ?_
    congr 1; ring
  have h5 : ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, (if s < q ∧ q < r then K (q * r * s) else 0) = T := by
    rw [hT_ite]
    calc ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, (if s < q ∧ q < r then K (q * r * s) else 0)
        = ∑ q ∈ S, ∑ s ∈ S, ∑ r ∈ S, (if s < q ∧ q < r then K (q * r * s) else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s ∈ S, ∑ q ∈ S, ∑ r ∈ S, (if s < q ∧ q < r then K (q * r * s) else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by
          congr 1; ring
  have h6s : ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, (if s < r ∧ r < q then K (q * r * s) else 0) = T := by
    rw [hT_ite]
    calc ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, (if s < r ∧ r < q then K (q * r * s) else 0)
        = ∑ q ∈ S, ∑ s ∈ S, ∑ r ∈ S, (if s < r ∧ r < q then K (q * r * s) else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s ∈ S, ∑ q ∈ S, ∑ r ∈ S, (if s < r ∧ r < q then K (q * r * s) else 0) := Finset.sum_comm
      _ = ∑ s ∈ S, ∑ r ∈ S, ∑ q ∈ S, (if s < r ∧ r < q then K (q * r * s) else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => by
          congr 1; ring
  rw [h1, h2, h3, h4, h5, h6s]; ring

private lemma sum_cube_repeat_le (S : Finset ℕ) (K : ℕ → ℝ) (hKnn : ∀ m, 0 ≤ K m) :
    ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, (if ¬ (q ≠ r ∧ q ≠ s ∧ r ≠ s) then K (q * r * s) else 0) ≤
      3 * ∑ p ∈ S, ∑ t ∈ S, K (t * p ^ 2) := by
  have hpt : ∀ q r s : ℕ,
      (if ¬ (q ≠ r ∧ q ≠ s ∧ r ≠ s) then K (q * r * s) else 0) ≤
      (if q = r then K (q * r * s) else 0) +
      (if q = s then K (q * r * s) else 0) +
      (if r = s then K (q * r * s) else 0) := by
    intro q r s
    have hnn := hKnn (q * r * s)
    by_cases h1 : q = r <;> by_cases h2 : q = s <;> by_cases h3 : r = s <;>
      split_ifs at * <;> first | (exfalso; lia) | linarith
  have hle : ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, (if ¬ (q ≠ r ∧ q ≠ s ∧ r ≠ s) then K (q * r * s) else 0) ≤
      ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, ((if q = r then K (q * r * s) else 0) +
        (if q = s then K (q * r * s) else 0) + (if r = s then K (q * r * s) else 0)) :=
    Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => hpt q r s
  refine hle.trans (le_of_eq ?_)
  simp_rw [Finset.sum_add_distrib]
  have hA : ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, (if q = r then K (q * r * s) else 0) =
      ∑ p ∈ S, ∑ t ∈ S, K (t * p ^ 2) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.sum_comm]
    calc ∑ s ∈ S, ∑ r ∈ S, (if q = r then K (q * r * s) else 0)
        = ∑ s ∈ S, (if q ∈ S then K (q * q * s) else 0) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_ite_eq S q (fun r => K (q * r * s))
      _ = ∑ s ∈ S, K (s * q ^ 2) := Finset.sum_congr rfl fun s _ => by rw [ite_eq_left_iff.mpr (fun h => absurd hq h)]; congr 1; ring
  have hB : ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, (if q = s then K (q * r * s) else 0) =
      ∑ p ∈ S, ∑ t ∈ S, K (t * p ^ 2) := by
    refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_ite_eq S q (fun s => K (q * r * s)), ite_eq_left_iff.mpr (fun h => absurd hq h)]; congr 1; ring
  have hC : ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, (if r = s then K (q * r * s) else 0) =
      ∑ p ∈ S, ∑ t ∈ S, K (t * p ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_ite_eq S r (fun s => K (q * r * s)), ite_eq_left_iff.mpr (fun h => absurd hr h)]; congr 1; ring
  rw [hA, hB, hC]; ring

/-! ### 5.2 Shared Strip-Peeling Helper & `spEq` Congruence -/

private lemma spEq_congr_famCorePrincMass {k N : ℕ} {c : FiniteCellCert} {zs : ℝ}
    {sp sp1 : QrCertSpec} {f : FamilyWitness}
    (hsp : sp.qLo.WF ∧ sp.qHi.WF ∧ sp.rLo.WF ∧ sp.rHi.WF ∧ sp.trans.WF)
    (hsp1 : sp1.qLo.WF ∧ sp1.qHi.WF ∧ sp1.rLo.WF ∧ sp1.rHi.WF ∧ sp1.trans.WF)
    (heq : spEq sp sp1 = true) :
    famCorePrincMass k c N zs sp1 f = famCorePrincMass k c N zs sp f := by
  unfold spEq at heq; simp only [Bool.and_eq_true] at heq
  have hqL : sp.qLo.val = sp1.qLo.val := ratEq_val hsp.1 hsp1.1 heq.1.1.1.1.1
  have hqH : sp.qHi.val = sp1.qHi.val := ratEq_val hsp.2.1 hsp1.2.1 heq.1.1.1.1.2
  have hrL : sp.rLo.val = sp1.rLo.val := ratEq_val hsp.2.2.1 hsp1.2.2.1 heq.1.1.1.2
  have hrH : sp.rHi.val = sp1.rHi.val := ratEq_val hsp.2.2.2.1 hsp1.2.2.2.1 heq.1.1.2
  have htr : sp.trans.val = sp1.trans.val := ratEq_val hsp.2.2.2.2 hsp1.2.2.2.2 heq.2
  have htr_pos : sp.trans.isPos = sp1.trans.isPos := by
    have hiff : ∀ x : RatQ, x.WF → (x.isPos = true ↔ 0 < x.val) := by
      intro x hx; unfold RatQ.isPos RatQ.val
      simp only [Bool.and_eq_true, Nat.ble_eq, tm_bltInt_iff]
      constructor
      · intro h; exact div_pos (by exact_mod_cast h.1) (Nat.cast_pos.mpr hx)
      · intro h; refine ⟨?_, hx⟩
        have h1 : (0 : ℝ) < (x.num : ℝ) := (div_pos_iff.mp h).elim (fun h => h.1)
          (fun h => absurd h.2 (not_lt.mpr (Nat.cast_nonneg _)))
        exact_mod_cast h1
    cases h1 : sp.trans.isPos <;> cases h2 : sp1.trans.isPos
    · rfl
    · exfalso; have := (hiff _ hsp1.2.2.2.2).mp h2; rw [← htr] at this
      have := (hiff _ hsp.2.2.2.2).mpr this; rw [h1] at this; exact Bool.false_ne_true this
    · exfalso; have := (hiff _ hsp.2.2.2.2).mp h1; rw [htr] at this
      have := (hiff _ hsp1.2.2.2.2).mpr this; rw [h2] at this; exact Bool.false_ne_true this
    · rfl
  have hQ : famQSet N sp1 = famQSet N sp := by unfold famQSet swSharpPrimes swAllSharpPrimes; rw [hqL, hqH]
  have hE : effTransVal sp1 = effTransVal sp := by unfold effTransVal; rw [htr_pos, htr]
  have hR : swRPrimes N sp1 = swRPrimes N sp := by unfold swRPrimes swSharpPrimes swAllSharpPrimes; rw [hrL, hrH, hE]
  have hW : ∀ r, swRWeight sp1 r = swRWeight sp r := by intro r; unfold swRWeight; rw [hrH, hE]
  unfold famCorePrincMass; rw [hQ, hR]
  congr 1; refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hW r]

private lemma strip_peel_le (hGRH : CitedPremises.UpstreamGRHPremise)
    {k N fd : ℕ} {c : FiniteCellCert} {sp : QrCertSpec} {f : FamilyWitness}
    (hN2 : 2 ≤ N) (hsi : 0 < c.stepInv) (hbDen : 0 < c.bDen)
    (hz4 : 4 * c.stepInv ≤ c.zBin) (hy8 : 8 * c.stepInv ≤ c.yBin)
    (hLb : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hH : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (hfd : 0 < fd) (hz_le_qLo : ((⟨c.zBin, c.stepInv⟩ : RatQ).val) ≤ sp.qLo.val)
    (hrLo_eq_y : sp.rLo.val = ((⟨c.yBin, c.stepInv⟩ : RatQ).val))
    (hfw_le1 : ∀ s, famSWeight k f s ≤ 1)
    {lo hi : ℝ} {S_strip : Finset ℕ}
    (hS_sub : S_strip ⊆ (Finset.Ioc (Nat.floor (Real.exp lo)) (Nat.floor (Real.exp hi))).filter Nat.Prime)
    (zs : ℝ) :
    let bQ : RatQ := ⟨c.bNum, c.bDen⟩
    let zQ : RatQ := ⟨c.zBin, c.stepInv⟩
    let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
    let expansion : RatQ := match c.mode with | .quad => ⟨0, 1⟩ | .linear => ⟨1, 1000⟩
    let moment22 : ℤ := match c.mode with
      | .quad => 6 * betaMomentUpper18 yQ bQ 0 * 10000
      | .linear => 2 * primeMomentCeiling22 yQ
    let zrec22 := expNegHi22 zQ.num.toNat zQ.den
    let removal22 := if bleInt SW22 (2 * zrec22) then SW22 * 10
      else SW22 + ceilDiv (zrec22 * SW22) (SW22 - 2 * zrec22)
    (1 / ((fd : ℝ) * weightNormalizer c.mode (N : ℝ))) *
      ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S_strip,
        qRemoval zs q * swRWeight sp r * famSWeight k f s * swKernelMaj c N (q * r * s) ≤
      ((1 / (fd : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val * sumInvPrimesIoc lo hi)) *
        bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) := by
  intro bQ zQ yQ expansion moment22 zrec22 removal22
  have hzQ_wf : zQ.WF := hsi
  have hyQ_wf : yQ.WF := hsi
  have hzQ4 : 4 ≤ zQ.val := by
    dsimp [zQ]; unfold RatQ.val; dsimp only; rw [le_div_iff₀ (Nat.cast_pos.mpr hsi)]; exact_mod_cast hz4
  have hyQ8 : 8 ≤ yQ.val := by
    dsimp [yQ]; unfold RatQ.val; dsimp only; rw [le_div_iff₀ (Nat.cast_pos.mpr hsi)]; exact_mod_cast hy8
  have hb_pos : 0 < bQ.val := lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (by lia : 1 < N))) hLb
  have hWpos : 0 < weightNormalizer c.mode (N : ℝ) := weightNormalizer_pos c.mode (Nat.cast_pos.mpr (by lia))
  have hmom_nn : (0 : ℝ) ≤ (moment22 : ℝ) / (SW22 : ℝ) :=
    tm_moment22_nonneg hGRH hN2 hsi hbDen hy8 hLb hK
  have hrem_ge1 : (1 : ℝ) ≤ (removal22 : ℝ) / (SW22 : ℝ) := by
    obtain ⟨q0, hq0⟩ : ∃ q : ℕ, Real.exp zQ.val < (q : ℝ) :=
      ⟨Nat.floor (Real.exp zQ.val) + 1, by push_cast; exact Nat.lt_floor_add_one _⟩
    exact (tm_removal22_sound hzQ_wf hzQ4 zs hq0).2
  have hR_primes : ∀ r ∈ swRPrimes N sp, r.Prime ∧ Real.exp yQ.val < (r : ℝ) := by
    intro r hr
    have hrm := (mem_swSharpPrimes_log_iff (N := N)).mp hr
    refine ⟨hrm.1, ?_⟩
    rw [← hrLo_eq_y, ← Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hrm.1.pos)]
    exact hrm.2.2.1
  have hswap :
      (1 / ((fd : ℝ) * weightNormalizer c.mode (N : ℝ))) *
        ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S_strip,
          qRemoval zs q * swRWeight sp r * famSWeight k f s * swKernelMaj c N (q * r * s) =
      (1 / (fd : ℝ)) *
        ∑ q ∈ famQSet N sp, qRemoval zs q *
          ∑ s ∈ S_strip, famSWeight k f s *
            ((1 / weightNormalizer c.mode (N : ℝ)) *
              ∑ r ∈ swRPrimes N sp, swRWeight sp r * swKernelMaj c N ((q * s) * r)) := by
    rw [← one_div_mul_one_div, mul_assoc]; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    have hqrs : q * r * s = (q * s) * r := by ring
    rw [hqrs]; ring
  rw [hswap]
  have hq_le : ∀ q ∈ famQSet N sp,
      qRemoval zs q *
        ∑ s ∈ S_strip, famSWeight k f s *
          ((1 / weightNormalizer c.mode (N : ℝ)) *
            ∑ r ∈ swRPrimes N sp, swRWeight sp r * swKernelMaj c N ((q * s) * r)) ≤
      (1 / (q : ℝ)) *
        (sumInvPrimesIoc lo hi * bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) *
          ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val)) := by
    intro q hq
    have hqm := (mem_swSharpPrimes_log_iff (N := N)).mp hq
    have hq_gt_z : Real.exp zQ.val < (q : ℝ) :=
      (Real.exp_le_exp.mpr hz_le_qLo).trans_lt ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hqm.1.pos)).mp hqm.2.2.1)
    have hq_ge3 : 3 ≤ q := by
      have hq54 : (54 : ℝ) < (q : ℝ) := (exp4_ge_54.trans (Real.exp_le_exp.mpr hzQ4)).trans_lt hq_gt_z
      exact_mod_cast (by linarith : (3 : ℝ) ≤ (q : ℝ))
    have hqR_nn : 0 ≤ qRemoval zs q := qRemoval_nonneg zs hq_ge3
    have hqR_le : qRemoval zs q ≤ (removal22 : ℝ) / (SW22 : ℝ) :=
      (tm_removal22_sound hzQ_wf hzQ4 zs hq_gt_z).1
    have hs_le : ∀ s ∈ S_strip,
        famSWeight k f s *
          ((1 / weightNormalizer c.mode (N : ℝ)) *
            ∑ r ∈ swRPrimes N sp, swRWeight sp r * swKernelMaj c N ((q * s) * r)) ≤
        (1 / (s : ℝ)) * ((1 / (q : ℝ)) * bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val)) := by
      intro s hs
      have hs_pr : s.Prime := (Finset.mem_filter.mp (hS_sub hs)).2
      have hR_nn : 0 ≤ (1 / weightNormalizer c.mode (N : ℝ)) *
          ∑ r ∈ swRPrimes N sp, swRWeight sp r * swKernelMaj c N ((q * s) * r) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun r hr =>
          mul_nonneg (swRWeight_nonneg sp r)
            (swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos hqm.1.pos hs_pr.pos) (hR_primes r hr).1.pos) hH hK))
      have hdrop_s : famSWeight k f s * ((1 / weightNormalizer c.mode (N : ℝ)) *
            ∑ r ∈ swRPrimes N sp, swRWeight sp r * swKernelMaj c N ((q * s) * r)) ≤
          (1 / weightNormalizer c.mode (N : ℝ)) *
            ∑ r ∈ swRPrimes N sp, swRWeight sp r * swKernelMaj c N ((q * s) * r) :=
        mul_le_of_le_one_left hR_nn (hfw_le1 s)
      have hdrop_r : ∑ r ∈ swRPrimes N sp, swRWeight sp r * swKernelMaj c N ((q * s) * r) ≤
          ∑ r ∈ swRPrimes N sp, swKernelMaj c N ((q * s) * r) :=
        Finset.sum_le_sum fun r hr =>
          mul_le_of_le_one_left
            (swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos hqm.1.pos hs_pr.pos) (hR_primes r hr).1.pos) hH hK)
            (swRWeight_le_one sp r)
      have hmom := innerPrimeSum_le_moment22 hGRH hN2 (Nat.mul_pos hqm.1.pos hs_pr.pos) hLb hK hyQ_wf hyQ8 hR_primes
      dsimp only at hmom
      refine hdrop_s.trans ((mul_le_mul_of_nonneg_left hdrop_r (by positivity)).trans (hmom.trans (le_of_eq ?_)))
      dsimp only [bQ, moment22, expansion]
      push_cast; field_simp [(Nat.cast_pos.mpr hqm.1.pos).ne', (Nat.cast_pos.mpr hs_pr.pos).ne']
      cases c.mode <;> simp only []
    have hs_sum : ∑ s ∈ S_strip, (1 : ℝ) / (s : ℝ) ≤ sumInvPrimesIoc lo hi :=
      sum_inv_le_sumInvPrimesIoc hS_sub
    have hsr : ∑ s ∈ S_strip, famSWeight k f s *
          ((1 / weightNormalizer c.mode (N : ℝ)) *
            ∑ r ∈ swRPrimes N sp, swRWeight sp r * swKernelMaj c N ((q * s) * r)) ≤
        sumInvPrimesIoc lo hi *
          ((1 / (q : ℝ)) * bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val)) := by
      refine (Finset.sum_le_sum hs_le).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hs_sum (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hsr hqR_nn
    have h2 := mul_le_mul_of_nonneg_right hqR_le (show 0 ≤ sumInvPrimesIoc lo hi *
        ((1 / (q : ℝ)) * bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val)) by
      have : 0 ≤ sumInvPrimesIoc lo hi := Finset.sum_nonneg fun p _ => by positivity
      positivity)
    exact (h1.trans h2).trans (le_of_eq (by ring))
  have hq_sum : ∑ q ∈ famQSet N sp, (1 : ℝ) / (q : ℝ) ≤ sumInvPrimesIoc sp.qLo.val sp.qHi.val :=
    sum_inv_le_sumInvPrimesIoc (fun q hq => by
      unfold famQSet swSharpPrimes swAllSharpPrimes at hq; exact (Finset.mem_filter.mp hq).1)
  have htot : ∑ q ∈ famQSet N sp, qRemoval zs q *
        ∑ s ∈ S_strip, famSWeight k f s *
          ((1 / weightNormalizer c.mode (N : ℝ)) *
            ∑ r ∈ swRPrimes N sp, swRWeight sp r * swKernelMaj c N ((q * s) * r)) ≤
      sumInvPrimesIoc sp.qLo.val sp.qHi.val *
        (sumInvPrimesIoc lo hi * bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) *
          ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val)) := by
    refine (Finset.sum_le_sum hq_le).trans ?_
    rw [← Finset.sum_mul]
    have hsi_nn : 0 ≤ sumInvPrimesIoc lo hi := Finset.sum_nonneg fun p _ => by positivity
    exact mul_le_mul_of_nonneg_right hq_sum (by positivity)
  exact (mul_le_mul_of_nonneg_left htot (by positivity)).trans (le_of_eq (by ring))

/-- Pure `SW22` strip contribution of one pair `(f0, f1)`, matching `groupSmoothedMass18WithF1`'s `foldl` step. -/
def pairStripTerm22 (k : ℕ) (top : RatQ) (pr : FamilyWitness × FamilyWitness) : ℤ :=
  let f0 := pr.1; let f1 := pr.2
  let qi := fwQrIdx f0; let fd0 := fwFacDen f0; let fd1 := fwFacDen f1
  match (qrTreeOfChunk k).get qi, envLookupBMax k (fwSWinIdx f0), envLookupBMax k (fwSWinIdx f1) with
  | some (sp, _), some (w0, _, _), some (w1, _, _) =>
    let st1 := harmonicsHi22 (w0.2.1.sub w0.2.2.2.1) w0.2.1
    let st2 :=
      if !sp.trans.isPos && RatQ.lt w0.2.2.1 ((top.sub sp.qLo).sub sp.rLo) then
        harmonicsHi22 w0.2.2.1 (w0.2.2.1.add w0.2.2.2.2)
      else 0
    let qm22 := harmonicsHi22 sp.qLo sp.qHi
    let term0 := ceilDiv (mulHi22 qm22 (st1 + st2)) (fd0 : ℤ)
    let term1 :=
      if !sp.trans.isPos then
        let st1F1 := harmonicsHi22 (w1.2.1.sub w1.2.2.2.1) w1.2.1
        ceilDiv (mulHi22 qm22 st1F1) (fd1 : ℤ)
      else 0
    term0 + term1
  | _, _, _ => SW22 * 100

private lemma stripsRaw22_foldl_eq_sum (k : ℕ) (top : RatQ) :
    ∀ (ps : List (FamilyWitness × FamilyWitness)) (acc : ℤ),
      ps.foldl (fun (acc : ℤ) (pr : FamilyWitness × FamilyWitness) =>
        let f0 := pr.1; let f1 := pr.2
        let qi := fwQrIdx f0; let fd0 := fwFacDen f0; let fd1 := fwFacDen f1
        match (qrTreeOfChunk k).get qi, envLookupBMax k (fwSWinIdx f0), envLookupBMax k (fwSWinIdx f1) with
        | some (sp, _), some (w0, _, _), some (w1, _, _) =>
          let st1 := harmonicsHi22 (w0.2.1.sub w0.2.2.2.1) w0.2.1
          let st2 :=
            if !sp.trans.isPos && RatQ.lt w0.2.2.1 ((top.sub sp.qLo).sub sp.rLo) then
              harmonicsHi22 w0.2.2.1 (w0.2.2.1.add w0.2.2.2.2)
            else 0
          let qm22 := harmonicsHi22 sp.qLo sp.qHi
          let term0 := ceilDiv (mulHi22 qm22 (st1 + st2)) (fd0 : ℤ)
          let term1 :=
            if !sp.trans.isPos then
              let st1F1 := harmonicsHi22 (w1.2.1.sub w1.2.2.2.1) w1.2.1
              ceilDiv (mulHi22 qm22 st1F1) (fd1 : ℤ)
            else 0
          acc + term0 + term1
        | _, _, _ => acc + SW22 * 100) acc =
      acc + (ps.map (pairStripTerm22 k top)).sum
  | [], acc => by simp
  | pr :: rest, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hstep : (match (qrTreeOfChunk k).get (fwQrIdx pr.1), envLookupBMax k (fwSWinIdx pr.1), envLookupBMax k (fwSWinIdx pr.2) with
      | some (sp, _), some (w0, _, _), some (w1, _, _) =>
        let st1 := harmonicsHi22 (w0.2.1.sub w0.2.2.2.1) w0.2.1
        let st2 :=
          if !sp.trans.isPos && RatQ.lt w0.2.2.1 ((top.sub sp.qLo).sub sp.rLo) then
            harmonicsHi22 w0.2.2.1 (w0.2.2.1.add w0.2.2.2.2)
          else 0
        let qm22 := harmonicsHi22 sp.qLo sp.qHi
        let term0 := ceilDiv (mulHi22 qm22 (st1 + st2)) (fwFacDen pr.1 : ℤ)
        let term1 :=
          if !sp.trans.isPos then
            let st1F1 := harmonicsHi22 (w1.2.1.sub w1.2.2.2.1) w1.2.1
            ceilDiv (mulHi22 qm22 st1F1) (fwFacDen pr.2 : ℤ)
          else 0
        acc + term0 + term1
      | _, _, _ => acc + SW22 * 100) = acc + pairStripTerm22 k top pr := by
      dsimp only [pairStripTerm22]
      cases (qrTreeOfChunk k).get (fwQrIdx pr.1) with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨sp, mp⟩
        cases envLookupBMax k (fwSWinIdx pr.1) with
        | none => rfl
        | some p2 =>
          rcases p2 with ⟨w0, ci0, md0⟩
          cases envLookupBMax k (fwSWinIdx pr.2) with
          | none => rfl
          | some p3 =>
            rcases p3 with ⟨w1, ci1, md1⟩
            exact Int.add_assoc _ _ _
    rw [hstep, stripsRaw22_foldl_eq_sum k top rest (acc + pairStripTerm22 k top pr), Int.add_assoc]

/-! ### 5.3 Per-Pair Decomposition (`oneMed` and `zeroMed`) -/

private lemma swKernelMaj_zero_of_log_gt_top {c : FiniteCellCert} {N q r s : ℕ}
    (hN2 : 2 ≤ N) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hLb : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hH : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (hgt : ((⟨c.bNum, c.bDen⟩ : RatQ).val) + (match c.mode with | .quad => (0 : ℝ) | .linear => 1 / 1000) <
      Real.log (q : ℝ) + Real.log (r : ℝ) + Real.log (s : ℝ)) :
    swKernelMaj c N (q * r * s) = 0 := by
  refine swKernelMaj_eq_zero_of_gt_top hN2 (Nat.mul_pos (Nat.mul_pos hq hr) hs) hK hH ?_
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by lia : 0 < N)
  have hlog : Real.log ((q * r * s : ℕ) : ℝ) = Real.log (q : ℝ) + Real.log (r : ℝ) + Real.log (s : ℝ) := by
    push_cast
    rw [Real.log_mul (mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne') (Nat.cast_ne_zero.mpr hr.ne')) (Nat.cast_ne_zero.mpr hs.ne'),
        Real.log_mul (Nat.cast_ne_zero.mpr hq.ne') (Nat.cast_ne_zero.mpr hr.ne')]
  rw [← Real.exp_log hNR, ← Real.exp_add]
  have hsum : Real.log (N : ℝ) + (match c.mode with | .quad => (0 : ℝ) | .linear => (1 / 1000 : ℝ)) <
      Real.log ((q * r * s : ℕ) : ℝ) := by
    rw [hlog]; unfold RatQ.val at hgt; dsimp only at hgt; simp only [Int.cast_natCast] at hgt; linarith
  exact (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hq hr) hs))).mp hsum

private lemma prime_le_2N_of_swKernelMaj_ne_zero {c : FiniteCellCert} {N q r s : ℕ}
    (hN2 : 2 ≤ N) (hq : 2 ≤ q) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hH : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (hne : swKernelMaj c N (q * r * s) ≠ 0) :
    q ≤ 2 * N ∧ r ≤ 2 * N ∧ s ≤ 2 * N := by
  have hle : q * r * s ≤ 2 * N := by
    by_contra hgt; push Not at hgt
    exact hne (swKernelMaj_eq_zero_of_gt_2N hN2 hgt hK hH)
  have h1 : q ≤ q * r * s := (Nat.le_mul_of_pos_right q (by lia)).trans (Nat.le_mul_of_pos_right _ (by lia))
  have h2 : r ≤ q * r * s := (Nat.le_mul_of_pos_left r (by lia)).trans (Nat.le_mul_of_pos_right _ (by lia))
  have h3 : s ≤ q * r * s := Nat.le_mul_of_pos_left s (Nat.mul_pos (by lia) (by lia))
  exact ⟨h1.trans hle, h2.trans hle, h3.trans hle⟩

private lemma pair_strip_int_le (hGRH : CitedPremises.UpstreamGRHPremise)
    {k fd0 fd1 : ℕ} {top : RatQ} {sp : QrCertSpec} {mp : ℕ} {w0 w1 : EnvWin} {ci0 md0 ci1 md1 : ℕ}
    {f0 f1 : FamilyWitness}
    (hqr : (qrTreeOfChunk k).get (fwQrIdx f0) = some (sp, mp))
    (hw0 : envLookupBMax k (fwSWinIdx f0) = some (w0, ci0, md0))
    (hw1 : envLookupBMax k (fwSWinIdx f1) = some (w1, ci1, md1))
    (hfd0_eq : fwFacDen f0 = fd0) (hfd1_eq : fwFacDen f1 = fd1)
    (hfd0 : 0 < fd0) (hfd1 : 0 < fd1)
    (hsp_wf : sp.qLo.WF ∧ sp.qHi.WF ∧ sp.rLo.WF ∧ sp.rHi.WF)
    (hw0_wf : w0.2.1.WF ∧ w0.2.2.1.WF ∧ w0.2.2.2.1.WF ∧ w0.2.2.2.2.WF)
    (hw1_wf : w1.2.1.WF ∧ w1.2.2.1.WF ∧ w1.2.2.2.1.WF ∧ w1.2.2.2.2.WF)
    (hqLo32 : (32 / 10 : ℝ) ≤ sp.qLo.val) (hqHi10k : sp.qHi.val ≤ 10000)
    (hw0_sub32 : (32 / 10 : ℝ) ≤ (w0.2.1.sub w0.2.2.2.1).val)
    (hw0_le : w0.2.1.val ≤ w0.2.2.1.val) (hw0_whi_nn : 0 ≤ w0.2.2.2.2.val)
    (hw0_add10k : (w0.2.2.1.add w0.2.2.2.2).val ≤ 10000)
    (hw1_sub32 : (32 / 10 : ℝ) ≤ (w1.2.1.sub w1.2.2.2.1).val) (hw1_a10k : w1.2.1.val ≤ 10000)
    (hrLo32 : (32 / 10 : ℝ) ≤ w0.2.2.1.val) :
    let st2Cond := !sp.trans.isPos && RatQ.lt w0.2.2.1 ((top.sub sp.qLo).sub sp.rLo)
    (1 / (fd0 : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val *
        (sumInvPrimesIoc (w0.2.1.val - w0.2.2.2.1.val) w0.2.1.val +
          if st2Cond = true then sumInvPrimesIoc w0.2.2.1.val (w0.2.2.1.val + w0.2.2.2.2.val) else 0)) +
    (if sp.trans.isPos = false then
      (1 / (fd1 : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val *
        sumInvPrimesIoc (w1.2.1.val - w1.2.2.2.1.val) w1.2.1.val)
     else 0) ≤
    (pairStripTerm22 k top (f0, f1) : ℝ) / (SW22 : ℝ) := by
  intro st2Cond
  have hS := tm_SW22_pos
  unfold pairStripTerm22
  simp only [hqr, hw0, hw1, hfd0_eq, hfd1_eq]
  have hqm := tm_sum_inv_primes_Ioc_le_harmonicsHi22 hGRH hsp_wf.1 hsp_wf.2.1 hqLo32 hqHi10k
  have hw0_a10k : w0.2.1.val ≤ 10000 := by
    have ha := RatQ.add_val hw0_wf.2.1 hw0_wf.2.2.2; linarith
  have hst1_wf := RatQ.sub_wf w0.2.1 w0.2.2.2.1
  have hst1_val := RatQ.sub_val hw0_wf.1 hw0_wf.2.2.1
  have hst1 := tm_sum_inv_primes_Ioc_le_harmonicsHi22 hGRH hst1_wf hw0_wf.1 hw0_sub32 hw0_a10k
  rw [hst1_val] at hst1
  have hst2_le : (if st2Cond = true then sumInvPrimesIoc w0.2.2.1.val (w0.2.2.1.val + w0.2.2.2.2.val) else 0) ≤
      ((if st2Cond = true then harmonicsHi22 w0.2.2.1 (w0.2.2.1.add w0.2.2.2.2) else 0 : ℤ) : ℝ) / (SW22 : ℝ) := by
    split_ifs with hst
    · have hadd_wf := RatQ.add_wf w0.2.2.1 w0.2.2.2.2
      have hadd_val := RatQ.add_val hw0_wf.2.1 hw0_wf.2.2.2
      have h := tm_sum_inv_primes_Ioc_le_harmonicsHi22 hGRH hw0_wf.2.1 hadd_wf hrLo32 hw0_add10k
      rw [hadd_val] at h; exact h.1
    · simp
  have hsumI0_nn : 0 ≤ sumInvPrimesIoc (w0.2.1.val - w0.2.2.2.1.val) w0.2.1.val +
      if st2Cond = true then sumInvPrimesIoc w0.2.2.1.val (w0.2.2.1.val + w0.2.2.2.2.val) else 0 := by
    have h1 : 0 ≤ sumInvPrimesIoc (w0.2.1.val - w0.2.2.2.1.val) w0.2.1.val := Finset.sum_nonneg fun p _ => by positivity
    have h2 : 0 ≤ if st2Cond = true then sumInvPrimesIoc w0.2.2.1.val (w0.2.2.1.val + w0.2.2.2.2.val) else 0 := by
      split_ifs
      · exact Finset.sum_nonneg fun p _ => by positivity
      · exact le_rfl
    linarith
  have hterm0 : (1 / (fd0 : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val *
        (sumInvPrimesIoc (w0.2.1.val - w0.2.2.2.1.val) w0.2.1.val +
          if st2Cond = true then sumInvPrimesIoc w0.2.2.1.val (w0.2.2.1.val + w0.2.2.2.2.val) else 0)) ≤
      (ceilDiv (mulHi22 (harmonicsHi22 sp.qLo sp.qHi)
        (harmonicsHi22 (w0.2.1.sub w0.2.2.2.1) w0.2.1 +
          if st2Cond = true then harmonicsHi22 w0.2.2.1 (w0.2.2.1.add w0.2.2.2.2) else 0)) (fd0 : ℤ) : ℝ) / (SW22 : ℝ) := by
    have hp := mulHi22_sound (Finset.sum_nonneg fun p _ => by positivity) hsumI0_nn hqm.1
      ((add_le_add hst1.1 hst2_le).trans (le_of_eq (by rw [← add_div, ← Int.cast_add])))
    have hc := tm_div_le_ceilDiv (mulHi22 (harmonicsHi22 sp.qLo sp.qHi)
        (harmonicsHi22 (w0.2.1.sub w0.2.2.2.1) w0.2.1 +
          if st2Cond = true then harmonicsHi22 w0.2.2.1 (w0.2.2.1.add w0.2.2.2.2) else 0))
      (by exact_mod_cast hfd0 : (0 : ℤ) < (fd0 : ℤ))
    have hc' := div_le_div_of_nonneg_right hc hS.le
    push_cast at hc'
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans (le_trans (le_of_eq ?_) hc')
    ring
  have hterm1 : (if sp.trans.isPos = false then
        (1 / (fd1 : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val *
          sumInvPrimesIoc (w1.2.1.val - w1.2.2.2.1.val) w1.2.1.val) else 0) ≤
      ((if !sp.trans.isPos = true then
          ceilDiv (mulHi22 (harmonicsHi22 sp.qLo sp.qHi) (harmonicsHi22 (w1.2.1.sub w1.2.2.2.1) w1.2.1)) (fd1 : ℤ)
        else 0 : ℤ) : ℝ) / (SW22 : ℝ) := by
    cases htp : sp.trans.isPos with
    | true => simp
    | false =>
      simp only [↓reduceIte]
      have hs1_wf := RatQ.sub_wf w1.2.1 w1.2.2.2.1
      have hs1_val := RatQ.sub_val hw1_wf.1 hw1_wf.2.2.1
      have hs1 := tm_sum_inv_primes_Ioc_le_harmonicsHi22 hGRH hs1_wf hw1_wf.1 hw1_sub32 hw1_a10k
      rw [hs1_val] at hs1
      have hp := mulHi22_sound (Finset.sum_nonneg fun p _ => by positivity)
        (Finset.sum_nonneg fun p _ => by positivity) hqm.1 hs1.1
      have hc := tm_div_le_ceilDiv (mulHi22 (harmonicsHi22 sp.qLo sp.qHi) (harmonicsHi22 (w1.2.1.sub w1.2.2.2.1) w1.2.1))
        (by exact_mod_cast hfd1 : (0 : ℤ) < (fd1 : ℤ))
      have hc' := div_le_div_of_nonneg_right hc hS.le
      push_cast at hc'
      refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans (le_trans (le_of_eq ?_) hc')
      ring
  rw [Int.cast_add, add_div]
  exact add_le_add hterm0 hterm1

private lemma famCorePrincMass_pair_oneMed_le (hGRH : CitedPremises.UpstreamGRHPremise)
    {k N : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    {f0 f1 : FamilyWitness} {sp sp1 : QrCertSpec} {mp mp1 : ℕ}
    {w0 w1 : EnvWin} {ci0 md0 ci1 md1 : ℕ}
    (hN2 : 2 ≤ N) (hsi : 0 < c.stepInv) (hbDen : 0 < c.bDen)
    (hz4 : 4 * c.stepInv ≤ c.zBin) (hy8 : 8 * c.stepInv ≤ c.yBin)
    (hcut_z : c.zBin ≤ (g.cap - 1) / 3)
    (hLb : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hH : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (hqr0 : (qrTreeOfChunk k).get (fwQrIdx f0) = some (sp, mp))
    (hqr1 : (qrTreeOfChunk k).get (fwQrIdx f1) = some (sp1, mp1))
    (hw0 : envLookupBMax k (fwSWinIdx f0) = some (w0, ci0, md0))
    (hw1 : envLookupBMax k (fwSWinIdx f1) = some (w1, ci1, md1))
    (hpair : checkFamPair k c g f0 f1 = true)
    (he0 : checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g f0 = true)
    (he1 : checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g f1 = true)
    (hbnd : RatQ.le sp.qHi (RatQ.ofNat 10000) = true ∧ RatQ.le sp.rHi (RatQ.ofNat 10000) = true ∧
      RatQ.le (w0.2.2.1.add w0.2.2.2.2) (RatQ.ofNat 10000) = true ∧ RatQ.le w1.2.1 (RatQ.ofNat 10000) = true)
    (hnotZ : ratEq sp.qLo ⟨c.yBin, c.stepInv⟩ = false)
    (zs : ℝ) :
    let bQ : RatQ := ⟨c.bNum, c.bDen⟩
    let zQ : RatQ := ⟨c.zBin, c.stepInv⟩
    let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
    let expansion : RatQ := match c.mode with | .quad => ⟨0, 1⟩ | .linear => ⟨1, 1000⟩
    let top := bQ.add expansion
    let moment22 : ℤ := match c.mode with
      | .quad => 6 * betaMomentUpper18 yQ bQ 0 * 10000
      | .linear => 2 * primeMomentCeiling22 yQ
    let zrec22 := expNegHi22 zQ.num.toNat zQ.den
    let removal22 := if bleInt SW22 (2 * zrec22) then SW22 * 10
      else SW22 + ceilDiv (zrec22 * SW22) (SW22 - 2 * zrec22)
    let P_Y := (Finset.Ioc (Nat.floor (Real.exp yQ.val)) (2 * N)).filter Nat.Prime
    famCorePrincMass k c N zs sp f0 + famCorePrincMass k c N zs sp1 f1 ≤
      (1 / 2 : ℝ) * ((1 / weightNormalizer c.mode (N : ℝ)) *
        ∑ q ∈ famQSet N sp, qRemoval zs q *
          ∑ r ∈ P_Y, ∑ s ∈ P_Y.filter (fun s => r < s), swKernelMaj c N (q * r * s)) +
      (1 / 4 : ℝ) * ((1 / weightNormalizer c.mode (N : ℝ)) *
        ∑ q ∈ famQSet N sp, qRemoval zs q * ∑ p ∈ P_Y, swKernelMaj c N (q * p ^ 2)) +
      ((pairStripTerm22 k top (f0, f1) : ℝ) / (SW22 : ℝ)) *
        bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) := by
  intro bQ zQ yQ expansion top moment22 zrec22 removal22 P_Y
  have hWpos : 0 < weightNormalizer c.mode (N : ℝ) := weightNormalizer_pos c.mode (Nat.cast_pos.mpr (by lia))
  have hbQ_wf : bQ.WF := hbDen
  have hzQ_wf : zQ.WF := hsi
  have hyQ_wf : yQ.WF := hsi
  have hcutQ_wf : (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).WF := hsi
  have hexp_wf : expansion.WF := by dsimp [expansion]; cases c.mode <;> unfold RatQ.WF <;> decide
  have htop_wf : top.WF := RatQ.add_wf bQ expansion
  have htop_val : top.val = bQ.val + expansion.val := RatQ.add_val hbQ_wf hexp_wf
  have hexp_val : expansion.val = match c.mode with | .quad => (0 : ℝ) | .linear => 1 / 1000 := by
    dsimp [expansion]; cases c.mode <;> unfold RatQ.val <;> norm_num
  have hsp_ok := checkFamDecompExtra_okSp hqr0 he0
  have hsp1_ok := checkFamDecompExtra_okSp hqr1 he1
  have hsp_wf : sp.qLo.WF ∧ sp.qHi.WF ∧ sp.rLo.WF ∧ sp.rHi.WF ∧ sp.trans.WF :=
    ⟨RatQ.wf_of_isPos hsp_ok.1, RatQ.wf_of_isPos hsp_ok.2.1, RatQ.wf_of_isPos hsp_ok.2.2.1,
     RatQ.wf_of_isPos hsp_ok.2.2.2.1, RatQ.wf_of_isNonneg hsp_ok.2.2.2.2.1⟩
  have hsp1_wf : sp1.qLo.WF ∧ sp1.qHi.WF ∧ sp1.rLo.WF ∧ sp1.rHi.WF ∧ sp1.trans.WF :=
    ⟨RatQ.wf_of_isPos hsp1_ok.1, RatQ.wf_of_isPos hsp1_ok.2.1, RatQ.wf_of_isPos hsp1_ok.2.2.1,
     RatQ.wf_of_isPos hsp1_ok.2.2.2.1, RatQ.wf_of_isNonneg hsp1_ok.2.2.2.2.1⟩
  have hw0_ex := checkEnvCutLo_spec hcutQ_wf hw0 (checkFamDecompExtra_sWin he0)
  have hw1_ex := checkEnvCutLo_spec hcutQ_wf hw1 (checkFamDecompExtra_sWin he1)
  -- Unpack `checkFamPair`
  unfold checkFamPair at hpair
  simp only [hqr0, hqr1] at hpair
  have hsp_eq : spEq sp sp1 = true := by
    by_contra hf; have h1 : spEq sp sp1 = false := by cases h2 : spEq sp sp1 <;> simp_all
    simp [h1] at hpair
  simp only [hsp_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotZ] at hpair
  have hfd_ok : fwFacDen f0 = 4 ∧ fwFacDen f1 = 2 := by
    by_contra hne
    have hbad : (fwFacDen f0 != 4 || fwFacDen f1 != 2) = true := by
      simp only [Bool.or_eq_true, bne_iff_ne]; tauto
    simp [hbad] at hpair
  simp only [hfd_ok.1, hfd_ok.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hw0, hw1,
    Bool.and_eq_true] at hpair
  rcases hpair with ⟨⟨⟨⟨⟨⟨⟨_hokB, hok0⟩, hokT⟩, hok1a_raw⟩, _hok1b⟩, hokPos⟩, _hcv0⟩, _hcv1⟩
  -- Rewrite `sp1` to `sp` in `famCorePrincMass`
  rw [spEq_congr_famCorePrincMass hsp_wf hsp1_wf hsp_eq]
  have hrLo_y : sp.rLo.val = yQ.val := ratEq_val hsp_wf.2.2.1 hyQ_wf hokT.1.1
  have hw0_a : w0.2.1.val = sp.rLo.val := ratEq_val hw0_ex.2.1 hsp_wf.2.2.1 hok0.1.1.1
  have hw0_b : w0.2.2.1.val = sp.rHi.val := ratEq_val hw0_ex.2.2.1 hsp_wf.2.2.2.1 hok0.1.1.2
  have hz_le_qLo : zQ.val ≤ sp.qLo.val := (RatQ.le_iff hzQ_wf hsp_wf.1).mp hokT.2.1.1
  have htCut_le : (top.val - sp.qLo.val) / 2 ≤ sp.rHi.val := by
    have h := (RatQ.le_iff (RatQ.div_wf (top.sub sp.qLo) (RatQ.ofNat 2)) hsp_wf.2.2.2.1).mp hokT.1.2
    rw [RatQ.div_val (RatQ.sub_wf top sp.qLo) (RatQ.ofNat_wf 2) (by decide),
        RatQ.sub_val htop_wf hsp_wf.1, RatQ.ofNat_val] at h
    simpa using h
  have hw0_pos := hokPos.1
  have hw1_pos := hokPos.2
  unfold checkWinPos at hw0_pos hw1_pos; simp only [Bool.and_eq_true] at hw0_pos hw1_pos
  have hw0_le : w0.2.1.val ≤ w0.2.2.1.val := (RatQ.le_iff hw0_ex.2.1 hw0_ex.2.2.1).mp hw0_pos.1.1.2
  have hw0_wHi_pos : 0 < w0.2.2.2.2.val := by
    unfold RatQ.val; exact div_pos (by exact_mod_cast RatQ.num_pos_of_isPos hw0_pos.2) (Nat.cast_pos.mpr hw0_ex.2.2.2.2.1)
  have hw1_wLo_pos : 0 < w1.2.2.2.1.val := by
    unfold RatQ.val; exact div_pos (by exact_mod_cast RatQ.num_pos_of_isPos hw1_pos.1.2) (Nat.cast_pos.mpr hw1_ex.2.2.2.1)
  have hz4R : (4 : ℝ) ≤ zQ.val := by
    dsimp [zQ]; unfold RatQ.val; dsimp only; rw [le_div_iff₀ (Nat.cast_pos.mpr hsi)]; exact_mod_cast hz4
  have hy8R : (8 : ℝ) ≤ yQ.val := by
    dsimp [yQ]; unfold RatQ.val; dsimp only; rw [le_div_iff₀ (Nat.cast_pos.mpr hsi)]; exact_mod_cast hy8
  have hcut_ge4 : (4 : ℝ) ≤ (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).val := by
    have : zQ.val ≤ (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).val := by
      dsimp [zQ]; unfold RatQ.val; dsimp only; exact div_le_div_of_nonneg_right (by exact_mod_cast hcut_z) (Nat.cast_nonneg _)
    linarith
  have hfw0_le1 : ∀ s, famSWeight k f0 s ≤ 1 := fun s => by
    unfold famSWeight; simp only [hw0]; exact tm_trapezoidWindow_le_one _ _ _ _ _
  have hfw1_le1 : ∀ s, famSWeight k f1 s ≤ 1 := fun s => by
    unfold famSWeight; simp only [hw1]; exact tm_trapezoidWindow_le_one _ _ _ _ _
  have hfamS0_eq : famSSet k N f0 = swTrapPrimes N w0.2.1.val w0.2.2.1.val w0.2.2.2.1.val w0.2.2.2.2.val := by
    unfold famSSet; rw [hw0]
  have hfamS1_eq : famSSet k N f1 = swTrapPrimes N w1.2.1.val w1.2.2.1.val w1.2.2.2.1.val w1.2.2.2.2.val := by
    unfold famSSet; rw [hw1]
  have hq3 : ∀ q ∈ famQSet N sp, 3 ≤ q := fun q hq => by
    have hqm := (mem_swSharpPrimes_log_iff (N := N)).mp hq
    have hq54 : (54 : ℝ) < (q : ℝ) := (exp4_ge_54.trans (Real.exp_le_exp.mpr (by linarith))).trans_lt
      ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hqm.1.pos)).mp hqm.2.2.1)
    exact_mod_cast (by linarith : (3 : ℝ) ≤ (q : ℝ))
  -- Split `f0` into: lower strip (`log s ≤ yQ`), upper strip (`!trans ∧ rHi < log s`), and core (`log s > yQ` and `trans ∨ log s ≤ rHi`)
  -- Split `f1` into: lower strip (`!trans ∧ log s ≤ rHi`) and core (`log s > rHi`)
  set st2Cond := !sp.trans.isPos && RatQ.lt w0.2.2.1 ((top.sub sp.qLo).sub sp.rLo)
  set S0_lo := (famSSet k N f0).filter (fun s : ℕ => Real.log (s : ℝ) ≤ w0.2.1.val)
  set S0_hi := (famSSet k N f0).filter (fun s : ℕ => sp.trans.isPos = false ∧ w0.2.2.1.val < Real.log (s : ℝ))
  set S0_core := (famSSet k N f0).filter (fun s : ℕ => w0.2.1.val < Real.log (s : ℝ) ∧
    (sp.trans.isPos = true ∨ Real.log (s : ℝ) ≤ w0.2.2.1.val))
  set S1_lo := (famSSet k N f1).filter (fun s : ℕ => sp.trans.isPos = false ∧ Real.log (s : ℝ) ≤ w1.2.1.val)
  set S1_core := (famSSet k N f1).filter (fun s : ℕ => sp.rHi.val < Real.log (s : ℝ))
  have hsplit_f0 : ∀ q ∈ famQSet N sp, ∀ r ∈ swRPrimes N sp,
      ∑ s ∈ famSSet k N f0, qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) =
        (∑ s ∈ S0_lo, qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s)) +
        (∑ s ∈ S0_hi, qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s)) +
        (∑ s ∈ S0_core, qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s)) := by
    intro q _ r _
    dsimp only [S0_lo, S0_hi, S0_core]
    simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    cases htp : sp.trans.isPos with
    | true =>
      by_cases h1 : Real.log (s : ℝ) ≤ w0.2.1.val
      · have h1' : ¬ w0.2.1.val < Real.log (s : ℝ) := not_lt.mpr h1
        simp [h1, h1']
      · have h1' : w0.2.1.val < Real.log (s : ℝ) := lt_of_not_ge h1
        simp [h1, h1']
    | false =>
      by_cases h1 : Real.log (s : ℝ) ≤ w0.2.1.val
      · have h1' : ¬ w0.2.1.val < Real.log (s : ℝ) := not_lt.mpr h1
        have h2' : ¬ w0.2.2.1.val < Real.log (s : ℝ) := not_lt.mpr (h1.trans hw0_le)
        simp [h1, h1', h2']
      · have h1' : w0.2.1.val < Real.log (s : ℝ) := lt_of_not_ge h1
        by_cases h2 : Real.log (s : ℝ) ≤ w0.2.2.1.val
        · have h2' : ¬ w0.2.2.1.val < Real.log (s : ℝ) := not_lt.mpr h2
          simp [h1, h1', h2, h2']
        · have h2' : w0.2.2.1.val < Real.log (s : ℝ) := lt_of_not_ge h2
          simp [h1, h1', h2, h2']
  have hsplit_f1 : ∀ q ∈ famQSet N sp, ∀ r ∈ swRPrimes N sp,
      ∑ s ∈ famSSet k N f1, qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s) =
        (∑ s ∈ S1_lo, qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s)) +
        (∑ s ∈ S1_core, qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s)) := by
    intro q _ r _
    dsimp only [S1_lo, S1_core]
    simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsm := (mem_swSharpPrimes_log_iff (N := N)).mp (hfamS1_eq ▸ hs)
    have hok1a := hok1a_raw
    cases htp : sp.trans.isPos with
    | true =>
      simp only [htp, ↓reduceIte, Bool.and_eq_true] at hok1a
      have hlo_eq : w1.2.1.val - w1.2.2.2.1.val = sp.rHi.val := by
        rw [← RatQ.sub_val hw1_ex.2.1 hw1_ex.2.2.2.1]
        exact ratEq_val (RatQ.sub_wf w1.2.1 w1.2.2.2.1) hsp_wf.2.2.2.1 hok1a.1
      have hgt : sp.rHi.val < Real.log (s : ℝ) := by linarith [hsm.2.2.1]
      simp [hgt]
    | false =>
      simp only [htp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok1a
      have hw1_a : w1.2.1.val = sp.rHi.val := ratEq_val hw1_ex.2.1 hsp_wf.2.2.2.1 hok1a.1
      rw [hw1_a]
      by_cases h1 : Real.log (s : ℝ) ≤ sp.rHi.val
      · have h2 : ¬ sp.rHi.val < Real.log (s : ℝ) := not_lt.mpr h1
        simp [h1, h2]
      · have h2 : sp.rHi.val < Real.log (s : ℝ) := lt_of_not_ge h1
        simp [h1, h2]
  -- Bound the core sum of `f0` + `f1` by `(1/2) * sharpOneMed + (1/4) * repeat`
  have hcore_le :
      (1 / ((4 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
        ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_core,
          qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
      (1 / ((2 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
        ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_core,
          qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s) ≤
      (1 / 2 : ℝ) * ((1 / weightNormalizer c.mode (N : ℝ)) *
        ∑ q ∈ famQSet N sp, qRemoval zs q *
          ∑ r ∈ P_Y, ∑ s ∈ P_Y.filter (fun s => r < s), swKernelMaj c N (q * r * s)) +
      (1 / 4 : ℝ) * ((1 / weightNormalizer c.mode (N : ℝ)) *
        ∑ q ∈ famQSet N sp, qRemoval zs q * ∑ p ∈ P_Y, swKernelMaj c N (q * p ^ 2)) := by
    have hfactor : ∀ q ∈ famQSet N sp,
        (1 / 4 : ℝ) * ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_core,
            swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
        (1 / 2 : ℝ) * ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_core,
            swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s) ≤
        (1 / 2 : ℝ) * ∑ r ∈ P_Y, ∑ s ∈ P_Y.filter (fun s => r < s), swKernelMaj c N (q * r * s) +
        (1 / 4 : ℝ) * ∑ p ∈ P_Y, swKernelMaj c N (q * p ^ 2) := by
      intro q hq
      have hqm := (mem_swSharpPrimes_log_iff (N := N)).mp hq
      let W0 : ℕ → ℕ → ℝ := fun r s =>
        (if r ∈ swRPrimes N sp ∧ s ∈ S0_core then (1 / 4 : ℝ) * swRWeight sp r * famSWeight k f0 s else 0) +
        (if r ∈ swRPrimes N sp ∧ s ∈ S1_core then (1 / 2 : ℝ) * swRWeight sp r * famSWeight k f1 s else 0)
      have hsum_eq :
          (1 / 4 : ℝ) * ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_core,
              swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
          (1 / 2 : ℝ) * ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_core,
              swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s) =
          ∑ r ∈ P_Y, ∑ s ∈ P_Y, W0 r s * swKernelMaj c N (q * r * s) := by
        have hlift : ∀ (S_s : Finset ℕ) (coef : ℝ) (ws : ℕ → ℝ)
            (hgtY : ∀ s ∈ S_s, s.Prime ∧ Real.exp yQ.val < (s : ℝ)),
            coef * ∑ r ∈ swRPrimes N sp, ∑ s ∈ S_s, swRWeight sp r * ws s * swKernelMaj c N (q * r * s) =
            ∑ r ∈ P_Y, ∑ s ∈ P_Y,
              (if r ∈ swRPrimes N sp ∧ s ∈ S_s then coef * swRWeight sp r * ws s else 0) * swKernelMaj c N (q * r * s) := by
          intro S_s coef ws hgtY
          rw [Finset.mul_sum]
          have h1 : ∀ r ∈ swRPrimes N sp,
              coef * ∑ s ∈ S_s, swRWeight sp r * ws s * swKernelMaj c N (q * r * s) =
              ∑ s ∈ S_s, (coef * swRWeight sp r * ws s) * swKernelMaj c N (q * r * s) := by
            intro r _; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
          rw [Finset.sum_congr rfl h1]
          have hr_sub : ∀ r ∈ swRPrimes N sp, ∀ s ∈ S_s,
              swKernelMaj c N (q * r * s) ≠ 0 → r ∈ P_Y ∧ s ∈ P_Y := by
            intro r hr s hs hne
            have hrm := (mem_swSharpPrimes_log_iff (N := N)).mp hr
            have hsm := hgtY s hs
            have hle := prime_le_2N_of_swKernelMaj_ne_zero hN2 hqm.1.two_le hrm.1.two_le hsm.1.two_le hH hK hne
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hle.2.1⟩, hrm.1⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hle.2.2⟩, hsm.1⟩⟩
            · exact (Nat.floor_lt (Real.exp_pos _).le).mpr ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hrm.1.pos)).mp (by linarith [hrm.2.2.1]))
            · exact (Nat.floor_lt (Real.exp_pos _).le).mpr hsm.2
          symm
          calc ∑ r ∈ P_Y, ∑ s ∈ P_Y,
                (if r ∈ swRPrimes N sp ∧ s ∈ S_s then coef * swRWeight sp r * ws s else 0) * swKernelMaj c N (q * r * s)
              = ∑ r ∈ P_Y ∩ swRPrimes N sp, ∑ s ∈ P_Y ∩ S_s, (coef * swRWeight sp r * ws s) * swKernelMaj c N (q * r * s) := by
                have h_inter : ∀ (A B : Finset ℕ) (g : ℕ → ℝ),
                    ∑ x ∈ A, (if x ∈ B then g x else 0) = ∑ x ∈ A ∩ B, g x := fun A B g => by
                  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
                rw [← h_inter P_Y (swRPrimes N sp)]
                refine Finset.sum_congr rfl fun r _ => ?_
                by_cases hr : r ∈ swRPrimes N sp
                · simp only [hr, true_and, ↓reduceIte, ← h_inter P_Y S_s]
                  refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
                · simp [hr]
            _ = ∑ r ∈ swRPrimes N sp, ∑ s ∈ S_s, (coef * swRWeight sp r * ws s) * swKernelMaj c N (q * r * s) := by
                refine (Finset.sum_subset Finset.inter_subset_right fun r hr hnot => ?_).trans ?_
                · refine Finset.sum_eq_zero fun s hs => ?_
                  by_cases hne : swKernelMaj c N (q * r * s) = 0
                  · rw [hne, mul_zero]
                  · exfalso; exact hnot (Finset.mem_inter.mpr ⟨(hr_sub r hr s (Finset.mem_inter.mp hs).2 hne).1, hr⟩)
                · refine Finset.sum_congr rfl fun r hr => ?_
                  refine Finset.sum_subset Finset.inter_subset_right fun s hs hnot => ?_
                  by_cases hne : swKernelMaj c N (q * r * s) = 0
                  · rw [hne, mul_zero]
                  · exfalso; exact hnot (Finset.mem_inter.mpr ⟨(hr_sub r hr s hs hne).2, hs⟩)
        have hS0_Y : ∀ s ∈ S0_core, s.Prime ∧ Real.exp yQ.val < (s : ℝ) := fun s hs => by
          have hs' := Finset.mem_filter.mp hs
          have hsm := (mem_swSharpPrimes_log_iff (N := N)).mp (hfamS0_eq ▸ hs'.1)
          exact ⟨hsm.1, (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hsm.1.pos)).mp (by linarith [hs'.2.1])⟩
        have hS1_Y : ∀ s ∈ S1_core, s.Prime ∧ Real.exp yQ.val < (s : ℝ) := fun s hs => by
          have hs' := Finset.mem_filter.mp hs
          have hsm := (mem_swSharpPrimes_log_iff (N := N)).mp (hfamS1_eq ▸ hs'.1)
          exact ⟨hsm.1, (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hsm.1.pos)).mp (by linarith [hs'.2, hw0_le])⟩
        rw [hlift S0_core (1 / 4) (famSWeight k f0) hS0_Y, hlift S1_core (1 / 2) (famSWeight k f1) hS1_Y,
            ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by dsimp [W0]; ring
      rw [hsum_eq, sum_sq_split_lt_diag P_Y (fun r s => W0 r s * swKernelMaj c N (q * r * s)), add_comm]
      refine add_le_add ?_ ?_
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr => ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs => ?_
        have hs' := Finset.mem_filter.mp hs
        have hrm : r.Prime := (Finset.mem_filter.mp hr).2
        have hsm : s.Prime := (Finset.mem_filter.mp hs'.1).2
        have hKeq : swKernelMaj c N (q * s * r) = swKernelMaj c N (q * r * s) := by congr 1; ring
        rw [hKeq, ← add_mul]
        by_cases hK0 : swKernelMaj c N (q * r * s) = 0
        · rw [hK0, mul_zero, mul_zero]
        · have hKnn : 0 ≤ swKernelMaj c N (q * r * s) :=
            swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos hqm.1.pos hrm.pos) hsm.pos) hH hK
          refine mul_le_mul_of_nonneg_right ?_ hKnn
          have hsum_le_top : Real.log (q : ℝ) + Real.log (r : ℝ) + Real.log (s : ℝ) ≤ bQ.val + expansion.val := by
            by_contra hgt; push Not at hgt
            exact hK0 (swKernelMaj_zero_of_log_gt_top hN2 hqm.1.pos hrm.pos hsm.pos hLb hH hK (by rw [← hexp_val]; exact hgt))
          have hlog_rs : Real.log (r : ℝ) < Real.log (s : ℝ) :=
            Real.log_lt_log (Nat.cast_pos.mpr hrm.pos) (by exact_mod_cast hs'.2)
          have hr_lt_rHi : Real.log (r : ℝ) < sp.rHi.val := by linarith [hqm.2.2.1, htCut_le, htop_val]
          have hr_not_S1 : r ∉ S1_core := fun h => not_lt.mpr hr_lt_rHi.le (Finset.mem_filter.mp h).2
          have hW0_sr_1 : (if s ∈ swRPrimes N sp ∧ r ∈ S1_core then (1 / 2 : ℝ) * swRWeight sp s * famSWeight k f1 r else 0) = 0 := by
            simp [hr_not_S1]
          dsimp only [W0]; rw [hW0_sr_1, add_zero]
          by_cases hs_le : Real.log (s : ℝ) ≤ sp.rHi.val
          · have hs_not_S1 : s ∉ S1_core := fun h => not_lt.mpr hs_le (Finset.mem_filter.mp h).2
            simp only [hs_not_S1, and_false, ↓reduceIte, add_zero]
            have h1 : (if r ∈ swRPrimes N sp ∧ s ∈ S0_core then (1 / 4 : ℝ) * swRWeight sp r * famSWeight k f0 s else 0) ≤ 1 / 4 := by
              split_ifs
              · have ha := swRWeight_le_one sp r; have hb := hfw0_le1 s
                have hc := swRWeight_nonneg sp r; have hd := famSWeight_nonneg k f0 s
                nlinarith only [ha, hb, hc, hd]
              · norm_num
            have h2 : (if s ∈ swRPrimes N sp ∧ r ∈ S0_core then (1 / 4 : ℝ) * swRWeight sp s * famSWeight k f0 r else 0) ≤ 1 / 4 := by
              split_ifs
              · have ha := swRWeight_le_one sp s; have hb := hfw0_le1 r
                have hc := swRWeight_nonneg sp s; have hd := famSWeight_nonneg k f0 r
                nlinarith only [ha, hb, hc, hd]
              · norm_num
            linarith
          · push Not at hs_le
            cases htp : sp.trans.isPos with
            | false =>
              have hs_not_S0 : s ∉ S0_core := fun h => by
                have := (Finset.mem_filter.mp h).2.2; simp [htp] at this; linarith
              have hs_not_R : s ∉ swRPrimes N sp := fun h => by
                have := ((mem_swSharpPrimes_log_iff (N := N)).mp h).2.2.2
                unfold effTransVal at this; simp [htp] at this; linarith
              simp only [hs_not_S0, hs_not_R, and_false, false_and, ↓reduceIte, zero_add, add_zero]
              split_ifs
              · have ha := swRWeight_le_one sp r; have hb := hfw1_le1 s
                have hc := swRWeight_nonneg sp r; have hd := famSWeight_nonneg k f1 s
                nlinarith only [ha, hb, hc, hd]
              · norm_num
            | true =>
              have htr_pos : 0 < sp.trans.val := by
                unfold RatQ.val; exact div_pos (by exact_mod_cast RatQ.num_pos_of_isPos htp) (Nat.cast_pos.mpr hsp_wf.2.2.2.2)
              have hw0_wHi_eq : w0.2.2.2.2.val = sp.trans.val := by
                have h := hok0.2; simp only [htp, ↓reduceIte] at h
                exact ratEq_val hw0_ex.2.2.2.2.1 hsp_wf.2.2.2.2 h
              have hok1a := hok1a_raw; simp only [htp, ↓reduceIte, Bool.and_eq_true] at hok1a
              have hw1_wLo_eq : w1.2.2.2.1.val = sp.trans.val := ratEq_val hw1_ex.2.2.2.1 hsp_wf.2.2.2.2 hok1a.2
              have hw1_a_eq : w1.2.1.val = sp.rHi.val + sp.trans.val := by
                have h := ratEq_val (RatQ.sub_wf w1.2.1 w1.2.2.2.1) hsp_wf.2.2.2.1 hok1a.1
                rw [RatQ.sub_val hw1_ex.2.1 hw1_ex.2.2.2.1] at h; linarith
              set α : ℝ := rampDown sp.rHi.val sp.trans.val (Real.log (s : ℝ))
              have hα_nn : 0 ≤ α := rampDown_nonneg _ _ _
              have hα_le1 : α ≤ 1 := rampDown_le_one _ _ _
              have hsw_s : swRWeight sp s = α := by
                unfold swRWeight swTaperWeight effTransVal; simp [htp, htr_pos, α]
              have hfw0_s : famSWeight k f0 s ≤ α := by
                unfold famSWeight; simp only [hw0]; unfold trapezoidWindow
                rw [hw0_b, hw0_wHi_eq]
                exact mul_le_of_le_one_left hα_nn (tm_rampUp_bounds _ _ _).2
              have hfw1_s : famSWeight k f1 s ≤ 1 - α := by
                unfold famSWeight; simp only [hw1]; unfold trapezoidWindow
                have hup : rampUp (w1.2.1.val - w1.2.2.2.1.val) w1.2.2.2.1.val (Real.log (s : ℝ)) = 1 - α := by
                  rw [hw1_a_eq, hw1_wLo_eq, show sp.rHi.val + sp.trans.val - sp.trans.val = sp.rHi.val by ring]
                  rfl
                rw [hup]
                exact mul_le_of_le_one_right (by linarith) (rampDown_le_one _ _ _)
              have hA : (if r ∈ swRPrimes N sp ∧ s ∈ S0_core then (1 / 4 : ℝ) * swRWeight sp r * famSWeight k f0 s else 0) ≤ (1 / 4 : ℝ) * α := by
                split_ifs
                · have ha := swRWeight_le_one sp r; have hb := swRWeight_nonneg sp r; have hc := famSWeight_nonneg k f0 s
                  nlinarith only [ha, hb, hc, hfw0_s, hα_nn]
                · positivity
              have hB : (if r ∈ swRPrimes N sp ∧ s ∈ S1_core then (1 / 2 : ℝ) * swRWeight sp r * famSWeight k f1 s else 0) ≤ (1 / 2 : ℝ) * (1 - α) := by
                split_ifs
                · have ha := swRWeight_le_one sp r; have hb := swRWeight_nonneg sp r; have hc := famSWeight_nonneg k f1 s
                  nlinarith only [ha, hb, hc, hfw1_s, hα_le1]
                · linarith
              have hC : (if s ∈ swRPrimes N sp ∧ r ∈ S0_core then (1 / 4 : ℝ) * swRWeight sp s * famSWeight k f0 r else 0) ≤ (1 / 4 : ℝ) * α := by
                split_ifs
                · rw [hsw_s]; have ha := hfw0_le1 r; have hb := famSWeight_nonneg k f0 r
                  nlinarith only [ha, hb, hα_nn]
                · positivity
              linarith
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
        have hpm : p.Prime := (Finset.mem_filter.mp hp).2
        have hsq : q * p * p = q * p ^ 2 := by ring
        rw [hsq]
        by_cases hK0 : swKernelMaj c N (q * p ^ 2) = 0
        · rw [hK0, mul_zero, mul_zero]
        · have hKnn : 0 ≤ swKernelMaj c N (q * p ^ 2) :=
            swKernelMaj_nonneg hN2 (Nat.mul_pos hqm.1.pos (pow_pos hpm.pos 2)) hH hK
          refine mul_le_mul_of_nonneg_right ?_ hKnn
          have hsum_le_top : Real.log (q : ℝ) + Real.log (p : ℝ) + Real.log (p : ℝ) ≤ bQ.val + expansion.val := by
            by_contra hgt; push Not at hgt
            exact hK0 (by rw [← hsq]; exact swKernelMaj_zero_of_log_gt_top hN2 hqm.1.pos hpm.pos hpm.pos hLb hH hK (by rw [← hexp_val]; exact hgt))
          have hp_le_rHi : Real.log (p : ℝ) ≤ sp.rHi.val := by linarith [hqm.2.2.1, htCut_le, htop_val]
          have hp_not_S1 : p ∉ S1_core := fun h => not_lt.mpr hp_le_rHi (Finset.mem_filter.mp h).2
          dsimp only [W0]; simp only [hp_not_S1, and_false, ↓reduceIte, add_zero]
          split_ifs
          · have ha := swRWeight_le_one sp p; have hb := hfw0_le1 p
            have hc := swRWeight_nonneg sp p; have hd := famSWeight_nonneg k f0 p
            nlinarith only [ha, hb, hc, hd]
          · norm_num
    have hmul_q : ∑ q ∈ famQSet N sp, qRemoval zs q *
          ((1 / 4 : ℝ) * ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_core,
              swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
           (1 / 2 : ℝ) * ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_core,
              swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s)) ≤
        ∑ q ∈ famQSet N sp, qRemoval zs q *
          ((1 / 2 : ℝ) * ∑ r ∈ P_Y, ∑ s ∈ P_Y.filter (fun s => r < s), swKernelMaj c N (q * r * s) +
           (1 / 4 : ℝ) * ∑ p ∈ P_Y, swKernelMaj c N (q * p ^ 2)) :=
      Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hfactor q hq) (qRemoval_nonneg zs (hq3 q hq))
    have hrew_L : (1 / ((4 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_core,
            qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
        (1 / ((2 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_core,
            qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s) =
        (1 / weightNormalizer c.mode (N : ℝ)) * ∑ q ∈ famQSet N sp, qRemoval zs q *
          ((1 / 4 : ℝ) * ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_core,
              swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
           (1 / 2 : ℝ) * ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_core,
              swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_add, mul_add]
      refine congrArg₂ (· + ·) ?_ ?_ <;> (
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring)
    have hrew_R : (1 / weightNormalizer c.mode (N : ℝ)) * ∑ q ∈ famQSet N sp, qRemoval zs q *
          ((1 / 2 : ℝ) * ∑ r ∈ P_Y, ∑ s ∈ P_Y.filter (fun s => r < s), swKernelMaj c N (q * r * s) +
           (1 / 4 : ℝ) * ∑ p ∈ P_Y, swKernelMaj c N (q * p ^ 2)) =
        (1 / 2 : ℝ) * ((1 / weightNormalizer c.mode (N : ℝ)) *
          ∑ q ∈ famQSet N sp, qRemoval zs q *
            ∑ r ∈ P_Y, ∑ s ∈ P_Y.filter (fun s => r < s), swKernelMaj c N (q * r * s)) +
        (1 / 4 : ℝ) * ((1 / weightNormalizer c.mode (N : ℝ)) *
          ∑ q ∈ famQSet N sp, qRemoval zs q * ∑ p ∈ P_Y, swKernelMaj c N (q * p ^ 2)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
      congr 1 <;> (rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring)
    rw [hrew_L, ← hrew_R]
    exact mul_le_mul_of_nonneg_left hmul_q (by positivity)
  -- Bound the 3 strip sums via `strip_peel_le` + `pair_strip_int_le`
  have hS0_lo_sub : S0_lo ⊆ (Finset.Ioc (Nat.floor (Real.exp (w0.2.1.val - w0.2.2.2.1.val))) (Nat.floor (Real.exp w0.2.1.val))).filter Nat.Prime := by
    intro s hs
    have hs' := Finset.mem_filter.mp hs
    have hsm := (mem_swSharpPrimes_log_iff (N := N)).mp (hfamS0_eq ▸ hs'.1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.floor_lt (Real.exp_pos _).le).mpr ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hsm.1.pos)).mp hsm.2.2.1),
       Nat.le_floor ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hsm.1.pos)).mp hs'.2)⟩, hsm.1⟩
  have hS0_hi_le : (1 / ((4 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
        ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_hi,
          qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) ≤
      ((1 / (4 : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val *
          (if st2Cond = true then sumInvPrimesIoc w0.2.2.1.val (w0.2.2.1.val + w0.2.2.2.2.val) else 0))) *
        bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) := by
    by_cases hst2 : st2Cond = true
    · simp only [hst2, ↓reduceIte]
      have hsub : S0_hi ⊆ (Finset.Ioc (Nat.floor (Real.exp w0.2.2.1.val)) (Nat.floor (Real.exp (w0.2.2.1.val + w0.2.2.2.2.val)))).filter Nat.Prime := by
        intro s hs
        have hs' := Finset.mem_filter.mp hs
        have hsm := (mem_swSharpPrimes_log_iff (N := N)).mp (hfamS0_eq ▸ hs'.1)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨(Nat.floor_lt (Real.exp_pos _).le).mpr ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hsm.1.pos)).mp hs'.2.2),
           Nat.le_floor ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hsm.1.pos)).mp hsm.2.2.2)⟩, hsm.1⟩
      exact strip_peel_le hGRH hN2 hsi hbDen hz4 hy8 hLb hH hK (by decide : 0 < 4) hz_le_qLo hrLo_y hfw0_le1 hsub zs
    · simp [hst2]
      have hsum0 : ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_hi,
          qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) = 0 := by
        refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
        have hs' := Finset.mem_filter.mp hs
        have hqm := (mem_swSharpPrimes_log_iff (N := N)).mp hq
        have hrm := (mem_swSharpPrimes_log_iff (N := N)).mp hr
        have hsm := (mem_swSharpPrimes_log_iff (N := N)).mp (hfamS0_eq ▸ hs'.1)
        have hnotlt : ¬ RatQ.lt w0.2.2.1 ((top.sub sp.qLo).sub sp.rLo) = true := by
          intro hlt; dsimp [st2Cond] at hst2; simp [hs'.2.1, hlt] at hst2
        have hge : ((top.sub sp.qLo).sub sp.rLo).val ≤ w0.2.2.1.val := by
          by_contra hlt; push Not at hlt
          exact hnotlt ((RatQ.lt_iff hw0_ex.2.2.1 (RatQ.sub_wf (top.sub sp.qLo) sp.rLo)).mpr hlt)
        rw [RatQ.sub_val (RatQ.sub_wf top sp.qLo) hsp_wf.2.2.1, RatQ.sub_val htop_wf hsp_wf.1, htop_val] at hge
        have hK0 := swKernelMaj_zero_of_log_gt_top hN2 hqm.1.pos hrm.1.pos hsm.1.pos hLb hH hK
          (by rw [← hexp_val]; linarith [hqm.2.2.1, hrm.2.2.1, hs'.2.2, hge])
        rw [hK0, mul_zero]
      rw [hsum0, mul_zero]
  have hS1_lo_le : (1 / ((2 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
        ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_lo,
          qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s) ≤
      (if sp.trans.isPos = false then
        (1 / (2 : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val *
          sumInvPrimesIoc (w1.2.1.val - w1.2.2.2.1.val) w1.2.1.val)
       else 0) * bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) := by
    cases htp : sp.trans.isPos with
    | true =>
      have hemp : S1_lo = ∅ := by ext s; simp [S1_lo, htp]
      simp [hemp]
    | false =>
      simp only [↓reduceIte]
      have hsub : S1_lo ⊆ (Finset.Ioc (Nat.floor (Real.exp (w1.2.1.val - w1.2.2.2.1.val))) (Nat.floor (Real.exp w1.2.1.val))).filter Nat.Prime := by
        intro s hs
        have hs' := Finset.mem_filter.mp hs
        have hsm := (mem_swSharpPrimes_log_iff (N := N)).mp (hfamS1_eq ▸ hs'.1)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨(Nat.floor_lt (Real.exp_pos _).le).mpr ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hsm.1.pos)).mp hsm.2.2.1),
           Nat.le_floor ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hsm.1.pos)).mp hs'.2.2)⟩, hsm.1⟩
      exact strip_peel_le hGRH hN2 hsi hbDen hz4 hy8 hLb hH hK (by decide : 0 < 2) hz_le_qLo hrLo_y hfw1_le1 hsub zs
  have hS0_lo_le := strip_peel_le hGRH hN2 hsi hbDen hz4 hy8 hLb hH hK (by decide : 0 < 4) hz_le_qLo hrLo_y hfw0_le1 hS0_lo_sub zs
  -- Combine core + all 3 strip bounds
  have hdecomp : famCorePrincMass k c N zs sp f0 + famCorePrincMass k c N zs sp f1 =
      ((1 / ((4 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_core,
            qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
       (1 / ((2 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_core,
            qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s)) +
      ((1 / ((4 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_lo,
            qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
       (1 / ((4 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_hi,
            qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
       (1 / ((2 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_lo,
            qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s)) := by
    unfold famCorePrincMass; rw [hfd_ok.1, hfd_ok.2]; push_cast
    have h0 : ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ famSSet k N f0,
          qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) =
        (∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_lo, qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s)) +
        (∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_hi, qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s)) +
        (∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_core, qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s)) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r hr => hsplit_f0 q hq r hr
    have h1 : ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ famSSet k N f1,
          qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s) =
        (∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_lo, qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s)) +
        (∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_core, qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s)) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r hr => hsplit_f1 q hq r hr
    rw [h0, h1]; ring
  rw [hdecomp]
  have hstrips_real :
      (1 / ((4 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_lo,
            qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
      (1 / ((4 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_hi,
            qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
      (1 / ((2 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_lo,
            qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s) ≤
      ((pairStripTerm22 k top (f0, f1) : ℝ) / (SW22 : ℝ)) *
        bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) := by
    have hsum3 := (add_le_add (add_le_add hS0_lo_le hS0_hi_le) hS1_lo_le).trans (le_of_eq (by ring :
        ((1 / (4 : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val * sumInvPrimesIoc (w0.2.1.val - w0.2.2.2.1.val) w0.2.1.val)) *
          bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) +
        ((1 / (4 : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val *
            (if st2Cond = true then sumInvPrimesIoc w0.2.2.1.val (w0.2.2.1.val + w0.2.2.2.2.val) else 0))) *
          bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) +
        (if sp.trans.isPos = false then
            (1 / (2 : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val *
              sumInvPrimesIoc (w1.2.1.val - w1.2.2.2.1.val) w1.2.1.val) else 0) *
          bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) =
        ((1 / (4 : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val *
            (sumInvPrimesIoc (w0.2.1.val - w0.2.2.2.1.val) w0.2.1.val +
              if st2Cond = true then sumInvPrimesIoc w0.2.2.1.val (w0.2.2.1.val + w0.2.2.2.2.val) else 0)) +
         (if sp.trans.isPos = false then
            (1 / (2 : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val *
              sumInvPrimesIoc (w1.2.1.val - w1.2.2.2.1.val) w1.2.1.val) else 0)) *
        bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val)))
    have hint := pair_strip_int_le hGRH (top := top) hqr0 hw0 hw1 hfd_ok.1 hfd_ok.2 (by decide) (by decide)
      ⟨hsp_wf.1, hsp_wf.2.1, hsp_wf.2.2.1, hsp_wf.2.2.2.1⟩
      ⟨hw0_ex.2.1, hw0_ex.2.2.1, hw0_ex.2.2.2.1, hw0_ex.2.2.2.2.1⟩
      ⟨hw1_ex.2.1, hw1_ex.2.2.1, hw1_ex.2.2.2.1, hw1_ex.2.2.2.2.1⟩
      (by linarith)
      (by simpa [RatQ.ofNat, RatQ.val] using (RatQ.le_iff hsp_wf.2.1 (RatQ.ofNat_wf 10000)).mp hbnd.1)
      (by rw [RatQ.sub_val hw0_ex.2.1 hw0_ex.2.2.2.1]; linarith [hw0_ex.2.2.2.2.2])
      hw0_le hw0_wHi_pos.le
      (by simpa [RatQ.ofNat, RatQ.val] using (RatQ.le_iff (RatQ.add_wf w0.2.2.1 w0.2.2.2.2) (RatQ.ofNat_wf 10000)).mp hbnd.2.2.1)
      (by rw [RatQ.sub_val hw1_ex.2.1 hw1_ex.2.2.2.1]; linarith [hw1_ex.2.2.2.2.2])
      (by simpa [RatQ.ofNat, RatQ.val] using (RatQ.le_iff hw1_ex.2.1 (RatQ.ofNat_wf 10000)).mp hbnd.2.2.2)
      (by linarith)
    have hfac_nn : 0 ≤ bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) := by
      have hb_pos : 0 < bQ.val := lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (by lia : 1 < N))) hLb
      have hmom_nn : (0 : ℝ) ≤ (moment22 : ℝ) / (SW22 : ℝ) :=
        tm_moment22_nonneg hGRH hN2 hsi hbDen hy8 hLb hK
      have hrem_nn : (0 : ℝ) ≤ (removal22 : ℝ) / (SW22 : ℝ) := by
        obtain ⟨q0, hq0⟩ : ∃ q : ℕ, Real.exp zQ.val < (q : ℝ) := ⟨Nat.floor (Real.exp zQ.val) + 1, by push_cast; exact Nat.lt_floor_add_one _⟩
        exact zero_le_one.trans (tm_removal22_sound hzQ_wf hz4R zs hq0).2
      positivity
    refine hsum3.trans ?_
    have hm := mul_le_mul_of_nonneg_right hint hfac_nn
    push_cast at hm
    simpa only [mul_assoc] using hm
  exact add_le_add hcore_le hstrips_real

private lemma famCorePrincMass_pair_zeroMed_le (hGRH : CitedPremises.UpstreamGRHPremise)
    {k N : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    {f0 f1 : FamilyWitness} {sp sp1 : QrCertSpec} {mp mp1 : ℕ}
    {w0 w1 : EnvWin} {ci0 md0 ci1 md1 : ℕ} {zs : ℝ}
    (hN2 : 2 ≤ N) (hsi : 0 < c.stepInv) (hbDen : 0 < c.bDen)
    (hz4 : 4 * c.stepInv ≤ c.zBin) (hy8 : 8 * c.stepInv ≤ c.yBin)
    (hzy : c.zBin ≤ c.yBin) (hcut_z : c.zBin ≤ (g.cap - 1) / 3) (hcut_y : (g.cap - 1) / 3 < c.yBin)
    (hLb : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hH : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (hqr0 : (qrTreeOfChunk k).get (fwQrIdx f0) = some (sp, mp))
    (hqr1 : (qrTreeOfChunk k).get (fwQrIdx f1) = some (sp1, mp1))
    (hw0 : envLookupBMax k (fwSWinIdx f0) = some (w0, ci0, md0))
    (hw1 : envLookupBMax k (fwSWinIdx f1) = some (w1, ci1, md1))
    (hpair : checkFamPair k c g f0 f1 = true)
    (he0 : checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g f0 = true)
    (he1 : checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g f1 = true)
    (hbnd : RatQ.le sp.qHi (RatQ.ofNat 10000) = true ∧ RatQ.le sp.rHi (RatQ.ofNat 10000) = true ∧
      RatQ.le (w0.2.2.1.add w0.2.2.2.2) (RatQ.ofNat 10000) = true ∧ RatQ.le w1.2.1 (RatQ.ofNat 10000) = true)
    (hisZ : ratEq sp.qLo ⟨c.yBin, c.stepInv⟩ = true)
    (hzs : zs = Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))) :
    let bQ : RatQ := ⟨c.bNum, c.bDen⟩
    let zQ : RatQ := ⟨c.zBin, c.stepInv⟩
    let yQ : RatQ := ⟨c.yBin, c.stepInv⟩
    let expansion : RatQ := match c.mode with | .quad => ⟨0, 1⟩ | .linear => ⟨1, 1000⟩
    let top := bQ.add expansion
    let moment22 : ℤ := match c.mode with
      | .quad => 6 * betaMomentUpper18 yQ bQ 0 * 10000
      | .linear => 2 * primeMomentCeiling22 yQ
    let zrec22 := expNegHi22 zQ.num.toNat zQ.den
    let removal22 := if bleInt SW22 (2 * zrec22) then SW22 * 10
      else SW22 + ceilDiv (zrec22 * SW22) (SW22 - 2 * zrec22)
    let P_Y := (Finset.Ioc (Nat.floor (Real.exp yQ.val)) (2 * N)).filter Nat.Prime
    famCorePrincMass k c N zs sp f0 + famCorePrincMass k c N zs sp1 f1 ≤
      sharpZeroMedMass c N yQ.val +
      (1 / 2 : ℝ) * ((1 / weightNormalizer c.mode (N : ℝ)) *
        ∑ p ∈ P_Y, ∑ t ∈ P_Y, qRemoval zs t * swKernelMaj c N (t * p ^ 2)) +
      ((pairStripTerm22 k top (f0, f1) : ℝ) / (SW22 : ℝ)) *
        bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) := by
  intro bQ zQ yQ expansion top moment22 zrec22 removal22 P_Y
  have hWpos : 0 < weightNormalizer c.mode (N : ℝ) := weightNormalizer_pos c.mode (Nat.cast_pos.mpr (by lia))
  have hbQ_wf : bQ.WF := hbDen
  have hzQ_wf : zQ.WF := hsi
  have hyQ_wf : yQ.WF := hsi
  have hcutQ_wf : (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).WF := hsi
  have hexp_wf : expansion.WF := by dsimp [expansion]; cases c.mode <;> unfold RatQ.WF <;> decide
  have htop_wf : top.WF := RatQ.add_wf bQ expansion
  have htop_val : top.val = bQ.val + expansion.val := RatQ.add_val hbQ_wf hexp_wf
  have hexp_val : expansion.val = match c.mode with | .quad => (0 : ℝ) | .linear => 1 / 1000 := by
    dsimp [expansion]; cases c.mode <;> unfold RatQ.val <;> norm_num
  have hsp_ok := checkFamDecompExtra_okSp hqr0 he0
  have hsp1_ok := checkFamDecompExtra_okSp hqr1 he1
  have hsp_wf : sp.qLo.WF ∧ sp.qHi.WF ∧ sp.rLo.WF ∧ sp.rHi.WF ∧ sp.trans.WF :=
    ⟨RatQ.wf_of_isPos hsp_ok.1, RatQ.wf_of_isPos hsp_ok.2.1, RatQ.wf_of_isPos hsp_ok.2.2.1,
     RatQ.wf_of_isPos hsp_ok.2.2.2.1, RatQ.wf_of_isNonneg hsp_ok.2.2.2.2.1⟩
  have hsp1_wf : sp1.qLo.WF ∧ sp1.qHi.WF ∧ sp1.rLo.WF ∧ sp1.rHi.WF ∧ sp1.trans.WF :=
    ⟨RatQ.wf_of_isPos hsp1_ok.1, RatQ.wf_of_isPos hsp1_ok.2.1, RatQ.wf_of_isPos hsp1_ok.2.2.1,
     RatQ.wf_of_isPos hsp1_ok.2.2.2.1, RatQ.wf_of_isNonneg hsp1_ok.2.2.2.2.1⟩
  have htrans_f : sp.trans.isPos = false := hsp_ok.2.2.2.2.2.2 hisZ
  have hw0_ex := checkEnvCutLo_spec hcutQ_wf hw0 (checkFamDecompExtra_sWin he0)
  have hw1_ex := checkEnvCutLo_spec hcutQ_wf hw1 (checkFamDecompExtra_sWin he1)
  unfold checkFamPair at hpair; simp only [hqr0, hqr1] at hpair
  have hsp_eq : spEq sp sp1 = true := by
    by_contra hf; have h1 : spEq sp sp1 = false := by cases h2 : spEq sp sp1 <;> simp_all
    simp [h1] at hpair
  simp only [hsp_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hisZ] at hpair
  have hfd_ok : fwFacDen f0 = 6 ∧ fwFacDen f1 = 2 := by
    by_contra hne
    have hbad : (fwFacDen f0 != 6 || fwFacDen f1 != 2) = true := by
      simp only [Bool.or_eq_true, bne_iff_ne]; tauto
    simp [hbad] at hpair
  simp only [hfd_ok.1, hfd_ok.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hw0, hw1,
    Bool.and_eq_true] at hpair
  rcases hpair with ⟨⟨⟨⟨⟨⟨⟨_hokB, hok0⟩, hokT⟩, hok1a⟩, _hok1b⟩, hokPos⟩, _hcv0⟩, _hcv1⟩
  rw [spEq_congr_famCorePrincMass hsp_wf hsp1_wf hsp_eq]
  have hqLo_y : sp.qLo.val = yQ.val := ratEq_val hsp_wf.1 hyQ_wf hisZ
  have hrLo_y : sp.rLo.val = yQ.val := ratEq_val hsp_wf.2.2.1 hyQ_wf hokT.1.1
  have hqHi_rHi : sp.qHi.val = sp.rHi.val := ratEq_val hsp_wf.2.1 hsp_wf.2.2.2.1 hokT.2.2
  have hw0_a : w0.2.1.val = sp.rLo.val := ratEq_val hw0_ex.2.1 hsp_wf.2.2.1 hok0.1.1.1
  have hw0_b : w0.2.2.1.val = sp.rHi.val := ratEq_val hw0_ex.2.2.1 hsp_wf.2.2.2.1 hok0.1.1.2
  have hw1_a : w1.2.1.val = sp.rHi.val := by
    simp only [htrans_f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok1a
    exact ratEq_val hw1_ex.2.1 hsp_wf.2.2.2.1 hok1a.1
  have hw0_pos := hokPos.1
  unfold checkWinPos at hw0_pos; simp only [Bool.and_eq_true] at hw0_pos
  have hw0_le : w0.2.1.val ≤ w0.2.2.1.val := (RatQ.le_iff hw0_ex.2.1 hw0_ex.2.2.1).mp hw0_pos.1.1.2
  have hw0_wHi_pos : 0 < w0.2.2.2.2.val := by
    unfold RatQ.val; exact div_pos (by exact_mod_cast RatQ.num_pos_of_isPos hw0_pos.2) (Nat.cast_pos.mpr hw0_ex.2.2.2.2.1)
  have hz4R : (4 : ℝ) ≤ zQ.val := by
    dsimp [zQ]; unfold RatQ.val; dsimp only; rw [le_div_iff₀ (Nat.cast_pos.mpr hsi)]; exact_mod_cast hz4
  have hy8R : (8 : ℝ) ≤ yQ.val := by
    dsimp [yQ]; unfold RatQ.val; dsimp only; rw [le_div_iff₀ (Nat.cast_pos.mpr hsi)]; exact_mod_cast hy8
  have hz_le_qLo : zQ.val ≤ sp.qLo.val := by
    rw [hqLo_y]; dsimp [zQ, yQ]; unfold RatQ.val; dsimp only
    exact div_le_div_of_nonneg_right (by exact_mod_cast hzy) (Nat.cast_nonneg _)
  have hcut_ge4 : (4 : ℝ) ≤ (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).val := by
    have : zQ.val ≤ (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).val := by
      dsimp [zQ]; unfold RatQ.val; dsimp only; exact div_le_div_of_nonneg_right (by exact_mod_cast hcut_z) (Nat.cast_nonneg _)
    linarith
  have hqRem_one : ∀ t ∈ P_Y, qRemoval zs t = 1 := by
    intro t ht
    have hgtY : Real.exp yQ.val < (t : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1).1
    have hzs_lt : zs < Real.exp yQ.val := by
      rw [hzs]; apply Real.exp_lt_exp.mpr
      dsimp [yQ]; unfold RatQ.val; dsimp only; exact div_lt_div_of_pos_right (by simp only [Int.cast_natCast]; exact_mod_cast hcut_y) (Nat.cast_pos.mpr hsi)
    unfold qRemoval; rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (hzs_lt.trans hgtY)))]
  have hqRem_one_q : ∀ q ∈ famQSet N sp, qRemoval zs q = 1 := by
    intro q hq
    have hqm := (mem_swSharpPrimes_log_iff (N := N)).mp hq
    have hgtY : Real.exp yQ.val < (q : ℝ) := by
      rw [← hqLo_y]; exact (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hqm.1.pos)).mp hqm.2.2.1
    have hzs_lt : zs < Real.exp yQ.val := by
      rw [hzs]; apply Real.exp_lt_exp.mpr
      dsimp [yQ]; unfold RatQ.val; dsimp only; exact div_lt_div_of_pos_right (by simp only [Int.cast_natCast]; exact_mod_cast hcut_y) (Nat.cast_pos.mpr hsi)
    unfold qRemoval; rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (hzs_lt.trans hgtY)))]
  have hswR_eq_Q : swRPrimes N sp = famQSet N sp := by
    unfold swRPrimes famQSet swSharpPrimes swAllSharpPrimes effTransVal
    simp only [htrans_f, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [hqLo_y, hrLo_y, hqHi_rHi]
  have hswR_w1 : ∀ r, swRWeight sp r = 1 := fun r => by
    unfold swRWeight swTaperWeight effTransVal; simp [htrans_f]
  have hfw0_le1 : ∀ s, famSWeight k f0 s ≤ 1 := fun s => by
    unfold famSWeight; simp only [hw0]; exact tm_trapezoidWindow_le_one _ _ _ _ _
  have hfw1_le1 : ∀ s, famSWeight k f1 s ≤ 1 := fun s => by
    unfold famSWeight; simp only [hw1]; exact tm_trapezoidWindow_le_one _ _ _ _ _
  have hfamS0_eq : famSSet k N f0 = swTrapPrimes N w0.2.1.val w0.2.2.1.val w0.2.2.2.1.val w0.2.2.2.2.val := by
    unfold famSSet; rw [hw0]
  have hfamS1_eq : famSSet k N f1 = swTrapPrimes N w1.2.1.val w1.2.2.1.val w1.2.2.2.1.val w1.2.2.2.2.val := by
    unfold famSSet; rw [hw1]
  set st2Cond := !sp.trans.isPos && RatQ.lt w0.2.2.1 ((top.sub sp.qLo).sub sp.rLo)
  set S0_lo := (famSSet k N f0).filter (fun s : ℕ => Real.log (s : ℝ) ≤ w0.2.1.val)
  set S0_hi := (famSSet k N f0).filter (fun s : ℕ => w0.2.2.1.val < Real.log (s : ℝ))
  set S0_core := (famSSet k N f0).filter (fun s : ℕ => w0.2.1.val < Real.log (s : ℝ) ∧ Real.log (s : ℝ) ≤ w0.2.2.1.val)
  set S1_lo := (famSSet k N f1).filter (fun s : ℕ => Real.log (s : ℝ) ≤ w1.2.1.val)
  set S1_core := (famSSet k N f1).filter (fun s : ℕ => w1.2.1.val < Real.log (s : ℝ))
  have hsplit_f0 : ∀ q ∈ famQSet N sp, ∀ r ∈ swRPrimes N sp,
      ∑ s ∈ famSSet k N f0, qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) =
        (∑ s ∈ S0_lo, qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s)) +
        (∑ s ∈ S0_hi, qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s)) +
        (∑ s ∈ S0_core, qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s)) := by
    intro q _ r _
    dsimp only [S0_lo, S0_hi, S0_core]
    simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : Real.log (s : ℝ) ≤ w0.2.1.val
    · have h1' : ¬ w0.2.1.val < Real.log (s : ℝ) := not_lt.mpr h1
      have h2' : ¬ w0.2.2.1.val < Real.log (s : ℝ) := not_lt.mpr (h1.trans hw0_le)
      simp [h1, h1', h2']
    · have h1' : w0.2.1.val < Real.log (s : ℝ) := lt_of_not_ge h1
      by_cases h2 : Real.log (s : ℝ) ≤ w0.2.2.1.val
      · have h2' : ¬ w0.2.2.1.val < Real.log (s : ℝ) := not_lt.mpr h2
        simp [h1, h1', h2, h2']
      · have h2' : w0.2.2.1.val < Real.log (s : ℝ) := lt_of_not_ge h2
        simp [h1, h1', h2, h2']
  have hsplit_f1 : ∀ q ∈ famQSet N sp, ∀ r ∈ swRPrimes N sp,
      ∑ s ∈ famSSet k N f1, qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s) =
        (∑ s ∈ S1_lo, qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s)) +
        (∑ s ∈ S1_core, qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s)) := by
    intro q _ r _
    dsimp only [S1_lo, S1_core]
    simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : Real.log (s : ℝ) ≤ w1.2.1.val
    · have h2 : ¬ w1.2.1.val < Real.log (s : ℝ) := not_lt.mpr h1; simp [h1, h2]
    · have h2 : w1.2.1.val < Real.log (s : ℝ) := lt_of_not_ge h1; simp [h1, h2]
  -- Core part bounded by `sharpZeroMedMass + (1/2) * repeat`
  have hcore_le :
      (1 / ((6 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
        ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_core,
          qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
      (1 / ((2 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
        ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_core,
          qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s) ≤
      sharpZeroMedMass c N yQ.val +
      (1 / 2 : ℝ) * ((1 / weightNormalizer c.mode (N : ℝ)) *
        ∑ p ∈ P_Y, ∑ t ∈ P_Y, qRemoval zs t * swKernelMaj c N (t * p ^ 2)) := by
    set S_mid := P_Y.filter (fun p : ℕ => Real.log (p : ℝ) ≤ sp.rHi.val)
    set S_hi := P_Y.filter (fun p : ℕ => sp.rHi.val < Real.log (p : ℝ))
    have hKnn : ∀ m, 0 ≤ (if 0 < m then swKernelMaj c N m else 0) := fun m => by
      split_ifs with hm
      · exact swKernelMaj_nonneg hN2 hm hH hK
      · exact le_rfl
    have h0_le : ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_core,
          qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) ≤
        ∑ q ∈ S_mid, ∑ r ∈ S_mid, ∑ s ∈ S_mid, swKernelMaj c N (q * r * s) := by
      have hdrop : ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_core,
            qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) ≤
          ∑ q ∈ famQSet N sp, ∑ r ∈ famQSet N sp, ∑ s ∈ famQSet N sp, swKernelMaj c N (q * r * s) := by
        rw [hswR_eq_Q]
        have hS0_sub_Q : S0_core ⊆ famQSet N sp := by
          intro s hs
          have hs' := Finset.mem_filter.mp hs
          have hsm := (mem_swSharpPrimes_log_iff (N := N)).mp (hfamS0_eq ▸ hs'.1)
          unfold famQSet; rw [mem_swSharpPrimes_log_iff]
          exact ⟨hsm.1, hsm.2.1, by linarith [hs'.2.1], by linarith [hs'.2.2]⟩
        refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r hr => ?_
        have hqm := (mem_swSharpPrimes_log_iff (N := N)).mp hq
        have hrm := (mem_swSharpPrimes_log_iff (N := N)).mp hr
        refine (Finset.sum_le_sum fun s hs => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hS0_sub_Q fun s hs _ =>
            swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos hqm.1.pos hrm.1.pos)
              ((mem_swSharpPrimes_log_iff (N := N)).mp hs).1.pos) hH hK)
        rw [hqRem_one_q q hq, hswR_w1 r, one_mul, one_mul]
        exact mul_le_of_le_one_left
          (swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos hqm.1.pos hrm.1.pos)
            ((mem_swSharpPrimes_log_iff (N := N)).mp (hS0_sub_Q hs)).1.pos) hH hK)
          (hfw0_le1 s)
      refine hdrop.trans ?_
      have hQ_to_mid : ∀ q ∈ famQSet N sp, ∀ r ∈ famQSet N sp, ∀ s ∈ famQSet N sp,
          swKernelMaj c N (q * r * s) ≠ 0 → q ∈ S_mid ∧ r ∈ S_mid ∧ s ∈ S_mid := by
        intro q hq r hr s hs hne
        have hqm := (mem_swSharpPrimes_log_iff (N := N)).mp hq
        have hrm := (mem_swSharpPrimes_log_iff (N := N)).mp hr
        have hsm := (mem_swSharpPrimes_log_iff (N := N)).mp hs
        have hle := prime_le_2N_of_swKernelMaj_ne_zero hN2 hqm.1.two_le hrm.1.two_le hsm.1.two_le hH hK hne
        have hmk : ∀ p : ℕ, p.Prime → sp.qLo.val < Real.log (p : ℝ) → Real.log (p : ℝ) ≤ sp.qHi.val → p ≤ 2 * N → p ∈ S_mid :=
          fun p hp h1 h2 h3 => by
            dsimp only [S_mid]
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
              ⟨(Nat.floor_lt (Real.exp_pos _).le).mpr ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hp.pos)).mp (by rwa [← hqLo_y])), h3⟩, hp⟩, by rwa [← hqHi_rHi]⟩
        exact ⟨hmk q hqm.1 hqm.2.2.1 hqm.2.2.2 hle.1, hmk r hrm.1 hrm.2.2.1 hrm.2.2.2 hle.2.1,
               hmk s hsm.1 hsm.2.2.1 hsm.2.2.2 hle.2.2⟩
      calc ∑ q ∈ famQSet N sp, ∑ r ∈ famQSet N sp, ∑ s ∈ famQSet N sp, swKernelMaj c N (q * r * s)
          = ∑ q ∈ S_mid ∩ famQSet N sp, ∑ r ∈ S_mid ∩ famQSet N sp, ∑ s ∈ S_mid ∩ famQSet N sp, swKernelMaj c N (q * r * s) := by
            symm
            refine (Finset.sum_subset Finset.inter_subset_right fun q hq hnot => Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_).trans ?_
            · by_contra hne; exact hnot (Finset.mem_inter.mpr ⟨(hQ_to_mid q hq r (Finset.mem_inter.mp hr).2 s (Finset.mem_inter.mp hs).2 hne).1, hq⟩)
            · refine Finset.sum_congr rfl fun q hq =>
                (Finset.sum_subset Finset.inter_subset_right fun r hr hnot => Finset.sum_eq_zero fun s hs => ?_).trans ?_
              · by_contra hne; exact hnot (Finset.mem_inter.mpr ⟨(hQ_to_mid q hq r hr s (Finset.mem_inter.mp hs).2 hne).2.1, hr⟩)
              · refine Finset.sum_congr rfl fun r hr =>
                  Finset.sum_subset Finset.inter_subset_right fun s hs hnot => ?_
                by_contra hne; exact hnot (Finset.mem_inter.mpr ⟨(hQ_to_mid q hq r hr s hs hne).2.2, hs⟩)
        _ ≤ ∑ q ∈ S_mid, ∑ r ∈ S_mid, ∑ s ∈ S_mid, swKernelMaj c N (q * r * s) := by
            have hpM : ∀ x ∈ S_mid, 0 < x := fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.pos
            have hpI : ∀ x ∈ S_mid ∩ famQSet N sp, 0 < x := fun x hx => hpM x (Finset.mem_inter.mp hx).1
            refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun q hq _ => Finset.sum_nonneg fun r hr => Finset.sum_nonneg fun s hs =>
              swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos (hpM q hq) (hpI r hr)) (hpI s hs)) hH hK).trans ?_
            refine Finset.sum_le_sum fun q hq => ?_
            refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun r hr _ => Finset.sum_nonneg fun s hs =>
              swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos (hpM q hq) (hpM r hr)) (hpI s hs)) hH hK).trans ?_
            refine Finset.sum_le_sum fun r hr =>
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun s hs _ =>
                swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos (hpM q hq) (hpM r hr)) (hpM s hs)) hH hK
    have h1_le : ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_core,
          qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s) ≤
        ∑ q ∈ S_mid, ∑ r ∈ S_mid, ∑ s ∈ S_hi, swKernelMaj c N (q * r * s) := by
      rw [hswR_eq_Q]
      have hdrop : ∑ q ∈ famQSet N sp, ∑ r ∈ famQSet N sp, ∑ s ∈ S1_core,
            qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s) ≤
          ∑ q ∈ famQSet N sp, ∑ r ∈ famQSet N sp, ∑ s ∈ S1_core, swKernelMaj c N (q * r * s) := by
        refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => ?_
        have hqm := (mem_swSharpPrimes_log_iff (N := N)).mp hq
        have hrm := (mem_swSharpPrimes_log_iff (N := N)).mp hr
        have hsm := (mem_swSharpPrimes_log_iff (N := N)).mp (hfamS1_eq ▸ (Finset.mem_filter.mp hs).1)
        rw [hqRem_one_q q hq, hswR_w1 r, one_mul, one_mul]
        exact mul_le_of_le_one_left (swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos hqm.1.pos hrm.1.pos) hsm.1.pos) hH hK) (hfw1_le1 s)
      refine hdrop.trans ?_
      have h1_to_mh : ∀ q ∈ famQSet N sp, ∀ r ∈ famQSet N sp, ∀ s ∈ S1_core,
          swKernelMaj c N (q * r * s) ≠ 0 → q ∈ S_mid ∧ r ∈ S_mid ∧ s ∈ S_hi := by
        intro q hq r hr s hs hne
        have hqm := (mem_swSharpPrimes_log_iff (N := N)).mp hq
        have hrm := (mem_swSharpPrimes_log_iff (N := N)).mp hr
        have hs' := Finset.mem_filter.mp hs
        have hsm := (mem_swSharpPrimes_log_iff (N := N)).mp (hfamS1_eq ▸ hs'.1)
        have hle := prime_le_2N_of_swKernelMaj_ne_zero hN2 hqm.1.two_le hrm.1.two_le hsm.1.two_le hH hK hne
        have hmk : ∀ p : ℕ, p.Prime → sp.qLo.val < Real.log (p : ℝ) → Real.log (p : ℝ) ≤ sp.qHi.val → p ≤ 2 * N → p ∈ S_mid :=
          fun p hp h1 h2 h3 => by
            dsimp only [S_mid]
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
              ⟨(Nat.floor_lt (Real.exp_pos _).le).mpr ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hp.pos)).mp (by rwa [← hqLo_y])), h3⟩, hp⟩, by rwa [← hqHi_rHi]⟩
        refine ⟨hmk q hqm.1 hqm.2.2.1 hqm.2.2.2 hle.1, hmk r hrm.1 hrm.2.2.1 hrm.2.2.2 hle.2.1,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
            ⟨(Nat.floor_lt (Real.exp_pos _).le).mpr ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hsm.1.pos)).mp (by linarith [hs'.2, hw0_le])),
             hle.2.2⟩, hsm.1⟩, by linarith [hs'.2]⟩⟩
      calc ∑ q ∈ famQSet N sp, ∑ r ∈ famQSet N sp, ∑ s ∈ S1_core, swKernelMaj c N (q * r * s)
          = ∑ q ∈ S_mid ∩ famQSet N sp, ∑ r ∈ S_mid ∩ famQSet N sp, ∑ s ∈ S_hi ∩ S1_core, swKernelMaj c N (q * r * s) := by
            symm
            refine (Finset.sum_subset Finset.inter_subset_right fun q hq hnot => Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_).trans ?_
            · by_contra hne; exact hnot (Finset.mem_inter.mpr ⟨(h1_to_mh q hq r (Finset.mem_inter.mp hr).2 s (Finset.mem_inter.mp hs).2 hne).1, hq⟩)
            · refine Finset.sum_congr rfl fun q hq =>
                (Finset.sum_subset Finset.inter_subset_right fun r hr hnot => Finset.sum_eq_zero fun s hs => ?_).trans ?_
              · by_contra hne; exact hnot (Finset.mem_inter.mpr ⟨(h1_to_mh q hq r hr s (Finset.mem_inter.mp hs).2 hne).2.1, hr⟩)
              · refine Finset.sum_congr rfl fun r hr =>
                  Finset.sum_subset Finset.inter_subset_right fun s hs hnot => ?_
                by_contra hne; exact hnot (Finset.mem_inter.mpr ⟨(h1_to_mh q hq r hr s hs hne).2.2, hs⟩)
        _ ≤ ∑ q ∈ S_mid, ∑ r ∈ S_mid, ∑ s ∈ S_hi, swKernelMaj c N (q * r * s) := by
            have hpM : ∀ x ∈ S_mid, 0 < x := fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.pos
            have hpH : ∀ x ∈ S_hi, 0 < x := fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.pos
            have hpMI : ∀ x ∈ S_mid ∩ famQSet N sp, 0 < x := fun x hx => hpM x (Finset.mem_inter.mp hx).1
            have hpHI : ∀ x ∈ S_hi ∩ S1_core, 0 < x := fun x hx => hpH x (Finset.mem_inter.mp hx).1
            refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun q hq _ => Finset.sum_nonneg fun r hr => Finset.sum_nonneg fun s hs =>
              swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos (hpM q hq) (hpMI r hr)) (hpHI s hs)) hH hK).trans ?_
            refine Finset.sum_le_sum fun q hq => ?_
            refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun r hr _ => Finset.sum_nonneg fun s hs =>
              swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos (hpM q hq) (hpM r hr)) (hpHI s hs)) hH hK).trans ?_
            refine Finset.sum_le_sum fun r hr =>
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun s hs _ =>
                swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos (hpM q hq) (hpM r hr)) (hpH s hs)) hH hK
    -- Split `S_mid^3` into distinct + repeats, and `S_mid^2 × S_hi` into `q < r` + `q = r`
    have hmid3 : (1 / 6 : ℝ) * ∑ q ∈ S_mid, ∑ r ∈ S_mid, ∑ s ∈ S_mid, swKernelMaj c N (q * r * s) ≤
        (∑ a ∈ S_mid, ∑ b ∈ S_mid.filter (fun b => a < b), ∑ s ∈ S_mid.filter (fun s => b < s), swKernelMaj c N (a * b * s)) +
        (1 / 2 : ℝ) * ∑ p ∈ S_mid, ∑ t ∈ S_mid, swKernelMaj c N (t * p ^ 2) := by
      have hpart : ∑ q ∈ S_mid, ∑ r ∈ S_mid, ∑ s ∈ S_mid, swKernelMaj c N (q * r * s) =
          (∑ q ∈ S_mid, ∑ r ∈ S_mid, ∑ s ∈ S_mid, (if q ≠ r ∧ q ≠ s ∧ r ≠ s then swKernelMaj c N (q * r * s) else 0)) +
          (∑ q ∈ S_mid, ∑ r ∈ S_mid, ∑ s ∈ S_mid, (if ¬ (q ≠ r ∧ q ≠ s ∧ r ≠ s) then swKernelMaj c N (q * r * s) else 0)) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
      rw [hpart, sum_cube_distinct_eq_six]
      have hrep_eq : ∑ q ∈ S_mid, ∑ r ∈ S_mid, ∑ s ∈ S_mid,
            (if ¬ (q ≠ r ∧ q ≠ s ∧ r ≠ s) then swKernelMaj c N (q * r * s) else 0) =
          ∑ q ∈ S_mid, ∑ r ∈ S_mid, ∑ s ∈ S_mid,
            (if ¬ (q ≠ r ∧ q ≠ s ∧ r ≠ s) then (if 0 < q * r * s then swKernelMaj c N (q * r * s) else 0) else 0) :=
        Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => by
          have hpos : 0 < q * r * s := Nat.mul_pos (Nat.mul_pos (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.pos
            (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.pos) (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.pos
          simp [hpos]
      have hrep := sum_cube_repeat_le S_mid (fun m => if 0 < m then swKernelMaj c N m else 0) hKnn
      have hrep_R : ∑ p ∈ S_mid, ∑ t ∈ S_mid, (if 0 < t * p ^ 2 then swKernelMaj c N (t * p ^ 2) else 0) =
          ∑ p ∈ S_mid, ∑ t ∈ S_mid, swKernelMaj c N (t * p ^ 2) :=
        Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun t ht => by
          have hpos : 0 < t * p ^ 2 := Nat.mul_pos (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.pos
            (by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.pos; positivity)
          simp [hpos]
      rw [hrep_R] at hrep; rw [← hrep_eq] at hrep
      linarith
    have hmid2hi : (1 / 2 : ℝ) * ∑ q ∈ S_mid, ∑ r ∈ S_mid, ∑ s ∈ S_hi, swKernelMaj c N (q * r * s) =
        (∑ a ∈ S_mid, ∑ b ∈ S_mid.filter (fun b => a < b), ∑ s ∈ S_hi, swKernelMaj c N (a * b * s)) +
        (1 / 2 : ℝ) * ∑ p ∈ S_mid, ∑ t ∈ S_hi, swKernelMaj c N (t * p ^ 2) := by
      rw [sum_sq_split_lt_diag S_mid (fun q r => ∑ s ∈ S_hi, swKernelMaj c N (q * r * s)), mul_add, add_comm]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        have hswap : ∑ s ∈ S_hi, swKernelMaj c N (b * a * s) = ∑ s ∈ S_hi, swKernelMaj c N (a * b * s) :=
          Finset.sum_congr rfl fun s _ => by congr 1; ring
        rw [hswap]; ring
      · refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => by congr 1; ring)
    have hdisj : Disjoint S_mid S_hi := Finset.disjoint_filter.mpr fun p _ h1 h2 => not_lt.mpr h1 h2
    have hcomb_dist :
        (∑ a ∈ S_mid, ∑ b ∈ S_mid.filter (fun b => a < b), ∑ s ∈ S_mid.filter (fun s => b < s), swKernelMaj c N (a * b * s)) +
        (∑ a ∈ S_mid, ∑ b ∈ S_mid.filter (fun b => a < b), ∑ s ∈ S_hi, swKernelMaj c N (a * b * s)) ≤
        ∑ a ∈ P_Y, ∑ b ∈ P_Y.filter (fun b => a < b), ∑ s ∈ P_Y.filter (fun s => b < s), swKernelMaj c N (a * b * s) := by
      rw [← Finset.sum_add_distrib]
      have hinner : ∀ a ∈ S_mid,
          (∑ b ∈ S_mid.filter (fun b => a < b), ∑ s ∈ S_mid.filter (fun s => b < s), swKernelMaj c N (a * b * s)) +
          (∑ b ∈ S_mid.filter (fun b => a < b), ∑ s ∈ S_hi, swKernelMaj c N (a * b * s)) ≤
          ∑ b ∈ P_Y.filter (fun b => a < b), ∑ s ∈ P_Y.filter (fun s => b < s), swKernelMaj c N (a * b * s) := by
        intro a ha
        rw [← Finset.sum_add_distrib]
        have hsub_b : S_mid.filter (fun b => a < b) ⊆ P_Y.filter (fun b => a < b) :=
          Finset.filter_subset_filter _ (Finset.filter_subset _ _)
        refine (Finset.sum_le_sum fun b hb => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_b fun b hb _ => Finset.sum_nonneg fun s hs =>
            swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.pos
              (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.pos)
              (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.pos) hH hK)
        have hb_le : Real.log (b : ℝ) ≤ sp.rHi.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
        have hdisj_s : Disjoint (S_mid.filter (fun s => b < s)) S_hi :=
          Disjoint.mono_left (Finset.filter_subset _ _) hdisj
        rw [← Finset.sum_union hdisj_s]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s hs _ =>
          swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.pos
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2.pos)
            (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.pos) hH hK
        intro s hs
        rcases Finset.mem_union.mp hs with hs1 | hs2
        · have hs1' := Finset.mem_filter.mp hs1
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs1'.1).1, hs1'.2⟩
        · have hs2' := Finset.mem_filter.mp hs2
          refine Finset.mem_filter.mpr ⟨hs2'.1, ?_⟩
          have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2.pos
          have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hs2'.1).2.pos
          have hlog : Real.log (b : ℝ) < Real.log (s : ℝ) := lt_of_le_of_lt hb_le hs2'.2
          exact_mod_cast (Real.log_lt_log_iff hb_pos hs_pos).mp hlog
      exact (Finset.sum_le_sum hinner).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a ha _ =>
          Finset.sum_nonneg fun b hb => Finset.sum_nonneg fun s hs =>
            swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos (Finset.mem_filter.mp ha).2.pos
              (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.pos)
              (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.pos) hH hK)
    have hcomb_rep :
        (1 / 2 : ℝ) * ∑ p ∈ S_mid, ∑ t ∈ S_mid, swKernelMaj c N (t * p ^ 2) +
        (1 / 2 : ℝ) * ∑ p ∈ S_mid, ∑ t ∈ S_hi, swKernelMaj c N (t * p ^ 2) ≤
        (1 / 2 : ℝ) * ∑ p ∈ P_Y, ∑ t ∈ P_Y, qRemoval zs t * swKernelMaj c N (t * p ^ 2) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hsub_t : ∀ p ∈ S_mid,
          (∑ t ∈ S_mid, swKernelMaj c N (t * p ^ 2)) + (∑ t ∈ S_hi, swKernelMaj c N (t * p ^ 2)) ≤
          ∑ t ∈ P_Y, qRemoval zs t * swKernelMaj c N (t * p ^ 2) := by
        intro p hp
        rw [← Finset.sum_union hdisj]
        have hcongr : ∑ t ∈ P_Y, qRemoval zs t * swKernelMaj c N (t * p ^ 2) =
            ∑ t ∈ P_Y, swKernelMaj c N (t * p ^ 2) :=
          Finset.sum_congr rfl fun t ht => by rw [hqRem_one t ht, one_mul]
        rw [hcongr]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          fun t ht _ => swKernelMaj_nonneg hN2 (Nat.mul_pos (Finset.mem_filter.mp ht).2.pos
            (by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.pos; positivity)) hH hK
      exact (Finset.sum_le_sum hsub_t).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
          Finset.sum_nonneg fun t ht => by
            rw [hqRem_one t ht, one_mul]
            exact swKernelMaj_nonneg hN2 (Nat.mul_pos (Finset.mem_filter.mp ht).2.pos
              (by have := (Finset.mem_filter.mp hp).2.pos; positivity)) hH hK)
    unfold sharpZeroMedMass
    have hrew : (1 / ((6 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_core,
            qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
        (1 / ((2 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_core,
            qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s) =
        (1 / weightNormalizer c.mode (N : ℝ)) *
          ((1 / 6 : ℝ) * ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_core,
              qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
           (1 / 2 : ℝ) * ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_core,
              qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s)) := by ring
    rw [hrew]
    have hsum_all : (1 / 6 : ℝ) * ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_core,
            qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
        (1 / 2 : ℝ) * ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_core,
            qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s) ≤
        (∑ a ∈ P_Y, ∑ b ∈ P_Y.filter (fun b => a < b), ∑ s ∈ P_Y.filter (fun s => b < s), swKernelMaj c N (a * b * s)) +
        (1 / 2 : ℝ) * ∑ p ∈ P_Y, ∑ t ∈ P_Y, qRemoval zs t * swKernelMaj c N (t * p ^ 2) := by
      have hA := mul_le_mul_of_nonneg_left h0_le (by norm_num : (0 : ℝ) ≤ 1 / 6) |>.trans hmid3
      have hB := (mul_le_mul_of_nonneg_left h1_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hmid2hi.le
      linarith
    have hm := mul_le_mul_of_nonneg_left hsum_all (by positivity : (0 : ℝ) ≤ 1 / weightNormalizer c.mode (N : ℝ))
    refine hm.trans (le_of_eq ?_); ring
  -- Bound the 3 strip sums via `strip_peel_le` + `pair_strip_int_le`
  have hS0_lo_sub : S0_lo ⊆ (Finset.Ioc (Nat.floor (Real.exp (w0.2.1.val - w0.2.2.2.1.val))) (Nat.floor (Real.exp w0.2.1.val))).filter Nat.Prime := by
    intro s hs; have hs' := Finset.mem_filter.mp hs
    have hsm := (mem_swSharpPrimes_log_iff (N := N)).mp (hfamS0_eq ▸ hs'.1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.floor_lt (Real.exp_pos _).le).mpr ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hsm.1.pos)).mp hsm.2.2.1),
       Nat.le_floor ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hsm.1.pos)).mp hs'.2)⟩, hsm.1⟩
  have hS0_lo_le := strip_peel_le hGRH hN2 hsi hbDen hz4 hy8 hLb hH hK (by decide : 0 < 6) hz_le_qLo hrLo_y hfw0_le1 hS0_lo_sub zs
  have hS0_hi_le : (1 / ((6 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
        ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_hi,
          qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) ≤
      ((1 / (6 : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val *
          (if st2Cond = true then sumInvPrimesIoc w0.2.2.1.val (w0.2.2.1.val + w0.2.2.2.2.val) else 0))) *
        bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) := by
    by_cases hst2 : st2Cond = true
    · simp only [hst2, ↓reduceIte]
      have hsub : S0_hi ⊆ (Finset.Ioc (Nat.floor (Real.exp w0.2.2.1.val)) (Nat.floor (Real.exp (w0.2.2.1.val + w0.2.2.2.2.val)))).filter Nat.Prime := by
        intro s hs; have hs' := Finset.mem_filter.mp hs
        have hsm := (mem_swSharpPrimes_log_iff (N := N)).mp (hfamS0_eq ▸ hs'.1)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨(Nat.floor_lt (Real.exp_pos _).le).mpr ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hsm.1.pos)).mp hs'.2),
           Nat.le_floor ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hsm.1.pos)).mp hsm.2.2.2)⟩, hsm.1⟩
      exact strip_peel_le hGRH hN2 hsi hbDen hz4 hy8 hLb hH hK (by decide : 0 < 6) hz_le_qLo hrLo_y hfw0_le1 hsub zs
    · simp [hst2]
      have hsum0 : ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_hi,
          qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) = 0 := by
        refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
        have hs' := Finset.mem_filter.mp hs
        have hqm := (mem_swSharpPrimes_log_iff (N := N)).mp hq
        have hrm := (mem_swSharpPrimes_log_iff (N := N)).mp hr
        have hsm := (mem_swSharpPrimes_log_iff (N := N)).mp (hfamS0_eq ▸ hs'.1)
        have hnotlt : ¬ RatQ.lt w0.2.2.1 ((top.sub sp.qLo).sub sp.rLo) = true := by
          intro hlt; dsimp [st2Cond] at hst2; simp [htrans_f, hlt] at hst2
        have hge : ((top.sub sp.qLo).sub sp.rLo).val ≤ w0.2.2.1.val := by
          by_contra hlt; push Not at hlt
          exact hnotlt ((RatQ.lt_iff hw0_ex.2.2.1 (RatQ.sub_wf (top.sub sp.qLo) sp.rLo)).mpr hlt)
        rw [RatQ.sub_val (RatQ.sub_wf top sp.qLo) hsp_wf.2.2.1, RatQ.sub_val htop_wf hsp_wf.1, htop_val] at hge
        have hK0 := swKernelMaj_zero_of_log_gt_top hN2 hqm.1.pos hrm.1.pos hsm.1.pos hLb hH hK
          (by rw [← hexp_val]; linarith [hqm.2.2.1, hrm.2.2.1, hs'.2, hge])
        rw [hK0, mul_zero]
      rw [hsum0, mul_zero]
  have hS1_lo_sub : S1_lo ⊆ (Finset.Ioc (Nat.floor (Real.exp (w1.2.1.val - w1.2.2.2.1.val))) (Nat.floor (Real.exp w1.2.1.val))).filter Nat.Prime := by
    intro s hs; have hs' := Finset.mem_filter.mp hs
    have hsm := (mem_swSharpPrimes_log_iff (N := N)).mp (hfamS1_eq ▸ hs'.1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.floor_lt (Real.exp_pos _).le).mpr ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hsm.1.pos)).mp hsm.2.2.1),
       Nat.le_floor ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hsm.1.pos)).mp hs'.2)⟩, hsm.1⟩
  have hS1_lo_le := strip_peel_le hGRH hN2 hsi hbDen hz4 hy8 hLb hH hK (by decide : 0 < 2) hz_le_qLo hrLo_y hfw1_le1 hS1_lo_sub zs
  have hdecomp : famCorePrincMass k c N zs sp f0 + famCorePrincMass k c N zs sp f1 =
      ((1 / ((6 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_core,
            qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
       (1 / ((2 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_core,
            qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s)) +
      ((1 / ((6 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_lo,
            qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
       (1 / ((6 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_hi,
            qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
       (1 / ((2 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_lo,
            qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s)) := by
    unfold famCorePrincMass; rw [hfd_ok.1, hfd_ok.2]; push_cast
    have h0 : ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ famSSet k N f0,
          qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) =
        (∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_lo, qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s)) +
        (∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_hi, qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s)) +
        (∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_core, qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s)) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r hr => hsplit_f0 q hq r hr
    have h1 : ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ famSSet k N f1,
          qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s) =
        (∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_lo, qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s)) +
        (∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_core, qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s)) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r hr => hsplit_f1 q hq r hr
    rw [h0, h1]; ring
  rw [hdecomp]
  have hstrips_real :
      (1 / ((6 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_lo,
            qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
      (1 / ((6 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_hi,
            qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
      (1 / ((2 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
          ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_lo,
            qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s) ≤
      ((pairStripTerm22 k top (f0, f1) : ℝ) / (SW22 : ℝ)) *
        bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) := by
    have hsum3 :
        (1 / ((6 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
            ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_lo,
              qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
        (1 / ((6 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
            ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S0_hi,
              qRemoval zs q * swRWeight sp r * famSWeight k f0 s * swKernelMaj c N (q * r * s) +
        (1 / ((2 : ℝ) * weightNormalizer c.mode (N : ℝ))) *
            ∑ q ∈ famQSet N sp, ∑ r ∈ swRPrimes N sp, ∑ s ∈ S1_lo,
              qRemoval zs q * swRWeight sp r * famSWeight k f1 s * swKernelMaj c N (q * r * s) ≤
        ((1 / (6 : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val *
            (sumInvPrimesIoc (w0.2.1.val - w0.2.2.2.1.val) w0.2.1.val +
              if st2Cond = true then sumInvPrimesIoc w0.2.2.1.val (w0.2.2.1.val + w0.2.2.2.2.val) else 0)) +
         (if sp.trans.isPos = false then
            (1 / (2 : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val *
              sumInvPrimesIoc (w1.2.1.val - w1.2.2.2.1.val) w1.2.1.val) else 0)) *
        bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) := by
      simp only [htrans_f, ↓reduceIte]
      have := add_le_add (add_le_add hS0_lo_le hS0_hi_le) hS1_lo_le
      refine this.trans (le_of_eq ?_); ring
    have hint := pair_strip_int_le hGRH (top := top) hqr0 hw0 hw1 hfd_ok.1 hfd_ok.2 (by decide) (by decide)
      ⟨hsp_wf.1, hsp_wf.2.1, hsp_wf.2.2.1, hsp_wf.2.2.2.1⟩
      ⟨hw0_ex.2.1, hw0_ex.2.2.1, hw0_ex.2.2.2.1, hw0_ex.2.2.2.2.1⟩
      ⟨hw1_ex.2.1, hw1_ex.2.2.1, hw1_ex.2.2.2.1, hw1_ex.2.2.2.2.1⟩
      (by linarith)
      (by simpa [RatQ.ofNat, RatQ.val] using (RatQ.le_iff hsp_wf.2.1 (RatQ.ofNat_wf 10000)).mp hbnd.1)
      (by rw [RatQ.sub_val hw0_ex.2.1 hw0_ex.2.2.2.1]; linarith [hw0_ex.2.2.2.2.2])
      hw0_le hw0_wHi_pos.le
      (by simpa [RatQ.ofNat, RatQ.val] using (RatQ.le_iff (RatQ.add_wf w0.2.2.1 w0.2.2.2.2) (RatQ.ofNat_wf 10000)).mp hbnd.2.2.1)
      (by rw [RatQ.sub_val hw1_ex.2.1 hw1_ex.2.2.2.1]; linarith [hw1_ex.2.2.2.2.2])
      (by simpa [RatQ.ofNat, RatQ.val] using (RatQ.le_iff hw1_ex.2.1 (RatQ.ofNat_wf 10000)).mp hbnd.2.2.2)
      (by linarith)
    have hfac_nn : 0 ≤ bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) := by
      have hb_pos : 0 < bQ.val := lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (by lia : 1 < N))) hLb
      have hmom_nn : (0 : ℝ) ≤ (moment22 : ℝ) / (SW22 : ℝ) :=
        tm_moment22_nonneg hGRH hN2 hsi hbDen hy8 hLb hK
      have hrem_nn : (0 : ℝ) ≤ (removal22 : ℝ) / (SW22 : ℝ) := by
        obtain ⟨q0, hq0⟩ : ∃ q : ℕ, Real.exp zQ.val < (q : ℝ) := ⟨Nat.floor (Real.exp zQ.val) + 1, by push_cast; exact Nat.lt_floor_add_one _⟩
        exact zero_le_one.trans (tm_removal22_sound hzQ_wf hz4R zs hq0).2
      positivity
    refine hsum3.trans ?_
    have hm := mul_le_mul_of_nonneg_right hint hfac_nn
    push_cast at hm
    simpa only [mul_assoc] using hm
  exact add_le_add hcore_le hstrips_real

/-! ### 5.4 Group Disjointness Induction & `groupSmoothedMass18WithF1_sound` -/

private lemma goPairs_and_span_spec (k N : ℕ) (yQ : RatQ) (_hyQ : yQ.WF)
    (F : ℕ → ℝ) (hFnn : ∀ q, 0 ≤ F q)
    (R : ℕ → ℝ) (hRnn : ∀ q, 0 ≤ R q)
    (Z Rz : ℝ) (hZnn : 0 ≤ Z) (hRznn : 0 ≤ Rz) :
    ∀ (ps : List (FamilyWitness × FamilyWitness))
      (hasOne : Bool) (lo hi : RatQ) (hasZero incZ ok : Bool),
      (hasOne = true → lo.WF ∧ hi.WF ∧ lo.val ≤ hi.val) →
      (hasZero = true → incZ = true) →
      (∀ pr ∈ ps, ∃ sp mp w0 ci0 md0 w1 ci1 md1,
        (qrTreeOfChunk k).get (fwQrIdx pr.1) = some (sp, mp) ∧
        envLookupBMax k (fwSWinIdx pr.1) = some (w0, ci0, md0) ∧
        envLookupBMax k (fwSWinIdx pr.2) = some (w1, ci1, md1) ∧
        sp.qLo.WF ∧ sp.qHi.WF ∧ (ratEq sp.qLo yQ = false → sp.qLo.val ≤ sp.qHi.val)) →
      checkGroupDisjointAndBnd.goPairs k yQ (RatQ.ofNat 10000) ps hasOne hi hasZero = true →
      let span := groupQSpan.go k yQ ps hasOne lo hi incZ ok
      (∀ pr ∈ ps, ∀ sp mp w0 ci0 md0 w1 ci1 md1,
        (qrTreeOfChunk k).get (fwQrIdx pr.1) = some (sp, mp) →
        envLookupBMax k (fwSWinIdx pr.1) = some (w0, ci0, md0) →
        envLookupBMax k (fwSWinIdx pr.2) = some (w1, ci1, md1) →
        RatQ.le sp.qHi (RatQ.ofNat 10000) = true ∧ RatQ.le sp.rHi (RatQ.ofNat 10000) = true ∧
        RatQ.le (w0.2.2.1.add w0.2.2.2.2) (RatQ.ofNat 10000) = true ∧ RatQ.le w1.2.1 (RatQ.ofNat 10000) = true) ∧
      (ps.map fun pr =>
        match (qrTreeOfChunk k).get (fwQrIdx pr.1) with
        | some (sp, _) => if ratEq sp.qLo yQ then 0 else ∑ q ∈ famQSet N sp, F q
        | none => 0).sum ≤
        (if span.1 then ∑ q ∈ (swAllSharpPrimes span.2.1.val span.2.2.1.val).filter
            (fun q : ℕ => ¬ (hasOne = true ∧ Real.log (q : ℝ) ≤ hi.val)), F q else 0) ∧
      (ps.map fun pr =>
        match (qrTreeOfChunk k).get (fwQrIdx pr.1) with
        | some (sp, _) => if ratEq sp.qLo yQ then 0 else ∑ q ∈ famQSet N sp, R q
        | none => 0).sum ≤
        (if span.1 then ∑ q ∈ (swAllSharpPrimes span.2.1.val span.2.2.1.val).filter
            (fun q : ℕ => ¬ (hasOne = true ∧ Real.log (q : ℝ) ≤ hi.val)), R q else 0) ∧
      (ps.map fun pr =>
        match (qrTreeOfChunk k).get (fwQrIdx pr.1) with
        | some (sp, _) => if ratEq sp.qLo yQ then Z else 0
        | none => 0).sum ≤ (if hasZero = false ∧ span.2.2.2.1 = true then Z else 0) ∧
      (ps.map fun pr =>
        match (qrTreeOfChunk k).get (fwQrIdx pr.1) with
        | some (sp, _) => if ratEq sp.qLo yQ then Rz else 0
        | none => 0).sum ≤ (if hasZero = false ∧ span.2.2.2.1 = true then Rz else 0) := by
  intro ps
  induction ps with
  | nil =>
    intro hasOne lo hi hasZero incZ ok _ _ _ _
    dsimp only
    rw [groupQSpan.go.eq_def]; dsimp only
    refine ⟨(fun _ h => nomatch h), ?_, ?_, ?_, ?_⟩
    · simp only [List.map_nil, List.sum_nil]; split_ifs
      · exact Finset.sum_nonneg fun q _ => hFnn q
      · exact le_rfl
    · simp only [List.map_nil, List.sum_nil]; split_ifs
      · exact Finset.sum_nonneg fun q _ => hRnn q
      · exact le_rfl
    · simp only [List.map_nil, List.sum_nil]; split_ifs <;> linarith
    · simp only [List.map_nil, List.sum_nil]; split_ifs <;> linarith
  | cons pr rest ih =>
    intro hasOne lo hi hasZero incZ ok hwf hZimp hall hgo
    rcases pr with ⟨f0, f1⟩
    obtain ⟨sp, mp, w0, ci0, md0, w1, ci1, md1, hqr, hw0, hw1, hqL_wf, hqH_wf, hqLH⟩ := hall (f0, f1) (by simp)
    have hrest_all := fun p hp => hall p (List.mem_cons_of_mem _ hp)
    rw [checkGroupDisjointAndBnd.goPairs.eq_def] at hgo
    simp only [hqr, hw0, hw1] at hgo
    have hokBnd : (RatQ.le sp.qHi (RatQ.ofNat 10000) && RatQ.le sp.rHi (RatQ.ofNat 10000) &&
        RatQ.le (w0.2.2.1.add w0.2.2.2.2) (RatQ.ofNat 10000) && RatQ.le w1.2.1 (RatQ.ofNat 10000)) = true := by
      cases h2 : (RatQ.le sp.qHi (RatQ.ofNat 10000) && RatQ.le sp.rHi (RatQ.ofNat 10000) &&
        RatQ.le (w0.2.2.1.add w0.2.2.2.2) (RatQ.ofNat 10000) && RatQ.le w1.2.1 (RatQ.ofNat 10000))
      · simp [h2] at hgo
      · rfl
    simp only [hokBnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgo
    have hokBnd4 : RatQ.le sp.qHi (RatQ.ofNat 10000) = true ∧ RatQ.le sp.rHi (RatQ.ofNat 10000) = true ∧
        RatQ.le (w0.2.2.1.add w0.2.2.2.2) (RatQ.ofNat 10000) = true ∧ RatQ.le w1.2.1 (RatQ.ofNat 10000) = true := by
      simp only [Bool.and_eq_true] at hokBnd; exact ⟨hokBnd.1.1.1, hokBnd.1.1.2, hokBnd.1.2, hokBnd.2⟩
    dsimp only
    rw [groupQSpan.go.eq_def]; simp only [hqr]
    by_cases hZ : ratEq sp.qLo yQ = true
    · simp only [hZ, ↓reduceIte] at hgo ⊢
      have hhzF : hasZero = false := by
        cases hh : hasZero
        · rfl
        · simp [hh] at hgo
      subst hhzF
      simp only [Bool.false_eq_true, ↓reduceIte] at hgo
      have hih := ih hasOne lo hi true true ok hwf (fun _ => rfl) hrest_all hgo
      have hinc_t : (groupQSpan.go k yQ rest hasOne lo hi true ok).2.2.2.1 = true := by
        have hgo_inc : ∀ (l : List (FamilyWitness × FamilyWitness)) ho l0 h0 o0,
            (groupQSpan.go k yQ l ho l0 h0 true o0).2.2.2.1 = true := by
          intro l; induction l with
          | nil => intro ho l0 h0 o0; rw [groupQSpan.go.eq_def]
          | cons p ps ihl =>
            intro ho l0 h0 o0; rw [groupQSpan.go.eq_def]; dsimp only
            cases (qrTreeOfChunk k).get (fwQrIdx p.1) with
            | none => rfl
            | some v => rcases v with ⟨sp', mp'⟩; dsimp only; split_ifs <;> exact ihl _ _ _ _
        exact hgo_inc rest hasOne lo hi ok
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro pr' hpr' sp' mp' w0' ci0' md0' w1' ci1' md1' hq' h0' h1'
        rcases List.mem_cons.mp hpr' with rfl | hmem
        · rw [hqr] at hq'; rw [hw0] at h0'; rw [hw1] at h1'
          cases hq'; cases h0'; cases h1'; exact hokBnd4
        · exact hih.1 pr' hmem sp' mp' w0' ci0' md0' w1' ci1' md1' hq' h0' h1'
      · simpa only [List.map_cons, List.sum_cons, hqr, hZ, ↓reduceIte, zero_add] using hih.2.1
      · simpa only [List.map_cons, List.sum_cons, hqr, hZ, ↓reduceIte, zero_add] using hih.2.2.1
      · simp only [List.map_cons, List.sum_cons, hqr, hZ, ↓reduceIte, hinc_t, and_self]
        have hrest0 : (rest.map fun pr => match (qrTreeOfChunk k).get (fwQrIdx pr.1) with
            | some (sp, _) => if ratEq sp.qLo yQ = true then Z else 0 | none => 0).sum ≤ 0 := by
          simpa using hih.2.2.2.1
        linarith
      · simp only [List.map_cons, List.sum_cons, hqr, hZ, ↓reduceIte, hinc_t, and_self]
        have hrest0 : (rest.map fun pr => match (qrTreeOfChunk k).get (fwQrIdx pr.1) with
            | some (sp, _) => if ratEq sp.qLo yQ = true then Rz else 0 | none => 0).sum ≤ 0 := by
          simpa using hih.2.2.2.2
        linarith
    · have hZF : ratEq sp.qLo yQ = false := Bool.eq_false_iff.mpr hZ
      simp only [hZF, Bool.false_eq_true, ↓reduceIte] at hgo ⊢
      have hqLH' : sp.qLo.val ≤ sp.qHi.val := hqLH hZF
      -- Helper: monotonicity of `groupQSpan.go` when `hasOne = true`
      have hspan_mono : ∀ (l : List (FamilyWitness × FamilyWitness)) (l0 h0 : RatQ) iZ o0,
          l0.WF → h0.WF → l0.val ≤ h0.val →
          (∀ p ∈ l, ∃ s m, (qrTreeOfChunk k).get (fwQrIdx p.1) = some (s, m) ∧ s.qLo.WF ∧ s.qHi.WF) →
          (groupQSpan.go k yQ l true l0 h0 iZ o0).1 = true ∧
          (groupQSpan.go k yQ l true l0 h0 iZ o0).2.1 = l0 ∧
          (groupQSpan.go k yQ l true l0 h0 iZ o0).2.2.1.WF ∧
          h0.val ≤ (groupQSpan.go k yQ l true l0 h0 iZ o0).2.2.1.val := by
        intro l; induction l with
        | nil => intro l0 h0 iZ o0 _ hh _ _; rw [groupQSpan.go.eq_def]; exact ⟨rfl, rfl, hh, le_rfl⟩
        | cons p ps ihl =>
          intro l0 h0 iZ o0 hl0 hh0 hle hall_l
          obtain ⟨s, m, hg, hsL, hsH⟩ := hall_l p (by simp)
          have hps := fun q hq => hall_l q (List.mem_cons_of_mem _ hq)
          rw [groupQSpan.go.eq_def]; simp only [hg]
          by_cases hzp : ratEq s.qLo yQ = true
          · simp only [hzp, ↓reduceIte]; exact ihl l0 h0 true o0 hl0 hh0 hle hps
          · simp only [hzp, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
            by_cases hcmp : RatQ.le h0 s.qHi = true
            · simp only [hcmp, ↓reduceIte]
              have hle2 : h0.val ≤ s.qHi.val := (RatQ.le_iff hh0 hsH).mp hcmp
              have hr := ihl l0 s.qHi iZ (o0 && RatQ.le s.qLo h0) hl0 hsH (hle.trans hle2) hps
              exact ⟨hr.1, hr.2.1, hr.2.2.1, hle2.trans hr.2.2.2⟩
            · have hcmpF : RatQ.le h0 s.qHi = false := Bool.eq_false_iff.mpr hcmp
              simp only [hcmpF, Bool.false_eq_true, ↓reduceIte]
              exact ihl l0 h0 iZ (o0 && RatQ.le s.qLo h0) hl0 hh0 hle hps
      have hrest_wf : ∀ p ∈ rest, ∃ s m, (qrTreeOfChunk k).get (fwQrIdx p.1) = some (s, m) ∧ s.qLo.WF ∧ s.qHi.WF := by
        intro p hp; obtain ⟨s, m, _, _, _, _, _, _, h1, _, _, h2, h3, _⟩ := hrest_all p hp; exact ⟨s, m, h1, h2, h3⟩
      cases hho : hasOne with
      | false =>
        simp only [hho, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hgo ⊢
        have hih := ih true sp.qLo sp.qHi hasZero incZ ok (fun _ => ⟨hqL_wf, hqH_wf, hqLH'⟩) hZimp hrest_all hgo
        have hmo := hspan_mono rest sp.qLo sp.qHi incZ ok hqL_wf hqH_wf hqLH' hrest_wf
        set span := groupQSpan.go k yQ rest true sp.qLo sp.qHi incZ ok
        have hadd_sum : ∀ (G : ℕ → ℝ) (hGnn : ∀ q, 0 ≤ G q),
            (∑ q ∈ famQSet N sp, G q) +
              (∑ q ∈ (swAllSharpPrimes span.2.1.val span.2.2.1.val).filter (fun q : ℕ => ¬ (true = true ∧ Real.log (q : ℝ) ≤ sp.qHi.val)), G q) ≤
            ∑ q ∈ (swAllSharpPrimes span.2.1.val span.2.2.1.val).filter (fun q : ℕ => ¬ (false = true ∧ Real.log (q : ℝ) ≤ hi.val)), G q := by
          intro G hGnn
          have hsub1 : famQSet N sp ⊆ (swAllSharpPrimes span.2.1.val span.2.2.1.val).filter (fun q : ℕ => Real.log (q : ℝ) ≤ sp.qHi.val) := by
            intro q hq
            have hqm := (mem_swSharpPrimes_log_iff (N := N)).mp hq
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hqm.1⟩, hqm.2.2.2⟩
            · rw [hmo.2.1]; exact (Nat.floor_lt (Real.exp_pos _).le).mpr ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hqm.1.pos)).mp hqm.2.2.1)
            · exact Nat.le_floor ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hqm.1.pos)).mp (hqm.2.2.2.trans hmo.2.2.2))
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun q _ _ => hGnn q)
          refine (add_le_add h1 le_rfl).trans (le_of_eq ?_)
          have hdisj : Disjoint ((swAllSharpPrimes span.2.1.val span.2.2.1.val).filter (fun q : ℕ => Real.log (q : ℝ) ≤ sp.qHi.val))
              ((swAllSharpPrimes span.2.1.val span.2.2.1.val).filter (fun q : ℕ => ¬ (true = true ∧ Real.log (q : ℝ) ≤ sp.qHi.val))) :=
            Finset.disjoint_filter.mpr fun q _ h1 h2 => h2 ⟨rfl, h1⟩
          rw [← Finset.sum_union hdisj]
          congr 1; ext q; simp only [Finset.mem_union, Finset.mem_filter, Bool.false_eq_true, false_and, not_false_eq_true, and_true, true_and]
          tauto
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro pr' hpr' sp' mp' w0' ci0' md0' w1' ci1' md1' hq' h0' h1'
          rcases List.mem_cons.mp hpr' with rfl | hmem
          · rw [hqr] at hq'; rw [hw0] at h0'; rw [hw1] at h1'; cases hq'; cases h0'; cases h1'; exact hokBnd4
          · exact hih.1 pr' hmem sp' mp' w0' ci0' md0' w1' ci1' md1' hq' h0' h1'
        · simp only [List.map_cons, List.sum_cons, hqr, hZF, Bool.false_eq_true, ↓reduceIte, hmo.1]
          have h2 := hih.2.1; simp only [hmo.1, ↓reduceIte] at h2
          exact (add_le_add le_rfl h2).trans (hadd_sum F hFnn)
        · simp only [List.map_cons, List.sum_cons, hqr, hZF, Bool.false_eq_true, ↓reduceIte, hmo.1]
          have h2 := hih.2.2.1; simp only [hmo.1, ↓reduceIte] at h2
          exact (add_le_add le_rfl h2).trans (hadd_sum R hRnn)
        · simpa only [List.map_cons, List.sum_cons, hqr, hZF, Bool.false_eq_true, ↓reduceIte, zero_add] using hih.2.2.2.1
        · simpa only [List.map_cons, List.sum_cons, hqr, hZF, Bool.false_eq_true, ↓reduceIte, zero_add] using hih.2.2.2.2
      | true =>
        simp only [hho, true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgo ⊢
        have hhi_le_qLo : RatQ.le hi sp.qLo = true := by
          cases h2 : RatQ.le hi sp.qLo
          · simp [h2] at hgo
          · rfl
        simp only [hhi_le_qLo, Bool.not_true] at hgo
        have ⟨hlo_wf, hhi_wf, hlohi⟩ := hwf hho
        have hhi_qLo_R : hi.val ≤ sp.qLo.val := (RatQ.le_iff hhi_wf hqL_wf).mp hhi_le_qLo
        have hhi_qHi_t : RatQ.le hi sp.qHi = true := (RatQ.le_iff hhi_wf hqH_wf).mpr (hhi_qLo_R.trans hqLH')
        simp only [hhi_qHi_t, ↓reduceIte]
        have hih := ih true lo sp.qHi hasZero incZ (ok && RatQ.le sp.qLo hi)
          (fun _ => ⟨hlo_wf, hqH_wf, hlohi.trans (hhi_qLo_R.trans hqLH')⟩) hZimp hrest_all hgo
        have hmo := hspan_mono rest lo sp.qHi incZ (ok && RatQ.le sp.qLo hi) hlo_wf hqH_wf (hlohi.trans (hhi_qLo_R.trans hqLH')) hrest_wf
        set span := groupQSpan.go k yQ rest true lo sp.qHi incZ (ok && RatQ.le sp.qLo hi)
        have hadd_sum : ∀ (G : ℕ → ℝ) (hGnn : ∀ q, 0 ≤ G q),
            (∑ q ∈ famQSet N sp, G q) +
              (∑ q ∈ (swAllSharpPrimes span.2.1.val span.2.2.1.val).filter (fun q : ℕ => ¬ (true = true ∧ Real.log (q : ℝ) ≤ sp.qHi.val)), G q) ≤
            ∑ q ∈ (swAllSharpPrimes span.2.1.val span.2.2.1.val).filter (fun q : ℕ => ¬ (true = true ∧ Real.log (q : ℝ) ≤ hi.val)), G q := by
          intro G hGnn
          have hsub1 : famQSet N sp ⊆ (swAllSharpPrimes span.2.1.val span.2.2.1.val).filter
              (fun q : ℕ => hi.val < Real.log (q : ℝ) ∧ Real.log (q : ℝ) ≤ sp.qHi.val) := by
            intro q hq
            have hqm := (mem_swSharpPrimes_log_iff (N := N)).mp hq
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hqm.1⟩, by linarith [hqm.2.2.1], hqm.2.2.2⟩
            · rw [hmo.2.1]; exact (Nat.floor_lt (Real.exp_pos _).le).mpr ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hqm.1.pos)).mp (by linarith [hqm.2.2.1]))
            · exact Nat.le_floor ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hqm.1.pos)).mp (hqm.2.2.2.trans hmo.2.2.2))
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun q _ _ => hGnn q)
          refine (add_le_add h1 le_rfl).trans ?_
          have hdisj : Disjoint ((swAllSharpPrimes span.2.1.val span.2.2.1.val).filter (fun q : ℕ => hi.val < Real.log (q : ℝ) ∧ Real.log (q : ℝ) ≤ sp.qHi.val))
              ((swAllSharpPrimes span.2.1.val span.2.2.1.val).filter (fun q : ℕ => ¬ (true = true ∧ Real.log (q : ℝ) ≤ sp.qHi.val))) :=
            Finset.disjoint_filter.mpr fun q _ h1 h2 => h2 ⟨rfl, h1.2⟩
          rw [← Finset.sum_union hdisj]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => hGnn q)
          intro q hq
          rcases Finset.mem_union.mp hq with hq1 | hq2
          · have hq1' := Finset.mem_filter.mp hq1
            exact Finset.mem_filter.mpr ⟨hq1'.1, fun h => not_lt.mpr h.2 hq1'.2.1⟩
          · have hq2' := Finset.mem_filter.mp hq2
            refine Finset.mem_filter.mpr ⟨hq2'.1, fun h => hq2'.2 ⟨rfl, h.2.trans (hhi_qLo_R.trans hqLH')⟩⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro pr' hpr' sp' mp' w0' ci0' md0' w1' ci1' md1' hq' h0' h1'
          rcases List.mem_cons.mp hpr' with rfl | hmem
          · rw [hqr] at hq'; rw [hw0] at h0'; rw [hw1] at h1'; cases hq'; cases h0'; cases h1'; exact hokBnd4
          · exact hih.1 pr' hmem sp' mp' w0' ci0' md0' w1' ci1' md1' hq' h0' h1'
        · simp only [List.map_cons, List.sum_cons, hqr, hZF, Bool.false_eq_true, ↓reduceIte, hmo.1]
          have h2 := hih.2.1; simp only [hmo.1, ↓reduceIte] at h2
          exact (add_le_add le_rfl h2).trans (hadd_sum F hFnn)
        · simp only [List.map_cons, List.sum_cons, hqr, hZF, Bool.false_eq_true, ↓reduceIte, hmo.1]
          have h2 := hih.2.2.1; simp only [hmo.1, ↓reduceIte] at h2
          exact (add_le_add le_rfl h2).trans (hadd_sum R hRnn)
        · simpa only [List.map_cons, List.sum_cons, hqr, hZF, Bool.false_eq_true, ↓reduceIte, zero_add] using hih.2.2.2.1
        · simpa only [List.map_cons, List.sum_cons, hqr, hZF, Bool.false_eq_true, ↓reduceIte, zero_add] using hih.2.2.2.2

/-- Complete soundness of `groupSmoothedMass18WithF1`: given a valid `centre18` bounding
    `groupSharpCentreMass k c g N zs` (up to `exp(2 * expansion)`), the total group core
    principal mass is bounded by `groupSmoothedMass18WithF1 k c g centre18 / SW18`. -/
theorem groupSmoothedMass18WithF1_sound (hGRH : CitedPremises.UpstreamGRHPremise)
    {k N : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert} {centre18 : ℤ}
    (hN2 : 2 ≤ N) (hsi : 0 < c.stepInv) (hbDen : 0 < c.bDen)
    (hz4 : 4 * c.stepInv ≤ c.zBin) (hzy : c.zBin ≤ c.yBin) (hy8 : 8 * c.stepInv ≤ c.yBin)
    (hcut_z : c.zBin ≤ (g.cap - 1) / 3) (hcut_y : (g.cap - 1) / 3 < c.yBin)
    (heven_len : g.families.length % 2 = 0)
    (hLb : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hH : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (hpairs : (pairsOfFW g.families).all (fun pr => checkFamPair k c g pr.1 pr.2) = true)
    (hextra : checkGroupDecompExtra k c g = true)
    (hdisj : checkGroupDisjointAndBnd k c g = true)
    (hcentre_nn : 0 ≤ centre18)
    (hcentre : groupSharpCentreMass k c g N (Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))) ≤
      ((centre18 : ℝ) / (SW18 : ℝ)) *
        Real.exp (2 * (match c.mode with | .quad => (0 : ℝ) | .linear => 1 / 1000))) :
    let zs := Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))
    (g.families.map fun f =>
      match (qrTreeOfChunk k).get (fwQrIdx f) with
      | some (sp, _) => famCorePrincMass k c N zs sp f
      | none => 0).sum ≤
    (groupSmoothedMass18WithF1 k c g centre18 : ℝ) / (SW18 : ℝ) := by
  intro zs
  have hS22 := tm_SW22_pos
  have hS18 := SW18_real_pos
  set bQ : RatQ := ⟨c.bNum, c.bDen⟩
  set zQ : RatQ := ⟨c.zBin, c.stepInv⟩
  set yQ : RatQ := ⟨c.yBin, c.stepInv⟩
  set expansion : RatQ := match c.mode with | .quad => ⟨0, 1⟩ | .linear => ⟨1, 1000⟩
  set top := bQ.add expansion
  set ps := pairsOfFW g.families
  have hzQ_wf : zQ.WF := hsi
  have hyQ_wf : yQ.WF := hsi
  have hbQ_wf : bQ.WF := hbDen
  have hz4R : (4 : ℝ) ≤ zQ.val := by
    dsimp [zQ]; unfold RatQ.val; dsimp only; rw [le_div_iff₀ (Nat.cast_pos.mpr hsi)]; exact_mod_cast hz4
  have hy8R : (8 : ℝ) ≤ yQ.val := by
    dsimp [yQ]; unfold RatQ.val; dsimp only; rw [le_div_iff₀ (Nat.cast_pos.mpr hsi)]; exact_mod_cast hy8
  have hb_pos : 0 < bQ.val := lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (by lia : 1 < N))) hLb
  have hexp_val : expansion.val = match c.mode with | .quad => (0 : ℝ) | .linear => 1 / 1000 := by
    dsimp [expansion]; cases c.mode <;> unfold RatQ.val <;> norm_num
  -- Handle empty group separately (so non-empty groups automatically satisfy `c.yBin ≤ 10000 * c.stepInv`)
  by_cases hps_nil : ps = []
  · have hfam_nil : g.families = [] := by
      cases hfl : g.families with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => simp [hfl] at heven_len
        | cons b tl' => dsimp [ps] at hps_nil; simp [hfl, pairsOfFW] at hps_nil
    rw [hfam_nil]; simp only [List.map_nil, List.sum_nil]
    unfold groupSmoothedMass18WithF1; simp only [hfam_nil, pairsOfFW, List.foldl_nil]
    set moment22 : ℤ := match c.mode with
      | .quad => 6 * betaMomentUpper18 yQ bQ 0 * 10000
      | .linear => 2 * primeMomentCeiling22 yQ
    set yrec22 := expNegHi22 yQ.num.toNat yQ.den
    set repCoeff : RatQ := match c.mode with | .quad => ⟨9, 2⟩ | .linear => RatQ.ofNat 6
    set repB := repCoeff.mul bQ
    set repB22 := ceilDiv (repB.num * SW22) (repB.den : ℤ)
    set repeats22 := if bleInt SW22 yrec22 then SW22 * 10 else mulHi22 repB22 (ceilDiv (yrec22 * SW22) (SW22 - yrec22))
    set zrec22 := expNegHi22 zQ.num.toNat zQ.den
    set removal22 := if bleInt SW22 (2 * zrec22) then SW22 * 10 else SW22 + ceilDiv (zrec22 * SW22) (SW22 - 2 * zrec22)
    set exp2_22 := ceilDiv (expPosHi28 (2 * expansion.num.toNat) expansion.den) 1000000
    have hrem_nn : (0 : ℤ) ≤ removal22 := by
      obtain ⟨q0, hq0⟩ : ∃ q : ℕ, Real.exp zQ.val < (q : ℝ) := ⟨Nat.floor (Real.exp zQ.val) + 1, by push_cast; exact Nat.lt_floor_add_one _⟩
      have h1 := (tm_removal22_sound hzQ_wf hz4R zs hq0).2
      have h2 : (0 : ℝ) ≤ (removal22 : ℝ) := by
        have := mul_nonneg (zero_le_one.trans h1) hS22.le; rwa [div_mul_cancel₀ _ hS22.ne'] at this
      exact_mod_cast h2
    have hrep_nn : (0 : ℤ) ≤ repeats22 := by
      dsimp only [repeats22]; split_ifs with hb
      · unfold SW22; decide
      · have hyrec_nn : (0 : ℤ) ≤ yrec22 := by
          have hy_pos : (0 : ℤ) ≤ yQ.num := by
            have : (0 : ℝ) ≤ yQ.val := by linarith
            unfold RatQ.val at this
            have h1 : (0 : ℝ) ≤ (yQ.num : ℝ) := (div_nonneg_iff.mp this).elim (fun h => h.1)
              (fun h => absurd h.2 (not_le.mpr (Nat.cast_pos.mpr hyQ_wf)))
            exact_mod_cast h1
          have h1 := tm_expNegHi22_sound (num := yQ.num.toNat) hyQ_wf
          have h2 : (0 : ℝ) ≤ (yrec22 : ℝ) := by
            have := mul_nonneg ((Real.exp_pos _).le.trans h1) hS22.le; rwa [div_mul_cancel₀ _ hS22.ne'] at this
          exact_mod_cast h2
        have hden_pos : (0 : ℤ) < SW22 - yrec22 := by
          have hf : bleInt SW22 yrec22 = false := Bool.eq_false_iff.mpr hb
          by_contra hle; push Not at hle; exact Bool.false_ne_true (hf ▸ tm_bleInt_iff.mpr (by lia))
        have hrepB_nn : (0 : ℤ) ≤ repB22 := by
          have hrc_wf : repCoeff.WF := by dsimp [repCoeff]; cases c.mode <;> unfold RatQ.WF <;> decide
          have hrc_nn : 0 ≤ repCoeff.val := by dsimp [repCoeff]; cases c.mode <;> unfold RatQ.val RatQ.ofNat <;> norm_num
          have hrb_nn : 0 ≤ repB.val := by dsimp [repB]; rw [RatQ.mul_val hrc_wf hbQ_wf]; exact mul_nonneg hrc_nn hb_pos.le
          have hrb_num : (0 : ℤ) ≤ repB.num := by
            unfold RatQ.val at hrb_nn
            have h1 : (0 : ℝ) ≤ (repB.num : ℝ) := (div_nonneg_iff.mp hrb_nn).elim (fun h => h.1)
              (fun h => absurd h.2 (not_le.mpr (Nat.cast_pos.mpr (RatQ.mul_wf repCoeff bQ))))
            exact_mod_cast h1
          exact ceilDiv_nonneg_int (mul_nonneg hrb_num (by unfold SW22; decide)) (by exact_mod_cast RatQ.mul_wf repCoeff bQ)
        exact ceilDiv_nonneg_int (mul_nonneg hrepB_nn (ceilDiv_nonneg_int (mul_nonneg hyrec_nn (by unfold SW22; decide)) hden_pos))
          (by unfold SW22; decide)
    have hexp_nn : (0 : ℤ) ≤ exp2_22 := by
      have h1 := tm_exp2_22_sound c.mode
      have h2 : (0 : ℝ) ≤ (exp2_22 : ℝ) := by
        have := mul_nonneg ((Real.exp_pos _).le.trans h1) hS22.le; rwa [div_mul_cancel₀ _ hS22.ne'] at this
      exact_mod_cast h2
    rw [mulHi22_zero_left, mulHi22_zero_left, zero_add]
    have hinner_nn : (0 : ℤ) ≤ centre18 * 10000 + mulHi22 repeats22 removal22 :=
      add_nonneg (mul_nonneg hcentre_nn (by decide)) (ceilDiv_nonneg_int (mul_nonneg hrep_nn hrem_nn) (by unfold SW22; decide))
    have htot_nn : (0 : ℤ) ≤ ceilDiv (mulHi22 (centre18 * 10000 + mulHi22 repeats22 removal22) exp2_22) 10000 :=
      ceilDiv_nonneg_int (ceilDiv_nonneg_int (mul_nonneg hinner_nn hexp_nn) (by unfold SW22; decide)) (by decide)
    exact div_nonneg (by exact_mod_cast htot_nn) hS18.le
  -- Non-empty group case!
  have hgoPairs : checkGroupDisjointAndBnd.goPairs k yQ (RatQ.ofNat 10000) ps false ⟨0, 1⟩ false = true := by
    unfold checkGroupDisjointAndBnd at hdisj; exact (Bool.and_eq_true _ _ |>.mp hdisj).1
  have hpair_mem : ∀ pr ∈ ps, checkFamPair k c g pr.1 pr.2 = true := List.all_eq_true.mp hpairs
  have hextra_mem : ∀ f ∈ g.families, checkFamDecompExtra k yQ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g f = true :=
    List.all_eq_true.mp hextra
  have hall_meta : ∀ pr ∈ ps, ∃ sp mp sp1 mp1 w0 ci0 md0 w1 ci1 md1,
      (qrTreeOfChunk k).get (fwQrIdx pr.1) = some (sp, mp) ∧
      (qrTreeOfChunk k).get (fwQrIdx pr.2) = some (sp1, mp1) ∧
      envLookupBMax k (fwSWinIdx pr.1) = some (w0, ci0, md0) ∧
      envLookupBMax k (fwSWinIdx pr.2) = some (w1, ci1, md1) ∧
      sp.qLo.WF ∧ sp.qHi.WF ∧ sp.rLo.WF ∧ sp.rHi.WF ∧
      (ratEq sp.qLo yQ = false → sp.qLo.val ≤ sp.qHi.val) := by
    intro pr hpr
    have hp := hpair_mem pr hpr
    have hm := mem_of_mem_pairsOfFW hpr
    have he0 := hextra_mem pr.1 hm.1
    unfold checkFamPair at hp
    cases hq0 : (qrTreeOfChunk k).get (fwQrIdx pr.1) with
    | none => simp [hq0] at hp
    | some p0 =>
      cases hq1 : (qrTreeOfChunk k).get (fwQrIdx pr.2) with
      | none => simp [hq0, hq1] at hp
      | some p1 =>
        rcases p0 with ⟨sp, mp⟩; rcases p1 with ⟨sp1, mp1⟩
        simp only [hq0, hq1] at hp
        have hok_sp := checkFamDecompExtra_okSp hq0 he0
        have hsp_wf : sp.qLo.WF ∧ sp.qHi.WF ∧ sp.rLo.WF ∧ sp.rHi.WF :=
          ⟨RatQ.wf_of_isPos hok_sp.1, RatQ.wf_of_isPos hok_sp.2.1,
           RatQ.wf_of_isPos hok_sp.2.2.1, RatQ.wf_of_isPos hok_sp.2.2.2.1⟩
        have hspEq : spEq sp sp1 = true := by
          cases h : spEq sp sp1
          · simp [h] at hp
          · rfl
        simp only [hspEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
        have hfd_chk : (fwFacDen pr.1 != (if ratEq sp.qLo ⟨c.yBin, c.stepInv⟩ then 6 else 4) || fwFacDen pr.2 != 2) = false := by
          cases h : (fwFacDen pr.1 != (if ratEq sp.qLo ⟨c.yBin, c.stepInv⟩ then 6 else 4) || fwFacDen pr.2 != 2)
          · rfl
          · simp [h] at hp
        simp only [hfd_chk, Bool.false_eq_true, ↓reduceIte] at hp
        cases hw0 : envLookupBMax k (fwSWinIdx pr.1) with
        | none => simp [hw0] at hp
        | some v0 =>
          cases hw1 : envLookupBMax k (fwSWinIdx pr.2) with
          | none => simp [hw0, hw1] at hp
          | some v1 =>
            rcases v0 with ⟨w0, ci0, md0⟩; rcases v1 with ⟨w1, ci1, md1⟩
            simp only [hw0, hw1, Bool.and_eq_true] at hp
            rcases hp with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hokT⟩, _⟩, _⟩, _⟩, _⟩, _⟩
            refine ⟨sp, mp, sp1, mp1, w0, ci0, md0, w1, ci1, md1, rfl, rfl, rfl, rfl,
              hsp_wf.1, hsp_wf.2.1, hsp_wf.2.2.1, hsp_wf.2.2.2, fun hnotZ => ?_⟩
            have hT := hokT.2
            dsimp only [yQ] at hnotZ
            simp only [hnotZ, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hT
            exact (RatQ.le_iff hsp_wf.1 hsp_wf.2.1).mp hT.1.2
  have hWpos : 0 < weightNormalizer c.mode (N : ℝ) := weightNormalizer_pos c.mode (Nat.cast_pos.mpr (by lia))
  set P_Y := (Finset.Ioc (Nat.floor (Real.exp yQ.val)) (2 * N)).filter Nat.Prime
  set P_Z := (Finset.Ioc (Nat.floor (Real.exp zQ.val)) (2 * N)).filter Nat.Prime
  let F_one : ℕ → ℝ := fun q =>
    (1 / 2 : ℝ) * ((1 / weightNormalizer c.mode (N : ℝ)) *
      (qRemoval zs q * ∑ r ∈ P_Y, ∑ s ∈ P_Y.filter (fun s => r < s), swKernelMaj c N (q * r * s)))
  let R_one : ℕ → ℝ := fun q =>
    (1 / 4 : ℝ) * ((1 / weightNormalizer c.mode (N : ℝ)) *
      (qRemoval zs q * ∑ p ∈ P_Y, swKernelMaj c N (q * p ^ 2)))
  let Z_zero : ℝ := sharpZeroMedMass c N yQ.val
  let R_zero : ℝ := (1 / 2 : ℝ) * ((1 / weightNormalizer c.mode (N : ℝ)) *
    ∑ p ∈ P_Y, ∑ t ∈ P_Y, qRemoval zs t * swKernelMaj c N (t * p ^ 2))
  have hF_nn : ∀ q, 0 ≤ F_one q := fun q => by
    dsimp [F_one]
    refine mul_nonneg (by norm_num) (mul_nonneg (by positivity) (mul_nonneg (qRemoval_nonneg_all zs q) ?_))
    by_cases hq0 : q = 0
    · subst hq0; refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => ?_
      unfold swKernelMaj swKernelC; cases c.mode
      · simp [quadMajorantKernelC, quadKernelC]
      · simp [logSmoothLinearKernelC]
    · exact Finset.sum_nonneg fun r hr => Finset.sum_nonneg fun s hs =>
        swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hq0) (Finset.mem_filter.mp hr).2.pos)
          (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.pos) hH hK
  have hR_nn : ∀ q, 0 ≤ R_one q := fun q => by
    dsimp [R_one]
    refine mul_nonneg (by norm_num) (mul_nonneg (by positivity) (mul_nonneg (qRemoval_nonneg_all zs q) ?_))
    by_cases hq0 : q = 0
    · subst hq0; refine Finset.sum_nonneg fun p _ => ?_
      unfold swKernelMaj swKernelC; cases c.mode
      · simp [quadMajorantKernelC, quadKernelC]
      · simp [logSmoothLinearKernelC]
    · exact Finset.sum_nonneg fun p hp =>
        swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.pos_of_ne_zero hq0)
          (by have := (Finset.mem_filter.mp hp).2.pos; positivity)) hH hK
  have hZ_nn : 0 ≤ Z_zero := by
    dsimp [Z_zero]; unfold sharpZeroMedMass
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun q hq => Finset.sum_nonneg fun r hr =>
      Finset.sum_nonneg fun s hs => swKernelMaj_nonneg hN2 (Nat.mul_pos (Nat.mul_pos (Finset.mem_filter.mp hq).2.pos
        (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.pos)
        (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.pos) hH hK)
  have hRz_nn : 0 ≤ R_zero := by
    dsimp [R_zero]
    refine mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp =>
      Finset.sum_nonneg fun t ht => mul_nonneg ?_ (swKernelMaj_nonneg hN2 (Nat.mul_pos
        (Finset.mem_filter.mp ht).2.pos (by have := (Finset.mem_filter.mp hp).2.pos; positivity)) hH hK)))
    unfold qRemoval; split_ifs
    · have hgt : Real.exp yQ.val < (t : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1).1
      have ht54 : (54 : ℝ) < (t : ℝ) := (exp4_ge_54.trans (Real.exp_le_exp.mpr (by linarith))).trans_lt hgt
      exact div_nonneg (by linarith) (by linarith)
    · exact zero_le_one
  have hgo_spec := goPairs_and_span_spec k N yQ hyQ_wf F_one hF_nn R_one hR_nn Z_zero R_zero hZ_nn hRz_nn
    ps false ⟨0, 1⟩ ⟨0, 1⟩ false false true (fun h => Bool.false_ne_true h |>.elim) (fun h => Bool.false_ne_true h |>.elim)
    (fun pr hpr => by
      obtain ⟨sp, mp, _, _, w0, ci0, md0, w1, ci1, md1, h1, _, h2, h3, h4, h5, _, _, h6⟩ := hall_meta pr hpr
      exact ⟨sp, mp, w0, ci0, md0, w1, ci1, md1, h1, h2, h3, h4, h5, h6⟩)
    hgoPairs
  -- Extract `c.yBin ≤ 10000 * c.stepInv` from the first pair in non-empty `ps`
  have hyMax : c.yBin ≤ 10000 * c.stepInv := by
    cases hps_c : ps with
    | nil => exact absurd hps_c hps_nil
    | cons pr0 _ =>
      have hpr0 : pr0 ∈ ps := by rw [hps_c]; simp
      obtain ⟨sp, mp, _, _, w0, ci0, md0, w1, ci1, md1, hq0, _, hw0, hw1, _, _, hrL_wf, hrH_wf, _⟩ := hall_meta pr0 hpr0
      have hbnd0 := hgo_spec.1 pr0 hpr0 sp mp w0 ci0 md0 w1 ci1 md1 hq0 hw0 hw1
      have hp0 := hpair_mem pr0 hpr0
      have he0 := hextra_mem pr0.1 (mem_of_mem_pairsOfFW hpr0).1
      have hcutQ_wf : (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).WF := hsi
      have hw0_ex := checkEnvCutLo_spec hcutQ_wf hw0 (checkFamDecompExtra_sWin he0)
      unfold checkFamPair at hp0; simp only [hq0] at hp0
      cases hq1 : (qrTreeOfChunk k).get (fwQrIdx pr0.2) with
      | none => simp [hq1] at hp0
      | some p1 =>
        rcases p1 with ⟨sp1, mp1⟩
        simp only [hq1] at hp0
        have hspEq : spEq sp sp1 = true := by
          cases h : spEq sp sp1
          · simp [h] at hp0
          · rfl
        simp only [hspEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp0
        have hfd_chk : (fwFacDen pr0.1 != (if ratEq sp.qLo ⟨c.yBin, c.stepInv⟩ then 6 else 4) || fwFacDen pr0.2 != 2) = false := by
          cases h : (fwFacDen pr0.1 != (if ratEq sp.qLo ⟨c.yBin, c.stepInv⟩ then 6 else 4) || fwFacDen pr0.2 != 2)
          · rfl
          · simp [h] at hp0
        simp only [hfd_chk, Bool.false_eq_true, ↓reduceIte, hw0, hw1, Bool.and_eq_true] at hp0
        rcases hp0 with ⟨⟨⟨⟨⟨⟨⟨_, hok0⟩, hokT⟩, _⟩, _⟩, hokPos⟩, _⟩, _⟩
        have hrLo_y := ratEq_val hrL_wf hyQ_wf hokT.1.1
        have hw0_a := ratEq_val hw0_ex.2.1 hrL_wf hok0.1.1.1
        have hw0_b := ratEq_val hw0_ex.2.2.1 hrH_wf hok0.1.1.2
        have hw0_pos := hokPos.1; unfold checkWinPos at hw0_pos; simp only [Bool.and_eq_true] at hw0_pos
        have hw0_le := (RatQ.le_iff hw0_ex.2.1 hw0_ex.2.2.1).mp hw0_pos.1.1.2
        have hrHi10k : sp.rHi.val ≤ 10000 := by
          simpa [RatQ.ofNat, RatQ.val] using (RatQ.le_iff hrH_wf (RatQ.ofNat_wf 10000)).mp hbnd0.2.1
        have hy_le : yQ.val ≤ 10000 := by linarith
        dsimp [yQ] at hy_le; unfold RatQ.val at hy_le; dsimp only at hy_le
        rw [div_le_iff₀ (Nat.cast_pos.mpr hsi)] at hy_le
        exact_mod_cast hy_le
  -- Bound sum over `g.families` via `pairsOfFW_sum` + per-pair lemmas!
  set moment22 : ℤ := match c.mode with
    | .quad => 6 * betaMomentUpper18 yQ bQ 0 * 10000
    | .linear => 2 * primeMomentCeiling22 yQ
  set zrec22 := expNegHi22 zQ.num.toNat zQ.den
  set removal22 := if bleInt SW22 (2 * zrec22) then SW22 * 10 else SW22 + ceilDiv (zrec22 * SW22) (SW22 - 2 * zrec22)
  set yrec22 := expNegHi22 yQ.num.toNat yQ.den
  set repCoeff : RatQ := match c.mode with | .quad => ⟨9, 2⟩ | .linear => RatQ.ofNat 6
  set repB := repCoeff.mul bQ
  set repB22 := ceilDiv (repB.num * SW22) (repB.den : ℤ)
  set repeats22 := if bleInt SW22 yrec22 then SW22 * 10 else mulHi22 repB22 (ceilDiv (yrec22 * SW22) (SW22 - yrec22))
  set exp2_22 := ceilDiv (expPosHi28 (2 * expansion.num.toNat) expansion.den) 1000000
  set stripsRaw22 : ℤ := (ps.map (pairStripTerm22 k top)).sum
  set b22 := ceilDiv (bQ.num * SW22) (bQ.den : ℤ)
  set strips22 := mulHi22 (mulHi22 stripsRaw22 b22) moment22
  have hfam_eq : (g.families.map fun f =>
        match (qrTreeOfChunk k).get (fwQrIdx f) with
        | some (sp, _) => famCorePrincMass k c N zs sp f
        | none => 0).sum =
      (ps.map fun pr =>
        (match (qrTreeOfChunk k).get (fwQrIdx pr.1) with | some (sp, _) => famCorePrincMass k c N zs sp pr.1 | none => 0) +
        (match (qrTreeOfChunk k).get (fwQrIdx pr.2) with | some (sp, _) => famCorePrincMass k c N zs sp pr.2 | none => 0)).sum :=
    pairsOfFW_sum _ g.families heven_len
  -- Per-pair bound summed over `ps`
  have hsum_le_split : ∀ (l : List (FamilyWitness × FamilyWitness)) (A B : (FamilyWitness × FamilyWitness) → ℝ),
      (∀ pr ∈ l, A pr ≤ B pr) → (l.map A).sum ≤ (l.map B).sum := by
    intro l A B h; induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons]; exact add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))
  have hmap_add : ∀ (l : List (FamilyWitness × FamilyWitness)) (A B : (FamilyWitness × FamilyWitness) → ℝ),
      (l.map fun pr => A pr + B pr).sum = (l.map A).sum + (l.map B).sum := by
    intro l A B; induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  let stripFac : ℝ := bQ.val * ((moment22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val)
  have hper_pair : ∀ pr ∈ ps,
      ((match (qrTreeOfChunk k).get (fwQrIdx pr.1) with | some (sp, _) => famCorePrincMass k c N zs sp pr.1 | none => 0) +
       (match (qrTreeOfChunk k).get (fwQrIdx pr.2) with | some (sp, _) => famCorePrincMass k c N zs sp pr.2 | none => 0)) ≤
      ((match (qrTreeOfChunk k).get (fwQrIdx pr.1) with
        | some (sp, _) => if ratEq sp.qLo yQ then 0 else ∑ q ∈ famQSet N sp, F_one q | none => 0) +
       (match (qrTreeOfChunk k).get (fwQrIdx pr.1) with
        | some (sp, _) => if ratEq sp.qLo yQ then Z_zero else 0 | none => 0)) +
      ((match (qrTreeOfChunk k).get (fwQrIdx pr.1) with
        | some (sp, _) => if ratEq sp.qLo yQ then 0 else ∑ q ∈ famQSet N sp, R_one q | none => 0) +
       (match (qrTreeOfChunk k).get (fwQrIdx pr.1) with
        | some (sp, _) => if ratEq sp.qLo yQ then R_zero else 0 | none => 0)) +
      ((pairStripTerm22 k top pr : ℝ) / (SW22 : ℝ)) * stripFac := by
    intro pr hpr
    obtain ⟨sp, mp, sp1, mp1, w0, ci0, md0, w1, ci1, md1, hq0, hq1, hw0, hw1, _, _, _, _, _⟩ := hall_meta pr hpr
    have hbnd := hgo_spec.1 pr hpr sp mp w0 ci0 md0 w1 ci1 md1 hq0 hw0 hw1
    have hp := hpair_mem pr hpr
    have hm := mem_of_mem_pairsOfFW hpr
    have he0 := hextra_mem pr.1 hm.1
    have he1 := hextra_mem pr.2 hm.2
    simp only [hq0, hq1]
    by_cases hZ : ratEq sp.qLo yQ = true
    · simp only [hZ, ↓reduceIte, zero_add]
      have h0 := famCorePrincMass_pair_zeroMed_le hGRH hN2 hsi hbDen hz4 hy8 hzy hcut_z hcut_y hLb hH hK
        hq0 hq1 hw0 hw1 hp he0 he1 hbnd hZ rfl
      dsimp only at h0
      refine h0.trans (le_of_eq ?_); dsimp only [Z_zero, R_zero, stripFac, P_Y]; ring
    · have hZF : ratEq sp.qLo yQ = false := Bool.eq_false_iff.mpr hZ
      simp only [hZF, Bool.false_eq_true, ↓reduceIte, add_zero]
      have h0 := famCorePrincMass_pair_oneMed_le hGRH hN2 hsi hbDen hz4 hy8 hcut_z hLb hH hK
        hq0 hq1 hw0 hw1 hp he0 he1 hbnd hZF zs
      refine h0.trans (le_of_eq ?_)
      dsimp only [F_one, R_one, stripFac, P_Y]
      simp_rw [← Finset.mul_sum]; ring
  have hsum_all := hsum_le_split ps _ _ hper_pair
  rw [hmap_add, hmap_add, hmap_add, hmap_add, hmap_add] at hsum_all
  -- Connect `F_one` + `Z_zero` to `groupSharpCentreMass`!
  set span := groupQSpan k yQ g
  have hcentre_part :
      (ps.map fun pr => match (qrTreeOfChunk k).get (fwQrIdx pr.1) with
        | some (sp, _) => if ratEq sp.qLo yQ = true then 0 else ∑ q ∈ famQSet N sp, F_one q | none => 0).sum +
      (ps.map fun pr => match (qrTreeOfChunk k).get (fwQrIdx pr.1) with
        | some (sp, _) => if ratEq sp.qLo yQ = true then Z_zero else 0 | none => 0).sum ≤
      groupSharpCentreMass k c g N zs := by
    have h1 := hgo_spec.2.1
    have h2 := hgo_spec.2.2.2.1
    simp only [Bool.false_eq_true, false_and, not_false_eq_true, Finset.filter_true, true_and] at h1 h2
    have hF_eq : (if span.1 = true then ∑ q ∈ swAllSharpPrimes span.2.1.val span.2.2.1.val, F_one q else 0) =
        (if span.1 = true then sharpOneMedMass c N zs span.2.1.val span.2.2.1.val yQ.val else 0) := by
      split_ifs
      · dsimp [F_one]; unfold sharpOneMedMass; rw [← Finset.mul_sum, ← Finset.mul_sum]
      · rfl
    have hZ_eq : (if span.2.2.2.1 = true then Z_zero else 0) =
        (if span.2.2.2.1 = true then sharpZeroMedMass c N yQ.val else 0) := rfl
    exact add_le_add (h1.trans (le_of_eq hF_eq)) (h2.trans (le_of_eq hZ_eq))
  -- Connect `R_one` + `R_zero` to `repeats22_sound`!
  have hrep_part :
      (ps.map fun pr => match (qrTreeOfChunk k).get (fwQrIdx pr.1) with
        | some (sp, _) => if ratEq sp.qLo yQ = true then 0 else ∑ q ∈ famQSet N sp, R_one q | none => 0).sum +
      (ps.map fun pr => match (qrTreeOfChunk k).get (fwQrIdx pr.1) with
        | some (sp, _) => if ratEq sp.qLo yQ = true then R_zero else 0 | none => 0).sum ≤
      ((repeats22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) := by
    have h1 := hgo_spec.2.2.1
    have h2 := hgo_spec.2.2.2.2
    simp only [Bool.false_eq_true, false_and, not_false_eq_true, Finset.filter_true, true_and] at h1 h2
    -- Every `q ∈ swAllSharpPrimes span.qLo span.qHi` (when `span.hasOne = true`) has `zQ < log q ≤ yQ`!
    -- Specifically, `span.qLo ≥ zQ` and `span.qHi ≤ yQ`!
    have hspan_zy : span.1 = true → zQ.val ≤ span.2.1.val ∧ span.2.2.1.val ≤ yQ.val := by
      intro hho
      -- Direct induction on `ps` using `checkFamPair`'s `zQ ≤ sp.qLo ≤ sp.qHi ≤ yQ`!
      have hinv : ∀ (l : List (FamilyWitness × FamilyWitness)) (ho : Bool) (lo hi : RatQ) (iZ o0 : Bool),
          (ho = true → lo.WF ∧ hi.WF ∧ zQ.val ≤ lo.val ∧ hi.val ≤ yQ.val) →
          (∀ pr ∈ l, ∃ sp mp, (qrTreeOfChunk k).get (fwQrIdx pr.1) = some (sp, mp) ∧
            sp.qLo.WF ∧ sp.qHi.WF ∧ (ratEq sp.qLo yQ = false → zQ.val ≤ sp.qLo.val ∧ sp.qHi.val ≤ yQ.val)) →
          (groupQSpan.go k yQ l ho lo hi iZ o0).1 = true →
            zQ.val ≤ (groupQSpan.go k yQ l ho lo hi iZ o0).2.1.val ∧
            (groupQSpan.go k yQ l ho lo hi iZ o0).2.2.1.val ≤ yQ.val := by
        intro l; induction l with
        | nil => intro ho lo hi iZ o0 hinv _ hr; rw [groupQSpan.go.eq_def] at hr ⊢; exact ⟨(hinv hr).2.2.1, (hinv hr).2.2.2⟩
        | cons p rest ihl =>
          intro ho lo hi iZ o0 hinv hall_l hr
          obtain ⟨sp, mp, hg, hqL, hqH, hzy_sp⟩ := hall_l p (by simp)
          have hrest_l := fun q hq => hall_l q (List.mem_cons_of_mem _ hq)
          rw [groupQSpan.go.eq_def] at hr ⊢; simp only [hg] at hr ⊢
          by_cases hz : ratEq sp.qLo yQ = true
          · simp only [hz, ↓reduceIte] at hr ⊢; exact ihl ho lo hi true o0 hinv hrest_l hr
          · have hzf : ratEq sp.qLo yQ = false := Bool.eq_false_iff.mpr hz
            simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hr ⊢
            cases ho with
            | false =>
              simp only [Bool.not_false, ↓reduceIte] at hr ⊢
              exact ihl true sp.qLo sp.qHi iZ o0 (fun _ => ⟨hqL, hqH, (hzy_sp hzf).1, (hzy_sp hzf).2⟩) hrest_l hr
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr ⊢
              by_cases hc : RatQ.le hi sp.qHi = true
              · simp only [hc, ↓reduceIte] at hr ⊢
                exact ihl true lo sp.qHi iZ (o0 && RatQ.le sp.qLo hi) (fun _ => ⟨(hinv rfl).1, hqH, (hinv rfl).2.2.1, (hzy_sp hzf).2⟩) hrest_l hr
              · have hcf : RatQ.le hi sp.qHi = false := Bool.eq_false_iff.mpr hc
                simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hr ⊢
                exact ihl true lo hi iZ (o0 && RatQ.le sp.qLo hi) hinv hrest_l hr
      refine hinv ps false ⟨0, 1⟩ ⟨0, 1⟩ false true (fun h => Bool.false_ne_true h |>.elim) (fun pr hpr => ?_) hho
      obtain ⟨sp, mp, sp1, _, w0, ci0, md0, w1, ci1, md1, hq0, hq1, hw0, hw1, hqL, hqH, _, _, _⟩ := hall_meta pr hpr
      refine ⟨sp, mp, hq0, hqL, hqH, fun hzf => ?_⟩
      have hp := hpair_mem pr hpr
      unfold checkFamPair at hp; simp only [hq0, hq1] at hp
      have hspEq : spEq sp sp1 = true := by
        cases h : spEq sp sp1
        · simp [h] at hp
        · rfl
      simp only [hspEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      have hfd_chk : (fwFacDen pr.1 != (if ratEq sp.qLo ⟨c.yBin, c.stepInv⟩ then 6 else 4) || fwFacDen pr.2 != 2) = false := by
        cases h : (fwFacDen pr.1 != (if ratEq sp.qLo ⟨c.yBin, c.stepInv⟩ then 6 else 4) || fwFacDen pr.2 != 2)
        · rfl
        · simp [h] at hp
      dsimp only [yQ] at hzf
      simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hfd_chk hp
      simp only [hfd_chk, Bool.false_eq_true, ↓reduceIte, hw0, hw1, Bool.and_eq_true] at hp
      rcases hp with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hokT⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      exact ⟨(RatQ.le_iff hzQ_wf hqL).mp hokT.2.1.1, (RatQ.le_iff hqH hyQ_wf).mp hokT.2.2⟩
    -- Combine `R_one` (on `t ≤ exp yQ`) and `R_zero` (on `t > exp yQ`) into `3 * (1/W) * ∑_{p ∈ P_Y} ∑_{t ∈ P_Z}`!
    have hR1_le : (if span.1 = true then ∑ q ∈ swAllSharpPrimes span.2.1.val span.2.2.1.val, R_one q else 0) ≤
        (1 / 4 : ℝ) * ((1 / weightNormalizer c.mode (N : ℝ)) *
          ∑ p ∈ P_Y, ∑ t ∈ P_Z.filter (fun t : ℕ => Real.log (t : ℝ) ≤ yQ.val), qRemoval zs t * swKernelMaj c N (t * p ^ 2)) := by
      split_ifs with hho
      · have ⟨hz_lo, hhi_y⟩ := hspan_zy hho
        dsimp [R_one]; rw [← Finset.mul_sum, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
        have hswap : ∑ q ∈ swAllSharpPrimes span.2.1.val span.2.2.1.val, qRemoval zs q * ∑ p ∈ P_Y, swKernelMaj c N (q * p ^ 2) =
            ∑ p ∈ P_Y, ∑ q ∈ swAllSharpPrimes span.2.1.val span.2.2.1.val, qRemoval zs q * swKernelMaj c N (q * p ^ 2) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        rw [hswap]
        refine Finset.sum_le_sum fun p hp => ?_
        have hpm := (Finset.mem_filter.mp hp).2
        set T1 := P_Z.filter (fun t : ℕ => Real.log (t : ℝ) ≤ yQ.val)
        have hq_to_T1 : ∀ q ∈ swAllSharpPrimes span.2.1.val span.2.2.1.val,
            swKernelMaj c N (q * p ^ 2) ≠ 0 → q ∈ T1 := by
          intro q hq hne
          have hq' := Finset.mem_filter.mp hq
          have hqm := hq'.2
          have hq_gt : Real.exp span.2.1.val < (q : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hq'.1).1
          have hq_le : (q : ℝ) ≤ Real.exp span.2.2.1.val :=
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp hq'.1).2).trans (Nat.floor_le (Real.exp_pos _).le)
          have hsq : q * p ^ 2 = q * p * p := by ring
          have hle := prime_le_2N_of_swKernelMaj_ne_zero hN2 hqm.two_le hpm.two_le hpm.two_le hH hK (by rwa [← hsq])
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hle.1⟩, hqm⟩, ?_⟩
          · exact (Nat.floor_lt (Real.exp_pos _).le).mpr ((Real.exp_le_exp.mpr hz_lo).trans_lt hq_gt)
          · exact ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hqm.pos)).mpr (hq_le.trans (Real.exp_le_exp.mpr hhi_y)))
        calc ∑ q ∈ swAllSharpPrimes span.2.1.val span.2.2.1.val, qRemoval zs q * swKernelMaj c N (q * p ^ 2)
            = ∑ q ∈ T1 ∩ swAllSharpPrimes span.2.1.val span.2.2.1.val, qRemoval zs q * swKernelMaj c N (q * p ^ 2) := by
              symm; refine Finset.sum_subset Finset.inter_subset_right fun q hq hnot => ?_
              by_cases h0 : swKernelMaj c N (q * p ^ 2) = 0
              · rw [h0, mul_zero]
              · exfalso; exact hnot (Finset.mem_inter.mpr ⟨hq_to_T1 q hq h0, hq⟩)
          _ ≤ ∑ t ∈ T1, qRemoval zs t * swKernelMaj c N (t * p ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun t ht _ => by
                have ht' := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
                have hgt : Real.exp zQ.val < (t : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp ht'.1).1
                have ht3 : 3 ≤ t := by
                  have h54 : (54 : ℝ) < (t : ℝ) := (exp4_ge_54.trans (Real.exp_le_exp.mpr hz4R)).trans_lt hgt
                  exact_mod_cast (by linarith : (3 : ℝ) ≤ (t : ℝ))
                exact mul_nonneg (qRemoval_nonneg zs ht3) (swKernelMaj_nonneg hN2 (Nat.mul_pos ht'.2.pos (pow_pos hpm.pos 2)) hH hK)
      · refine mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun t ht => ?_))
        have ht' := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
        exact mul_nonneg (qRemoval_nonneg_all zs t) (swKernelMaj_nonneg hN2 (Nat.mul_pos ht'.2.pos (pow_pos (Finset.mem_filter.mp hp).2.pos 2)) hH hK)
    have hR2_le : (if span.2.2.2.1 = true then R_zero else 0) ≤
        (1 / 2 : ℝ) * ((1 / weightNormalizer c.mode (N : ℝ)) *
          ∑ p ∈ P_Y, ∑ t ∈ P_Z.filter (fun t : ℕ => yQ.val < Real.log (t : ℝ)), qRemoval zs t * swKernelMaj c N (t * p ^ 2)) := by
      have hPY_sub : P_Y ⊆ P_Z.filter (fun t : ℕ => yQ.val < Real.log (t : ℝ)) := by
        intro t ht
        have ht' := Finset.mem_filter.mp ht
        have hgt : Real.exp yQ.val < (t : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp ht'.1).1
        have hzyR : zQ.val ≤ yQ.val := by
          dsimp [zQ, yQ]; unfold RatQ.val; dsimp only; exact div_le_div_of_nonneg_right (by exact_mod_cast hzy) (Nat.cast_nonneg _)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, (Finset.mem_Ioc.mp ht'.1).2⟩, ht'.2⟩,
          (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr ht'.2.pos)).mpr hgt⟩
        exact (Nat.floor_lt (Real.exp_pos _).le).mpr ((Real.exp_le_exp.mpr hzyR).trans_lt hgt)
      have hterm_nn : ∀ p ∈ P_Y, ∀ t ∈ P_Z.filter (fun t : ℕ => yQ.val < Real.log (t : ℝ)),
          0 ≤ qRemoval zs t * swKernelMaj c N (t * p ^ 2) := fun p hp t ht => by
        have ht' := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
        exact mul_nonneg (qRemoval_nonneg_all zs t) (swKernelMaj_nonneg hN2 (Nat.mul_pos ht'.2.pos (pow_pos (Finset.mem_filter.mp hp).2.pos 2)) hH hK)
      split_ifs
      · dsimp [R_zero]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
        exact Finset.sum_le_sum fun p hp => Finset.sum_le_sum_of_subset_of_nonneg hPY_sub fun t ht _ => hterm_nn p hp t ht
      · exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun t ht => hterm_nn p hp t ht))
    have hdisj_t : Disjoint (P_Z.filter (fun t : ℕ => Real.log (t : ℝ) ≤ yQ.val)) (P_Z.filter (fun t : ℕ => yQ.val < Real.log (t : ℝ))) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr h1 h2
    have hcomb_3 :
        (1 / 4 : ℝ) * ((1 / weightNormalizer c.mode (N : ℝ)) *
          ∑ p ∈ P_Y, ∑ t ∈ P_Z.filter (fun t : ℕ => Real.log (t : ℝ) ≤ yQ.val), qRemoval zs t * swKernelMaj c N (t * p ^ 2)) +
        (1 / 2 : ℝ) * ((1 / weightNormalizer c.mode (N : ℝ)) *
          ∑ p ∈ P_Y, ∑ t ∈ P_Z.filter (fun t : ℕ => yQ.val < Real.log (t : ℝ)), qRemoval zs t * swKernelMaj c N (t * p ^ 2)) ≤
        3 * ((1 / weightNormalizer c.mode (N : ℝ)) *
          ∑ p ∈ P_Y, ∑ t ∈ P_Z, qRemoval zs t * swKernelMaj c N (t * p ^ 2)) := by
      have hnn1 : 0 ≤ (1 / weightNormalizer c.mode (N : ℝ)) *
          ∑ p ∈ P_Y, ∑ t ∈ P_Z.filter (fun t : ℕ => Real.log (t : ℝ) ≤ yQ.val), qRemoval zs t * swKernelMaj c N (t * p ^ 2) := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun t ht => ?_)
        have ht' := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
        exact mul_nonneg (qRemoval_nonneg_all zs t) (swKernelMaj_nonneg hN2 (Nat.mul_pos ht'.2.pos (pow_pos (Finset.mem_filter.mp hp).2.pos 2)) hH hK)
      have hnn2 : 0 ≤ (1 / weightNormalizer c.mode (N : ℝ)) *
          ∑ p ∈ P_Y, ∑ t ∈ P_Z.filter (fun t : ℕ => yQ.val < Real.log (t : ℝ)), qRemoval zs t * swKernelMaj c N (t * p ^ 2) := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun t ht => ?_)
        have ht' := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
        exact mul_nonneg (qRemoval_nonneg_all zs t) (swKernelMaj_nonneg hN2 (Nat.mul_pos ht'.2.pos (pow_pos (Finset.mem_filter.mp hp).2.pos 2)) hH hK)
      have hunion : (∑ p ∈ P_Y, ∑ t ∈ P_Z.filter (fun t : ℕ => Real.log (t : ℝ) ≤ yQ.val), qRemoval zs t * swKernelMaj c N (t * p ^ 2)) +
          (∑ p ∈ P_Y, ∑ t ∈ P_Z.filter (fun t : ℕ => yQ.val < Real.log (t : ℝ)), qRemoval zs t * swKernelMaj c N (t * p ^ 2)) =
          ∑ p ∈ P_Y, ∑ t ∈ P_Z, qRemoval zs t * swKernelMaj c N (t * p ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_union hdisj_t]
        congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hl : Real.log (t : ℝ) ≤ yQ.val
          · exact Or.inl ⟨h, hl⟩
          · exact Or.inr ⟨h, lt_of_not_ge hl⟩
      rw [← hunion, mul_add]; linarith [hnn1, hnn2]
    have hrep_bnd := repeats22_sound hN2 hsi hbDen hz4 hy8 hyMax hLb hH hK zs
    exact (add_le_add (h1.trans hR1_le) (h2.trans hR2_le)).trans (hcomb_3.trans hrep_bnd)
  -- Connect strip sum to `strips22` (and record `0 ≤ strips22 / SW22`)!
  have hstrip_part :
      (ps.map fun pr => ((pairStripTerm22 k top pr : ℝ) / (SW22 : ℝ)) * stripFac).sum ≤
        ((strips22 : ℝ) / (SW22 : ℝ)) * ((removal22 : ℝ) / (SW22 : ℝ)) * Real.exp (2 * expansion.val) ∧
      (0 : ℝ) ≤ (strips22 : ℝ) / (SW22 : ℝ) := by
    have hsum_cast : (ps.map fun pr => ((pairStripTerm22 k top pr : ℝ) / (SW22 : ℝ)) * stripFac).sum =
        ((stripsRaw22 : ℝ) / (SW22 : ℝ)) * stripFac := by
      dsimp [stripsRaw22]
      induction ps with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, add_mul, ih]
    rw [hsum_cast]; dsimp [stripFac]
    have hst_nn : (0 : ℝ) ≤ (stripsRaw22 : ℝ) / (SW22 : ℝ) := by
      have hall_nn : ∀ pr ∈ ps, (0 : ℤ) ≤ pairStripTerm22 k top pr := fun pr hpr => by
        obtain ⟨sp, mp, _, _, w0, ci0, md0, w1, ci1, md1, hq0, _, hw0, hw1, hqL, hqH, hrL, hrH, _⟩ := hall_meta pr hpr
        have hbnd := hgo_spec.1 pr hpr sp mp w0 ci0 md0 w1 ci1 md1 hq0 hw0 hw1
        have hp := hpair_mem pr hpr
        have hm := mem_of_mem_pairsOfFW hpr
        have he0 := hextra_mem pr.1 hm.1
        have he1 := hextra_mem pr.2 hm.2
        have hcutQ_wf : (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).WF := hsi
        have hw0_ex := checkEnvCutLo_spec hcutQ_wf hw0 (checkFamDecompExtra_sWin he0)
        have hw1_ex := checkEnvCutLo_spec hcutQ_wf hw1 (checkFamDecompExtra_sWin he1)
        have hcut_ge4 : (4 : ℝ) ≤ (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).val := by
          have : zQ.val ≤ (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).val := by
            dsimp [zQ]; unfold RatQ.val; dsimp only; exact div_le_div_of_nonneg_right (by exact_mod_cast hcut_z) (Nat.cast_nonneg _)
          linarith
        unfold checkFamPair at hp; simp only [hq0] at hp
        cases hq1 : (qrTreeOfChunk k).get (fwQrIdx pr.2) with
        | none => simp [hq1] at hp
        | some p1 =>
          rcases p1 with ⟨sp1, mp1⟩
          simp only [hq1] at hp
          have hspEq : spEq sp sp1 = true := by
            cases h : spEq sp sp1
            · simp [h] at hp
            · rfl
          simp only [hspEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
          have hfd_chk : (fwFacDen pr.1 != (if ratEq sp.qLo ⟨c.yBin, c.stepInv⟩ then 6 else 4) || fwFacDen pr.2 != 2) = false := by
            cases h : (fwFacDen pr.1 != (if ratEq sp.qLo ⟨c.yBin, c.stepInv⟩ then 6 else 4) || fwFacDen pr.2 != 2)
            · rfl
            · simp [h] at hp
          simp only [hfd_chk, Bool.false_eq_true, ↓reduceIte, hw0, hw1, Bool.and_eq_true] at hp
          rcases hp with ⟨⟨⟨⟨⟨⟨⟨_, hok0⟩, hokT⟩, _⟩, _⟩, hokPos⟩, _⟩, _⟩
          have hfd0_pos : 0 < fwFacDen pr.1 := by
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hfd_chk
            have h1 := hfd_chk.1; split_ifs at h1 <;> lia
          have hfd1_pos : 0 < fwFacDen pr.2 := by
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hfd_chk; lia
          have hrLo_y := ratEq_val hrL hyQ_wf hokT.1.1
          have hw0_a := ratEq_val hw0_ex.2.1 hrL hok0.1.1.1
          have hw0_b := ratEq_val hw0_ex.2.2.1 hrH hok0.1.1.2
          have hw0_pos := hokPos.1; unfold checkWinPos at hw0_pos; simp only [Bool.and_eq_true] at hw0_pos
          have hw0_le := (RatQ.le_iff hw0_ex.2.1 hw0_ex.2.2.1).mp hw0_pos.1.1.2
          have hw0_wHi_pos : 0 < w0.2.2.2.2.val := by
            unfold RatQ.val; exact div_pos (by exact_mod_cast RatQ.num_pos_of_isPos hw0_pos.2) (Nat.cast_pos.mpr hw0_ex.2.2.2.2.1)
          have hqLo32 : (32 / 10 : ℝ) ≤ sp.qLo.val := by
            by_cases hZ : ratEq sp.qLo yQ = true
            · have := ratEq_val hqL hyQ_wf hZ; linarith
            · have hZF : ratEq sp.qLo yQ = false := Bool.eq_false_iff.mpr hZ
              dsimp only [yQ] at hZF
              have hT := hokT.2; simp only [hZF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hT
              have := (RatQ.le_iff hzQ_wf hqL).mp hT.1.1; linarith
          have hint := pair_strip_int_le hGRH (top := top) hq0 hw0 hw1 rfl rfl hfd0_pos hfd1_pos
            ⟨hqL, hqH, hrL, hrH⟩ ⟨hw0_ex.2.1, hw0_ex.2.2.1, hw0_ex.2.2.2.1, hw0_ex.2.2.2.2.1⟩
            ⟨hw1_ex.2.1, hw1_ex.2.2.1, hw1_ex.2.2.2.1, hw1_ex.2.2.2.2.1⟩
            hqLo32 (by simpa [RatQ.ofNat, RatQ.val] using (RatQ.le_iff hqH (RatQ.ofNat_wf 10000)).mp hbnd.1)
            (by rw [RatQ.sub_val hw0_ex.2.1 hw0_ex.2.2.2.1]; linarith [hw0_ex.2.2.2.2.2])
            hw0_le hw0_wHi_pos.le
            (by simpa [RatQ.ofNat, RatQ.val] using (RatQ.le_iff (RatQ.add_wf w0.2.2.1 w0.2.2.2.2) (RatQ.ofNat_wf 10000)).mp hbnd.2.2.1)
            (by rw [RatQ.sub_val hw1_ex.2.1 hw1_ex.2.2.2.1]; linarith [hw1_ex.2.2.2.2.2])
            (by simpa [RatQ.ofNat, RatQ.val] using (RatQ.le_iff hw1_ex.2.1 (RatQ.ofNat_wf 10000)).mp hbnd.2.2.2)
            (by linarith)
          have hdiv_nn : (0 : ℝ) ≤ (pairStripTerm22 k top pr : ℝ) / (SW22 : ℝ) := by
            have h1 : 0 ≤ sumInvPrimesIoc sp.qLo.val sp.qHi.val := Finset.sum_nonneg fun p _ => by positivity
            have h2 : 0 ≤ sumInvPrimesIoc (w0.2.1.val - w0.2.2.2.1.val) w0.2.1.val := Finset.sum_nonneg fun p _ => by positivity
            have h3 : 0 ≤ if (!sp.trans.isPos && RatQ.lt w0.2.2.1 ((top.sub sp.qLo).sub sp.rLo)) = true then
                sumInvPrimesIoc w0.2.2.1.val (w0.2.2.1.val + w0.2.2.2.2.val) else 0 := by
              split_ifs
              · exact Finset.sum_nonneg fun p _ => by positivity
              · exact le_rfl
            have h4 : 0 ≤ if sp.trans.isPos = false then
                (1 / (fwFacDen pr.2 : ℝ)) * (sumInvPrimesIoc sp.qLo.val sp.qHi.val *
                  sumInvPrimesIoc (w1.2.1.val - w1.2.2.2.1.val) w1.2.1.val) else 0 := by
              split_ifs
              · exact mul_nonneg (by positivity) (mul_nonneg h1 (Finset.sum_nonneg fun p _ => by positivity))
              · exact le_rfl
            exact (add_nonneg (mul_nonneg (by positivity) (mul_nonneg h1 (add_nonneg h2 h3))) h4).trans hint
          have hZ_nn : (0 : ℝ) ≤ (pairStripTerm22 k top pr : ℝ) := by
            have := mul_nonneg hdiv_nn hS22.le; rwa [div_mul_cancel₀ _ hS22.ne'] at this
          exact_mod_cast hZ_nn
      have hsum_nn : (0 : ℤ) ≤ stripsRaw22 := by
        dsimp [stripsRaw22]
        have hfold : ∀ l : List (FamilyWitness × FamilyWitness), (∀ x ∈ l, (0 : ℤ) ≤ pairStripTerm22 k top x) →
            (0 : ℤ) ≤ (l.map (pairStripTerm22 k top)).sum := by
          intro l; induction l with
          | nil => intro _; simp
          | cons x xs ihl => intro h; simp only [List.map_cons, List.sum_cons]; exact add_nonneg (h x (by simp)) (ihl fun y hy => h y (by simp [hy]))
        exact hfold ps hall_nn
      exact div_nonneg (by exact_mod_cast hsum_nn) hS22.le
    have hb22_le : bQ.val ≤ (b22 : ℝ) / (SW22 : ℝ) := by
      dsimp [b22, bQ]; unfold RatQ.val; dsimp only
      have hc := tm_div_le_ceilDiv ((c.bNum : ℤ) * SW22) (by exact_mod_cast hbDen : (0 : ℤ) < (c.bDen : ℤ))
      have hc' := div_le_div_of_nonneg_right hc hS22.le
      push_cast at hc'
      refine le_trans (le_of_eq ?_) hc'
      simp only [Int.cast_natCast]
      field_simp [hS22.ne', (Nat.cast_pos.mpr hbDen).ne']
    have hmom_nn : (0 : ℝ) ≤ (moment22 : ℝ) / (SW22 : ℝ) :=
      tm_moment22_nonneg hGRH hN2 hsi hbDen hy8 hLb hK
    have hrem_nn : (0 : ℝ) ≤ (removal22 : ℝ) / (SW22 : ℝ) := by
      obtain ⟨q0, hq0⟩ : ∃ q : ℕ, Real.exp zQ.val < (q : ℝ) := ⟨Nat.floor (Real.exp zQ.val) + 1, by push_cast; exact Nat.lt_floor_add_one _⟩
      exact zero_le_one.trans (tm_removal22_sound hzQ_wf hz4R zs hq0).2
    have hm1 := mulHi22_sound hst_nn hb_pos.le le_rfl hb22_le
    have hm2 := mulHi22_sound (by positivity) hmom_nn hm1 le_rfl
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm2 hrem_nn) (Real.exp_pos (2 * expansion.val)).le
    exact ⟨le_trans (le_of_eq (by ring)) hmul, (mul_nonneg (mul_nonneg hst_nn hb_pos.le) hmom_nn).trans hm2⟩
  -- Combine centre + strips + repeats and match `groupSmoothedMass18WithF1` integer rounding!
  rw [hfam_eq]
  have hcombined : (ps.map fun pr =>
        (match (qrTreeOfChunk k).get (fwQrIdx pr.1) with | some (sp, _) => famCorePrincMass k c N zs sp pr.1 | none => 0) +
        (match (qrTreeOfChunk k).get (fwQrIdx pr.2) with | some (sp, _) => famCorePrincMass k c N zs sp pr.2 | none => 0)).sum ≤
      (((centre18 : ℝ) / (SW18 : ℝ)) +
        (((strips22 : ℝ) / (SW22 : ℝ)) + ((repeats22 : ℝ) / (SW22 : ℝ))) * ((removal22 : ℝ) / (SW22 : ℝ))) *
        Real.exp (2 * expansion.val) := by
    rw [hexp_val]
    have hc' : groupSharpCentreMass k c g N zs ≤ ((centre18 : ℝ) / (SW18 : ℝ)) *
        Real.exp (2 * (match c.mode with | .quad => (0 : ℝ) | .linear => 1 / 1000)) := hcentre
    rw [← hexp_val] at hc' ⊢
    rw [hmap_add]
    refine hsum_all.trans ((add_le_add (add_le_add (hcentre_part.trans hc') hrep_part) hstrip_part.1).trans (le_of_eq ?_))
    ring
  refine hcombined.trans ?_
  have hsm_eq : groupSmoothedMass18WithF1 k c g centre18 =
      ceilDiv (mulHi22 (centre18 * 10000 + mulHi22 (strips22 + repeats22) removal22) exp2_22) 10000 := by
    unfold groupSmoothedMass18WithF1
    exact congrArg
      (fun x => ceilDiv (mulHi22 (centre18 * 10000 + mulHi22 (mulHi22 (mulHi22 x b22) moment22 + repeats22) removal22) exp2_22) 10000)
      ((stripsRaw22_foldl_eq_sum k top ps 0).trans (zero_add _))
  rw [hsm_eq]
  have hrem_nn : (0 : ℝ) ≤ (removal22 : ℝ) / (SW22 : ℝ) := by
    obtain ⟨q0, hq0⟩ : ∃ q : ℕ, Real.exp zQ.val < (q : ℝ) := ⟨Nat.floor (Real.exp zQ.val) + 1, by push_cast; exact Nat.lt_floor_add_one _⟩
    exact zero_le_one.trans (tm_removal22_sound hzQ_wf hz4R zs hq0).2
  have hsr_nn : (0 : ℝ) ≤ ((strips22 : ℝ) / (SW22 : ℝ)) + ((repeats22 : ℝ) / (SW22 : ℝ)) := by
    have hst_nn : (0 : ℝ) ≤ (strips22 : ℝ) / (SW22 : ℝ) := hstrip_part.2
    have hrep_nn : (0 : ℝ) ≤ (repeats22 : ℝ) / (SW22 : ℝ) := by
      have hrep_bnd := repeats22_sound hN2 hsi hbDen hz4 hy8 hyMax hLb hH hK zs
      have hlhs_nn : 0 ≤ 3 * ((1 / weightNormalizer c.mode (N : ℝ)) *
          ∑ p ∈ P_Y, ∑ t ∈ P_Z, qRemoval zs t * swKernelMaj c N (t * p ^ 2)) := by
        refine mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun t ht => ?_))
        have ht' := Finset.mem_filter.mp ht
        exact mul_nonneg (qRemoval_nonneg_all zs t) (swKernelMaj_nonneg hN2 (Nat.mul_pos ht'.2.pos (pow_pos (Finset.mem_filter.mp hp).2.pos 2)) hH hK)
      have h1 := hlhs_nn.trans hrep_bnd
      have hrem_pos : (0 : ℝ) < (removal22 : ℝ) / (SW22 : ℝ) := by
        obtain ⟨q0, hq0⟩ : ∃ q : ℕ, Real.exp zQ.val < (q : ℝ) := ⟨Nat.floor (Real.exp zQ.val) + 1, by push_cast; exact Nat.lt_floor_add_one _⟩
        exact lt_of_lt_of_le zero_lt_one (tm_removal22_sound hzQ_wf hz4R zs hq0).2
      exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)) hrem_pos
    linarith
  have hmul_sr : (((strips22 : ℝ) / (SW22 : ℝ)) + ((repeats22 : ℝ) / (SW22 : ℝ))) * ((removal22 : ℝ) / (SW22 : ℝ)) ≤
      (mulHi22 (strips22 + repeats22) removal22 : ℝ) / (SW22 : ℝ) := by
    have hadd : ((strips22 : ℝ) / (SW22 : ℝ)) + ((repeats22 : ℝ) / (SW22 : ℝ)) =
        ((strips22 + repeats22 : ℤ) : ℝ) / (SW22 : ℝ) := by push_cast; ring
    exact mulHi22_sound hsr_nn hrem_nn (le_of_eq hadd) le_rfl
  have hctr_cast : (centre18 : ℝ) / (SW18 : ℝ) = ((centre18 * 10000 : ℤ) : ℝ) / (SW22 : ℝ) := by
    have hSW : (SW22 : ℝ) = (SW18 : ℝ) * 10000 := by norm_num [SW22, SW18]
    push_cast; rw [hSW]; field_simp [hS18.ne']
  have hinner_le : ((centre18 : ℝ) / (SW18 : ℝ)) +
        (((strips22 : ℝ) / (SW22 : ℝ)) + ((repeats22 : ℝ) / (SW22 : ℝ))) * ((removal22 : ℝ) / (SW22 : ℝ)) ≤
      ((centre18 * 10000 + mulHi22 (strips22 + repeats22) removal22 : ℤ) : ℝ) / (SW22 : ℝ) := by
    rw [Int.cast_add, add_div, ← hctr_cast]; linarith
  have hinner_nn : 0 ≤ ((centre18 : ℝ) / (SW18 : ℝ)) +
      (((strips22 : ℝ) / (SW22 : ℝ)) + ((repeats22 : ℝ) / (SW22 : ℝ))) * ((removal22 : ℝ) / (SW22 : ℝ)) :=
    add_nonneg (div_nonneg (by exact_mod_cast hcentre_nn) hS18.le) (mul_nonneg hsr_nn hrem_nn)
  have hexp_le : Real.exp (2 * expansion.val) ≤ (exp2_22 : ℝ) / (SW22 : ℝ) := tm_exp2_22_sound c.mode
  have hmul_exp := mulHi22_sound hinner_nn (Real.exp_pos _).le hinner_le hexp_le
  have hfinal : (mulHi22 (centre18 * 10000 + mulHi22 (strips22 + repeats22) removal22) exp2_22 : ℝ) / (SW22 : ℝ) ≤
      (ceilDiv (mulHi22 (centre18 * 10000 + mulHi22 (strips22 + repeats22) removal22) exp2_22) 10000 : ℝ) / (SW18 : ℝ) := by
    have hc := tm_div_le_ceilDiv (mulHi22 (centre18 * 10000 + mulHi22 (strips22 + repeats22) removal22) exp2_22) (by decide : (0 : ℤ) < 10000)
    have hc' := div_le_div_of_nonneg_right hc hS18.le
    have hSW : (SW22 : ℝ) = (10000 : ℝ) * (SW18 : ℝ) := by norm_num [SW22, SW18]
    rw [hSW, ← div_div]; push_cast at hc'; exact hc'
  exact hmul_exp.trans hfinal

end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
