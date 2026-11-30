import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundArith
set_option autoImplicit false
set_option Elab.async false
namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def scaledProfileCentre (fsiQ fq lq cutF : ℕ) (incZero : Bool) (p : RatQ × ProfOut) : ℕ :=
  mulHiN p.1.to18Hi.toNat (groupSharpFromProfRounded p.2 fsiQ fq lq cutF incZero)

/-- The linear-profile loop accepts exactly the checked upper bounds and accumulates their deficits. -/
theorem checkRestRounded_spec (fsiQ fq lq cutF : ℕ) (iz : Bool) (s0 : ℕ)
    (ps : List (RatQ × ProfOut)) (ok : Bool) (acc : ℕ) :
    let res := groupCentreFromProfsRounded.checkRest fsiQ fq lq cutF iz s0 ps ok acc
    (res.1 = true ↔ ok = true ∧ ∀ p ∈ ps, p.2.ok = true ∧ scaledProfileCentre fsiQ fq lq cutF iz p ≤ s0) ∧
    res.2 = acc + (ps.map (fun p => s0 - scaledProfileCentre fsiQ fq lq cutF iz p)).sum := by
  induction ps generalizing ok acc with
  | nil => exact ⟨by simp only [List.not_mem_nil, false_implies, implies_true, and_true]; rfl, (Nat.add_zero _).symm⟩
  | cons p ps ih =>
    rcases p with ⟨ni, po⟩
    rw [groupCentreFromProfsRounded.checkRest.eq_def]
    dsimp only [List.map_cons, List.sum_cons]
    have h := ih (ok && po.ok && decide (scaledProfileCentre fsiQ fq lq cutF iz (ni, po) ≤ s0))
      (acc + (s0 - scaledProfileCentre fsiQ fq lq cutF iz (ni, po)))
    refine ⟨h.1.trans ?_, h.2.trans (Nat.add_assoc ..)⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.forall_mem_cons]
    exact ⟨fun ⟨⟨⟨ho, hp⟩, hs⟩, ht⟩ => ⟨ho, ⟨hp, hs⟩, ht⟩,
      fun ⟨ho, ⟨hp, hs⟩, ht⟩ => ⟨⟨⟨ho, hp⟩, hs⟩, ht⟩⟩

/-- Rounding the subtracted deficit downward keeps the reported centre an upper bound. -/
theorem profileCentre_sub_bound (s0 tick deficit : ℕ) {w : ℝ}
    (htick : (tick : ℝ) / (S18N : ℝ) ≤ w) :
    (s0 : ℝ) / (S18N : ℝ) - w * ((deficit : ℝ) / (S18N : ℝ)) ≤
      ((s0 - mulLoN tick deficit : ℕ) : ℝ) / (S18N : ℝ) := by
  have h := mulLoN_sound htick (le_refl ((deficit : ℝ) / (S18N : ℝ)))
  by_cases hd : mulLoN tick deficit ≤ s0
  · rw [Nat.cast_sub hd, sub_div]
    linarith
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hd), Nat.cast_zero, zero_div]
    have hle := div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge hd) :
      (s0 : ℝ) ≤ (mulLoN tick deficit : ℝ)) S18N_real_pos.le
    linarith

/-- The fixed-point interpolation step is a lower bound throughout the cell. -/
theorem profileCentre_tick_le {bQ : RatQ} {L : ℝ} (hb : bQ.WF)
    (hL : 0 < L) (hLb : L ≤ bQ.val) :
    let q : RatQ := ⟨(LOG2_LO22 / 10000 : ℕ), SW18_NAT⟩
    (max 0 ((q.div bQ).to18Lo : ℝ)) / (S18N : ℝ) ≤ Real.log 2 / L := by
  intro q
  have hw : q.WF := by change 0 < (1000000000000000000 : ℕ); decide
  have hbpos := hL.trans_le hLb
  have hn : bQ.num ≠ 0 := by
    intro he
    simp [RatQ.val, he] at hbpos
  have hv : q.val ≤ Real.log 2 := by
    apply le_trans _ LOG2_LO22_sound
    have hf := Nat.div_mul_le_self LOG2_LO22 10000
    have hr : ((LOG2_LO22 / 10000 : ℕ) : ℝ) * 10000 ≤ (LOG2_LO22 : ℝ) := by exact_mod_cast hf
    change ((LOG2_LO22 / 10000 : ℕ) : ℝ) / 1000000000000000000 ≤ (LOG2_LO22 : ℝ) / 10000000000000000000000
    linarith only [hr]
  have hfl := RatQ.to18Lo_le (RatQ.div_wf q bQ)
  rw [RatQ.div_val hw hb hn] at hfl
  have h := (hfl.trans (div_le_div_of_nonneg_right hv hbpos.le)).trans
    (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) hL hLb)
  by_cases hsign : (0 : ℝ) ≤ ((q.div bQ).to18Lo : ℝ)
  · rw [max_eq_right hsign, S18N_real_eq]
    exact h
  · rw [max_eq_left (le_of_not_ge hsign), zero_div]
    exact div_nonneg (Real.log_nonneg (by norm_num)) hL.le

/-- Normalization of a shifted linear profile, uniform over the full logarithmic cell. -/
theorem linearProfile_log_ratio {a aP bP L shift : ℝ} (haP : 0 < aP)
    (ha : 0 < a) (haL : a ≤ L) (hshift : aP ≤ a + shift)
    (hupper : L + shift ≤ bP) :
    L ≤ bP * (a / min a aP) := by
  have hm : 0 < min a aP := lt_min ha haP
  rw [← mul_div_assoc, le_div_iff₀ hm]
  by_cases h : a ≤ aP
  · rw [min_eq_left h]
    exact mul_le_mul_of_nonneg_right (by linarith : L ≤ bP) ha.le
  · rw [min_eq_right (le_of_not_ge h)]
    have hprod := mul_nonneg (sub_nonneg.mpr haL) (sub_nonneg.mpr (le_of_not_ge h))
    have hprod' := mul_le_mul_of_nonneg_right (show L + aP - a ≤ bP by linarith) ha.le
    nlinarith only [hprod, hprod']

/-- Real interpolation bound for a successful list of fixed-point profile scores. -/
theorem weightedProfileCentre_le (s0 tick : ℕ) (scores : List ℕ) {w : ℝ}
    (htick : (tick : ℝ) / (S18N : ℝ) ≤ w)
    (hs : ∀ s ∈ scores, s ≤ s0) :
    (1 - (scores.length : ℝ) * w) * ((s0 : ℝ) / (S18N : ℝ)) +
      (scores.map (fun s : ℕ => w * ((s : ℝ) / (S18N : ℝ)))).sum ≤
      ((s0 - mulLoN tick (scores.map (s0 - ·)).sum : ℕ) : ℝ) / (S18N : ℝ) := by
  apply le_trans _ (profileCentre_sub_bound s0 tick _ htick)
  apply le_of_eq
  induction scores with
  | nil => simp
  | cons s rest ih =>
    have hh := hs s (by simp)
    have h := ih (fun x hx => hs x (by simp [hx]))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons,
      Nat.cast_sub hh]
    rw [show (1 - ((rest.length : ℝ) + 1) * w) * ((s0 : ℝ) / S18N) +
           (w * ((s : ℝ) / S18N) + (rest.map (fun x : ℕ => w * ((x : ℝ) / S18N))).sum) =
           (1 - (rest.length : ℝ) * w) * ((s0 : ℝ) / S18N) +
           (rest.map (fun x : ℕ => w * ((x : ℝ) / S18N))).sum -
           w * (((s0 : ℝ) - s) / S18N) by ring, h]
    ring

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
