import Mathlib
import Conjectures.Goldbach.ArcMajorFloor
import Conjectures.Goldbach.GrhProgressionError

/- The Ramanujan normalization and powerset reindexing follow ArcMajorFloor.
The lower bound keeps the positive factors of a selected divisor. -/

open Finset
open scoped BigOperators

namespace GoldbachTwoShift

open GoldbachMajorArc

private theorem coefficient_vanishes {q : ℕ} (n : ℕ) (hq : 0 < q)
    (hs : ¬ Squarefree q) : coefficient q n = 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hs squarefree_one).elim
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact (hs (by simpa using hp.squarefree)).elim
      | succ j => exact coefficient_higher_power hp j n
  | coprime a b ha hb hab ia ib =>
    rw [coefficient_mul (by omega) (by omega) hab]
    by_cases h : Squarefree a
    · rw [ib (by omega) (fun h' => hs ((Nat.squarefree_mul hab).mpr ⟨h, h'⟩)), mul_zero]
    · rw [ia (by omega) h, zero_mul]

private theorem coefficient_product (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    coefficient (∏ p ∈ s, p) n = ((∏ p ∈ s, localCoefficient p n : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one]
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hs' r hr)).mpr fun he => hp (he ▸ hr)
    rw [prod_insert hp, prod_insert hp, coefficient_mul hprime.pos (prod_pos fun r hr => (hs' r hr).pos) hcop,
      coefficient_prime hprime, ih hs', Complex.ofReal_mul]

theorem coefficient_real {q : ℕ} (hq : 0 < q) (n : ℕ) : (coefficient q n).im = 0 := by
  by_cases hsq : Squarefree q
  · have h := coefficient_product n q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rw [Nat.prod_primeFactors_of_squarefree hsq] at h
    rw [h, Complex.ofReal_im]
  · rw [coefficient_vanishes n hq hsq, Complex.zero_im]

private theorem coefficient_sum_powerset (Q n : ℕ) (W : ℕ → ℝ) (hcut : ∀ q, Q < q → W q = 0) :
    (∑ q ∈ Icc 1 Q, (coefficient q n).re * W q) =
      ∑ t ∈ ((range (Q + 1)).filter Nat.Prime).powerset,
        (∏ p ∈ t, localCoefficient p n) * W (∏ p ∈ t, p) := by
  classical
  let P := (range (Q + 1)).filter Nat.Prime
  have hprime {t : Finset ℕ} (ht : t ∈ P.powerset) : ∀ p ∈ t, p.Prime :=
    fun p hp => (mem_filter.mp (mem_powerset.mp ht hp)).2
  symm
  apply sum_bij_ne_zero (fun t _ _ => ∏ p ∈ t, p)
  · intro t ht hnz
    exact mem_Icc.mpr ⟨prod_pos fun p hp => (hprime ht p hp).pos,
      le_of_not_gt fun h => hnz (by rw [hcut _ h, mul_zero])⟩
  · intro s hs _ t ht _ he
    exact (Nat.primeFactors_prod (hprime hs)).symm.trans
      ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hprime ht)))
  · intro q hq hnz
    have hq' := mem_Icc.mp hq
    have hsq : Squarefree q := by
      by_contra hh
      exact hnz (by rw [coefficient_vanishes n hq'.1 hh]; simp)
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    have hsub : q.primeFactors ∈ P.powerset := by
      apply mem_powerset.mpr
      intro p hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hq'.2)),
        Nat.prime_of_mem_primeFactors hp⟩
    have h := coefficient_product n q.primeFactors (hprime hsub)
    rw [hprod] at h
    exact ⟨q.primeFactors, hsub, fun hh => hnz (by rw [hprod] at hh; simpa only [h, Complex.ofReal_re] using hh), hprod⟩
  · intro t ht _
    rw [coefficient_product n t (hprime ht), Complex.ofReal_re]

private theorem local_nonneg {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) : 0 ≤ localCoefficient p n := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  simp [localCoefficient, hpn, le_of_lt hp']

private theorem signed_factor_sum_floor (n : ℕ) (W : ℕ → ℝ) (hnonneg : ∀ k, 0 ≤ W k)
    (hmono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i)
    (B G : Finset ℕ) (hB : ∀ p ∈ B, (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n)
    (hG : ∀ p ∈ G, p.Prime ∧ p ∣ n) (d : ℕ) (hd : 0 < d) :
    (∑ t ∈ G.powerset, (∏ p ∈ t, localCoefficient p n) * W (d * ∏ p ∈ t, p)) / 3 ≤
      ∑ t ∈ (G ∪ B).powerset, (∏ p ∈ t, localCoefficient p n) * W (d * ∏ p ∈ t, p) := by
  classical
  induction G using Finset.induction_on generalizing d with
  | empty =>
    simp only [powerset_empty, sum_singleton, prod_empty, one_mul, mul_one, empty_union]
    apply (negative_factors_lower (fun p hp => (hB p hp).1) W hnonneg hmono hd).trans
    apply le_of_eq
    apply sum_congr rfl
    intro t ht
    congr 1
    apply prod_congr rfl
    intro p hp
    simp [localCoefficient, badFactor, (hB p (mem_powerset.mp ht hp)).2]
  | @insert p G hp ih =>
    have hp' := hG p (mem_insert_self _ _)
    have hG' : ∀ r ∈ G, r.Prime ∧ r ∣ n := fun r hr => hG _ (mem_insert_of_mem hr)
    have hpB : p ∉ B := fun h => (hB p h).2 hp'.2
    have hpGB : p ∉ G ∪ B := by simp [hp, hpB]
    have hInsert (T : Finset ℕ) (hT : p ∉ T) :
        (∑ t ∈ T.powerset, (∏ r ∈ insert p t, localCoefficient r n) * W (d * ∏ r ∈ insert p t, r)) =
          localCoefficient p n *
            ∑ t ∈ T.powerset, (∏ r ∈ t, localCoefficient r n) * W (d * p * ∏ r ∈ t, r) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t ht
      have hpt : p ∉ t := fun h => hT (mem_powerset.mp ht h)
      rw [prod_insert hpt, prod_insert hpt, ← mul_assoc d, mul_assoc (localCoefficient p n)]
    rw [insert_union, sum_powerset_insert hpGB, sum_powerset_insert hp, hInsert _ hp, hInsert _ hpGB]
    have h₁ := ih hG' d hd
    have h₂ := mul_le_mul_of_nonneg_left (ih hG' (d * p) (Nat.mul_pos hd hp'.1.pos))
      (local_nonneg hp'.1 hp'.2)
    linarith only [h₁, h₂]

noncomputable def gcdFactor (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1)

theorem gcdFactor_one_le (d : ℕ) : 1 ≤ gcdFactor d := by
  unfold gcdFactor
  refine Finset.one_le_prod₀ fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  have h : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  exact (one_le_div (by linarith : 0 < (p : ℝ) - 1)).2 (by linarith)

/-- The finite singular sum retains the Euler factors of any positive divisor
of the target whose size fits the denominator cutoff. -/
theorem coefficient_gcd_floor {Q n d : ℕ} (hn : Even n) (hd : 0 < d) (hdn : d ∣ n) (hdQ : d ≤ Q) :
    gcdFactor d / 3 ≤ ∑ q ∈ Icc 1 Q, (coefficient q n).re := by
  classical
  let W : ℕ → ℝ := fun q => if q ≤ Q then 1 else 0
  let P := (range (Q + 1)).filter Nat.Prime
  let G := P.filter (fun p => p ∣ n)
  let B := P.filter (fun p => ¬ p ∣ n)
  have hGB : G ∪ B = P := by ext p; simp [G, B]; tauto
  have hB (p : ℕ) (hp : p ∈ B) : (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n := by
    have hp' := mem_filter.mp hp
    have hpr := (mem_filter.mp hp'.1).2
    have hne : p ≠ 2 := fun e => hp'.2 (e ▸ even_iff_two_dvd.mp hn)
    exact ⟨⟨hpr, lt_of_le_of_ne hpr.two_le (Ne.symm hne)⟩, hp'.2⟩
  have hG (p : ℕ) (hp : p ∈ G) : p.Prime ∧ p ∣ n :=
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  have h0 (q : ℕ) : 0 ≤ W q := by unfold W; split_ifs <;> norm_num
  have hmono (q r : ℕ) (_ : 0 < q) (hqr : q ≤ r) : W r ≤ W q := by
    unfold W
    by_cases hr : r ≤ Q
    · simp [hr, hqr.trans hr]
    · simpa [hr] using h0 q
  have hcut (q : ℕ) (hq : Q < q) : W q = 0 := by simp [W, not_le.mpr hq]
  have hsub : d.primeFactors ⊆ G := by
    intro p hp
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hdQ)),
        Nat.prime_of_mem_primeFactors hp⟩, (Nat.dvd_of_mem_primeFactors hp).trans hdn⟩
  have hsubP := Finset.powerset_mono.mpr hsub
  have hGood := signed_factor_sum_floor n W h0 hmono B G hB hG 1 zero_lt_one
  rw [hGB] at hGood
  simp only [one_mul] at hGood
  rw [← coefficient_sum_powerset Q n W hcut] at hGood
  have hbound : gcdFactor d ≤ ∑ t ∈ G.powerset,
      (∏ p ∈ t, localCoefficient p n) * W (∏ p ∈ t, p) := by
    have hExpand : gcdFactor d =
        ∑ t ∈ d.primeFactors.powerset, (∏ p ∈ t, localCoefficient p n) := by
      rw [gcdFactor, ← Finset.prod_one_add]
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨hpr, hpn⟩ := hG p (hsub hp)
      have hp' : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
      rw [localCoefficient, if_pos hpn]
      field_simp <;> ring
    rw [hExpand]
    calc
      _ = ∑ t ∈ d.primeFactors.powerset, (∏ p ∈ t, localCoefficient p n) * W (∏ p ∈ t, p) := by
        apply sum_congr rfl
        intro t ht
        have htD := Finset.mem_powerset.mp ht
        have hdiv : (∏ p ∈ t, p) ∣ d :=
          (Finset.prod_dvd_prod_of_subset _ _ id htD).trans (Nat.prod_primeFactors_dvd d)
        simp [W, (Nat.le_of_dvd hd hdiv).trans hdQ]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubP fun t ht _ =>
        mul_nonneg (Finset.prod_nonneg fun p hp =>
          local_nonneg (hG p (mem_powerset.mp ht hp)).1 (hG p (mem_powerset.mp ht hp)).2) (h0 _)
  have hSum : (∑ q ∈ Icc 1 Q, (coefficient q n).re * W q) = ∑ q ∈ Icc 1 Q, (coefficient q n).re := by
    apply sum_congr rfl
    intro q hq
    simp [W, (Finset.mem_Icc.mp hq).2]
  rw [hSum] at hGood
  exact (div_le_div_of_nonneg_right hbound (by norm_num)).trans hGood

end GoldbachTwoShift

open Finset MeasureTheory Set
open scoped Interval BigOperators

namespace GoldbachTwoShift

def centers (q : ℕ) : Finset ℕ := (Finset.range (q + 1)).filter fun a => a.Coprime q

noncomputable def rationalCenter (q a : ℕ) : ℝ := (a : ℝ) / q

noncomputable def majorWindow (h : ℝ) (q a : ℕ) : Set ℝ :=
  Icc (rationalCenter q a - h) (rationalCenter q a + h)

noncomputable def majorRegion (Q : ℕ) (h : ℝ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ h}

theorem mem_majorWindow {h t : ℝ} {q a : ℕ} :
    t ∈ majorWindow h q a ↔ |t - rationalCenter q a| ≤ h := by
  rw [majorWindow, Set.mem_Icc, abs_le]
  constructor <;> intro hh <;> exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

theorem mem_majorRegion {Q : ℕ} {h t : ℝ} :
    t ∈ majorRegion Q h ↔ ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ centers q, t ∈ majorWindow h q a := by
  simp only [majorRegion, Set.mem_ofPred_eq, centers, Finset.mem_filter, Finset.mem_Icc,
    Finset.mem_range, Nat.lt_add_one_iff, mem_majorWindow, rationalCenter]
  constructor
  · rintro ⟨q, a, hq₁, hq₂, ha₁, ha₂, hdist⟩
    exact ⟨q, ⟨hq₁, hq₂⟩, a, ⟨ha₁, ha₂⟩, hdist⟩
  · rintro ⟨q, ⟨hq₁, hq₂⟩, a, ⟨ha₁, ha₂⟩, hdist⟩
    exact ⟨q, a, hq₁, hq₂, ha₁, ha₂, hdist⟩

theorem majorRegion_measurable (Q : ℕ) (h : ℝ) : MeasurableSet (majorRegion Q h) := by
  have hset : majorRegion Q h = ⋃ q ∈ Finset.Icc 1 Q, ⋃ a ∈ centers q, majorWindow h q a := by
    ext t
    simp only [mem_majorRegion, mem_iUnion, exists_prop]
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun q _ =>
    Finset.measurableSet_biUnion _ fun a _ => measurableSet_Icc

private theorem rational_unique {q r a c : ℕ} (hq : 0 < q)
    (ha : a.Coprime q) (hc : c.Coprime r) (he : a * r = c * q) : (q, a) = (r, c) := by
  have hqr : q ∣ r := ha.symm.dvd_of_dvd_mul_left (by
    rw [he, Nat.mul_comm c q]
    exact dvd_mul_right q c)
  have hrq : r ∣ q := hc.symm.dvd_of_dvd_mul_left (by
    rw [← he, Nat.mul_comm a r]
    exact dvd_mul_right r a)
  have hqr' := Nat.dvd_antisymm hqr hrq
  subst r
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hq he)

private theorem center_dist {q r a c : ℕ} (hq : 0 < q) (hr : 0 < r) (hne : a * r ≠ c * q) :
    1 / ((q : ℝ) * r) ≤ |rationalCenter q a - rationalCenter r c| := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hcross : (1 : ℝ) ≤ |(a : ℝ) * r - (c : ℝ) * q| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hstep : (a : ℝ) * r + 1 ≤ (c : ℝ) * q := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_trans (by linarith) (neg_le_abs _)
    · have hstep : (c : ℝ) * q + 1 ≤ (a : ℝ) * r := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_trans (by linarith) (le_abs_self _)
  have hquot : rationalCenter q a - rationalCenter r c =
      ((a : ℝ) * r - (c : ℝ) * q) / ((q : ℝ) * r) := by
    unfold rationalCenter
    field_simp
  rw [hquot, abs_div, abs_of_pos (mul_pos hq' hr')]
  exact div_le_div_of_nonneg_right hcross (mul_pos hq' hr').le

theorem point_has_unique_center {Q q r a c : ℕ} {h t : ℝ} (hsep : 2 * h * (Q : ℝ) ^ 2 < 1)
    (hq : q ∈ Finset.Icc 1 Q) (hr : r ∈ Finset.Icc 1 Q) (ha : a ∈ centers q) (hc : c ∈ centers r)
    (hw₁ : t ∈ majorWindow h q a) (hw₂ : t ∈ majorWindow h r c) : (q, a) = (r, c) := by
  have hq' : 0 < q := (Finset.mem_Icc.mp hq).1
  have hr' : 0 < r := (Finset.mem_Icc.mp hr).1
  apply rational_unique hq' (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2
  by_contra hCross
  have hlow := center_dist hq' hr' hCross
  have hUp : |rationalCenter q a - rationalCenter r c| ≤ 2 * h := by
    rw [show rationalCenter q a - rationalCenter r c =
      -(t - rationalCenter q a) + (t - rationalCenter r c) by ring]
    exact (abs_add_le ..).trans (by rw [abs_neg]; linarith [mem_majorWindow.mp hw₁, mem_majorWindow.mp hw₂])
  have hh : 0 ≤ 2 * h := (abs_nonneg _).trans hUp
  have hqc : (q : ℝ) ≤ Q := by exact_mod_cast (Finset.mem_Icc.mp hq).2
  have hrc : (r : ℝ) ≤ Q := by exact_mod_cast (Finset.mem_Icc.mp hr).2
  have hqr : (q : ℝ) * r ≤ (Q : ℝ) ^ 2 := by rw [pow_two]; gcongr
  have hLower := (div_le_iff₀ (by positivity : 0 < (q : ℝ) * r)).mp (hlow.trans hUp)
  linarith [mul_le_mul_of_nonneg_left hqr hh]

theorem major_indicator_sum {Q : ℕ} {h : ℝ} (hsep : 2 * h * (Q : ℝ) ^ 2 < 1)
    (F : ℝ → ℂ) (t : ℝ) :
    (majorRegion Q h).indicator F t =
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ centers q, (majorWindow h q a).indicator F t := by
  classical
  by_cases ht : t ∈ majorRegion Q h
  · obtain ⟨q, hq, a, ha, hw⟩ := mem_majorRegion.mp ht
    rw [indicator_of_mem ht, Finset.sum_eq_single_of_mem q hq]
    · rw [Finset.sum_eq_single_of_mem a ha, indicator_of_mem hw]
      intro b hb hba
      exact indicator_of_notMem (fun h => hba (congrArg Prod.snd
        (point_has_unique_center hsep hq hq hb ha h hw))) _
    · intro r hr hrq
      apply Finset.sum_eq_zero
      intro b hb
      exact indicator_of_notMem (fun h => hrq (congrArg Prod.fst
        (point_has_unique_center hsep hr hq hb ha h hw))) _
  · rw [indicator_of_notMem ht]
    symm
    apply Finset.sum_eq_zero
    intro q hq
    apply Finset.sum_eq_zero
    intro a ha
    exact indicator_of_notMem (fun h => ht (mem_majorRegion.mpr ⟨q, hq, a, ha, h⟩)) _

noncomputable def clippedLeft (h : ℝ) (q a : ℕ) : ℝ := max (rationalCenter q a - h) 0 - rationalCenter q a

noncomputable def clippedRight (h : ℝ) (q a : ℕ) : ℝ := min (rationalCenter q a + h) 1 - rationalCenter q a

theorem clipped_order {h : ℝ} (hh : 0 ≤ h) {q a : ℕ} (hq : 0 < q) (ha : a ≤ q) :
    -h ≤ clippedLeft h q a ∧ clippedLeft h q a ≤ clippedRight h q a ∧ clippedRight h q a ≤ h := by
  have h₁ : 0 ≤ rationalCenter q a := by unfold rationalCenter; positivity
  have h₂ : rationalCenter q a ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
  unfold clippedLeft clippedRight
  constructor
  · linarith [le_max_left (rationalCenter q a - h) 0]
  constructor
  · exact sub_le_sub_right (max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) zero_le_one)) _
  · linarith [min_le_left (rationalCenter q a + h) 1]

theorem center_indicator_clipped {h : ℝ} (hh : 0 ≤ h) {q a : ℕ} (hq : 0 < q) (ha : a ≤ q)
    (F : ℝ → ℂ) :
    (∫ t in (0 : ℝ)..1, (majorWindow h q a).indicator F t) =
      ∫ β in clippedLeft h q a..clippedRight h q a, F (rationalCenter q a + β) := by
  rw [intervalIntegral.integral_comp_add_left]
  have h := (clipped_order hh hq ha).2.1
  unfold clippedLeft clippedRight at h ⊢
  simp only [add_sub_cancel]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    majorWindow, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Set.Icc_inter_Icc, intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]

theorem major_integral_split {Q : ℕ} {h : ℝ} (hh : 0 ≤ h) (hsep : 2 * h * (Q : ℝ) ^ 2 < 1)
    (F : ℝ → ℂ) (hF : Continuous F) :
    (∫ t in (0 : ℝ)..1, (majorRegion Q h).indicator F t) =
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ centers q,
        ∫ β in clippedLeft h q a..clippedRight h q a, F (rationalCenter q a + β) := by
  have hInt (q a : ℕ) : IntervalIntegrable ((majorWindow h q a).indicator F) volume 0 1 :=
    ⟨(hF.intervalIntegrable 0 1).1.indicator measurableSet_Icc,
      (hF.intervalIntegrable 0 1).2.indicator measurableSet_Icc⟩
  have hSum (q : ℕ) : IntervalIntegrable
      (fun t => ∑ a ∈ centers q, (majorWindow h q a).indicator F t) volume 0 1 :=
    ⟨integrable_finsetSum _ (fun a _ => (hInt q a).1), integrable_finsetSum _ (fun a _ => (hInt q a).2)⟩
  simp_rw [major_indicator_sum hsep]
  rw [intervalIntegral.integral_finsetSum (fun q _ => hSum q)]
  refine sum_congr rfl fun q hq => ?_
  rw [intervalIntegral.integral_finsetSum (fun a _ => hInt q a)]
  exact sum_congr rfl fun a ha => center_indicator_clipped hh (Finset.mem_Icc.mp hq).1
    (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)) F

end GoldbachTwoShift

open Finset MeasureTheory Set
open scoped Interval BigOperators

namespace GoldbachTwoShift

open GoldbachMajorArc

theorem phase_additive (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_neg_nat (m : ℕ) : phase (-(m : ℝ)) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I (-(m : ℤ)) using 2
  push_cast
  ring

noncomputable def shiftedKernel (X m : ℕ) (β : ℝ) : ℂ :=
  kernel X β ^ 2 * phase (-(m : ℝ) * β)

theorem shiftedKernel_continuous (X m : ℕ) : Continuous (shiftedKernel X m) := by
  unfold shiftedKernel kernel phase
  fun_prop

noncomputable def modelKernelIntegral (X m : ℕ) (h : ℝ) : ℂ :=
  ∫ β in -h..h, shiftedKernel X m β

noncomputable def modelOnCell (X m q a : ℕ) (β : ℝ) : ℂ :=
  (unitMean q a * kernel X β) ^ 2 * phase (-(m : ℝ) * (rationalCenter q a + β))

private theorem model_cell_integral (X m q a : ℕ) (h : ℝ) :
    (∫ β in clippedLeft h q a..clippedRight h q a, modelOnCell X m q a β) =
      (unitMean q a ^ 2 * phase (-(m : ℝ) * rationalCenter q a)) *
        ∫ β in clippedLeft h q a..clippedRight h q a, shiftedKernel X m β := by
  have hpoint (β : ℝ) : modelOnCell X m q a β =
      (unitMean q a ^ 2 * phase (-(m : ℝ) * rationalCenter q a)) * shiftedKernel X m β := by
    unfold modelOnCell shiftedKernel
    rw [mul_add, phase_additive]
    ring
  simp_rw [hpoint, intervalIntegral.integral_const_mul]

private theorem centers_interior {q a : ℕ} (hq : 1 < q) (ha : a ∈ centers q) : 0 < a ∧ a < q := by
  obtain ⟨h, hc⟩ := mem_filter.mp ha
  have hle : a ≤ q := Nat.le_of_lt_succ (mem_range.mp h)
  have ha₀ : a ≠ 0 := by rintro rfl; simp [Nat.Coprime] at hc; omega
  have haq : a ≠ q := by rintro rfl; simp [Nat.Coprime] at hc; omega
  omega

private theorem unclipped_of_interior {q a : ℕ} {h : ℝ} (hq : 1 < q) (ha : a ∈ centers q)
    (hWidth : h ≤ 1 / (q : ℝ)) : clippedLeft h q a = -h ∧ clippedRight h q a = h := by
  obtain ⟨ha₀, haq⟩ := centers_interior hq ha
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hL : 1 / (q : ℝ) ≤ rationalCenter q a :=
    div_le_div_of_nonneg_right (by exact_mod_cast ha₀) hq'.le
  have hR : rationalCenter q a + 1 / q ≤ 1 := by
    rw [rationalCenter, ← add_div, div_le_one hq']
    exact_mod_cast Nat.succ_le_of_lt haq
  unfold clippedLeft clippedRight
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  constructor <;> ring

private theorem one_denominator_model (X m : ℕ) {h : ℝ} (hh : 0 ≤ h) (hh₁ : h ≤ 1) :
    (∑ a ∈ centers 1,
      ∫ β in clippedLeft h 1 a..clippedRight h 1 a, modelOnCell X m 1 a β) =
        modelKernelIntegral X m h := by
  have h₀ : clippedLeft h 1 0 = 0 ∧ clippedRight h 1 0 = h := by
    simp [clippedLeft, clippedRight, rationalCenter, hh, hh₁]
  have h₁ : clippedLeft h 1 1 = -h ∧ clippedRight h 1 1 = 0 := by
    unfold clippedLeft clippedRight rationalCenter
    norm_num only [Nat.cast_one, div_one]
    rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    constructor <;> ring
  have hu (a : ℕ) : unitMean 1 a = 1 := by rw [unitMean_eq_ram (by simp), ram_one]; simp
  have hc : centers 1 = {0, 1} := by decide
  have hCont := shiftedKernel_continuous X m
  rw [hc, sum_insert (by decide : (0 : ℕ) ∉ {1}), sum_singleton, model_cell_integral,
    model_cell_integral, hu, hu, h₀.1, h₀.2, h₁.1, h₁.2]
  simp only [rationalCenter, Nat.cast_zero, Nat.cast_one, div_one, mul_zero, mul_one,
    one_pow, one_mul, phase_neg_nat]
  rw [show phase 0 = 1 by simp [phase], one_mul, add_comm]
  unfold modelKernelIntegral
  exact intervalIntegral.integral_add_adjacent_intervals
    (hCont.intervalIntegrable (-h) 0) (hCont.intervalIntegrable 0 h)

private theorem width_by_denominator {Q q : ℕ} (hq : 0 < q) (hqQ : q ≤ Q) {h : ℝ}
    (hh : 0 ≤ h) (hsep : 2 * h * (Q : ℝ) ^ 2 < 1) : h ≤ 1 / (q : ℝ) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hqq : (q : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have hQ₁ : (1 : ℝ) ≤ Q := hq'.trans hQ'
    exact hQ'.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hQ₁) (show 0 ≤ (Q : ℝ) by positivity)])
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < q)).2
  linarith only [hsep, mul_le_mul_of_nonneg_left hqq hh, mul_nonneg hh (by positivity : 0 ≤ (Q : ℝ) ^ 2)]

theorem model_sum_val {Q : ℕ} {h : ℝ} (hh : 0 ≤ h) (hsep : 2 * h * (Q : ℝ) ^ 2 < 1) (X m : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ centers q,
      ∫ β in clippedLeft h q a..clippedRight h q a, modelOnCell X m q a β) =
        (∑ q ∈ Finset.Icc 1 Q, coefficient q m) * modelKernelIntegral X m h := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨hq₀, hqQ⟩ := Finset.mem_Icc.mp hq
  have hWidth := width_by_denominator hq₀ hqQ hh hsep
  rcases eq_or_lt_of_le hq₀ with hq₁ | hq₁
  · subst q
    rw [coefficient_one, one_mul]
    exact one_denominator_model X m hh (by simpa using hWidth)
  · have hCenters : centers q = (range q).filter (fun a => a.Coprime q) := by
      ext a
      constructor
      · intro ha
        exact mem_filter.mpr ⟨mem_range.mpr (centers_interior hq₁ ha).2, (mem_filter.mp ha).2⟩
      · intro ha
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp (mem_filter.mp ha).1; omega),
          (mem_filter.mp ha).2⟩
    rw [← sum_centers_eq_coefficient, ← hCenters, sum_mul]
    refine sum_congr rfl fun a ha => ?_
    have hc := unclipped_of_interior hq₁ ha hWidth
    rw [model_cell_integral, hc.1, hc.2]
    rfl

set_option maxHeartbeats 2000000 in
theorem modelKernel_floor {X m : ℕ} (hX : 0 < X) (hm : m ≤ X) {h : ℝ}
    (hMin : 1 / (6 * (X : ℝ)) ≤ h) (hShift : ((X : ℝ) - m) * h ≤ 1 / 6) :
    (X : ℝ) / 48 ≤ (modelKernelIntegral X m h).re := by
  have hh : 0 ≤ h := (by positivity : (0 : ℝ) ≤ 1 / (6 * (X : ℝ))).trans hMin
  have hxm : 0 ≤ (X : ℝ) - m := sub_nonneg.mpr (by exact_mod_cast hm)
  have hEq (β : ℝ) : shiftedKernel X m β =
      ((‖kernel X β‖ ^ 2 : ℝ) : ℂ) * phase (((X : ℝ) - m) * β) := by
    rw [← kernel_square_twist]
    unfold shiftedKernel
    rw [mul_assoc, ← phase_additive]
    congr 2 <;> ring
  have hPhase (β : ℝ) (hβ : |β| ≤ h) :
      (1 / 2 : ℝ) ≤ (phase (((X : ℝ) - m) * β)).re := by
    rw [phase, Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_three,
      ← Real.cos_abs (2 * Real.pi * (((X : ℝ) - m) * β))]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    · linarith [Real.pi_pos]
    have h₂ : ((X : ℝ) - m) * |β| ≤ 1 / 6 :=
      (mul_le_mul_of_nonneg_left hβ hxm).trans hShift
    simp only [abs_mul, abs_of_nonneg hxm, abs_of_pos Real.pi_pos,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le]
  have hPoint (β : ℝ) (hβ : β ∈ Icc (-h) h) :
      (1 / 2 : ℝ) * ‖kernel X β‖ ^ 2 ≤ (shiftedKernel X m β).re := by
    rw [hEq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hPhase β (abs_le.mpr hβ)) (sq_nonneg _)
  have hK : Continuous (kernel X) := by unfold kernel phase; fun_prop
  have hI := intervalIntegral.integral_mono_on (μ := volume) (show -h ≤ h by linarith)
    ((continuous_const.mul (hK.norm.pow 2)).intervalIntegrable _ _)
    ((Complex.continuous_re.comp (shiftedKernel_continuous X m)).intervalIntegrable _ _) hPoint
  have hv : -h ≤ h := by linarith
  have hRe : (modelKernelIntegral X m h).re = ∫ β in -h..h, (shiftedKernel X m β).re := by
    unfold modelKernelIntegral
    rw [intervalIntegral.integral_of_le hv, intervalIntegral.integral_of_le hv]
    exact (integral_re ((shiftedKernel_continuous X m).intervalIntegrable (μ := volume) (-h) h).1).symm
  change (∫ t in -h..h, (1 / 2 : ℝ) * ‖kernel X t‖ ^ 2) ≤
    ∫ t in -h..h, (shiftedKernel X m t).re at hI
  rw [intervalIntegral.integral_const_mul, ← hRe] at hI
  have hk := kernelMass_floor hX hMin
  change (1 / 2 : ℝ) * kernelMass X h ≤ (modelKernelIntegral X m h).re at hI
  linarith only [hI, hk]

theorem model_sum_lower {Q d X m : ℕ} (hX : 0 < X) (hm : m ≤ X) (hmEven : Even m)
    (hd : 0 < d) (hdm : d ∣ m) (hdQ : d ≤ Q) (h : ℝ) (hh : 0 ≤ h)
    (hsep : 2 * h * (Q : ℝ) ^ 2 < 1) (hMin : 1 / (6 * (X : ℝ)) ≤ h)
    (hShift : ((X : ℝ) - m) * h ≤ 1 / 6) :
    (X : ℝ) * gcdFactor d / 144 ≤
      (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ centers q,
        ∫ β in clippedLeft h q a..clippedRight h q a, modelOnCell X m q a β).re := by
  rw [model_sum_val hh hsep]
  have him : (∑ q ∈ Finset.Icc 1 Q, coefficient q m).im = 0 := by
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun q hq => coefficient_real (Finset.mem_Icc.mp hq).1 m
  rw [Complex.mul_re, him, zero_mul, sub_zero, Complex.re_sum]
  have hK := modelKernel_floor hX hm hMin hShift
  have hA := coefficient_gcd_floor hmEven hd hdm hdQ
  have hF := gcdFactor_one_le d
  have hMul := mul_le_mul hA hK (by positivity : (0 : ℝ) ≤ (X : ℝ) / 48)
    (by linarith : (0 : ℝ) ≤ ∑ q ∈ Finset.Icc 1 Q, (coefficient q m).re)
  linarith only [hMul]

end GoldbachTwoShift

open Finset
open scoped BigOperators

namespace GoldbachTwoShift

open GoldbachMajorArc

abbrev DirichletGRH : Prop := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
  0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

noncomputable def mangoldtSum (X : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ range (X + 1), (ArithmeticFunction.vonMangoldt m : ℂ) * phase ((m : ℝ) * t)

theorem mangoldtSum_continuous (X : ℕ) : Continuous (mangoldtSum X) := by
  unfold mangoldtSum phase
  fun_prop

private theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem mangoldtSum_norm_le (X : ℕ) (t : ℝ) :
    ‖mangoldtSum X t‖ ≤ Chebyshev.psi X := by
  have hsum : (∑ m ∈ range (X + 1), ArithmeticFunction.vonMangoldt m) = Chebyshev.psi X := by
    rw [Chebyshev.psi, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc]
    · simp
    · exact Nat.zero_le _
  rw [← hsum]
  unfold mangoldtSum
  refine (norm_sum_le ..).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
  rw [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

theorem mangoldtSum_linear_bound (X : ℕ) (t : ℝ) :
    ‖mangoldtSum X t‖ ≤ (Real.log 4 + 4) * X :=
  (mangoldtSum_norm_le X t).trans (Chebyshev.psi_le_const_mul_self (by positivity))

theorem kernel_bound (X : ℕ) (β : ℝ) : ‖kernel X β‖ ≤ (X : ℝ) + 1 := by
  unfold kernel
  simpa only [phase_norm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one] using norm_sum_le (range (X + 1)) (fun m => phase ((m : ℝ) * β))

theorem unitMean_norm_le {q : ℕ} (hq : 0 < q) (a : ℕ) : ‖unitMean q a‖ ≤ 1 := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hc : ((range q).filter (fun b => b.Coprime q)).card = q.totient := by
    simp only [Nat.totient, Nat.coprime_comm (n := q)]
  unfold unitMean
  rw [norm_div, Complex.norm_natCast, div_le_one hφ]
  refine (norm_sum_le ..).trans_eq ?_
  simp [phase_norm, hc]

private theorem primeWeight_le (m : ℕ) : primeWeight m ≤ ArithmeticFunction.vonMangoldt m := by
  by_cases hm : m.Prime
  · simp [primeWeight, hm, ArithmeticFunction.vonMangoldt_apply_prime hm]
  · simp [primeWeight, hm]

private theorem primeWeight_nonnegative (m : ℕ) : 0 ≤ primeWeight m := by
  by_cases hm : m.Prime
  · exact (by simpa [primeWeight, hm] using Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast hm.one_le))
  · simp [primeWeight, hm]

theorem primePower_norm_le (X : ℕ) (t : ℝ) :
    ‖mangoldtSum X t - primeSum X t‖ ≤ Chebyshev.psi X - Chebyshev.theta X := by
  have hsum : (∑ m ∈ range (X + 1), (ArithmeticFunction.vonMangoldt m - primeWeight m)) =
      Chebyshev.psi X - Chebyshev.theta X := by
    rw [Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le X)]
    have hzero : ArithmeticFunction.vonMangoldt 0 = 0 := by simp
    simp only [hzero, primeWeight, Nat.not_prime_zero,
      ite_false, sub_self, zero_add, Finset.sum_sub_distrib, Chebyshev.psi, Chebyshev.theta,
      Nat.floor_natCast, Finset.sum_filter]
  rw [← hsum]
  unfold mangoldtSum primeSum
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, phase_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (primeWeight_le m))]

private theorem nat_log_bound {m : ℕ} (hm : 1 ≤ m) : (Nat.log 2 m : ℝ) ≤ 2 * Real.log m := by
  have hp : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) :=
    by exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have h := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at h
  have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith only [h, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (Nat.log 2 m))]

private theorem prefix_residue_eq {m q b : ℕ} (hb : b < q) :
    (∑ k ∈ (range (m + 1)).filter (fun k => k % q = b % q), ArithmeticFunction.vonMangoldt k) =
      OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt m q b := by
  rw [Nat.mod_eq_of_lt hb, OAI.LargePrimeGaps.residuePrefix, OAI.LargePrimeGaps.residueSlice,
    Nat.range_succ_eq_Icc_zero, sum_filter, sum_filter, ← add_sum_Ioc_eq_sum_Icc]
  · simp
  · exact Nat.zero_le _

private theorem classMass_nonunit_bound (m q b : ℕ) (hq : 0 < q) (hb : ¬ b.Coprime q) :
    classMass (m + 1) q b ≤ (Nat.log 2 m : ℝ) * Real.log q := by
  have hs : (Finset.Ioc 0 m).filter (fun k => k % q = b) ⊆
      (Finset.Ioc 0 m).filter (fun k => ¬ k.Coprime q) := by
    intro k hk
    obtain ⟨hkN, hkb⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hkN, fun h => hb ?_⟩
    rw [← hkb, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact h.gcd_eq_one
  have he : classMass (m + 1) q b = ∑ k ∈ (Finset.Ioc 0 m).filter (fun k => k % q = b), primeWeight k := by
    rw [classMass, Nat.range_succ_eq_Icc_zero, sum_filter, sum_filter, ← add_sum_Ioc_eq_sum_Icc]
    · simp [primeWeight]
    · exact Nat.zero_le _
  rw [he]
  calc
    _ ≤ ∑ k ∈ (Finset.Ioc 0 m).filter (fun k => k % q = b), ArithmeticFunction.vonMangoldt k :=
      sum_le_sum fun k _ => primeWeight_le k
    _ ≤ ∑ k ∈ (Finset.Ioc 0 m).filter (fun k => ¬ k.Coprime q), ArithmeticFunction.vonMangoldt k :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ _ := OAI.LargePrimeGaps.vonMangoldt_noncoprime_sum_le m hq

noncomputable def progressionScale (X q : ℕ) : ℝ := Real.sqrt X * (1 + Real.log (2 * (q : ℝ) * X)) ^ 2

theorem mangoldt_arc_approximation (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ X q a : ℕ, 2 ≤ X → 0 < q → ∀ β : ℝ,
      ‖mangoldtSum X ((a : ℝ) / q + β) - unitMean q a * kernel X β‖ ≤
        C * q * progressionScale X q * (1 + 2 * Real.pi * X * |β|) := by
  obtain ⟨D, hD, hProgression⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  obtain ⟨A₀, hA₀⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let A := max 0 A₀
  have hA : 0 ≤ A := le_max_left ..
  have hPsi (x : ℝ) : Chebyshev.psi x - Chebyshev.theta x ≤ A * Real.sqrt x :=
    (hA₀ x).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg x))
  refine ⟨D + 2 * A + 3, by linarith, ?_⟩
  intro X q a hX hq β
  let L := 1 + Real.log (2 * (q : ℝ) * X)
  let P := progressionScale X q
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL : 1 ≤ L := by unfold L; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (q : ℝ) * X by nlinarith)]
  have hroot : 1 ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ X by linarith)
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hSP : Real.sqrt X ≤ P := by
    change Real.sqrt X ≤ Real.sqrt X * L ^ 2
    simpa using mul_le_mul_of_nonneg_left hL2 (Real.sqrt_nonneg (X : ℝ))
  have hP : 1 ≤ P := hroot.trans hSP
  have hLogX : 0 ≤ Real.log X ∧ Real.log X ≤ L := by
    refine ⟨Real.log_nonneg (by linarith), ?_⟩
    have h := Real.log_le_log (by linarith : (0 : ℝ) < X) (show (X : ℝ) ≤ 2 * (q : ℝ) * X by nlinarith)
    linarith [h]
  have hLogq : 0 ≤ Real.log q ∧ Real.log q ≤ L := by
    refine ⟨Real.log_nonneg hq', ?_⟩
    have h := Real.log_le_log (by linarith : (0 : ℝ) < q) (show (q : ℝ) ≤ 2 * (q : ℝ) * X by nlinarith)
    linarith [h]
  have hclass (m b : ℕ) (hm : m ≤ X + 1) (hb : b < q) :
      |classError m q b| ≤ (D + A + 3) * P := by
    have hscale : (3 : ℝ) ≤ (D + A + 3) * P := by
      nlinarith only [hD, hA, hP, mul_nonneg (show 0 ≤ D + A + 3 by linarith) (sub_nonneg.mpr hP)]
    cases m with
    | zero => simp [classError, classMass]; linarith
    | succ m =>
      have hmX : m ≤ X := by omega
      by_cases hsmall : m < 2
      · have hMass : classMass (m + 1) q b = 0 := by
          unfold classMass
          apply Finset.sum_eq_zero
          intro k hk
          have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          have hn : ¬k.Prime := fun hp => by have := hp.two_le; omega
          simp [primeWeight, hn]
        have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
        have hm' : ((m + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show m + 1 ≤ 2 by omega)
        have hdiv : ((m + 1 : ℕ) : ℝ) / q.totient ≤ 2 := by
          apply (div_le_iff₀ (by linarith : 0 < (q.totient : ℝ))).mpr
          linarith
        by_cases hc : b.Coprime q
        · rw [classError, hMass, if_pos hc, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
          linarith only [hdiv, hscale]
        · simp only [classError, hMass, if_neg hc, sub_zero, abs_zero]
          linarith only [hscale]
      · have hm2 : 2 ≤ m := by omega
        have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        have hmX' : (m : ℝ) ≤ X := by exact_mod_cast hmX
        have hSqrt := Real.sqrt_le_sqrt hmX'
        by_cases hcop : b.Coprime q
        · have he := hProgression q b m hq hcop hm2
          rw [prefix_residue_eq hb] at he
          have hLogs : Real.log (2 * (q : ℝ) * m) ^ 2 ≤ L ^ 2 := by
            refine pow_le_pow_left₀ (Real.log_nonneg (by nlinarith)) ?_ _
            have hl := Real.log_le_log (by positivity : 0 < 2 * (q : ℝ) * m)
              (mul_le_mul_of_nonneg_left hmX' (by positivity : 0 ≤ 2 * (q : ℝ)))
            linarith
          have he' : |OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt m q b -
              (m : ℝ) / q.totient| ≤ D * P := by
            refine he.trans ?_
            change D * Real.sqrt m * Real.log (2 * (q : ℝ) * m) ^ 2 ≤ D * (Real.sqrt X * L ^ 2)
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hSqrt hLogs (sq_nonneg _) (Real.sqrt_nonneg _)) hD.le
          have hp : |classMass (m + 1) q b -
                OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt m q b| ≤ A * P :=
            (prime_power_correction m q b).trans ((hPsi _).trans
              (mul_le_mul_of_nonneg_left (hSqrt.trans hSP) hA))
          have hLast : |(m : ℝ) / q.totient - ((m + 1 : ℕ) : ℝ) / q.totient| ≤ 1 := by
            have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
            rw [show (m : ℝ) / q.totient - ((m + 1 : ℕ) : ℝ) / q.totient = -(1 / (q.totient : ℝ)) by
              push_cast; ring, abs_neg, abs_of_nonneg (by positivity)]
            exact (div_le_one (by linarith)).mpr hφ
          rw [classError, if_pos hcop]
          refine (abs_sub_le _ (OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt m q b) _).trans ?_
          have hmid := abs_sub_le (OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt m q b)
            ((m : ℝ) / q.totient) (((m + 1 : ℕ) : ℝ) / q.totient)
          linarith only [hp, he', hLast, hmid, hP]
        · have hMass₀ : 0 ≤ classMass (m + 1) q b := by
            unfold classMass
            exact Finset.sum_nonneg fun k _ => primeWeight_nonnegative k
          rw [classError, if_neg hcop, sub_zero, abs_of_nonneg hMass₀]
          refine (classMass_nonunit_bound m q b hq hcop).trans ?_
          have hnL := (nat_log_bound (by omega : 1 ≤ m)).trans
            (by linarith [Real.log_le_log (by linarith : (0 : ℝ) < m) hmX'] : _ ≤ 2 * Real.log X)
          have hh : (Nat.log 2 m : ℝ) * Real.log q ≤ 2 * L ^ 2 := by
            calc
              _ ≤ (2 * L) * L := by
                gcongr
                · linarith [hLogX.2]
                · exact hLogq.2
              _ = _ := by ring
          have hLP : L ^ 2 ≤ P := by
            change L ^ 2 ≤ Real.sqrt X * L ^ 2
            simpa using mul_le_mul_of_nonneg_right hroot (sq_nonneg L)
          nlinarith only [hh, hLP, mul_nonneg (show 0 ≤ D + A + 1 by linarith) (show 0 ≤ P by linarith)]
  have hprefix : prefixError X ((a : ℝ) / q) (unitMean q a) ≤ q * ((D + A + 3) * P) := by
    unfold prefixError
    apply Finset.sup'_le
    intro m hm
    refine (center_prefix_bound hq a m).trans ?_
    have hm' : m ≤ X + 1 := by have := Finset.mem_range.mp hm; omega
    calc
      _ ≤ ∑ b ∈ range q, (D + A + 3) * P := Finset.sum_le_sum fun b hb => hclass m b hm' (Finset.mem_range.mp hb)
      _ = _ := by simp
  let E := 1 + 2 * Real.pi * X * |β|
  have hE : 1 ≤ E := le_add_of_nonneg_right (by positivity)
  have hQPE : P ≤ q * P * E := by
    calc
      P ≤ q * P := by simpa using mul_le_mul_of_nonneg_right hq' (show 0 ≤ P by linarith)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hE (show 0 ≤ (q : ℝ) * P by positivity)
  have hAerror : ‖mangoldtSum X ((a : ℝ) / q + β) - primeSum X ((a : ℝ) / q + β)‖ ≤ A * P :=
    (primePower_norm_le _ _).trans ((hPsi _).trans (mul_le_mul_of_nonneg_left hSP hA))
  have hAbel := shifted_sum_error X ((a : ℝ) / q) β (unitMean q a)
  change _ ≤ _ * E at hAbel
  have he := (norm_sub_le_norm_sub_add_norm_sub (mangoldtSum X ((a : ℝ) / q + β))
    (primeSum X ((a : ℝ) / q + β)) (unitMean q a * kernel X β)).trans
    (add_le_add hAerror (hAbel.trans (mul_le_mul_of_nonneg_right hprefix (by linarith))))
  refine he.trans ?_
  change A * P + (q : ℝ) * ((D + A + 3) * P) * E ≤ (D + 2 * A + 3) * q * P * E
  nlinarith only [mul_le_mul_of_nonneg_left hQPE hA]

end GoldbachTwoShift

open Finset MeasureTheory Set
open scoped Interval BigOperators

namespace GoldbachTwoShift

open GoldbachMajorArc

noncomputable def actualOnArc (X m : ℕ) (t : ℝ) : ℂ :=
  mangoldtSum X t ^ 2 * phase (-(m : ℝ) * t)

theorem actualOnArc_continuous (X m : ℕ) : Continuous (actualOnArc X m) := by
  unfold actualOnArc phase
  have h := mangoldtSum_continuous X
  fun_prop

private theorem norm_square_sub_le (a b c : ℂ) (hc : ‖c‖ = 1) :
    ‖a ^ 2 * c - b ^ 2 * c‖ ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  rw [← sub_mul, norm_mul, hc, mul_one, show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)

private theorem modelOnCell_continuous (X m q a : ℕ) : Continuous (modelOnCell X m q a) := by
  unfold modelOnCell kernel phase
  fun_prop

theorem norm_actual_sub_model {Q : ℕ} (hQ : 1 ≤ Q) {h E B : ℝ}
    (hh : 0 ≤ h) (hsep : 2 * h * (Q : ℝ) ^ 2 < 1) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (X m : ℕ)
    (hError : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ centers q, ∀ β : ℝ, |β| ≤ h →
      ‖mangoldtSum X (rationalCenter q a + β) - unitMean q a * kernel X β‖ ≤ E)
    (hBound : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ centers q, ∀ β : ℝ, |β| ≤ h →
      ‖mangoldtSum X (rationalCenter q a + β)‖ + ‖unitMean q a * kernel X β‖ ≤ B) :
    ‖(∫ t in (0 : ℝ)..1, (majorRegion Q h).indicator (actualOnArc X m) t) -
        ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ centers q,
          ∫ β in clippedLeft h q a..clippedRight h q a, modelOnCell X m q a β‖ ≤
      4 * h * (Q : ℝ) ^ 2 * E * B := by
  rw [major_integral_split hh hsep (actualOnArc X m) (actualOnArc_continuous X m), ← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  have hPiece (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) (a : ℕ) (ha : a ∈ centers q) :
      ‖(∫ β in clippedLeft h q a..clippedRight h q a, actualOnArc X m (rationalCenter q a + β)) -
        ∫ β in clippedLeft h q a..clippedRight h q a, modelOnCell X m q a β‖ ≤ 2 * h * E * B := by
    let lo := clippedLeft h q a
    let hi := clippedRight h q a
    let f (β : ℝ) := actualOnArc X m (rationalCenter q a + β)
    let g := modelOnCell X m q a
    have hq₀ : 0 < q := (Finset.mem_Icc.mp hq).1
    have ha' : a ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    have ⟨hle₀, hord, hhi₀⟩ := clipped_order hh hq₀ ha'
    have hf : Continuous f := (actualOnArc_continuous X m).comp (continuous_const.add continuous_id)
    have hg : Continuous g := modelOnCell_continuous X m q a
    change ‖(∫ β in lo..hi, f β) - ∫ β in lo..hi, g β‖ ≤ _
    rw [← intervalIntegral.integral_sub (hf.intervalIntegrable lo hi) (hg.intervalIntegrable lo hi)]
    refine (intervalIntegral.norm_integral_le_integral_norm hord).trans ?_
    calc
      _ ≤ ∫ _β in lo..hi, E * B := by
        apply intervalIntegral.integral_mono_on (μ := volume) hord
          (((hf.sub hg).norm).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        intro β hβ
        have habs : |β| ≤ h := abs_le.mpr ⟨hle₀.trans hβ.1, hβ.2.trans hhi₀⟩
        have hLocal := norm_square_sub_le (mangoldtSum X (rationalCenter q a + β))
          (unitMean q a * kernel X β) (phase (-(m : ℝ) * (rationalCenter q a + β)))
          (Complex.norm_exp_ofReal_mul_I _)
        exact hLocal.trans (mul_le_mul (hError q hq a ha β habs) (hBound q hq a ha β habs)
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) hE)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hlen : hi - lo ≤ 2 * h := by
          change clippedRight h q a - clippedLeft h q a ≤ _
          linarith
        calc
          _ ≤ (2 * h) * (E * B) := mul_le_mul_of_nonneg_right hlen (mul_nonneg hE hB)
          _ = _ := by ring
  have hEach (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
      ‖∑ a ∈ centers q,
        ((∫ β in clippedLeft h q a..clippedRight h q a, actualOnArc X m (rationalCenter q a + β)) -
          ∫ β in clippedLeft h q a..clippedRight h q a, modelOnCell X m q a β)‖ ≤
        ((Q : ℝ) + 1) * (2 * h * E * B) := by
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ _a ∈ centers q, 2 * h * E * B :=
        Finset.sum_le_sum (fun a ha => hPiece q hq a ha)
      _ = ((centers q).card : ℝ) * (2 * h * E * B) := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hc : (centers q).card ≤ Q + 1 := by
          unfold centers
          exact (Finset.card_filter_le _ _).trans (by simp [(Finset.mem_Icc.mp hq).2])
        exact_mod_cast hc
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, ((Q : ℝ) + 1) * (2 * h * E * B) := Finset.sum_le_sum hEach
    _ = (Q : ℝ) * (((Q : ℝ) + 1) * (2 * h * E * B)) := by
      simp [Nat.card_Icc, nsmul_eq_mul]
    _ ≤ _ := by
      have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
      have hlen : ((Q : ℝ) + 1) ≤ 2 * Q := by linarith
      calc
        _ ≤ (Q : ℝ) * ((2 * Q) * (2 * h * E * B)) := by gcongr
        _ = _ := by ring

end GoldbachTwoShift

open Filter
open scoped Topology

namespace GoldbachTwoShift

noncomputable def wheelCutoff (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊
noncomputable def wheelWidth (N : ℕ) : ℝ := Real.log (N : ℝ) ^ 4 / N

theorem wheelCutoff_le (N : ℕ) (hN : 1 ≤ N) : wheelCutoff N ≤ N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ht : ((wheelCutoff N : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
    Nat.floor_le (by positivity)
  have hbound : (N : ℝ) ^ (1 / 10 : ℝ) ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN'
      (by norm_num : (1 / 10 : ℝ) ≤ 1)
  exact_mod_cast ht.trans hbound

theorem wheel_le_cutoff {N W : ℕ} (hW : 1 ≤ W) (hWN : W ^ 12 ≤ N) : W ≤ wheelCutoff N := by
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hWN' : (W : ℝ) ^ (12 : ℕ) ≤ N := by exact_mod_cast hWN
  unfold wheelCutoff
  apply Nat.le_floor
  calc
    (W : ℝ) ≤ (W : ℝ) ^ (12 * (1 / 10 : ℝ)) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hW'
        (by norm_num : (1 : ℝ) ≤ 12 * (1 / 10))
    _ = ((W : ℝ) ^ (12 : ℕ)) ^ (1 / 10 : ℝ) := by
      rw [Real.rpow_mul (by positivity)]
      simpa only [Nat.cast_ofNat] using
        congrArg (fun z : ℝ => z ^ (1 / 10 : ℝ)) (Real.rpow_natCast (W : ℝ) 12)
    _ ≤ (N : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hWN' (by norm_num)

theorem wheelCutoff_pow (N k : ℕ) : ((wheelCutoff N : ℕ) : ℝ) ^ k ≤ (N : ℝ) ^ ((k : ℝ) / 10) := by
  have h := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) N) (1 / 10 : ℝ))
  calc
    _ ≤ ((N : ℝ) ^ (1 / 10 : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) h k
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ N)]
      congr 1
      ring

theorem eventual_log_envelope (k : ℕ) {C r : ℝ} (hC : 0 < C) (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, C * (1 + Real.log (N : ℝ)) ^ k ≤ (N : ℝ) ^ r := by
  have hAsym := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hr).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hLim : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ k / (N : ℝ) ^ r) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using hAsym
  let B : ℝ := C * 2 ^ k
  have hB : 0 < B := by dsimp [B]; positivity
  have hTarget : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ k / (N : ℝ) ^ r < 1 / B :=
    hLim.eventually (eventually_lt_nhds (div_pos zero_lt_one hB))
  filter_upwards [hTarget, (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℕ)] with N hN hlog hNpos
  change (1 : ℝ) ≤ Real.log (N : ℝ) at hlog
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have hN' := (div_le_iff₀ (Real.rpow_pos_of_pos hNr r)).mp hN.le
  have hcap : B * Real.log (N : ℝ) ^ k ≤ (N : ℝ) ^ r := by
    have hp := mul_le_mul_of_nonneg_left hN' hB.le
    have he : B * (1 / B) = 1 := by field_simp
    rwa [← mul_assoc, he, one_mul] at hp
  calc
    _ ≤ C * (2 * Real.log (N : ℝ)) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) k) hC.le
    _ = _ := by rw [mul_pow, ← mul_assoc]
    _ ≤ _ := hcap

theorem wheel_width_eventually : ∀ᶠ N : ℕ in atTop,
    2 ≤ N ∧ 1 / (N : ℝ) ≤ wheelWidth N ∧
      2 * wheelWidth N * (wheelCutoff N : ℝ) ^ 2 ≤ 1 / 6 := by
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [eventual_log_envelope 4 (C := 12) (r := 4 / 5) (by norm_num) (by norm_num),
    hLog, eventually_ge_atTop (2 : ℕ)] with N hmain hlog hN
  change (1 : ℝ) ≤ Real.log (N : ℝ) at hlog
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog4 : Real.log (N : ℝ) ^ 4 ≤ (1 + Real.log (N : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  refine ⟨hN, ?_, ?_⟩
  · unfold wheelWidth
    exact div_le_div_of_nonneg_right (one_le_pow₀ hlog) hNr.le
  · have hMul : 12 * Real.log (N : ℝ) ^ 4 * (wheelCutoff N : ℝ) ^ 2 ≤ N := by
      calc
        _ ≤ (N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (2 / 10 : ℝ) :=
          mul_le_mul ((mul_le_mul_of_nonneg_left hlog4 (by norm_num)).trans hmain)
            (by simpa only [Nat.cast_ofNat] using wheelCutoff_pow N 2) (sq_nonneg _) (by positivity)
        _ = _ := by rw [← Real.rpow_add hNr]; norm_num
    unfold wheelWidth
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hNr]
    nlinarith only [hMul]

end GoldbachTwoShift

open Finset Filter MeasureTheory
open scoped Interval Topology BigOperators

namespace GoldbachTwoShift

open GoldbachMajorArc

private theorem uniform_actual_model_error (hGRH : DirichletGRH) :
    ∀ᶠ N : ℕ in atTop, ∀ W m : ℕ, 2 ≤ W → W ^ 12 ≤ N →
      ‖(∫ t in (0 : ℝ)..1, (majorRegion (wheelCutoff N) (wheelWidth N)).indicator
          (actualOnArc (N + W) m) t) -
        ∑ q ∈ Finset.Icc 1 (wheelCutoff N), ∑ a ∈ centers q,
          ∫ β in clippedLeft (wheelWidth N) q a..clippedRight (wheelWidth N) q a,
            modelOnCell (N + W) m q a β‖ ≤ (N : ℝ) / 288 := by
  obtain ⟨C, hC, hArc⟩ := mangoldt_arc_approximation hGRH
  have hLargeC : 0 < 32640 * 288 * C := by positivity
  filter_upwards [wheel_width_eventually, eventual_log_envelope 10 hLargeC (by norm_num : (0 : ℝ) < 1 / 5)]
    with N hScale hBudget W m hW hWN
  obtain ⟨hN, hWidthLo, hSepScale⟩ := hScale
  let Q := wheelCutoff N
  let h := wheelWidth N
  let X := N + W
  let L := 1 + Real.log (N : ℝ)
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hWQ : W ≤ Q := wheel_le_cutoff (by omega) hWN
  have hQN : Q ≤ N := wheelCutoff_le N (by omega)
  have hQ : 1 ≤ Q := by omega
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hX : 2 ≤ X := by dsimp [X]; omega
  have hXU : (X : ℝ) ≤ 2 * N := by dsimp [X]; exact_mod_cast (show N + W ≤ 2 * N by omega)
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hXpos : (0 : ℝ) < X := by linarith
  have hh : 0 ≤ h := (show 0 ≤ 1 / (N : ℝ) by positivity).trans hWidthLo
  have hsep : 2 * h * (Q : ℝ) ^ 2 < 1 := hSepScale.trans_lt (by norm_num)
  have hℓ : 1 ≤ L := by unfold L; linarith [Real.log_nonneg hN₁]
  have hLog4 : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have hsqrt : Real.sqrt (X : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have hxx : (Real.sqrt (X : ℝ)) ^ 2 ≤ (2 * Real.sqrt (N : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hXpos.le, mul_pow, Real.sq_sqrt hNpos.le]
      linarith
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 hxx
  let E := 544 * C * (Q : ℝ) * Real.sqrt (N : ℝ) * L ^ 6
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hLog4pow : Real.log (N : ℝ) ^ 4 ≤ L ^ 4 :=
    pow_le_pow_left₀ (Real.log_nonneg hN₁) (by unfold L; linarith) _
  have hConstPi : (2 * Real.pi : ℝ) ≤ 8 := by linarith [Real.pi_lt_four]
  have hAmplification : 1 + 2 * Real.pi * (X : ℝ) * h ≤ 17 * L ^ 4 := by
    have hL4 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ hℓ
    have hWidth : (X : ℝ) * h ≤ 2 * Real.log (N : ℝ) ^ 4 := by
      unfold h wheelWidth
      rw [← mul_div_assoc, div_le_iff₀ hNpos]
      nlinarith only [mul_le_mul_of_nonneg_right hXU (show 0 ≤ Real.log (N : ℝ) ^ 4 by positivity)]
    have hp : 2 * Real.pi * ((X : ℝ) * h) ≤ 8 * (2 * Real.log (N : ℝ) ^ 4) :=
      mul_le_mul hConstPi hWidth (mul_nonneg hXpos.le hh) (by norm_num)
    linarith only [hLog4pow, hL4, hp]
  have hError (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) (a : ℕ) (_ha : a ∈ centers q)
      (β : ℝ) (hβ : |β| ≤ h) :
      ‖mangoldtSum X (rationalCenter q a + β) - unitMean q a * kernel X β‖ ≤ E := by
    obtain ⟨hq₀, hqQ⟩ := Finset.mem_Icc.mp hq
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq₀
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq₀
    have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have hqN : (q : ℝ) ≤ N := by exact_mod_cast hqQ.trans hQN
    have hLq : 1 + Real.log (2 * (q : ℝ) * X) ≤ 4 * L := by
      have ha : 2 * (q : ℝ) * (X : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by
        calc
          _ ≤ 2 * (N : ℝ) * (2 * N) := by gcongr
          _ = _ := by ring
      have hl := Real.log_le_log (by positivity : 0 < 2 * (q : ℝ) * X) ha
      rw [Real.log_mul (by norm_num) (by positivity : (N : ℝ) ^ 2 ≠ 0), Real.log_pow] at hl
      norm_num only [Nat.cast_ofNat] at hl
      unfold L
      linarith only [hl, hLog4, Real.log_nonneg hN₁]
    have hLq₀ : 0 ≤ 1 + Real.log (2 * (q : ℝ) * X) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (q : ℝ) * X by nlinarith)]
    have hScaleQ : progressionScale X q ≤ (2 * Real.sqrt (N : ℝ)) * (4 * L) ^ 2 := by
      unfold progressionScale
      exact mul_le_mul hsqrt (pow_le_pow_left₀ hLq₀ hLq 2) (sq_nonneg _) (by positivity)
    have hScaleQ₀ : 0 ≤ progressionScale X q := by unfold progressionScale; positivity
    have hm : 1 + 2 * Real.pi * (X : ℝ) * |β| ≤ 17 * L ^ 4 := by
      refine le_trans ?_ hAmplification
      gcongr
    have hArc' := hArc X q a hX hq₀ β
    refine hArc'.trans ?_
    calc
      _ ≤ C * (Q : ℝ) * ((2 * Real.sqrt (N : ℝ)) * (4 * L) ^ 2) * (17 * L ^ 4) := by
        gcongr
      _ = _ := by unfold E; ring
  have hBound (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) (a : ℕ) (_ha : a ∈ centers q)
      (β : ℝ) (_hβ : |β| ≤ h) :
      ‖mangoldtSum X (rationalCenter q a + β)‖ + ‖unitMean q a * kernel X β‖ ≤ 15 * (N : ℝ) := by
    have hq₀ : 0 < q := (Finset.mem_Icc.mp hq).1
    have h₁ := mangoldtSum_linear_bound X (rationalCenter q a + β)
    have h₂ : ‖unitMean q a * kernel X β‖ ≤ (X : ℝ) + 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (unitMean_norm_le hq₀ a)).trans (kernel_bound X β)
    nlinarith only [h₁, h₂, hN₁, hXU, mul_le_mul_of_nonneg_right hLog4 hXpos.le]
  have hCompare := norm_actual_sub_model hQ hh hsep hE (show 0 ≤ 15 * (N : ℝ) by positivity)
    X m hError hBound
  refine hCompare.trans ?_
  have hQ3 : (Q : ℝ) ^ 3 ≤ (N : ℝ) ^ (3 / 10 : ℝ) := by simpa using wheelCutoff_pow N 3
  have hPower : (Q : ℝ) ^ 3 * Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (4 / 5 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    refine (mul_le_mul_of_nonneg_right hQ3 (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hNpos]
    norm_num
  have hBudget' : (32640 * 288 * C) * L ^ 10 ≤ (N : ℝ) ^ (1 / 5 : ℝ) := hBudget
  have hRpow : (N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_add hNpos]
    norm_num
  have hBudget'' := mul_le_mul_of_nonneg_right hBudget' (by positivity : 0 ≤ (N : ℝ) ^ (4 / 5 : ℝ))
  rw [hRpow] at hBudget''
  calc
    _ = 32640 * C * ((Q : ℝ) ^ 3 * Real.sqrt N) * (Real.log (N : ℝ) ^ 4 * L ^ 6) := by
      dsimp only [h, E, wheelWidth]
      field_simp <;> ring
    _ ≤ 32640 * C * ((N : ℝ) ^ (4 / 5 : ℝ)) * (L ^ 4 * L ^ 6) := by
      gcongr
    _ ≤ _ := by
      rw [← pow_add]
      norm_num only [Nat.reduceAdd]
      nlinarith only [hBudget'']

theorem frozen_two_shift_floor (hGRH : DirichletGRH) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ N W : ℕ,
      N₀ ≤ N → Even N → 2 ≤ W → Even W → Squarefree W → W ^ 12 ≤ N →
      c * (N : ℝ) * gcdFactor (W.gcd N) ≤
        (∫ t in (0 : ℝ)..1, (majorRegion (wheelCutoff N) (wheelWidth N)).indicator
          (fun t => mangoldtSum (N + W) t ^ 2 *
            (phase (-(N : ℝ) * t) + phase (-((N + W : ℕ) : ℝ) * t))) t).re := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((uniform_actual_model_error hGRH).and wheel_width_eventually)
  refine ⟨1 / 144, N₀, by norm_num, ?_⟩
  intro N W hN hn hW hw _hsq hWN
  obtain ⟨hCompare, hScale⟩ := hN₀ N hN
  obtain ⟨hN₂, hWidthLo, hSepScale⟩ := hScale
  let X := N + W
  let Q := wheelCutoff N
  let h := wheelWidth N
  let d := W.gcd N
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hX : 0 < X := by dsimp [X]; omega
  have hX' : 0 < (X : ℝ) := by exact_mod_cast hX
  have hXn : N ≤ X := Nat.le_add_right N W
  have hd : 0 < d := Nat.gcd_pos_of_pos_right W (by omega)
  have hdN : d ∣ N := Nat.gcd_dvd_right W N
  have hdW : d ∣ W := Nat.gcd_dvd_left W N
  have hdX : d ∣ X := dvd_add hdN hdW
  have hWQ : W ≤ Q := wheel_le_cutoff (by omega) hWN
  have hQ : 1 ≤ Q := by omega
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hdQ : d ≤ Q := (Nat.le_of_dvd (by omega : 0 < W) hdW).trans hWQ
  have hh : 0 ≤ h := (show 0 ≤ 1 / (N : ℝ) by positivity).trans hWidthLo
  have hsep : 2 * h * (Q : ℝ) ^ 2 < 1 := hSepScale.trans_lt (by norm_num)
  have hMin : 1 / (6 * (X : ℝ)) ≤ h :=
    (one_div_le_one_div_of_le hN' (by exact_mod_cast (show N ≤ 6 * X by omega))).trans hWidthLo
  have hWsmall : (W : ℝ) * h ≤ 1 / 6 := by
    have hWQ' : (W : ℝ) ≤ Q := by exact_mod_cast hWQ
    have hq2 : (Q : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hQ') (show 0 ≤ (Q : ℝ) by positivity)]
    have hmul : (W : ℝ) * h ≤ (Q : ℝ) ^ 2 * h :=
      mul_le_mul_of_nonneg_right (hWQ'.trans hq2) hh
    linarith only [hmul, hSepScale, mul_nonneg (sq_nonneg (Q : ℝ)) hh]
  have hGcd := gcdFactor_one_le d
  have hOne (m : ℕ) (hm : m ≤ X) (hEven : Even m) (hdm : d ∣ m)
      (hShift : ((X : ℝ) - m) * h ≤ 1 / 6) :
      ((N : ℝ) * gcdFactor d) / 288 ≤
        (∫ t in (0 : ℝ)..1, (majorRegion Q h).indicator (actualOnArc X m) t).re := by
    let a := ∫ t in (0 : ℝ)..1, (majorRegion Q h).indicator (actualOnArc X m) t
    let b := ∑ q ∈ Finset.Icc 1 Q, ∑ j ∈ centers q,
      ∫ β in clippedLeft h q j..clippedRight h q j, modelOnCell X m q j β
    have hA : (X : ℝ) * gcdFactor d / 144 ≤ b.re := model_sum_lower hX hm hEven hd hdm hdQ h hh hsep hMin hShift
    have hE : ‖a - b‖ ≤ (N : ℝ) / 288 := hCompare W m hW hWN
    have hDiff : (b - a).re ≤ (N : ℝ) / 288 :=
      (Complex.re_le_norm (b - a)).trans (by rwa [norm_sub_rev])
    rw [Complex.sub_re] at hDiff
    have hGpos : 0 ≤ gcdFactor d := by linarith
    have hNX : (N : ℝ) ≤ X := by exact_mod_cast hXn
    change _ ≤ a.re
    nlinarith only [hA, hDiff, mul_le_mul_of_nonneg_right hNX hGpos,
      mul_le_mul_of_nonneg_left hGcd hN'.le]
  have hLeft := hOne N hXn hn hdN (by simpa [X] using hWsmall)
  have hRight := hOne X le_rfl (hn.add hw) hdX (by simp)
  have hadd (t : ℝ) : mangoldtSum X t ^ 2 *
      (phase (-(N : ℝ) * t) + phase (-(X : ℝ) * t)) = actualOnArc X N t + actualOnArc X X t := by
    rw [mul_add, actualOnArc, actualOnArc]
  change (1 / 144 : ℝ) * (N : ℝ) * gcdFactor d ≤
    (∫ t in (0 : ℝ)..1, (majorRegion Q h).indicator (fun t => mangoldtSum X t ^ 2 *
      (phase (-(N : ℝ) * t) + phase (-(X : ℝ) * t))) t).re
  have hSum : (majorRegion Q h).indicator (fun t => mangoldtSum X t ^ 2 *
      (phase (-(N : ℝ) * t) + phase (-(X : ℝ) * t))) =
      fun t => (majorRegion Q h).indicator (actualOnArc X N) t +
        (majorRegion Q h).indicator (actualOnArc X X) t := by
    funext t
    by_cases ht : t ∈ majorRegion Q h
    · simpa only [Set.indicator_of_mem ht] using hadd t
    · simp [ht]
  rw [hSum]
  have hs := majorRegion_measurable Q h
  have hI (m : ℕ) : IntervalIntegrable ((majorRegion Q h).indicator (actualOnArc X m)) volume 0 1 :=
    ⟨((actualOnArc_continuous X m).intervalIntegrable 0 1).1.indicator hs,
      ((actualOnArc_continuous X m).intervalIntegrable 0 1).2.indicator hs⟩
  rw [intervalIntegral.integral_add (hI N) (hI X), Complex.add_re]
  linarith only [hLeft, hRight]

end GoldbachTwoShift

open Finset MeasureTheory

theorem Conjectures.Cuts.Task7d8c4c70f1744c13a4165978 :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (0 : ℝ) < x4.re → x4.re < (1 : ℝ) → DirichletCharacter.LFunction x3 x4 = (0 : ℂ) → x4.re = (1 / 2 : ℝ)) →   have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I);   have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x3 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x5) : ℂ) * x2 ((↑x5 : ℝ) * x4);   have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ ⌊(↑x4 : ℝ) ^ (1 / 10 : ℝ)⌋₊ ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 : ℝ) / (↑x6 : ℝ)| ≤ Real.log (↑x4 : ℝ) ^ (4 : ℕ) / (↑x4 : ℝ)};   ∃ (x5 : ℝ) (x6 : ℕ), (0 : ℝ) < x5 ∧ ∀ (x7 x8 : ℕ), x6 ≤ x7 → Even x7 → (2 : ℕ) ≤ x8 → Even x8 → Squarefree x8 → x8 ^ (12 : ℕ) ≤ x7 → x5 * (↑x7 : ℝ) * ∏ x15 ∈ (x8.gcd x7).primeFactors, (↑x15 : ℝ) / ((↑x15 : ℝ) - (1 : ℝ)) ≤ (∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (x4 x7).indicator (fun (x16 : ℝ) => x3 (x7 + x8) x16 ^ (2 : ℕ) * (x2 (-(↑x7 : ℝ) * x16) + x2 (-(↑(x7 + x8) : ℝ) * x16))) x15).re :=
  GoldbachTwoShift.frozen_two_shift_floor
