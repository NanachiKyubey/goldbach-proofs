import Goldbach.DoubleSieve7SpectralEstimateShell

namespace Goldbach.DS7

open Finset Function MeasureTheory DS5Plan DoubleSieve5TypeI2Shell
open scoped Classical

noncomputable section

/-- The retained top-shell input after choosing the shell parameter and
paying the spectral and elementary losses on that part. -/
def QuarterTopEstimate : Prop :=
  ∀ (a σ ρ level K : ℝ) (family : ℕ → Set TwoSmoothBox),
    0 < a → 0 < σ → 0 < ρ → ρ < min (a / 2) (1 / 30) → 0 < level → 1 ≤ K →
    HasMaskedTwists family → ∃ r C : ℝ,
      0 < r ∧ r < 1 / 400 ∧ 12 * r ≤ a ∧ r ≤ ρ ∧ 0 < C ∧ sr2Eventually fun X =>
        ∀ (A : Finset ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (arc : ℝ → ArcData)
          (U : wideCentres X → Set ℝ),
          A ⊆ Icc X (Y X) → x X ^ a ≤ m A → b ∈ family X → FixedBox X b K →
          RetainedSides X b r → b.short ≤ x X ^ (1 / 4 - σ) →
          E.Matches b → x X / 8 ≤ E.productLo → E.productHi ≤ 2 * x X →
          (∀ i, MeasurableSet (U i)) → Pairwise (Disjoint on U) →
          (⋃ i, U i) = DS5Plan.spectrum X A level (x X ^ ρ) arc →
          (∀ i, U i ⊆ wideCell X (x X ^ ρ) i.val) →
          (∑ i : wideCentres X, ∫ α in U i,
            ‖taperedTop X b E (x X ^ (-10 * r)) r i.val.1 i.val.2.1 (α - centre i.val)‖ ^ 2) ≤
            C * x X ^ (1 - r)

private theorem divisor_card_le_int (V : ℕ) : (V.divisors.card : ℝ) ≤ V := by
  have h : V.divisors ⊆ Icc 1 V := fun d hd =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1⟩
  exact_mod_cast (show V.divisors.card ≤ V by simpa [Nat.card_Icc] using card_le_card h)

private theorem retainedNumeratorMass_nonneg (X : ℕ) (S : Finset ℕ) (b : TwoSmoothBox)
    (E : BoxEndpoints) (δ r η β : ℝ) (q : ℕ) :
    0 ≤ retainedNumeratorMass X S b E δ r η β q :=
  sum_nonneg fun _ _ => mul_nonneg (spectrumMajorant_nonneg _ _ _) (sq_nonneg _)

private theorem retainedNumeratorMass_continuous (X : ℕ) (S : Finset ℕ) (b : TwoSmoothBox)
    (E : BoxEndpoints) (δ r η : ℝ) (q : ℕ) :
    Continuous (fun β => retainedNumeratorMass X S b E δ r η β q) := by
  have hA : Continuous (srAhat S) := continuous_finsetSum S fun n _ => LinnikAssembly.continuous_e_mul n
  exact continuous_finsetSum _ fun a _ =>
    (((hA.comp (continuous_const.add continuous_id)).norm.pow _).div_const _).mul
      ((continuous_taperedTop X b E δ r q a).norm.pow _)

private theorem assigned_retained_le_common {X : ℕ} {S : Finset ℕ} {b : TwoSmoothBox} {E : BoxEndpoints}
    {r δ level R : ℝ} {arc : ℝ → ArcData} {U : wideCentres X → Set ℝ}
    (hx : 0 < x X) (hη : 0 < (level * srEta X) * m S)
    (hU : ∀ i, MeasurableSet (U i)) (hUnion : (⋃ i, U i) = DS5Plan.spectrum X S level R arc)
    (hc : ∀ i, U i ⊆ wideCell X R i.val) :
    (∑ i : wideCentres X, ∫ α in U i, ‖taperedTop X b E δ r i.val.1 i.val.2.1 (α - centre i.val)‖ ^ 2) ≤
      3 * ∫ β in commonOffset X r, ∑ q ∈ retainedModuli X r,
        retainedNumeratorMass X S b E δ r (level * srEta X) β q := by
  let F (q : ℕ) (β : ℝ) := retainedNumeratorMass X S b E δ r (level * srEta X) β q
  have hf (q : ℕ) : Continuous (F q) := retainedNumeratorMass_continuous _ _ _ _ _ _ _ _
  refine (assigned_spectrum_majorized hη hU hUnion hc
    (continuous_taperedTop X b E δ r)).trans ?_
  change 3 * (∑ q ∈ Icc 1 (Q X), ∫ β in wideOffset X q, F q β) ≤ _
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  change (∑ q ∈ Icc 1 (Q X), ∫ β in wideOffset X q, F q β) ≤
    ∫ β in commonOffset X r, ∑ q ∈ retainedModuli X r, F q β
  have hInt (q : ℕ) : IntegrableOn (F q) (commonOffset X r) := (hf q).integrableOn_Icc
  rw [integral_finsetSum _ (fun q _ => hInt q), retainedModuli, sum_filter]
  refine sum_le_sum fun q hq => ?_
  by_cases hqtop : x X ^ (1 / 2 - r) < (q : ℝ)
  · rw [if_pos hqtop]
    exact setIntegral_mono_set (hf q).integrableOn_Icc (ae_of_all _ fun β => retainedNumeratorMass_nonneg _ _ _ _ _ _ _ _ _)
      (wideOffset_subset_commonOffset hx hqtop).eventuallyLE
  · rw [if_neg hqtop]
    have hF0 : F q = 0 := by
      funext β
      unfold F retainedNumeratorMass
      refine sum_eq_zero fun a ha => ?_
      have hq₀ : q ≠ 0 := (show 0 < q from (mem_Icc.mp hq).1).ne'
      have ha₀ := (mem_filter.mp ha).2
      rw [taperedTop, onNumerator, dif_pos hq₀, dif_pos ha₀, taperedTopUnit, if_neg hqtop]
      simp
    simp [hF0]

set_option maxHeartbeats 1000000 in
/-- The retained top shell in Theorem 1, using the half-exponent input.
The large-divisor, lower-shell and principal bounds enter separately
in the circle theorem. -/
theorem quarterTopEstimate (hP : PublishedKloostermanBoundWith (1 / 2)) : QuarterTopEstimate := by
  intro a σ ρ level K family ha hσ hρ _hρa hlevel hK hfam
  let s := min a (min (σ / 2) (1 / 4))
  have hs : 0 < s := lt_min ha (lt_min (by positivity) (by norm_num))
  have hsa : s ≤ a := min_le_left _ _
  have hsσ : s ≤ σ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hs₄ : s ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let ε := s / 1000
  let r := min (s / 10000) (ρ / 2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrle : r ≤ s / 10000 := min_le_left _ _
  have hr₀ : r < 1 / 400 := by linarith
  have har : 12 * r ≤ a := by linarith
  have hrρ : r ≤ ρ := (min_le_right _ _).trans (by linarith)
  have hrσ : r ≤ σ / 2 := by linarith
  have hsmall : 130 * r + 10 * ε ≤ 1 := by dsimp [ε]; linarith
  have hsave : 1313 * r + 102 * ε ≤ s := by dsimp [ε]; linarith
  obtain ⟨C, hC, Xd, _, hd⟩ := retained_stratum_dyad_bound hP hr hr₀ hrσ hK hε hsmall hfam
  obtain ⟨Xl, _, hl⟩ := ps_log_budget_of 10 ε 1 hε
  obtain ⟨Xη, _, hη⟩ := ps_log_budget_of (1 / level ^ 2) ε 10 hε
  let X₀ := max 4 (max Xd (max Xl Xη))
  refine ⟨r, 36 * C, hr, hr₀, har, hrρ, by positivity, X₀, by dsimp [X₀]; omega, ?_⟩
  intro X hX S b E arc U hS hm hb hBox hside hshort _hE _hlo _hhi hU _hdis hUnion hc
  have hX₃ : 3 ≤ X := by dsimp [X₀] at hX; omega
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hxp := zero_lt_one.trans_le hx
  let Z := x X ^ (130 * r + 10 * ε)
  let η := level * srEta X
  let δ := x X ^ (-10 * r)
  let Ls := x X ^ (-a) + x X ^ (-σ / 2) + x X ^ (-(1 / 4) : ℝ)
  let P := C * x X ^ 2 * (Z ^ 10 / η ^ 2) * Ls
  have hη₀ : 0 < η := mul_pos hlevel (SieveRangeLevels.eta_pos hx)
  have hm₀ : 0 < m S := (Real.rpow_pos_of_pos hxp _).trans_le hm
  have hP₀ : 0 ≤ P := by dsimp [P, Ls, Z]; positivity
  have hηLoss : 1 / η ^ 2 ≤ x X ^ ε := calc
    _ = (1 / level ^ 2) * L X ^ (10 : ℕ) := by
      have hL₀ := SieveRangePieces.one_le_L hX₃
      unfold η srEta
      field_simp
    _ ≤ _ := by
      simpa [abs_of_nonneg (show 0 ≤ 1 / level ^ 2 by positivity)] using hη X (by dsimp [X₀] at hX; omega)
  have hLs : Ls ≤ 3 * x X ^ (-s) := by
    have h₁ := Real.rpow_le_rpow_of_exponent_le hx (show -a ≤ -s by linarith)
    have h₂ := Real.rpow_le_rpow_of_exponent_le hx (show -σ / 2 ≤ -s by linarith)
    have h₃ := Real.rpow_le_rpow_of_exponent_le hx (show -(1 / 4) ≤ -s by linarith)
    dsimp [Ls]
    linarith only [h₁, h₂, h₃]
  let T (β : ℝ) := ∑ q ∈ retainedModuli X r, retainedNumeratorMass X S b E δ r η β q
  have hT (β : ℝ) (hβ : β ∈ commonOffset X r) : T β ≤ 3 * C * x X ^ (2 - 2 * r) := by
    let W := smoothedAmplitude X b E δ β
    let M := retainedTuples X r
    let J := range ((Q X).log2 + 1)
    let F (i : ShellDivisorTuple) (g k : ℕ) := ∑ h ∈ retainedDyad X r i g k,
      ∑ v ∈ reducedNumerators (g * h), spectrumMajorant S η ((v : ℝ) / (g * h : ℕ) + β) *
        ‖retainedStratum X b i W (g * h) v‖ ^ 2
    have hF (i : ShellDivisorTuple) (hi : i ∈ M) (g : ℕ) (hg : g ∈ (stratumVolume i).divisors) (k : ℕ) :
        F i g k ≤ P := by
      by_cases hne : (retainedDyad X r i g k).Nonempty
      · obtain ⟨v, hv⟩ := hne
        obtain ⟨hH, hHv, _, hq, hd₀, hq'⟩ := retainedDyad_data hg hv
        let H := (2 : ℝ) ^ k
        have hH₁ : 1 ≤ H := one_le_pow₀ (by norm_num)
        have hg₀ := Nat.pos_of_mem_divisors hg
        have hqV := (mem_filter.mp hv).2.2.2.1
        have hV : 0 < stratumVolume i := (mem_filter.mp hi).2.1
        have hVr : (stratumVolume i : ℝ) ≤ x X ^ r := (mem_filter.mp hi).2.2
        have he : g * v / (g * v).gcd (stratumVolume i) = v := by
          rw [hqV, Nat.mul_div_cancel_left _ hg₀]
        have hHmin : x X ^ (1 / 2 - 2 * r) / 2 ≤ H :=
          (dyadic_scale_lower hx hq' hq hV hVr (by simpa only [he] using hHv)).le
        have hHX : H ≤ Real.sqrt (x X) := hH.trans (by
          have h := (retained_reduced_modulus hx hq' hq hV hVr).2.1
          rwa [he] at h)
        exact hd X (by dsimp [X₀] at hX; omega) S b E β η H i g (retainedDyad X r i g k)
          hS hm hη₀ hb hBox hside hshort hβ hg hd₀ hVr hH₁ hHX hHmin
          (fun h hh => let t := retainedDyad_data hg hh; ⟨t.1, t.2.1.le, t.2.2.1, t.2.2.2.1⟩)
      · simpa [F, Finset.not_nonempty_iff_eq_empty.mp hne] using hP₀
    have hJ : (J.card : ℝ) ≤ x X ^ ε := calc
      _ ≤ (((Q X).log2 + 2 : ℕ) : ℝ) := by
        rw [show J.card = (Q X).log2 + 1 from card_range _]
        push_cast
        linarith
      _ ≤ 10 * L X := log2_count_le hX₃
        ((Nat.cast_le.mpr (q_le_X (by omega : 1 ≤ X) le_rfl)).trans (le_self_pow₀ hx (by decide)))
      _ ≤ _ := by simpa using hl X (by dsimp [X₀] at hX; omega)
    have hG (i : ShellDivisorTuple) (hi : i ∈ M) : (((stratumVolume i).divisors).card : ℝ) ≤ x X ^ r :=
      (divisor_card_le_int _).trans (mem_filter.mp hi).2.2
    have hSum : (∑ i ∈ M, ∑ g ∈ (stratumVolume i).divisors, ∑ k ∈ J, F i g k) ≤
        (M.card : ℝ) * x X ^ r * x X ^ ε * P := calc
      _ ≤ ∑ i ∈ M, ∑ _g ∈ (stratumVolume i).divisors, ∑ _k ∈ J, P :=
        sum_le_sum fun i hi => sum_le_sum fun g hg => sum_le_sum fun k _ => hF i hi g hg k
      _ ≤ ∑ _i ∈ M, x X ^ r * (x X ^ ε * P) := by
        refine sum_le_sum fun i hi => ?_
        simp only [sum_const, nsmul_eq_mul]
        have h := hG i hi
        gcongr
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
    have hM : (M.card : ℝ) ≤ (x X ^ r) ^ 5 := retainedTuples_card_le _ _
    calc
      _ ≤ (M.card : ℝ) * (∑ i ∈ M, ∑ g ∈ (stratumVolume i).divisors, ∑ k ∈ J, F i g k) :=
        retainedNumeratorMass_le_strata X S b E δ r η β
      _ ≤ (M.card : ℝ) * ((M.card : ℝ) * x X ^ r * x X ^ ε * P) :=
        mul_le_mul_of_nonneg_left hSum (Nat.cast_nonneg _)
      _ ≤ (x X ^ r) ^ 5 * ((x X ^ r) ^ 5 * x X ^ r * x X ^ ε *
          (C * x X ^ 2 * (Z ^ 10 * x X ^ ε) * (3 * x X ^ (-s)))) := by
        have hP' : P ≤ C * x X ^ 2 * (Z ^ 10 * x X ^ ε) * (3 * x X ^ (-s)) := by
          unfold P
          rw [div_eq_mul_inv, ← one_div]
          gcongr
        gcongr
      _ = 3 * C * x X ^ (2 + 1311 * r + 102 * ε - s) := by
        unfold Z
        simp only [← Real.rpow_mul_natCast hxp.le, Nat.cast_ofNat]
        rw [← Real.rpow_two]
        calc
          _ = 3 * C * (x X ^ (r * 5) * x X ^ (r * 5) * x X ^ r * x X ^ ε *
              x X ^ (2 : ℝ) * x X ^ ((130 * r + 10 * ε) * 10) * x X ^ ε * x X ^ (-s)) := by ring
          _ = _ := by simp only [← Real.rpow_add hxp]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity)
  have hTc : Continuous T := continuous_finsetSum _ fun q _ => retainedNumeratorMass_continuous _ _ _ _ _ _ _ _
  have hVolume : (volume : Measure ℝ).real (commonOffset X r) = 4 * x X ^ (-1 + r) := by
    have hW : 0 ≤ 2 * x X ^ (-1 + r) := by positivity
    unfold commonOffset Measure.real
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hW])]
    ring
  have hIntegral : (∫ β in commonOffset X r, T β) ≤ 12 * C * x X ^ (1 - r) := calc
    _ ≤ ∫ _β in commonOffset X r, 3 * C * x X ^ (2 - 2 * r) :=
      setIntegral_mono_on hTc.integrableOn_Icc continuous_const.integrableOn_Icc measurableSet_Icc hT
    _ = _ := by
      rw [setIntegral_const, hVolume, smul_eq_mul]
      rw [show 4 * x X ^ (-1 + r) * (3 * C * x X ^ (2 - 2 * r)) =
        12 * C * (x X ^ (-1 + r) * x X ^ (2 - 2 * r)) by ring, ← Real.rpow_add hxp]
      rw [show -1 + r + (2 - 2 * r) = 1 - r by ring]
  exact (assigned_retained_le_common hxp (mul_pos hη₀ hm₀) hU hUnion hc).trans
    ((mul_le_mul_of_nonneg_left hIntegral (by norm_num)).trans_eq (by ring))

end

end Goldbach.DS7
