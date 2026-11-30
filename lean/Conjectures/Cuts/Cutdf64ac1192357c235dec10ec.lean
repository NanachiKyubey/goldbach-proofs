import Conjectures.Goldbach.B13BilateralVaughanReduction

/- Uses the wide-arc and Fourier framework in the published B13 bilateral
Vaughan reduction, goldbach-proofs PRs #2468 and #5001 (Apache-2.0). -/

open Finset MeasureTheory Filter Asymptotics Topology ArithmeticFunction
open B13BilateralVaughanReductionProof
open DyadicMixedB4Geometric DyadicMixedB4ArcGeometry DyadicMixedB4ArcCenters
open DyadicMixedB4ArcDecomposition DyadicMixedB4Scale DyadicMixedB4Fourier
open DyadicMixedB4GcdHarmonic DyadicMixedB4PairIntegral DyadicMixedB4LowBand
open DyadicMixedB4MoebiusGauss DyadicMixedB4TailScale DyadicMixedB4EnergyTail
open DyadicMixedB4FinalGrowth
open scoped Classical ArithmeticFunction.Moebius

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem Conjectures.Cuts.Cutdf64ac1192357c235dec10ec :
(let I := Σ _ : ℕ, ℕ
  let p := fun (x : ℝ) => (Real.fourierChar x : ℂ)
  let wave := fun (v l r : ℕ) (t : ℝ) => ∑ j ∈ Ioc l r, p ((↑(v*j) : ℝ)*t)
  ∀ (S : Finset I) (v l r : I → ℕ) (w : I → ℂ) (n B H V : ℕ) (W : ℝ) (f : ℝ → ℂ),
    0 < n → 0 < B → 0 ≤ W → 2*H*B < n → 2*H*V ≤ n →
    (∀ i ∈ S, 0 < v i ∧ v i ≤ V) →
    (∀ k ∈ Icc 1 V, ∑ i ∈ S with v i = k, ‖w i‖ ≤ W) → Continuous f →
    ‖∫ t : ℝ in 0..1, f t * ∑ q ∈ Icc 1 B, ∑ a ∈ Icc 0 q with a.Coprime q,
      ({x : ℝ | |x-(a : ℝ)/q| ≤ (H : ℝ)/((q : ℝ)*n)} : Set ℝ).indicator
        (fun x => ∑ i ∈ S with ¬q ∣ v i, w i*wave (v i) (l i) (r i) x) t‖ ≤
      2*W*((V : ℝ)+B)*(1+Real.log B)*Real.sqrt (4*(H : ℝ)*B/n)*
        Real.sqrt (∫ t : ℝ in 0..1, ‖f t‖^2)) →
(let F := fun (n : ℕ) (s : ℝ) => ⌊(n : ℝ)^s⌋₊
  let W := fun n => F n (63/64)
  let H := fun (n : ℕ) => (256*F n (1/3)*(Nat.log 2 (n+2))^2 : ℕ)
  let p := fun (x : ℝ) => (Real.fourierChar x : ℂ)
  let A := fun n m => ∑ c ∈ m.divisors with F n (1/16) < c ∧ c ≤ F n (1/4) ∧ F n (1/16) < m/c,
    (∑ s ∈ c.divisors with F n (1/16) < s, (μ s : ℂ))*(vonMangoldt (m/c) : ℂ)
  let R := fun n d => {x : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ∣ d ∧ a ≤ q ∧ a.Coprime q ∧
    |x-(a : ℝ)/q| ≤ (H n : ℝ)/((q : ℝ)*n)}
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    |(∫ t : ℝ in 0..1, (∑ m ∈ Ioo (W n) (n-W n), A n m * p (((m : ℝ)-n)*t)) *
      ∑ b ∈ Ioc (F n (111/256)) (F n (1/2)) with b.Prime ∧ ¬b ∣ n,
      ∑ d ∈ Icc 1 (F n (1/16)) with F n (1/16)*F n (111/256) < d*b,
        -(μ d : ℂ)*(vonMangoldt b : ℂ)*(R n d)ᶜ.indicator (fun x =>
          ∑ j ∈ Ioc (W n/(d*b)) ((n-W n-1)/(d*b)), p ((↑(d*b*j) : ℝ)*x)) t).re| ≤ ε*n) →
(have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℕ := fun (x2 : ℕ) (x3 : ℝ) => ⌊(↑x2 : ℝ) ^ x3⌋₊; have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 (1 / 3 : ℝ) ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 : ℝ) / (↑x5 : ℝ)| ≤ (↑((256 : ℕ) * x2 x3 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x5 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => ∑ x6 ∈ x5.divisors with x2 x4 (1 / 16 : ℝ) < x6 ∧ x6 ≤ x2 x4 (1 / 4 : ℝ) ∧ Max.max (x2 x4 (1 / 16 : ℝ)) (0 : ℕ) < x5 / x6 ∧ x5 / x6 ≤ x4, (∑ x7 ∈ x6.divisors with x2 x4 (1 / 16 : ℝ) < x7, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x7) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x5 / x6); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => ∑ x7 ∈ x6.divisors with x2 x5 (1 / 3 : ℝ) < x7 ∧ x7 ≤ x2 x5 (2 / 3 : ℝ) ∧ x2 x5 (1 / 16 : ℝ) < x6 / x7 ∧ x6 / x7 ≤ x2 x5 (33 / 64 : ℝ) ∧ Nat.Prime (x6 / x7) ∧ ¬x6 / x7 ∣ x5 ∧ x2 x5 (111 / 256 : ℝ) < x6 / x7 ∧ x6 / x7 ≤ x2 x5 (1 / 2 : ℝ), (-∑ x8 ∈ x7.divisors with x8 ≤ x2 x5 (1 / 16 : ℝ) ∧ ¬x8 * (x6 / x7) ≤ x2 x5 (1 / 16 : ℝ) * x2 x5 (111 / 256 : ℝ), (↑((ArithmeticFunction.moebius : ℕ → ℤ) x8) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x6 / x7); have x6 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℕ → ℝ) (x8 : ℝ) => ∑ x9 ∈ Finset.Ioo (x2 x6 (63 / 64 : ℝ)) (x6 - x2 x6 (63 / 64 : ℝ)), (↑(x7 x9) : ℂ) * x1 ((↑x9 : ℝ) * x8); ∀ (x7 : ℝ), (0 : ℝ) < x7 → ∃ (x9 : ℕ), ∀ (x10 : ℕ), x9 ≤ x10 → Even x10 → |(∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (x3 x10)ᶜ.indicator (fun (x14 : ℝ) => x6 x10 (x4 x10) x14 * x6 x10 (x5 x10) x14 * x1 (-(↑x10 : ℝ) * x14)) x13).re| ≤ x7 * (↑x10 : ℝ)) := by
  intro hNon hRes

  have cutoffU_eq (n : ℕ) : cutoffU n = ⌊(n : ℝ)^(1/16 : ℝ)⌋₊ := rfl
  have cutoffB_eq (n : ℕ) : cutoffB n = ⌊(n : ℝ)^(1/3 : ℝ)⌋₊ := rfl
  have cutoffH_eq (n : ℕ) : cutoffH n = 256*cutoffB n*(Nat.log 2 (n+2))^2 := rfl
  have lowCut_eq (n : ℕ) : lowCut n = ⌊(n : ℝ)^(1/4 : ℝ)⌋₊ := rfl
  have upperCut_eq (n : ℕ) : upperCut n = ⌊(n : ℝ)^(2/3 : ℝ)⌋₊ := rfl
  have cofactorCap_eq (n : ℕ) : cofactorCap n = ⌊(n : ℝ)^(111/256 : ℝ)⌋₊ := rfl
  have maximumStep_eq (n : ℕ) : maximumStep n = cutoffU n*cofactorCap n := rfl

  let longNonresonantTerm : Prop :=
    let I := Σ _ : ℕ, ℕ
      let p := fun (x : ℝ) => (Real.fourierChar x : ℂ)
      let wave := fun (v l r : ℕ) (t : ℝ) => ∑ j ∈ Ioc l r, p ((↑(v*j) : ℝ)*t)
      ∀ (S : Finset I) (v l r : I → ℕ) (w : I → ℂ) (n B H V : ℕ) (W : ℝ) (f : ℝ → ℂ),
        0 < n → 0 < B → 0 ≤ W → 2*H*B < n → 2*H*V ≤ n →
        (∀ i ∈ S, 0 < v i ∧ v i ≤ V) →
        (∀ k ∈ Icc 1 V, ∑ i ∈ S with v i = k, ‖w i‖ ≤ W) → Continuous f →
        ‖∫ t : ℝ in 0..1, f t * ∑ q ∈ Icc 1 B, ∑ a ∈ Icc 0 q with a.Coprime q,
          ({x : ℝ | |x-(a : ℝ)/q| ≤ (H : ℝ)/((q : ℝ)*n)} : Set ℝ).indicator
            (fun x => ∑ i ∈ S with ¬q ∣ v i, w i*wave (v i) (l i) (r i) x) t‖ ≤
          2*W*((V : ℝ)+B)*(1+Real.log B)*Real.sqrt (4*(H : ℝ)*B/n)*
            Real.sqrt (∫ t : ℝ in 0..1, ‖f t‖^2)

  let longResonantTerm : Prop :=
    let F := fun (n : ℕ) (s : ℝ) => ⌊(n : ℝ)^s⌋₊
      let W := fun n => F n (63/64)
      let H := fun (n : ℕ) => (256*F n (1/3)*(Nat.log 2 (n+2))^2 : ℕ)
      let p := fun (x : ℝ) => (Real.fourierChar x : ℂ)
      let A := fun n m => ∑ c ∈ m.divisors with F n (1/16) < c ∧ c ≤ F n (1/4) ∧ F n (1/16) < m/c,
        (∑ s ∈ c.divisors with F n (1/16) < s, (μ s : ℂ))*(vonMangoldt (m/c) : ℂ)
      let R := fun n d => {x : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ∣ d ∧ a ≤ q ∧ a.Coprime q ∧
        |x-(a : ℝ)/q| ≤ (H n : ℝ)/((q : ℝ)*n)}
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
        |(∫ t : ℝ in 0..1, (∑ m ∈ Ioo (W n) (n-W n), A n m * p (((m : ℝ)-n)*t)) *
          ∑ b ∈ Ioc (F n (111/256)) (F n (1/2)) with b.Prime ∧ ¬b ∣ n,
          ∑ d ∈ Icc 1 (F n (1/16)) with F n (1/16)*F n (111/256) < d*b,
            -(μ d : ℂ)*(vonMangoldt b : ℂ)*(R n d)ᶜ.indicator (fun x =>
              ∑ j ∈ Ioc (W n/(d*b)) ((n-W n-1)/(d*b)), p ((↑(d*b*j) : ℝ)*x)) t).re| ≤ ε*n

  let cutCenters (B : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Icc 1 B).sigma numSet

  let arc (n H : ℕ) (i : Σ _ : ℕ, ℕ) : Set ℝ :=
    {t | |t - (i.2 : ℝ)/i.1| ≤ (H : ℝ)/((i.1 : ℝ)*n)}

  have arc_measurable (n H : ℕ) (i : Σ _ : ℕ, ℕ) : MeasurableSet (arc n H i) := by
    exact measurableSet_le (by fun_prop) measurable_const

  have wide_eq_arcs (n B H : ℕ) : wide n B H = ⋃ i ∈ cutCenters B, arc n H i := by
    ext t
    delta wide
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, arc, cutCenters, mem_sigma, mem_Icc,
      numSet, mem_filter, mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨q,a,hq,hB,ha,hcp,ht⟩
      exact ⟨⟨q,a⟩,⟨⟨hq,hB⟩,ha,hcp⟩,ht⟩
    · rintro ⟨⟨q,a⟩,⟨⟨hq,hB⟩,ha,hcp⟩,ht⟩
      exact ⟨q,a,hq,hB,ha,hcp,ht⟩

  /- The estimates below specialize the rational-center spacing argument in the
  published B13 arc geometry, goldbach-proofs PR #2468 (Apache-2.0). -/

  have arcs_disjoint {n B H : ℕ} (hn : 0 < n) (hwidth : 2*H*B < n) :
      (cutCenters B : Set (Σ _ : ℕ, ℕ)).Pairwise (fun i j => Disjoint (arc n H i) (arc n H j)) := by
    rintro ⟨q,a⟩ hi ⟨r,b⟩ hj hne
    change (⟨q,a⟩ : Σ _ : ℕ, ℕ) ∈ cutCenters B at hi
    change (⟨r,b⟩ : Σ _ : ℕ, ℕ) ∈ cutCenters B at hj
    obtain ⟨⟨hq0,hqB⟩,ha,hac⟩ := by simpa only [cutCenters, mem_sigma, mem_Icc, numSet, mem_filter] using hi
    obtain ⟨⟨hr0,hrB⟩,hb,hbc⟩ := by simpa only [cutCenters, mem_sigma, mem_Icc, numSet, mem_filter] using hj
    have hq : 0 < q := hq0
    have hr : 0 < r := hr0
    have hcross : a*r ≠ b*q := by
      intro h
      have ha' : q ∣ a*r := h ▸ Nat.dvd_mul_left q b
      have hb' : r ∣ b*q := h.symm ▸ Nat.dvd_mul_left r a
      have he := Nat.dvd_antisymm (hac.symm.dvd_of_dvd_mul_left ha') (hbc.symm.dvd_of_dvd_mul_left hb')
      subst r
      have hab := Nat.eq_of_mul_eq_mul_right hq h
      subst b
      exact hne rfl
    rw [Set.disjoint_left]
    intro t hti htj
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hdiff : 1 ≤ |(a : ℝ)*r-b*q| := by
      rcases lt_or_gt_of_ne hcross with h|h
      · have hh : (a : ℝ)*r+1 ≤ b*q := by exact_mod_cast Nat.succ_le_of_lt h
        linarith only [hh, neg_le_abs ((a : ℝ)*r-b*q)]
      · have hh : (b : ℝ)*q+1 ≤ a*r := by exact_mod_cast Nat.succ_le_of_lt h
        linarith only [hh, le_abs_self ((a : ℝ)*r-b*q)]
    have hsep : 1/((q : ℝ)*r) ≤ |(a : ℝ)/q-b/r| := by
      rw [show (a : ℝ)/q-b/r = (a*r-b*q)/(q*r) by field_simp,
        abs_div, abs_of_pos (mul_pos hqR hrR)]
      exact div_le_div_of_nonneg_right hdiff (by positivity)
    have hti' : |t-(a : ℝ)/q| ≤ (H : ℝ)/((q : ℝ)*n) := hti
    have htj' : |t-(b : ℝ)/r| ≤ (H : ℝ)/((r : ℝ)*n) := htj
    have htri := abs_sub_le ((a : ℝ)/q) t (b/r)
    rw [abs_sub_comm ((a : ℝ)/q) t] at htri
    have ht := htri.trans (add_le_add hti' htj')
    have hsum : (H : ℝ)/((q : ℝ)*n)+(H : ℝ)/((r : ℝ)*n) < 1/((q : ℝ)*r) := by
      have hqr : q+r ≤ 2*B := by omega
      have hn' : H*(q+r) < n := by
        calc
          _ ≤ H*(2*B) := Nat.mul_le_mul_left H hqr
          _ = 2*H*B := by ac_rfl
          _ < n := hwidth
      have hn'' : (H : ℝ)*(q+r) < n := by exact_mod_cast hn'
      have heq : (H : ℝ)/((q : ℝ)*n)+(H : ℝ)/((r : ℝ)*n) =
          (H*(q+r))/n * (1/((q : ℝ)*r)) := by field_simp; ring
      rw [heq]
      exact (mul_lt_mul_of_pos_right ((div_lt_one hnR).mpr hn'') (by positivity)).trans_eq (one_mul _)
    exact (not_lt_of_ge hsep) (ht.trans_lt hsum)

  let trim (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (63 / 64 : ℝ)⌋₊

  let rootCut (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 2 : ℝ)⌋₊

  let middleStepBound (n : ℕ) : ℕ := cutoffU n*rootCut n

  have middleStepBound_le_power (n : ℕ) (hn : 0 < n) :
      (middleStepBound n : ℝ) ≤ (n : ℝ)^(9 / 16 : ℝ) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    unfold middleStepBound rootCut
    delta cutoffU
    push_cast
    calc
      _ ≤ (n : ℝ)^(1/16 : ℝ)*(n : ℝ)^(1/2 : ℝ) :=
        mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
          (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add hn']; norm_num

  /- The logarithmic-width calculation specializes the public short-step argument
  to the larger middle-prime step cap. -/

  have eventually_middle_width : ∀ᶠ n : ℕ in atTop, 16*cutoffH n*middleStepBound n ≤ n := by
    have limit : Tendsto (fun n : ℕ => (Real.log n)^2/(n : ℝ)^(5/48 : ℝ)) atTop (𝓝 0) := by
      have asymptotic := (isLittleO_log_rpow_rpow_atTop (2 : ℕ) (show (0 : ℝ) < 5/48 by norm_num)).tendsto_div_nhds_zero
      simpa only [Real.rpow_natCast, Function.comp_def] using asymptotic.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [eventually_ge_atTop 2, limit.eventually_lt_const (show (0 : ℝ) < 1/65536 by norm_num)] with n hn small
    have hn' : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
    have hb : (cutoffB n : ℝ) ≤ (n : ℝ)^(1/3 : ℝ) := Nat.floor_le (by positivity)
    have hs := middleStepBound_le_power n hn'
    have hlog := log2_le_four_log n hn
    have h : (16 : ℝ)*(cutoffH n : ℝ)*middleStepBound n ≤ n := by
      calc
        _ = 4096*(cutoffB n : ℝ)*(Nat.log 2 (n+2) : ℝ)^2*middleStepBound n := by
          delta cutoffH
          push_cast
          ring
        _ ≤ 4096*((n : ℝ)^(1/3 : ℝ))*(4*Real.log n)^2*((n : ℝ)^(9/16 : ℝ)) := by gcongr
        _ = (n : ℝ)^(43/48 : ℝ)*(65536*(Real.log n)^2) := by
          have heq : (n : ℝ)^(43/48 : ℝ) = (n : ℝ)^(1/3 : ℝ)*(n : ℝ)^(9/16 : ℝ) := by
            rw [← Real.rpow_add hnR]
            norm_num
          rw [heq]
          ring
        _ ≤ (n : ℝ)^(43/48 : ℝ)*(n : ℝ)^(5/48 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have absorbed := (div_lt_iff₀ (show 0 < (n : ℝ)^(5/48 : ℝ) by positivity)).mp small
          linarith only [absorbed]
        _ = _ := by rw [← Real.rpow_add hnR]; norm_num
    exact_mod_cast h

  have central_cofactor {n k b : ℕ} (hn : 0 < n) (hk : trim n < k) (hkn : k ≤ n)
      (hb : cofactorCap n < b) (hbr : b ≤ rootCut n) (hdiv : b ∣ k) :
      cutoffB n < k/b ∧ k/b ≤ upperCut n := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hsmall : cutoffB n * b ≤ trim n := by
      have hlo := Nat.floor_le (Real.rpow_nonneg hn0 (1 / 3 : ℝ))
      have hbrR : (b : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
        (by exact_mod_cast hbr : (b : ℝ) ≤ (rootCut n : ℝ)).trans (Nat.floor_le (by positivity))
      apply Nat.le_floor
      push_cast
      calc
        _ ≤ (n : ℝ) ^ (1 / 3 : ℝ)*(n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul hlo hbrR (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ (1 / 3 + 1 / 2 : ℝ) := (Real.rpow_add hnpos _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hlarge : n < (upperCut n+1)*b := by
      have h1 : (n : ℝ) ^ (2 / 3 : ℝ) < (upperCut n : ℝ)+1 := Nat.lt_floor_add_one _
      have h2 : (n : ℝ) ^ (111 / 256 : ℝ) < (b : ℝ) :=
        Nat.lt_of_floor_lt hb
      have hbpos : (0 : ℝ) < b := by exact_mod_cast (Nat.zero_le _).trans_lt hb
      have h : (n : ℝ) < ((upperCut n : ℝ)+1)*b := by
        calc
          _ ≤ (n : ℝ) ^ (2 / 3 + 111 / 256 : ℝ) := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1
              (by norm_num : (1 : ℝ) ≤ 2 / 3 + 111 / 256)
          _ = (n : ℝ) ^ (2 / 3 : ℝ)*(n : ℝ) ^ (111 / 256 : ℝ) :=
            Real.rpow_add (by positivity) _ _
          _ < _ := mul_lt_mul h1 h2.le (by positivity) (by positivity)
      exact_mod_cast h
    have he := Nat.div_mul_cancel hdiv
    constructor
    · by_contra hh
      have hle := Nat.mul_le_mul_right b (le_of_not_gt hh)
      rw [he] at hle
      exact (not_le_of_gt hk) (hle.trans hsmall)
    · by_contra hh
      have hge := Nat.mul_le_mul_right b (Nat.succ_le_of_lt (lt_of_not_ge hh))
      rw [he] at hge
      exact (not_le_of_gt hlarge) (hge.trans hkn)

  let frozenRight (n : ℕ) (gate : ℕ → Prop) (k : ℕ) : ℝ :=
    ∑ a ∈ k.divisors with cutoffB n < a ∧ a ≤ upperCut n ∧ cutoffU n < k/a ∧
        k/a ≤ ⌊(n : ℝ) ^ (33 / 64 : ℝ)⌋₊ ∧ (k/a).Prime ∧ ¬k/a ∣ n ∧
        cofactorCap n < k/a ∧ k/a ≤ rootCut n,
      (-(∑ d ∈ a.divisors with d ≤ cutoffU n ∧ gate (d*(k/a)), (μ d : ℝ)))*vonMangoldt (k/a)

  have frozenRight_eq_prime_rows (n k : ℕ) (gate : ℕ → Prop) (hn : 0 < n)
      (hk : trim n < k) (hkn : k ≤ n) :
      frozenRight n gate k =
        ∑ b ∈ k.divisors with b.Prime ∧ ¬b ∣ n ∧ cofactorCap n < b ∧ b ≤ rootCut n,
          (-(∑ d ∈ (k/b).divisors with d ≤ cutoffU n ∧ gate (d*b), (μ d : ℝ)))*vonMangoldt b := by
    let bound := (⌊(n : ℝ) ^ (33 / 64 : ℝ)⌋₊ : ℕ)
    let valid (b : ℕ) : Prop := b.Prime ∧ ¬b ∣ n ∧ cofactorCap n < b ∧ b ≤ rootCut n
    let w (a b : ℕ) : ℝ :=
      (-(∑ d ∈ a.divisors, if d ≤ cutoffU n ∧ gate (d*b) then (μ d : ℝ) else 0))*vonMangoldt b
    let band (a b : ℕ) : Prop := cutoffB n < a ∧ a ≤ upperCut n ∧ cutoffU n < b ∧ b ≤ bound
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hb1 : cutoffU n ≤ cofactorCap n :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
    have hb2 : rootCut n ≤ bound :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
    unfold frozenRight
    simp only [sum_filter]
    change (∑ a ∈ k.divisors, if cutoffB n < a ∧ a ≤ upperCut n ∧ cutoffU n < k/a ∧
        k/a ≤ bound ∧ valid (k/a) then w a (k/a) else 0) = _
    calc
      _ = ∑ x ∈ k.divisorsAntidiagonal, if band x.1 x.2 ∧ valid x.2 then w x.1 x.2 else 0 := by
        rw [Nat.sum_divisorsAntidiagonal (fun a b => if band a b ∧ valid b then w a b else 0)]
        exact sum_congr rfl fun a _ => by simp only [band, and_assoc]
      _ = ∑ x ∈ k.divisorsAntidiagonal, if valid x.2 then w x.1 x.2 else 0 := by
        apply sum_congr rfl
        intro x hx
        by_cases h : valid x.2
        · have hdiv := Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
          have hq : k/x.2 = x.1 := by
            rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1,
              Nat.mul_div_cancel _ (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx).bot_lt]
          have hcentral := central_cofactor hn hk hkn h.2.2.1 h.2.2.2 hdiv
          rw [hq] at hcentral
          have hw : band x.1 x.2 := ⟨hcentral.1,hcentral.2,hb1.trans_lt h.2.2.1,
            h.2.2.2.trans hb2⟩
          simp [h,hw]
        · simp [h]
      _ = _ := Nat.sum_divisorsAntidiagonal' (fun a b => if valid b then w a b else 0)

  let selectedPrimes (n : ℕ) : Finset ℕ :=
    (Ioc (cofactorCap n) (rootCut n)).filter (fun b => b.Prime ∧ ¬b ∣ n)

  have selected_step_injective (n : ℕ) (hn : 0 < n) {b₁ b₂ d₁ d₂ : ℕ}
      (hb₁ : b₁ ∈ selectedPrimes n) (hb₂ : b₂ ∈ selectedPrimes n)
      (_hd₁ : d₁ ∈ Icc 1 (cutoffU n)) (hd₂ : d₂ ∈ Icc 1 (cutoffU n))
      (he : d₁*b₁ = d₂*b₂) : b₁ = b₂ ∧ d₁ = d₂ := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hU : cutoffU n ≤ cofactorCap n :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))
    have hb₁' := mem_filter.mp hb₁
    have hb₂' := mem_filter.mp hb₂
    have hb₁d₂ : ¬b₁ ∣ d₂ := by
      intro h
      have ht : d₂ < b₁ := (mem_Icc.mp hd₂).2.trans_lt (hU.trans_lt (mem_Ioc.mp hb₁'.1).1)
      exact (not_le_of_gt ht) (Nat.le_of_dvd (mem_Icc.mp hd₂).1 h)
    have hbb : b₁ ∣ d₂*b₂ := he ▸ dvd_mul_left b₁ d₁
    have hdiv := (hb₁'.2.1.dvd_mul.mp hbb).resolve_left hb₁d₂
    have hbe := (Nat.prime_dvd_prime_iff_eq hb₁'.2.1 hb₂'.2.1).mp hdiv
    exact ⟨hbe,Nat.eq_of_mul_eq_mul_right hb₂'.2.1.pos (by simpa only [hbe] using he)⟩

  have frozenRight_eq_step_rows (n k : ℕ) (gate : ℕ → Prop) (hn : 0 < n)
      (hk : trim n < k) (hkn : k ≤ n) :
      frozenRight n gate k = ∑ b ∈ selectedPrimes n,
        ∑ d ∈ (Icc 1 (cutoffU n)).filter (fun d => gate (d*b) ∧ d*b ∣ k),
          -(μ d : ℝ)*vonMangoldt b := by
    rw [frozenRight_eq_prime_rows n k gate hn hk hkn]
    have hk0 : 0 < k := (Nat.zero_le _).trans_lt hk
    let part := (selectedPrimes n).filter (fun b => b ∣ k)
    have hbset : k.divisors.filter (fun b =>
        b.Prime ∧ ¬b ∣ n ∧ cofactorCap n < b ∧ b ≤ rootCut n) = part := by
      ext b
      simp only [part, selectedPrimes, mem_filter, mem_Ioc, Nat.mem_divisors]
      have hkne := hk0.ne'
      tauto
    rw [hbset]
    let row (b : ℕ) : ℝ := ∑ d ∈ (Icc 1 (cutoffU n)).filter (fun d => gate (d*b) ∧ d*b ∣ k),
      -(μ d : ℝ)*vonMangoldt b
    change _ = ∑ b ∈ selectedPrimes n, row b
    calc
      _ = ∑ b ∈ part, row b := by
        refine sum_congr rfl fun b hb => ?_
        have hkdiv := (mem_filter.mp (show b ∈ part from hb)).2
        have hkb : 0 < k/b := by
          exact Nat.div_pos (Nat.le_of_dvd hk0 hkdiv)
            ((mem_filter.mp (mem_filter.mp (show b ∈ part from hb)).1).2.1.pos)
        have hset : (k/b).divisors.filter (fun d => d ≤ cutoffU n ∧ gate (d*b)) =
            (Icc 1 (cutoffU n)).filter (fun d => gate (d*b) ∧ d*b ∣ k) := by
          ext d
          simp only [mem_filter, mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hd,_⟩,hU,hg⟩
            exact ⟨⟨Nat.one_le_of_lt (Nat.pos_of_dvd_of_pos hd hkb),hU⟩,hg,
              by simpa only [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hkdiv).mp hd⟩
          · rintro ⟨⟨_,hU⟩,hg,hd⟩
            exact ⟨⟨(Nat.dvd_div_iff_mul_dvd hkdiv).mpr (by simpa only [Nat.mul_comm] using hd),
              hkb.ne'⟩,hU,hg⟩
        rw [hset, ← sum_neg_distrib, sum_mul]
      _ = _ := by
        refine sum_subset (filter_subset _ _) fun b _ hb => ?_
        apply sum_eq_zero
        intro d hd
        exfalso
        have hkdiv := (dvd_mul_left b d).trans (mem_filter.mp hd).2.2
        exact hb (mem_filter.mpr ⟨by assumption,hkdiv⟩)

  have middle_resonant_denominators {n b d : ℕ} (hn : 0 < n)
      (hb : cofactorCap n < b) (hp : b.Prime) (hd : 0 < d) (hdU : d ≤ cutoffU n) :
      (Icc 1 (cutoffB n)).filter (fun q => q ∣ d*b) = d.divisors := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hUB : cutoffU n ≤ cutoffB n :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
    have hBC : cutoffB n ≤ cofactorCap n :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
    ext q
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hq0,hqB⟩,hq⟩
      have hlt := hqB.trans_lt (hBC.trans_lt hb)
      have hcp : q.Coprime b := (hp.coprime_iff_not_dvd.mpr fun h =>
        (not_le_of_gt hlt) (Nat.le_of_dvd (by omega) h)).symm
      exact ⟨hcp.dvd_of_dvd_mul_right hq, hd.ne'⟩
    · rintro ⟨hq,_⟩
      have hbound := Nat.le_of_dvd hd hq
      exact ⟨⟨Nat.one_le_of_lt (Nat.pos_of_dvd_of_pos hq hd),
        hbound.trans (hdU.trans hUB)⟩, hq.trans (dvd_mul_right d b)⟩

  let centralIndices (n : ℕ) : Finset ℕ := Ioo (trim n) (n-trim n)

  let rightItems (n : ℕ) (gate : ℕ → Prop) : Finset (Σ _ : ℕ, ℕ) :=
    (selectedPrimes n).sigma fun b => (Icc 1 (cutoffU n)).filter (fun d => gate (d*b))

  let itemStep (i : Σ _ : ℕ, ℕ) : ℕ := i.2*i.1

  let itemWeight (i : Σ _ : ℕ, ℕ) : ℂ := -(μ i.2 : ℂ)*(vonMangoldt i.1 : ℂ)

  have itemStep_bounds {n : ℕ} {gate : ℕ → Prop} {i : Σ _ : ℕ, ℕ} (h : i ∈ rightItems n gate) :
      0 < itemStep i ∧ itemStep i ≤ middleStepBound n := by
    obtain ⟨hb,hd⟩ := mem_sigma.mp h
    have hb' := mem_Ioc.mp (mem_filter.mp hb).1
    have hd' := mem_Icc.mp (mem_filter.mp hd).1
    exact ⟨Nat.mul_pos hd'.1 (Nat.zero_lt_of_lt hb'.1),Nat.mul_le_mul hd'.2 hb'.2⟩

  have sum_central_multiples (n v : ℕ) (hv : 0 < v) (F : ℕ → ℂ) :
      (∑ k ∈ (centralIndices n).filter (fun k => v ∣ k), F k) =
        ∑ j ∈ Ioc (trim n/v) ((n-trim n-1)/v), F (v*j) := by
    symm
    refine sum_bij (fun j _ => v*j) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
      have hl' := (Nat.div_lt_iff_lt_mul hv).mp hl
      have hu' := (Nat.le_div_iff_mul_le hv).mp hu
      rw [Nat.mul_comm j v] at hl' hu'
      exact mem_filter.mpr ⟨mem_Ioo.mpr (by omega),dvd_mul_right v j⟩
    · intro j _ k _ he
      exact Nat.eq_of_mul_eq_mul_left hv he
    · intro k hk
      obtain ⟨hk',hdiv⟩ := mem_filter.mp hk
      obtain ⟨hl,hu⟩ := mem_Ioo.mp hk'
      have he := Nat.div_mul_cancel hdiv
      have hupper : k ≤ n-trim n-1 := by omega
      refine ⟨k/v,mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hv).mpr ?_,
        (Nat.le_div_iff_mul_le hv).mpr ?_⟩,Nat.mul_div_cancel' hdiv⟩
      · rwa [he]
      · rwa [he]
    · intro j _
      rfl

  have central_right_polynomial_eq_waves (n : ℕ) (gate : ℕ → Prop) (hn : 0 < n) (t : ℝ) :
      (∑ k ∈ centralIndices n, (frozenRight n gate k : ℂ)*phase ((k : ℝ)*t)) =
        ∑ i ∈ rightItems n gate, itemWeight i *
          wave (itemStep i) (trim n/itemStep i) ((n-trim n-1)/itemStep i) t := by
    let F (k : ℕ) := phase ((k : ℝ)*t)
    calc
      _ = ∑ k ∈ centralIndices n, ∑ i ∈ (rightItems n gate).filter (fun i => itemStep i ∣ k),
          itemWeight i*F k := by
        refine sum_congr rfl fun k hk => ?_
        obtain ⟨hk₁,hk₂⟩ := mem_Ioo.mp hk
        rw [frozenRight_eq_step_rows n k gate hn hk₁ (by omega)]
        push_cast
        unfold rightItems
        simp only [selectedPrimes,sum_filter,sum_sigma,itemStep,itemWeight,F,sum_mul]
        refine sum_congr rfl fun b _ => ?_
        by_cases hb : b.Prime ∧ ¬b ∣ n
        · simp only [ite_eq_left hb,sum_mul]
          refine sum_congr rfl fun d _ => ?_
          by_cases hg : gate (d*b) <;> by_cases hd : d*b ∣ k <;> simp [hg,hd]
        · simp [hb]
      _ = ∑ i ∈ rightItems n gate, ∑ k ∈ (centralIndices n).filter (fun k => itemStep i ∣ k),
          itemWeight i*F k := by simp only [sum_filter]; rw [sum_comm]
      _ = _ := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_central_multiples n (itemStep i) (itemStep_bounds hi).1]
        rw [wave,mul_sum]

  let nonresBasePolynomial (S : Finset (Sigma (fun _ : ℕ => ℕ))) (step lo hi : (Sigma (fun _ : ℕ => ℕ)) → ℕ) (weight : (Sigma (fun _ : ℕ => ℕ)) → ℂ)
      (n B H : ℕ) (t : ℝ) : ℂ :=
    ∑ i ∈ cutCenters B, (arc n H i).indicator (fun x =>
      ∑ j ∈ S.filter (fun j => ¬i.1 ∣ step j), weight j*wave (step j) (lo j) (hi j) x) t

  let centralShift (n : ℕ) (A : ℕ → ℂ) (t : ℝ) : ℂ :=
    (∑ m ∈ centralIndices n, A m*phase ((m : ℝ)*t))*phase (-(n : ℝ)*t)

  let frozenMinor (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) : ℂ :=
    ∫ t : ℝ in 0..1, (wide n (cutoffB n) (cutoffH n))ᶜ.indicator (fun x =>
      (∑ m ∈ centralIndices n, A m*phase ((m : ℝ)*x)) *
      (∑ k ∈ centralIndices n, (frozenRight n gate k : ℂ)*phase ((k : ℝ)*x)) *
      phase (-(n : ℝ)*x)) t

  let continuumInput (n : ℕ) (gate : ℕ → Prop) (t : ℝ) : ℂ :=
    ∑ i ∈ rightItems n gate, itemWeight i *
      wave (itemStep i) (trim n/itemStep i) ((n-trim n-1)/itemStep i) t

  let nonresonantPolynomial (n : ℕ) (gate : ℕ → Prop) (t : ℝ) : ℂ :=
    nonresBasePolynomial (rightItems n gate) itemStep
      (fun i => trim n/itemStep i) (fun i => (n-trim n-1)/itemStep i) itemWeight
      n (cutoffB n) (cutoffH n) t

  have centralShift_parseval (n : ℕ) (A : ℕ → ℂ) :
      (∫ t : ℝ in 0..1, ‖centralShift n A t‖^2) = ∑ m ∈ centralIndices n, ‖A m‖^2 := by
    let At (m : ℕ) := if m ∈ centralIndices n then A m else 0
    have hI : centralIndices n ⊆ range (n+1) := by
      intro m hm
      have hh := (mem_Ioo.mp hm).2
      exact mem_range.mpr (by omega)
    have hfil : (range (n+1)).filter (fun m => m ∈ centralIndices n) = centralIndices n := by
      ext m
      exact ⟨fun hm => (mem_filter.mp hm).2, fun hm => mem_filter.mpr ⟨hI hm,hm⟩⟩
    have hs : centralShift n A = shiftedPolynomial n At := by
      funext t
      rw [shiftedPolynomial_eq]
      unfold centralShift plainPolynomial
      congr 1
      rw [← hfil,sum_filter]
      refine sum_congr rfl fun m _ => ?_
      by_cases hm : m ∈ centralIndices n <;> simp [At,hm]
    rw [hs, shiftedPolynomial_parseval, ← hfil, sum_filter]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : m ∈ centralIndices n <;> simp [At,hm]

  have bound_weight_by_step (n : ℕ) (gate : ℕ → Prop) (hn : 0 < n) (v : ℕ) :
      ∑ i ∈ (rightItems n gate).filter (fun i => itemStep i = v), ‖itemWeight i‖ ≤ logBudget n := by
    let S := (rightItems n gate).filter (fun i => itemStep i = v)
    have hS : S.card ≤ 1 := card_le_one_iff.mpr (by
      rintro ⟨b₁,d₁⟩ ⟨b₂,d₂⟩ hi hj
      obtain ⟨h₁,he₁⟩ := mem_filter.mp hi
      obtain ⟨h₂,he₂⟩ := mem_filter.mp hj
      obtain ⟨hb₁,hd₁⟩ := mem_sigma.mp h₁
      obtain ⟨hb₂,hd₂⟩ := mem_sigma.mp h₂
      obtain ⟨hbe,hde⟩ := selected_step_injective n hn hb₁ hb₂
        (mem_filter.mp hd₁).1 (mem_filter.mp hd₂).1 (he₁.trans he₂.symm)
      change b₁ = b₂ at hbe
      change d₁ = d₂ at hde
      subst b₂
      subst d₂
      rfl)
    have hroot : rootCut n ≤ n := by
      apply Nat.floor_le_of_le
      exact Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)
    have hbound (i : Σ _ : ℕ, ℕ) (hi : i ∈ S) : ‖itemWeight i‖ ≤ logBudget n := by
      obtain ⟨hb,hd⟩ := mem_sigma.mp (mem_filter.mp hi).1
      have hr := mem_Ioc.mp (mem_filter.mp hb).1
      have hpos := (mem_filter.mp hb).2.1.pos
      have hvM : ‖(vonMangoldt i.1 : ℂ)‖ ≤ logBudget n := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
        exact vonMangoldt_le_log.trans (log_le_logBudget hpos (hr.2.trans hroot))
      unfold itemWeight
      rw [norm_mul,norm_neg]
      exact (mul_le_mul_of_nonneg_right (norm_moebiusComplex_le_one i.2) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hvM)
    change ∑ i ∈ S, ‖itemWeight i‖ ≤ _
    calc
      _ ≤ ∑ _i ∈ S, logBudget n := sum_le_sum hbound
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (zero_le_one.trans (one_le_logBudget n))).trans_eq (one_mul _)

  have root_scale_le (n : ℕ) (hn : 2 ≤ n)
      (hlog : logBudget n ≤ (n : ℝ)^(1/1024 : ℝ)) :
      Real.sqrt (4*(cutoffH n : ℝ)*cutoffB n/n) ≤
        128*(n : ℝ)^(-(1/6) : ℝ)*(n : ℝ)^(1/1024 : ℝ) := by
    let X := (n : ℝ)^(1/1024 : ℝ)
    let U := (n : ℝ)^(1/3 : ℝ)
    have hn0 : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hB : (cutoffB n : ℝ) ≤ U := Nat.floor_le (by positivity)
    have hz : (Nat.log 2 (n+2) : ℝ) ≤ 4*X := (log2_le_four_log n hn).trans
      (mul_le_mul_of_nonneg_left ((log_le_logBudget hn0 le_rfl).trans hlog) (by norm_num))
    have hH : (cutoffH n : ℝ) ≤ 4096*U*X^2 := by
      delta cutoffH
      push_cast
      calc
        _ ≤ 256*U*(4*X)^2 := by gcongr
        _ = _ := by ring
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ 4*(4096*U*X^2)*U/n := by gcongr
      _ = 16384*((n : ℝ)^(-(1/3) : ℝ))*X^2 := by
        have hr : U*U/n = (n : ℝ)^(-(1/3) : ℝ) := by
          unfold U
          calc
            _ = (n : ℝ)^(1/3+1/3 : ℝ)/(n : ℝ)^(1 : ℝ) :=
              by rw [Real.rpow_one,Real.rpow_add hnR]
            _ = _ := by rw [← Real.rpow_sub hnR]; norm_num
        calc
          _ = 16384*(U*U/n)*X^2 := by ring
          _ = _ := by rw [hr]
      _ = _ := by
        change 16384*((n : ℝ)^(-(1/3) : ℝ))*X^2 = (128*(n : ℝ)^(-(1/6) : ℝ)*X)^2
        have hr : ((n : ℝ)^(-(1/6) : ℝ))^2 = (n : ℝ)^(-(1/3) : ℝ) := by
          rw [← Real.rpow_natCast,← Real.rpow_mul hnR.le]
          norm_num
        rw [mul_pow,mul_pow,hr]
        ring

  have root_energy_le (n : ℕ) (D : ℝ) (hn : 0 < n) (_hD : 0 ≤ D)
      (hlog : logBudget n ≤ (n : ℝ)^(1/1024 : ℝ))
      (hdiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ D*(n : ℝ)^(1/1024 : ℝ)) :
      Real.sqrt (∑ m ∈ centralIndices n, ‖lowCoefficients n m‖^2) ≤
        2*(n : ℝ)^(1/2 : ℝ)*D^2*((n : ℝ)^(1/1024 : ℝ))^3 := by
    let X := (n : ℝ)^(1/1024 : ℝ)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hI : centralIndices n ⊆ range (n+1) := by
      intro m hm
      have hh := (mem_Ioo.mp hm).2
      exact mem_range.mpr (by omega)
    have hbound (m : ℕ) (hm : m ∈ centralIndices n) : ‖lowCoefficients n m‖ ≤ D^2*X^3 := by
      have hm' : m ≤ n := by
        have hh := mem_range.mp (hI hm)
        omega
      unfold lowCoefficients
      rw [Complex.norm_real,Real.norm_eq_abs]
      refine (abs_lowBandCoefficient_le (cutoffU n) (lowCut n) m n hm' hn).trans ?_
      calc
        _ ≤ (D*X)^2*X :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv m hm') 2)
            ((log_le_logBudget hn le_rfl).trans hlog) (Real.log_nonneg (by exact_mod_cast hn)) (sq_nonneg _)
        _ = _ := by ring
    have hcard : ((centralIndices n).card : ℝ) ≤ 4*(n : ℝ) := by
      have hh : (centralIndices n).card ≤ n+1 := (card_le_card hI).trans_eq (card_range _)
      have hR : ((centralIndices n).card : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast hh
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith only [hR,hn']
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ ∑ _m ∈ centralIndices n, (D^2*X^3)^2 := by
        exact sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hbound m hm) 2
      _ ≤ (4*(n : ℝ))*(D^2*X^3)^2 := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = _ := by
        change 4*(n : ℝ)*(D^2*X^3)^2 = (2*(n : ℝ)^(1/2 : ℝ)*D^2*X^3)^2
        have hr : ((n : ℝ)^(1/2 : ℝ))^2 = (n : ℝ) := by
          rw [← Real.rpow_natCast,← Real.rpow_mul hnR.le]
          norm_num
        simp only [mul_pow,hr]
        ring

  let FrozenNonresBound : Prop := ∀ (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ),
      0 < n → 2*cutoffH n*cutoffB n < n → 2*cutoffH n*middleStepBound n ≤ n →
      ‖∫ t : ℝ in 0..1, centralShift n A t*nonresonantPolynomial n gate t‖ ≤
        2*logBudget n*((middleStepBound n : ℝ)+cutoffB n)*(1+Real.log (cutoffB n))*
          Real.sqrt (4*(cutoffH n : ℝ)*cutoffB n/n)*Real.sqrt (∑ m ∈ centralIndices n, ‖A m‖^2)

  have frozen_nonresonant_o_linear_using (estimate : FrozenNonresBound)
      (gate : ℕ → ℕ → Prop) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ n : ℕ in atTop,
        ‖∫ t : ℝ in 0..1, centralShift n (lowCoefficients n) t*nonresonantPolynomial n (gate n) t‖ ≤ ε*n := by
    obtain ⟨D,hD,hdiv⟩ := divisor_envelope
    have hD0 := (show (0 : ℝ) ≤ 1 by norm_num).trans hD
    let C := 1024*D^2
    have hlimit : Tendsto (fun n : ℕ => C*(n : ℝ)^(-(1/16) : ℝ)) atTop (𝓝 0) := by
      have hbase := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/16 by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [Function.comp_def,mul_zero] using tendsto_const_nhds.mul hbase
    filter_upwards [eventually_ge_atTop 2, eventually_middle_width, eventually_log_budget_le,
      hlimit.eventually_lt_const hε] with n hn hwidth hlog hεn
    have hn0 : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hBV : cutoffB n ≤ middleStepBound n := by
      have hBR : cutoffB n ≤ rootCut n :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
      have hU1 : 1 ≤ cutoffU n := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
      unfold middleStepBound
      exact hBR.trans (by simpa only [one_mul] using Nat.mul_le_mul_right (rootCut n) hU1)
    have hw0 : 2*cutoffH n*cutoffB n < n := by
      have hh := Nat.mul_le_mul_left (16*cutoffH n) hBV
      have hl := hh.trans hwidth
      have he : 16*cutoffH n*cutoffB n = 8*(2*cutoffH n*cutoffB n) := by ring
      rw [he] at hl
      omega
    have hw1 : 2*cutoffH n*middleStepBound n ≤ n := by
      have he : 16*cutoffH n*middleStepBound n = 8*(2*cutoffH n*middleStepBound n) := by ring
      rw [he] at hwidth
      omega
    have hBV' : (middleStepBound n : ℝ)+cutoffB n ≤ 2*(n : ℝ)^(9/16 : ℝ) := by
      have hb : (cutoffB n : ℝ) ≤ middleStepBound n := by exact_mod_cast hBV
      linarith only [hb,middleStepBound_le_power n hn0]
    have hB0 : 0 < cutoffB n := (cuts_ordered n hn0).1
    have hblog : 1+Real.log (cutoffB n) ≤ (n : ℝ)^(1/1024 : ℝ) := by
      have hBN : (cutoffB n : ℝ) ≤ n :=
        (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hn1 (by norm_num))
      have hBbig : (cutoffB n : ℝ) ≤ (n : ℝ)+2 := by linarith only [hBN]
      have hlogBn := Real.log_le_log (by exact_mod_cast hB0) hBbig
      exact (show 1+Real.log (cutoffB n) ≤ logBudget n from by unfold logBudget; linarith only [hlogBn]).trans hlog
    let X := (n : ℝ)^(1/1024 : ℝ)
    have hbnd := estimate n (gate n) (lowCoefficients n) hn0 hw0 hw1
    refine hbnd.trans ?_
    calc
      _ ≤ 2*X*(2*(n : ℝ)^(9/16 : ℝ))*X*(128*(n : ℝ)^(-(1/6) : ℝ)*X)*
          (2*(n : ℝ)^(1/2 : ℝ)*D^2*X^3) := by
        gcongr
        · exact root_scale_le n hn hlog
        · exact root_energy_le n D hn0 hD0 hlog (hdiv n)
      _ = C*(n : ℝ)^(43/48+6/1024 : ℝ) := by
        have hpow (p q : ℝ) : (n : ℝ)^p*(n : ℝ)^q = (n : ℝ)^(p+q) := (Real.rpow_add hnR p q).symm
        have hx : X^6 = (n : ℝ)^(6/1024 : ℝ) := by
          unfold X
          rw [← Real.rpow_natCast,← Real.rpow_mul hnR.le]
          norm_num
        calc
          _ = C*((n : ℝ)^(9/16 : ℝ)*((n : ℝ)^(-(1/6) : ℝ)*(n : ℝ)^(1/2 : ℝ)))*X^6 := by unfold C; ring
          _ = _ := by rw [hpow,hpow,hx,mul_assoc,hpow]; norm_num
      _ ≤ C*(n : ℝ)^(15/16 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by unfold C; positivity)
      _ = (C*(n : ℝ)^(-(1/16) : ℝ))*n := by
        rw [show (n : ℝ)^(15/16 : ℝ) = (n : ℝ)^(-(1/16) : ℝ)*n by
          calc
            _ = (n : ℝ)^(-(1/16) : ℝ)*(n : ℝ)^(1 : ℝ) := by rw [← Real.rpow_add hnR]; norm_num
            _ = _ := by rw [Real.rpow_one]]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hεn.le hnR.le

  let resonantSet (n d : ℕ) : Set ℝ := {x | ∃ q a : ℕ, 1 ≤ q ∧ q ∣ d ∧ a ≤ q ∧ a.Coprime q ∧
    |x-(a : ℝ)/q| ≤ (cutoffH n : ℝ)/((q : ℝ)*n)}

  let residualPolynomial (n : ℕ) (gate : ℕ → Prop) (t : ℝ) : ℂ :=
    ∑ i ∈ rightItems n gate, itemWeight i*(resonantSet n i.2)ᶜ.indicator
      (wave (itemStep i) (trim n/itemStep i) ((n-trim n-1)/itemStep i)) t

  have denominators_le {n : ℕ} (hn : 0 < n) : cutoffU n ≤ cutoffB n := by
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))

  have resonantSet_subset_wide (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (hU : d ≤ cutoffU n) :
      resonantSet n d ⊆ wide n (cutoffB n) (cutoffH n) := by
    intro t ht
    obtain ⟨q,a,hq,hdvd,ha,hcp,hβ⟩ := ht
    exact ⟨q,a,hq,(Nat.le_of_dvd hd hdvd).trans (hU.trans (denominators_le hn)),ha,hcp,hβ⟩

  have resonance_on_arc {n : ℕ} {gate : ℕ → Prop} (hn : 0 < n)
      (hwidth : 2*cutoffH n*cutoffB n < n) {i c : Σ _ : ℕ, ℕ}
      (hi : i ∈ rightItems n gate) (hc : c ∈ cutCenters (cutoffB n))
      {t : ℝ} (ht : t ∈ arc n (cutoffH n) c) :
      t ∈ resonantSet n i.2 ↔ c.1 ∣ itemStep i := by
    obtain ⟨hb,hd⟩ := mem_sigma.mp hi
    have hd' := mem_Icc.mp (mem_filter.mp hd).1
    have hbp := (mem_filter.mp hb).2.1
    have hb' := mem_Ioc.mp (mem_filter.mp hb).1
    have hdenom := middle_resonant_denominators hn hb'.1 hbp hd'.1 hd'.2
    constructor
    · rintro ⟨q,a,hq,hdiv,ha,hcp,hβ⟩
      let ca : Sigma (fun _ : ℕ => ℕ) := ⟨q,a⟩
      have hqB := (Nat.le_of_dvd hd'.1 hdiv).trans (hd'.2.trans (denominators_le hn))
      have hca : ca ∈ cutCenters (cutoffB n) :=
        mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq,hqB⟩,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha),hcp⟩⟩
      have he : ca = c := by
        by_contra hne
        exact Set.disjoint_left.mp (arcs_disjoint hn hwidth hca hc hne) hβ ht
      have he' : q = c.1 := congrArg Sigma.fst he
      have hh : c.1 ∣ i.2 := he' ▸ hdiv
      exact hh.trans (dvd_mul_right _ _)
    · intro hcdiv
      obtain ⟨hc₀,hca⟩ := mem_sigma.mp hc
      have hq := mem_Icc.mp hc₀
      obtain ⟨ha,hcp⟩ := mem_filter.mp hca
      have hmem : c.1 ∈ i.2.divisors := by
        rw [← hdenom]
        exact mem_filter.mpr ⟨hc₀,hcdiv⟩
      exact ⟨c.1,c.2,hq.1,Nat.dvd_of_mem_divisors hmem,
        Nat.le_of_lt_succ (mem_range.mp ha),hcp,ht⟩

  have residual_polynomial_split (n : ℕ) (gate : ℕ → Prop) (hn : 0 < n)
      (hwidth : 2*cutoffH n*cutoffB n < n) (t : ℝ) :
      residualPolynomial n gate t =
        (wide n (cutoffB n) (cutoffH n))ᶜ.indicator (continuumInput n gate) t+
          nonresonantPolynomial n gate t := by
    let B := cutoffB n
    let H := cutoffH n
    let S := rightItems n gate
    let wv (i : Sigma (fun _ : ℕ => ℕ)) := wave (itemStep i) (trim n/itemStep i) ((n-trim n-1)/itemStep i)
    let K (c : Sigma (fun _ : ℕ => ℕ)) (x : ℝ) :=
      ∑ i ∈ S.filter (fun i => ¬c.1 ∣ itemStep i), itemWeight i*wv i x
    have hnr : nonresonantPolynomial n gate t =
        ∑ c ∈ cutCenters B, (arc n H c).indicator (K c) t := rfl
    rw [hnr]
    by_cases ht : t ∈ wide n B H
    · have hh := ht
      rw [wide_eq_arcs] at hh
      obtain ⟨c,hc,hct⟩ := by simpa only [Set.mem_iUnion] using hh
      have hsum : (∑ a ∈ cutCenters B, (arc n H a).indicator (K a) t) = K c t := by
        rw [sum_eq_single_of_mem c hc,Set.indicator_of_mem hct]
        intro a ha hne
        refine Set.indicator_of_notMem ?_ _
        intro hat
        exact Set.disjoint_left.mp (arcs_disjoint hn hwidth ha hc hne) hat hct
      have ht' : t ∉ (wide n B H)ᶜ := not_not_intro ht
      rw [hsum,Set.indicator_of_notMem ht',zero_add]
      unfold residualPolynomial K
      rw [sum_filter]
      refine sum_congr rfl fun i hi => ?_
      have hiff := resonance_on_arc hn hwidth hi hc hct
      by_cases hv : c.1 ∣ itemStep i
      · have hnot : t ∉ (resonantSet n i.2)ᶜ := by exact not_not_intro (hiff.mpr hv)
        simp [Set.indicator_of_notMem hnot,hv]
      · have hin : t ∈ (resonantSet n i.2)ᶜ := fun h => hv (hiff.mp h)
        simp [Set.indicator_of_mem hin,hv,wv]
    · have hsum : (∑ a ∈ cutCenters B, (arc n H a).indicator (K a) t) = 0 := by
        refine sum_eq_zero fun c hc => Set.indicator_of_notMem ?_ _
        intro hct
        apply ht
        rw [wide_eq_arcs]
        exact Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr ⟨hc,hct⟩⟩
      have ht' : t ∈ (wide n B H)ᶜ := ht
      rw [hsum,Set.indicator_of_mem ht',add_zero]
      unfold residualPolynomial continuumInput
      refine sum_congr rfl fun i hi => ?_
      have hd := mem_Icc.mp (mem_filter.mp (mem_sigma.mp hi).2).1
      have hh := resonantSet_subset_wide n i.2 hn hd.1 hd.2
      have hin : t ∈ (resonantSet n i.2)ᶜ := fun h => ht (hh h)
      rw [Set.indicator_of_mem hin]

  let longGate (n v : ℕ) : Prop := ¬v ≤ maximumStep n

  have residual_bound_of_child (h : longResonantTerm) {ε : ℝ} (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, Even n →
        |(∫ t : ℝ in 0..1, centralShift n (lowCoefficients n) t*
          residualPolynomial n (longGate n) t).re| ≤ ε*n := by
    unfold longResonantTerm at h
    obtain ⟨N,hN⟩ := h ε hε
    refine ⟨N,fun n hn he => ?_⟩
    have raw := hN n hn he
    have hA (m : ℕ) (t : ℝ) :
        lowCoefficients n m*phase ((m : ℝ)*t)*phase (-(n : ℝ)*t) =
          (∑ c ∈ m.divisors with cutoffU n < c ∧ c ≤ lowCut n ∧ cutoffU n < m/c,
            (∑ s ∈ c.divisors with cutoffU n < s, (μ s : ℂ))*(vonMangoldt (m/c) : ℂ))*
            (Real.fourierChar (((m : ℝ)-n)*t) : ℂ) := by
      rw [mul_assoc,← phase_add]
      have heq : (m : ℝ)*t + -(n : ℝ)*t = ((m : ℝ)-n)*t := by ring
      rw [heq]
      unfold lowCoefficients lowBandCoefficient lowMoebiusWeight
      push_cast
      rfl
    have hshift (t : ℝ) : centralShift n (lowCoefficients n) t =
        ∑ m ∈ centralIndices n,
          (∑ c ∈ m.divisors with cutoffU n < c ∧ c ≤ lowCut n ∧ cutoffU n < m/c,
            (∑ s ∈ c.divisors with cutoffU n < s, (μ s : ℂ))*(vonMangoldt (m/c) : ℂ))*
            (Real.fourierChar (((m : ℝ)-n)*t) : ℂ) := by
      unfold centralShift
      rw [sum_mul]
      exact sum_congr rfl fun m _ => hA m t
    simp_rw [hshift]
    have hwave (v l r : ℕ) : wave v l r =
        fun x => ∑ j ∈ Ioc l r, Complex.exp ((↑((2 : ℝ)*Real.pi*((↑(v*j) : ℝ)*x)) : ℂ)*Complex.I) := rfl
    simp only [centralIndices,trim,rootCut,residualPolynomial,rightItems,selectedPrimes,itemWeight,
      itemStep,longGate,resonantSet,hwave,
      Real.fourierChar_apply,sum_sigma,not_le,cutoffH_eq,maximumStep_eq,lowCut_eq,cofactorCap_eq,cutoffU_eq,cutoffB_eq] at raw ⊢
    convert raw using 4

  have nonres_integrable (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) :
      IntervalIntegrable (fun t => centralShift n A t*nonresonantPolynomial n gate t) volume 0 1 := by
    unfold nonresonantPolynomial nonresBasePolynomial
    have h : (fun t => centralShift n A t *
        ∑ i ∈ cutCenters (cutoffB n), (arc n (cutoffH n) i).indicator (fun x =>
          ∑ j ∈ (rightItems n gate).filter (fun j => ¬i.1 ∣ itemStep j),
          itemWeight j*wave (itemStep j) (trim n/itemStep j) ((n-trim n-1)/itemStep j) x) t) =
        ∑ i ∈ cutCenters (cutoffB n), (arc n (cutoffH n) i).indicator (fun x =>
          centralShift n A x * ∑ j ∈ (rightItems n gate).filter (fun j => ¬i.1 ∣ itemStep j),
          itemWeight j*wave (itemStep j) (trim n/itemStep j) ((n-trim n-1)/itemStep j) x) := by
      funext t
      simp only [Finset.sum_apply,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases ht : t ∈ arc n (cutoffH n) i
      · rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht,mul_sum]
      · rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem ht,mul_zero]
    rw [h]
    exact IntervalIntegrable.sum _ fun i _ => indicator_intervalIntegrable
      (by unfold centralShift wave phase; fun_prop) (arc_measurable n (cutoffH n) i)

  have residual_integral_split (n : ℕ) (gate : ℕ → Prop) (A : ℕ → ℂ) (hn : 0 < n)
      (hwidth : 2*cutoffH n*cutoffB n < n) :
      (∫ t : ℝ in 0..1, centralShift n A t*residualPolynomial n gate t) = frozenMinor n gate A +
        ∫ t : ℝ in 0..1, centralShift n A t*nonresonantPolynomial n gate t := by
    let f (t : ℝ) := centralShift n A t*continuumInput n gate t
    let g (t : ℝ) := centralShift n A t*nonresonantPolynomial n gate t
    let D := (wide n (cutoffB n) (cutoffH n))ᶜ
    have heq : (fun t => centralShift n A t*residualPolynomial n gate t) = fun t => D.indicator f t+g t := by
      funext t
      rw [residual_polynomial_split n gate hn hwidth,mul_add]
      by_cases ht : t ∈ D <;> simp [ht,f,g,D]
    have hI : (∫ t in (0 : ℝ)..1, D.indicator f t) = frozenMinor n gate A := by
      unfold frozenMinor
      apply intervalIntegral.integral_congr
      intro t _
      by_cases ht : t ∈ (wide n (cutoffB n) (cutoffH n))ᶜ
      · rw [Set.indicator_of_mem (show t ∈ D from ht),Set.indicator_of_mem ht]
        unfold f continuumInput centralShift
        rw [← central_right_polynomial_eq_waves n gate hn]
        ring
      · rw [Set.indicator_of_notMem (show t ∉ D from ht),Set.indicator_of_notMem ht]
    have hf : IntervalIntegrable (D.indicator f) volume 0 1 :=
      indicator_intervalIntegrable (by unfold f centralShift continuumInput wave phase; fun_prop)
        (wide_measurable ..).compl
    have hg : IntervalIntegrable g volume 0 1 := nonres_integrable n gate A
    rw [heq,intervalIntegral.integral_add hf hg,hI]

  have frozen_estimate_from_child (h : longNonresonantTerm) : FrozenNonresBound := by
    unfold FrozenNonresBound
    intro n gate A hn hw hstepWidth
    have hnum (q : ℕ) : numSet q = (Icc 0 q).filter (fun a => a.Coprime q) := by
      ext x
      simp [numSet]
    have hf : Continuous (centralShift n A) := by unfold centralShift phase; fun_prop
    have hraw := h (rightItems n gate) itemStep (fun i => trim n/itemStep i)
      (fun i => (n-trim n-1)/itemStep i) itemWeight n (cutoffB n) (cutoffH n) (middleStepBound n)
      (logBudget n) (centralShift n A) hn (cuts_ordered n hn).1 (zero_le_one.trans (one_le_logBudget n))
      hw hstepWidth (fun _ hi => itemStep_bounds hi) (fun v _ => bound_weight_by_step n gate hn v) hf
    rw [← centralShift_parseval n A]
    simpa only [nonresonantPolynomial,nonresBasePolynomial,
      cutCenters,sum_sigma,hnum,arc,Real.fourierChar_apply,wave,phase] using hraw

  let fullLongSaving : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
    |(frozenMinor n (longGate n) (lowCoefficients n)).re| ≤ ε*n

  have combine_children (hN : longNonresonantTerm) (hR : longResonantTerm) : fullLongSaving := by
    intro ε hε
    have hε2 : 0 < ε/2 := by positivity
    obtain ⟨N,hR'⟩ := residual_bound_of_child hR hε2
    obtain ⟨M,hN'⟩ := eventually_atTop.mp (frozen_nonresonant_o_linear_using
      (frozen_estimate_from_child hN) longGate hε2)
    obtain ⟨K,hwidth⟩ := eventually_atTop.mp eventually_middle_width
    refine ⟨max 2 (max N (max M K)),fun n hn he => ?_⟩
    have hn0 : 0 < n := by omega
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hBV : cutoffB n ≤ middleStepBound n := by
      have hBR : cutoffB n ≤ rootCut n :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))
      have hU : 1 ≤ cutoffU n := Nat.le_floor (Real.one_le_rpow hnR (by norm_num))
      exact hBR.trans (by simpa only [middleStepBound,one_mul] using Nat.mul_le_mul_right (rootCut n) hU)
    have hw : 2*cutoffH n*cutoffB n < n := by
      have hh := (Nat.mul_le_mul_left (16*cutoffH n) hBV).trans (hwidth n (by omega))
      have eq : 16*cutoffH n*cutoffB n = 8*(2*cutoffH n*cutoffB n) := by ring
      rw [eq] at hh
      omega
    have hsplit := residual_integral_split n (longGate n) (lowCoefficients n) hn0 hw
    have hleft := hR' n (by omega) he
    have hright := hN' n (by omega)
    let L := (∫ t : ℝ in 0..1, centralShift n (lowCoefficients n) t*residualPolynomial n (longGate n) t)
    let R := (∫ t : ℝ in 0..1, centralShift n (lowCoefficients n) t*nonresonantPolynomial n (longGate n) t)
    have heq : frozenMinor n (longGate n) (lowCoefficients n) = L-R := by
      exact eq_sub_iff_add_eq.mpr hsplit.symm
    have hpoint : |R.re| ≤ ε/2*n := (Complex.abs_re_le_norm _).trans hright
    rw [heq,Complex.sub_re]
    exact (abs_sub _ _).trans (by linarith only [hleft,hpoint])

  let rawLeft (n m : ℕ) : ℝ :=
    ∑ a ∈ m.divisors with cutoffU n < a ∧ a ≤ lowCut n ∧ max (cutoffU n) 0 < m/a ∧ m/a ≤ n,
      (∑ d ∈ a.divisors with cutoffU n < d, (μ d : ℝ))*vonMangoldt (m/a)

  have rawLeft_eq_low {n m : ℕ} (hm : m ≤ n) : (rawLeft n m : ℂ) = lowCoefficients n m := by
    unfold rawLeft lowCoefficients lowBandCoefficient lowMoebiusWeight
    have h (a : ℕ) : m/a ≤ n := (Nat.div_le_self ..).trans hm
    simp only [max_eq_left (Nat.zero_le _),h,and_true]

  let rawTarget : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    |(∫ t : ℝ in 0..1, (wide n (cutoffB n) (cutoffH n))ᶜ.indicator (fun x =>
      (∑ m ∈ centralIndices n, (rawLeft n m : ℂ)*phase ((m : ℝ)*x)) *
      (∑ k ∈ centralIndices n, (frozenRight n (longGate n) k : ℂ)*phase ((k : ℝ)*x)) *
      phase (-(n : ℝ)*x)) t).re| ≤ ε*(n : ℝ)

  have raw_of_full (h : fullLongSaving) : rawTarget := by
    intro ε hε
    obtain ⟨N,hN⟩ := h ε hε
    refine ⟨N,fun n hn he => ?_⟩
    have hleft (t : ℝ) : (∑ m ∈ centralIndices n, (rawLeft n m : ℂ)*phase ((m : ℝ)*t)) =
        ∑ m ∈ centralIndices n, lowCoefficients n m*phase ((m : ℝ)*t) := by
      refine sum_congr rfl fun m hm => ?_
      have hh := (mem_Ioo.mp hm).2
      rw [rawLeft_eq_low (by omega : m ≤ n)]
    simp_rw [hleft]
    exact hN n hn he

  intro e F D L R P ε hε
  have he : e = phase := rfl
  have hD (n : ℕ) : D n = wide n (cutoffB n) (cutoffH n) := rfl
  have hL (n : ℕ) : L n = rawLeft n := rfl
  have hR (n : ℕ) : R n = frozenRight n (longGate n) := by
    funext k
    simp only [R,F,frozenRight,longGate,rootCut,maximumStep_eq,cofactorCap_eq,cutoffU_eq,cutoffB_eq,upperCut_eq]
  have hP (n : ℕ) (a : ℕ → ℝ) (t : ℝ) : P n a t =
      ∑ m ∈ centralIndices n, (a m : ℂ)*phase ((m : ℝ)*t) := rfl
  simp_rw [hP,hD,hL,hR,he]
  exact raw_of_full (combine_children hNon hRes) ε hε
