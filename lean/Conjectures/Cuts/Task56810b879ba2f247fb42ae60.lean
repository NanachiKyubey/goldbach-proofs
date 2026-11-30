import Mathlib
import Conjectures.Goldbach.MajorArcAbelApproximation
import Conjectures.Goldbach.SqrtArcSeparationScale

section
open Finset MeasureTheory
namespace SqrtBandDistanceTransfer


noncomputable abbrev radius (n H q : ℕ) : ℝ := (H : ℝ) / ((q : ℝ) * (n : ℝ))
noncomputable abbrev center (i : ℕ × ℕ) : ℝ := (i.2 : ℝ) / (i.1 : ℝ)

noncomputable def arc (n H : ℕ) (i : ℕ × ℕ) : Set ℝ :=
  {t | |t - center i| ≤ radius n H i.1}


noncomputable def cap (n C H : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ C ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * (n : ℝ))}

theorem arc_eq_Icc (n H : ℕ) (i : ℕ × ℕ) :
    arc n H i = Set.Icc (center i - radius n H i.1) (center i + radius n H i.1) := by
  ext t
  change |t - center i| ≤ radius n H i.1 ↔ _
  rw [abs_le, Set.mem_Icc]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

theorem measurable_arc (n H : ℕ) (i : ℕ × ℕ) : MeasurableSet (arc n H i) := by
  rw [arc_eq_Icc]
  exact measurableSet_Icc



private theorem eq_of_common_point {n B H : ℕ} {i j : ℕ × ℕ} {t : ℝ}
    (hsep : 2 * H * B < n)
    (hi : 1 ≤ i.1) (hj : 1 ≤ j.1) (hiB : i.1 ≤ B) (hjB : j.1 ≤ B)
    (hci : i.2.Coprime i.1) (hcj : j.2.Coprime j.1)
    (hti : t ∈ arc n H i) (htj : t ∈ arc n H j) : i = j := by
  obtain ⟨q, a⟩ := i
  obtain ⟨r, b⟩ := j
  change |t - (a : ℝ) / q| ≤ radius n H q at hti
  change |t - (b : ℝ) / r| ≤ radius n H r at htj
  have hq : 0 < (q : ℝ) := by exact_mod_cast hi
  have hr : 0 < (r : ℝ) := by exact_mod_cast hj
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsmall : H * r + H * q < n := by
    nlinarith only [hsep, Nat.mul_le_mul_left H hiB, Nat.mul_le_mul_left H hjB]
  have hradii : radius n H q + radius n H r < 1 / ((q : ℝ) * r) := calc
    _ = ((H : ℝ) * r + H * q) / (q * r * n) := by dsimp [radius]; field_simp
    _ < (n : ℝ) / (q * r * n) :=
      (div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast hsmall)
    _ = 1 / ((q : ℝ) * r) := by field_simp
  have hcross : a * r = b * q := by
    by_contra hne
    have hdist : 1 / ((q : ℝ) * r) ≤ |(a : ℝ) / q - b / r| := by
      rw [show (a : ℝ) / q - b / r = (a * r - b * q) / (q * r) by field_simp,
        abs_div, abs_of_pos (mul_pos hq hr)]
      apply (div_le_div_iff_of_pos_right (mul_pos hq hr)).mpr
      rcases lt_or_gt_of_ne hne with hab | hba
      · have hgap : (a : ℝ) * r + 1 ≤ b * q := by exact_mod_cast Nat.succ_le_of_lt hab
        linarith [neg_le_abs ((a : ℝ) * r - b * q)]
      · have hgap : (b : ℝ) * q + 1 ≤ a * r := by exact_mod_cast Nat.succ_le_of_lt hba
        linarith [le_abs_self ((a : ℝ) * r - b * q)]
    have htriangle := abs_sub_le ((a : ℝ) / q) t ((b : ℝ) / r)
    rw [abs_sub_comm ((a : ℝ) / q) t] at htriangle
    linarith
  have hqr : q ∣ r := hci.symm.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left q b)
  have hrq : r ∣ q := hcj.symm.dvd_of_dvd_mul_left (hcross.symm ▸ dvd_mul_left r a)
  obtain rfl := Nat.dvd_antisymm hqr hrq
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hi hcross)


private theorem measurableDenominatorMask (n B H : ℕ) : MeasurableSet (cap n B H) := by
  have heq : cap n B H = ⋃ q : ℕ, ⋃ a : ℕ,
      (if 1 ≤ q ∧ q ≤ B ∧ a ≤ q ∧ a.Coprime q then
        {t : ℝ | |t - (a : ℝ)/q| ≤ (H : ℝ)/((q : ℝ)*n)} else ∅) := by
    ext t
    simp only [cap, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨q,a,hq,hqB,ha,hco,h⟩
      exact ⟨q, a, by rw [ite_eq_left ⟨hq, hqB, ha, hco⟩]; exact h⟩
    · rintro ⟨q,a,h⟩
      split at h
      · rename_i hx
        exact ⟨q,a,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2,h⟩
      · contradiction
  rw [heq]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro a
  split
  · exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  · exact MeasurableSet.empty

noncomputable def C₁ (n : ℕ) := ⌊(n : ℝ)^(1/3 : ℝ)⌋₊
noncomputable def C₂ (n : ℕ) := ⌊Real.sqrt (n : ℝ) / ((Nat.log 2 (n+2) : ℝ)^4)⌋₊
def width (n C : ℕ) := 256*C*(Nat.log 2 (n+2))^2
noncomputable def band (n : ℕ) := cap n (C₂ n) (width n (C₂ n)) \ cap n (C₁ n) (width n (C₁ n))
noncomputable def w (j : ℕ) : ℝ := if j.Prime then Real.log (j : ℝ) else 0
noncomputable def E (x : ℝ) := Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)
def pairs (n : ℕ) := ((range (n+1)).product (range (n+1))).filter (fun p => p.1+p.2 ≠ n)
def distance (n : ℕ) (p : ℕ × ℕ) := ((p.1 : ℤ) + p.2 - n).natAbs
noncomputable def mass (n k : ℕ) : ℝ :=
  ∑ p ∈ (pairs n).filter (fun p => distance n p = k), w p.1 * w p.2
noncomputable def off (n : ℕ) (t : ℝ) :=
  ∑ p ∈ pairs n, ((w p.1 * w p.2 : ℝ) : ℂ) * E (((p.1 : ℝ) + p.2 - n)*t)
noncomputable def cosine (k : ℕ) (t : ℝ) := Real.cos ((2*Real.pi*k)*t)
noncomputable def kernel (M : Set ℝ) (k : ℕ) := ∫ t in (0 : ℝ)..1, M.indicator (cosine k) t

theorem mass_nonneg (n k : ℕ) : 0 ≤ mass n k := by
  have hw (j : ℕ) : 0 ≤ w j := by unfold w; split <;> positivity
  exact sum_nonneg fun p _ => mul_nonneg (hw _) (hw _)

private theorem re_off (n : ℕ) (t : ℝ) :
    (off n t).re = ∑ k ∈ Icc 1 n, mass n k * cosine k t := by
  have hm : (↑(pairs n) : Set (ℕ × ℕ)).MapsTo (distance n) (↑(Icc 1 n) : Set ℕ) := by
    intro p hp
    obtain ⟨hprod, hne⟩ := mem_filter.mp (show p ∈ pairs n from hp)
    obtain ⟨ha, hb⟩ := mem_product.mp hprod
    have ha := mem_range.mp ha
    have hb := mem_range.mp hb
    apply mem_Icc.mpr
    unfold distance
    omega
  have phase (p : ℕ × ℕ) : (E (((p.1 : ℝ) + p.2 - n)*t)).re = cosine (distance n p) t := by
    let j : ℤ := (p.1 : ℤ) + p.2 - n
    change (E (((p.1 : ℝ) + p.2 - n)*t)).re = cosine j.natAbs t
    have hj : (j : ℝ) = (p.1 : ℝ) + p.2 - n := by simp [j]
    simp only [E, Complex.exp_ofReal_mul_I_re, cosine, ← hj]
    rcases Int.natAbs_eq j with h | h
    · have he := congrArg (fun z : ℤ => (z : ℝ)) h
      simp only [Int.cast_natCast] at he
      rw [he]; congr 1; ring
    · have he := congrArg (fun z : ℤ => (z : ℝ)) h
      simp only [Int.cast_neg, Int.cast_natCast] at he
      rw [he, show 2*Real.pi*(-(j.natAbs : ℝ)*t) = -((2*Real.pi*j.natAbs)*t) by ring, Real.cos_neg]
  simp only [off, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, phase]
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro k _
  unfold mass
  rw [sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

set_option maxHeartbeats 1000000 in

theorem off_eq_distance_sum (n : ℕ) (M : Set ℝ) (hM : MeasurableSet M) :
    (∫ t in (0 : ℝ)..1, M.indicator (off n) t).re = ∑ k ∈ Icc 1 n, mass n k * kernel M k := by
  have hi {V : Type} [NormedAddCommGroup V] {f : ℝ → V} (hf : Continuous f) :
      IntervalIntegrable (M.indicator f) volume 0 1 :=
    ⟨(hf.intervalIntegrable 0 1).1.indicator hM, (hf.intervalIntegrable 0 1).2.indicator hM⟩
  have hcont : Continuous (off n) := by
    unfold off
    exact continuous_finsetSum _ (fun p _ => by unfold E; fun_prop)
  change RCLike.re (∫ t in (0:ℝ)..1, M.indicator (off n) t) = _
  rw [← intervalIntegral.intervalIntegral_re (hi hcont)]
  have pt (t : ℝ) : RCLike.re (M.indicator (off n) t) =
      ∑ k ∈ Icc 1 n, mass n k * M.indicator (cosine k) t := by
    rw [RCLike.re_eq_complex_re]
    by_cases ht : t ∈ M
    · simpa only [Set.indicator_of_mem ht] using re_off n t
    · simp [Set.indicator_of_notMem ht]
  rw [intervalIntegral.integral_congr (fun t _ => pt t)]
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (hi (f := cosine k) (by unfold cosine; fun_prop)).const_mul (mass n k))]
  simp only [intervalIntegral.integral_const_mul, kernel]

theorem frozen_band_eq (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (band n).indicator (off n) t).re =
      ∑ k ∈ Icc 1 n, mass n k * kernel (band n) k :=
  off_eq_distance_sum _ _ ((measurableDenominatorMask _ _ _).diff (measurableDenominatorMask _ _ _))


def centers (C : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 C).product (range (C+1))).filter (fun i => i.2 ≤ i.1 ∧ i.2.Coprime i.1)

private theorem mem_centers {i : ℕ × ℕ} {C : ℕ} :
    i ∈ centers C ↔ 1 ≤ i.1 ∧ i.1 ≤ C ∧ i.2 ≤ i.1 ∧ i.2.Coprime i.1 := by
  constructor
  · intro hi
    obtain ⟨h,ha,hco⟩ := mem_filter.mp hi
    have hq := mem_Icc.mp (mem_product.mp h).1
    exact ⟨hq.1,hq.2,ha,hco⟩
  · rintro ⟨hq,hC,ha,hco⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hq,hC⟩,
      mem_range.mpr (Nat.lt_succ_of_le (ha.trans hC))⟩, ha, hco⟩

noncomputable def leftEnd (n H : ℕ) (i : ℕ × ℕ) := max 0 (center i - radius n H i.1)
noncomputable def rightEnd (n H : ℕ) (i : ℕ × ℕ) := min 1 (center i + radius n H i.1)
noncomputable def capSpectrum (n C H k : ℕ) : ℝ :=
  let z := 2*Real.pi*k
  ∑ i ∈ centers C, (Real.sin (z * rightEnd n H i) - Real.sin (z * leftEnd n H i)) / z

private theorem kernel_cap {n C H k : ℕ} (hsep : 2*H*C < n) (hk : 0 < k) :
    kernel (cap n C H) k = capSpectrum n C H k := by
  let S (i : ℕ × ℕ) := Set.Icc (leftEnd n H i) (rightEnd n H i)
  have hS (i : ℕ × ℕ) : S i = Set.Icc (0 : ℝ) 1 ∩ arc n H i := by
    rw [arc_eq_Icc, Set.Icc_inter_Icc]; rfl
  have hu : Set.Icc (0 : ℝ) 1 ∩ cap n C H = ⋃ i ∈ centers C, S i := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨ht, q,a,hq,hC,ha,hco,hd⟩
      exact ⟨(q,a), mem_centers.mpr ⟨hq,hC,ha,hco⟩, (hS _ ▸ ⟨ht,hd⟩ : t ∈ S (q,a))⟩
    · rintro ⟨i, hi, ht⟩
      rw [hS] at ht
      obtain ⟨hq,hC,ha,hco⟩ := mem_centers.mp hi
      exact ⟨ht.1,i.1,i.2,hq,hC,ha,hco,ht.2⟩
  have hdis : (↑(centers C) : Set (ℕ × ℕ)).PairwiseDisjoint S := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro t ht ht'
    rw [hS] at ht ht'
    obtain ⟨hi₁,hiC,_,hci⟩ := mem_centers.mp hi
    obtain ⟨hj₁,hjC,_,hcj⟩ := mem_centers.mp hj
    exact hij (eq_of_common_point hsep hi₁ hj₁ hiC hjC hci hcj ht.2 ht'.2)
  have hc : Continuous (cosine k) := by unfold cosine; fun_prop
  unfold kernel capSpectrum
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), ←integral_Icc_eq_integral_Ioc,
    setIntegral_indicator (measurableDenominatorMask _ _ _), hu,
    integral_biUnion_finset (centers C) (fun _ _ => measurableSet_Icc) hdis
      (fun i _ => hc.continuousOn.integrableOn_Icc)]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hq,_,ha,_⟩ := mem_centers.mp hi
  have hc1 : center i ≤ 1 := by
    apply (div_le_iff₀ (show 0 < (i.1:ℝ) by exact_mod_cast (show 0 < i.1 by omega))).mpr
    simpa using (show (i.2:ℝ) ≤ i.1 by exact_mod_cast ha)
  have hend : leftEnd n H i ≤ rightEnd n H i := by
    have h0 : 0 ≤ center i := by unfold center; positivity
    have hr : 0 ≤ radius n H i.1 := by unfold radius; positivity
    unfold leftEnd rightEnd
    exact (max_le h0 (by linarith)).trans (le_min hc1 (by linarith))
  change (∫ t in Set.Icc (leftEnd n H i) (rightEnd n H i), cosine k t) = _
  rw [integral_Icc_eq_integral_Ioc, ←intervalIntegral.integral_of_le hend]
  let z : ℝ := 2*Real.pi*k
  have hz : z ≠ 0 := by dsimp [z]; positivity
  apply (eq_div_iff hz).mpr
  change (∫ t in (leftEnd n H i)..(rightEnd n H i), Real.cos (z*t)) * z = _
  rw [mul_comm, intervalIntegral.mul_integral_comp_mul_left, integral_cos]

private theorem kernel_diff {A B : Set ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hBA : B ⊆ A) (k : ℕ) : kernel (A \ B) k = kernel A k - kernel B k := by
  have hc : Continuous (cosine k) := by unfold cosine; fun_prop
  have hi {D : Set ℝ} (hD : MeasurableSet D) : IntervalIntegrable (D.indicator (cosine k)) volume 0 1 :=
    ⟨(hc.intervalIntegrable 0 1).1.indicator hD,(hc.intervalIntegrable 0 1).2.indicator hD⟩
  unfold kernel
  rw [← intervalIntegral.integral_sub (hi ha) (hi hb)]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases htB : t ∈ B
  · simp [Set.indicator_of_mem htB, Set.indicator_of_mem (hBA htB),
      Set.indicator_of_notMem (show t ∉ A \ B from fun h => h.2 htB)]
  · by_cases htA : t ∈ A
    · simp [Set.indicator_of_mem htA, Set.indicator_of_notMem htB,
        Set.indicator_of_mem (show t ∈ A \ B from ⟨htA,htB⟩)]
    · simp [Set.indicator_of_notMem htA, Set.indicator_of_notMem htB,
        Set.indicator_of_notMem (show t ∉ A \ B from fun h => htA h.1)]


theorem eventually_explicit_band : ∃ N : ℕ, ∀ n ≥ N,
    (∫ t in (0:ℝ)..1, (band n).indicator (off n) t).re = ∑ k ∈ Icc 1 n, mass n k *
      (capSpectrum n (C₂ n) (width n (C₂ n)) k - capSpectrum n (C₁ n) (width n (C₁ n)) k) := by
  obtain ⟨N,hN⟩ := Conjectures.Goldbach.SqrtArcSeparationScale
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨hC,hsep⟩ := hN n hn
  change C₁ n < C₂ n at hC
  change 2 * width n (C₂ n) * C₂ n < n at hsep
  have hw : width n (C₁ n) ≤ width n (C₂ n) := by unfold width; gcongr
  have hs₁ : 2 * width n (C₁ n) * C₁ n < n := by apply lt_of_le_of_lt _ hsep; gcongr
  have hsub : cap n (C₁ n) (width n (C₁ n)) ⊆ cap n (C₂ n) (width n (C₂ n)) := by
    rintro t ⟨q,a,hq,hqC,ha,hco,hr⟩
    exact ⟨q,a,hq,hqC.trans hC.le,ha,hco,hr.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hw) (by positivity))⟩
  rw [frozen_band_eq]
  apply sum_congr rfl
  intro k hk
  have hk0 : 0 < k := (mem_Icc.mp hk).1
  rw [band, kernel_diff (measurableDenominatorMask _ _ _) (measurableDenominatorMask _ _ _) hsub,
    kernel_cap hsep hk0, kernel_cap hs₁ hk0]


theorem frozen_off_iff_explicit : (
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
      let L := Nat.log 2 (n+2)
      let C₁ := ⌊(n : ℝ)^(1/3 : ℝ)⌋₊
      let C₂ := ⌊Real.sqrt (n : ℝ) / (L : ℝ)^4⌋₊
      let width := fun C : ℕ => 256*C*L^2
      let cap := fun C H : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ C ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ)/q| ≤ (H : ℝ)/((q : ℝ)*n)}
      let w := fun j : ℕ => if j.Prime then Real.log (j : ℝ) else 0
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let R := Finset.range (n+1)
      let off := fun t : ℝ => ∑ p ∈ (R.product R).filter (fun p => p.1+p.2 ≠ n),
        ((w p.1 * w p.2 : ℝ) : ℂ) * E (((p.1 : ℝ) + p.2 - n) * t);
      -(ε * (n : ℝ)) ≤ (∫ t in (0 : ℝ)..1,
        (cap C₂ (width C₂) \ cap C₁ (width C₁)).indicator off t).re) ↔ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
    -(ε * (n : ℝ)) ≤ ∑ k ∈ Icc 1 n, mass n k *
      (capSpectrum n (C₂ n) (width n (C₂ n)) k - capSpectrum n (C₁ n) (width n (C₁ n)) k)) := by
  change (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
    -(ε * (n : ℝ)) ≤ (∫ t in (0:ℝ)..1, (band n).indicator (off n) t).re) ↔ _
  obtain ⟨G,hG⟩ := eventually_explicit_band
  constructor
  · intro h ε hε
    obtain ⟨N,hN⟩ := h ε hε
    refine ⟨max G N, fun n hn he => ?_⟩
    rw [← hG n ((le_max_left G N).trans hn)]
    exact hN n ((le_max_right G N).trans hn) he
  · intro h ε hε
    obtain ⟨N,hN⟩ := h ε hε
    refine ⟨max G N, fun n hn he => ?_⟩
    rw [hG n ((le_max_left G N).trans hn)]
    exact hN n ((le_max_right G N).trans hn) he





theorem cap_volume_le (n B H : ℕ) (hn : 0 < n) :
    volume (cap n B H) ≤ ENNReal.ofReal (4 * (H:ℝ) * B / n) := by
  have hcover : cap n B H ⊆ ⋃ q ∈ Finset.Icc 1 B, ⋃ a ∈ Finset.range (q+1), arc n H (q,a) := by
    rintro t ⟨q,a,hq,hqB,ha,_,ht⟩
    exact Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hq,hqB⟩,
      Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha),ht⟩⟩⟩⟩
  have hz : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ volume (⋃ q ∈ Finset.Icc 1 B, ⋃ a ∈ Finset.range (q+1), arc n H (q,a)) := measure_mono hcover
    _ ≤ ∑ q ∈ Finset.Icc 1 B, volume (⋃ a ∈ Finset.range (q+1), arc n H (q,a)) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ Finset.Icc 1 B, ENNReal.ofReal (4 * (H:ℝ) / n) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqR : (0:ℝ) < q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      have hqR1 : (1:ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      refine (measure_biUnion_finset_le _ _).trans ?_
      have harc (a : ℕ) : volume (arc n H (q,a)) = ENNReal.ofReal (2 * (H:ℝ) / (q*n)) := by
        rw [arc_eq_Icc, Real.volume_Icc]
        congr 1
        unfold radius
        push_cast
        ring
      simp_rw [harc]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a ha => by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      push_cast
      field_simp [hqR.ne',hz.ne']
      nlinarith only [mul_nonneg (show 0 ≤ (q:ℝ)-1 by linarith) (Nat.cast_nonneg H : (0:ℝ) ≤ H)]
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun q hq => by positivity)]
      congr 1
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      ring





theorem frozen_sqrt_band_volume (n : ℕ) (hn : 2 ≤ n) :
    let L := Nat.log 2 (n+2)
    let A := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
    let B := ⌊Real.sqrt (n:ℝ)/(L:ℝ)^4⌋₊
    let width := fun C : ℕ => 256*C*L^2
    volume (cap n B (width B) \ cap n A (width A)) ≤ ENNReal.ofReal (1024 / (L:ℝ)^6) := by
  dsimp only
  let L := Nat.log 2 (n+2)
  let B := ⌊Real.sqrt (n:ℝ)/(L:ℝ)^4⌋₊
  have hn0 : 0 < n := by omega
  have hL0 : 0 < L := Nat.log_pos (by decide) (by omega)
  have hL : (0:ℝ) < L := by exact_mod_cast hL0
  have hx : (0:ℝ) < n := by exact_mod_cast hn0
  have hB : (B : ℝ) ≤ Real.sqrt (n:ℝ)/(L:ℝ)^4 := Nat.floor_le (by positivity)
  refine ((measure_mono Set.sdiff_subset).trans (cap_volume_le n B (256*B*L^2) hn0)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  push_cast
  calc
    _ = 1024 * (B:ℝ)^2 * (L:ℝ)^2 / n := by ring
    _ ≤ 1024 * (Real.sqrt (n:ℝ)/(L:ℝ)^4)^2 * (L:ℝ)^2 / n := by gcongr
    _ = _ := by rw [div_pow, Real.sq_sqrt hx.le]; field_simp [hx.ne', hL.ne']; ring

private theorem pair_coords_le {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs n) :
    p.1 ≤ n ∧ p.2 ≤ n := by
  have h := (mem_filter.mp hp).1
  have h' := mem_product.mp h
  exact ⟨Nat.lt_succ_iff.mp (mem_range.mp h'.1), Nat.lt_succ_iff.mp (mem_range.mp h'.2)⟩

private theorem w_nonneg (a : ℕ) : 0 ≤ w a := by
  unfold w
  split_ifs <;> first | exact Real.log_natCast_nonneg a | exact le_rfl

private theorem w_le_log {a n : ℕ} (ha : a ≤ n) :
    w a ≤ Real.log (n : ℝ) := by
  by_cases hp : a.Prime
  · rw [w, ite_eq_left hp]
    exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast ha)
  · rw [w, ite_eq_right hp]
    exact Real.log_natCast_nonneg n

private theorem distance_fiber_card_le (n k : ℕ) :
    ((pairs n).filter (fun p => distance n p = k)).card ≤ 2 * (n+1) := by
  let tag (p : ℕ × ℕ) : ℕ × Bool := (p.1, decide (n ≤ p.1 + p.2))
  calc
    _ ≤ ((range (n+1)).product (univ : Finset Bool)).card := by
      apply card_le_card_of_injOn tag
      · intro p hp
        have hp' := (mem_filter.mp (mem_coe.mp hp)).1
        exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (pair_coords_le hp').1), mem_univ _⟩
      · intro p hp p' hp' heq
        have hfirst : p.1 = p'.1 := congrArg (Prod.fst : ℕ × Bool → ℕ) heq
        have hside : n ≤ p.1 + p.2 ↔ n ≤ p'.1 + p'.2 := by
          simpa only [tag, decide_eq_decide] using congrArg Prod.snd heq
        have hdistance : distance n p = distance n p' :=
          (mem_filter.mp (mem_coe.mp hp)).2.trans (mem_filter.mp (mem_coe.mp hp')).2.symm
        unfold distance at hdistance
        apply Prod.ext hfirst
        rcases Int.natAbs_eq_natAbs_iff.mp hdistance with h | h
        · omega
        · by_cases hs : n ≤ p.1 + p.2
          · have hs' := hside.mp hs
            omega
          · have hs' := mt hside.mpr hs
            omega
    _ = 2 * (n+1) := by simp [Nat.mul_comm]


theorem mass_bounds (n k : ℕ) :
    0 ≤ mass n k ∧ mass n k ≤ 2 * ((n : ℝ)+1) * (Real.log (n : ℝ))^2 := by
  constructor
  · unfold mass
    exact sum_nonneg fun p _ => mul_nonneg (w_nonneg p.1) (w_nonneg p.2)
  · unfold mass
    calc
      _ ≤ ∑ _p ∈ (pairs n).filter (fun p => distance n p = k), (Real.log (n : ℝ))^2 := by
        apply sum_le_sum
        intro p hp
        obtain ⟨h₁, h₂⟩ := pair_coords_le (mem_filter.mp hp).1
        rw [pow_two]
        exact mul_le_mul (w_le_log h₁) (w_le_log h₂)
          (w_nonneg p.2) (Real.log_natCast_nonneg n)
      _ = (((pairs n).filter (fun p => distance n p = k)).card : ℝ) * (Real.log (n : ℝ))^2 := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((n : ℝ)+1) * (Real.log (n : ℝ))^2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast distance_fiber_card_le n k) (sq_nonneg _)

private theorem abs_band_kernel_le {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    |kernel (band n) k| ≤ 1024 / ((Nat.log 2 (n+2) : ℝ)^6) := by
  have hm : MeasurableSet (band n) := (measurableDenominatorMask n (C₂ n) (width n (C₂ n))).diff
    (measurableDenominatorMask n (C₁ n) (width n (C₁ n)))
  have hv : volume (band n) ≤ ENNReal.ofReal (1024 / ((Nat.log 2 (n+2) : ℝ)^6)) :=
    frozen_sqrt_band_volume n hn
  let s := Set.Ioc (0 : ℝ) 1 ∩ band n
  have hfin : volume s < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Ioc_lt_top
  change |∫ t in (0 : ℝ)..1, (band n).indicator (cosine k) t| ≤ _
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), setIntegral_indicator hm, ← Real.norm_eq_abs]
  have hcos : ∀ t ∈ s, ‖cosine k t‖ ≤ (1:ℝ) := fun t _ => by
    simpa only [cosine, Real.norm_eq_abs] using Real.abs_cos_le_one ((2*Real.pi*k)*t)
  calc
    _ ≤ 1 * volume.real s := norm_setIntegral_le_of_norm_le_const hfin hcos
    _ ≤ _ := by
      rw [one_mul, measureReal_def]
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono Set.inter_subset_right).trans hv : volume s ≤ _)
      simpa only [ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 1024 / ((Nat.log 2 (n+2) : ℝ)^6))] using h


theorem prefix_abs_bound (n D : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Icc 1 D, |mass n k * kernel (band n) k| ≤
      (D : ℝ) * (16384 * (n : ℝ) / ((Nat.log 2 (n+2) : ℝ)^4)) := by
  let L := Nat.log 2 (n+2)
  have hx : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : (1:ℝ) ≤ L := by exact_mod_cast (Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2^1 ≤ n+2))
  have hL0 : (0:ℝ) < L := by linarith
  have hpow : (n:ℝ) ≤ (2:ℝ)^(L+1) := by
    exact_mod_cast (show n ≤ 2^(L+1) from le_of_lt ((Nat.lt_add_of_pos_right (by omega : 0 < 2)).trans (Nat.lt_pow_succ_log_self (by decide) (n+2))))
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hlog : Real.log (n:ℝ) ≤ 2 * L := by
    have hg := Real.log_le_log hx hpow
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hg
    exact hg.trans ((mul_le_mul_of_nonneg_left hlog2 (by positivity)).trans (by linarith))
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hper (k : ℕ) : |mass n k * kernel (band n) k| ≤ 16384 * (n:ℝ) / (L:ℝ)^4 := by
    rw [abs_mul, abs_of_nonneg (mass_nonneg n k)]
    calc
      _ ≤ (2*((n:ℝ)+1)*(Real.log n)^2) * (1024/(L:ℝ)^6) :=
        mul_le_mul (mass_bounds n k).2 (abs_band_kernel_le hn k) (abs_nonneg _) (by positivity)
      _ ≤ (2*(2*(n:ℝ))*(2*(L:ℝ))^2) * (1024/(L:ℝ)^6) := by
        gcongr
        linarith
      _ = _ := by field_simp [hL0.ne']; ring
  refine (sum_le_sum (fun k _ => hper k)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]


theorem log_cube_prefix (n : ℕ) (hn : 2 ≤ n) :
    let L := Nat.log 2 (n+2)
    ∑ k ∈ Icc 1 (L^3), |mass n k * kernel (band n) k| ≤ 16384 * (n:ℝ) / L := by
  intro L
  have hL : (0:ℝ) < L := by exact_mod_cast (Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ n+2))
  refine (prefix_abs_bound n (L^3) hn).trans_eq ?_
  change ((L^3 : ℕ):ℝ) * (16384*(n:ℝ)/(L:ℝ)^4) = _
  push_cast
  field_simp [hL.ne']


theorem eventually_kernel_eq_capDifference : ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, 0 < k →
    kernel (band n) k = capSpectrum n (C₂ n) (width n (C₂ n)) k -
      capSpectrum n (C₁ n) (width n (C₁ n)) k := by
  obtain ⟨N, hN⟩ := Conjectures.Goldbach.SqrtArcSeparationScale
  refine ⟨N, ?_⟩
  intro n hn k hk
  obtain ⟨hC, hsep⟩ := hN n hn
  change C₁ n < C₂ n at hC
  change 2 * width n (C₂ n) * C₂ n < n at hsep
  have hw : width n (C₁ n) ≤ width n (C₂ n) := by unfold width; gcongr
  have hs₁ : 2 * width n (C₁ n) * C₁ n < n := by
    apply lt_of_le_of_lt _ hsep
    gcongr
  have hsub : cap n (C₁ n) (width n (C₁ n)) ⊆ cap n (C₂ n) (width n (C₂ n)) := by
    rintro t ⟨q, a, hq, hqC, ha, hco, hr⟩
    exact ⟨q, a, hq, hqC.trans hC.le, ha, hco, hr.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hw) (by positivity))⟩
  rw [band, kernel_diff (measurableDenominatorMask _ _ _) (measurableDenominatorMask _ _ _) hsub,
    kernel_cap hsep hk, kernel_cap hs₁ hk]

end SqrtBandDistanceTransfer
end

section
open scoped BigOperators

namespace WideSkirtRamanujan


theorem cos_sum_eq_divisor_sum (q : ℕ) (j : ℤ) (hq : 0 < q) :
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      Real.cos (2 * Real.pi * ((j : ℝ) * (a : ℝ) / (q : ℝ)))) =
    ∑ d ∈ (q.gcd j.natAbs).divisors,
      (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) := by
  have hcast : (j.natAbs : ℝ) = |(j : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun k : ℤ => (k : ℝ)) (Int.natCast_natAbs j)
  have hfilter : q.divisors.filter (fun d => d ∣ j.natAbs) = (q.gcd j.natAbs).divisors := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hq.ne',
      (Nat.gcd_pos_of_pos_left j.natAbs hq).ne']
  calc
    _ = ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        Real.cos (2 * Real.pi * ((j.natAbs : ℝ) * (a : ℝ) / (q : ℝ))) := by
      apply Finset.sum_congr rfl
      intro a _
      let c : ℝ := 2 * Real.pi * (a : ℝ) / (q : ℝ)
      have hc : 0 ≤ c := by dsimp [c]; positivity
      calc
        _ = Real.cos (c * (j : ℝ)) := by congr 1; dsimp [c]; ring
        _ = Real.cos |c * (j : ℝ)| := by rw [Real.cos_abs]
        _ = Real.cos (c * |(j : ℝ)|) := by rw [abs_mul, abs_of_nonneg hc]
        _ = _ := by rw [hcast]; congr 1; dsimp [c]; ring
    _ = ∑ d ∈ q.divisors, if d ∣ j.natAbs then
          (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) else 0 := by
      have h := congrArg Complex.re (class_split_aux_ramanujan_divisor_formula q j.natAbs hq)
      simp only [Complex.re_sum, abelE, Complex.exp_ofReal_mul_I_re] at h
      rw [h]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d ∣ j.natAbs <;> simp [hd, Complex.mul_re]
    _ = _ := by rw [← Finset.sum_filter, hfilter]


theorem exp_sum_re_eq_divisor_sum (q : ℕ) (j : ℤ) (hq : 0 < q) :
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      Complex.exp (((2 * Real.pi * ((j : ℝ) * (a : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)).re =
    ∑ d ∈ (q.gcd j.natAbs).divisors,
      (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) := by
  simp only [Complex.re_sum, Complex.exp_ofReal_mul_I_re]
  exact cos_sum_eq_divisor_sum q j hq

end WideSkirtRamanujan
end

section
open Finset



theorem Conjectures.Goldbach.SqrtBandPrimeMass (n k : ℕ) :
    let w := fun j : ℕ => if j.Prime then Real.log (j : ℝ) else 0
    let R := Finset.range (n + 1)
    let P := (R.product R).filter (fun p => p.1 + p.2 ≠ n)
    (∑ p ∈ P.filter (fun p => ((p.1 : ℤ) + p.2 - n).natAbs = k),
      w p.1 * w p.2) ≤ 2 * Real.log 4 * (n : ℝ) * Real.log n := by
  intro w R P
  let S := P.filter (fun p => ((p.1 : ℤ) + p.2 - n).natAbs = k)
  let tag (p : ℕ × ℕ) : ℕ × Bool := (p.1, decide (n ≤ p.1 + p.2))
  have inRange {p : ℕ × ℕ} (hp : p ∈ S) : p.1 ∈ R ∧ p.2 ∈ R :=
    mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have inj : Set.InjOn tag (↑S) := by
    intro p hp q hq he
    have hfirst : p.1 = q.1 := congrArg (Prod.fst : ℕ × Bool → ℕ) he
    have hside : n ≤ p.1 + p.2 ↔ n ≤ q.1 + q.2 := by
      simpa only [tag, decide_eq_decide] using congrArg Prod.snd he
    have hd := (mem_filter.mp (mem_coe.mp hp)).2.trans (mem_filter.mp (mem_coe.mp hq)).2.symm
    apply Prod.ext hfirst
    rcases Int.natAbs_eq_natAbs_iff.mp hd with h | h
    · omega
    · by_cases hs : n ≤ p.1 + p.2
      · have := hside.mp hs
        omega
      · have := mt hside.mpr hs
        omega
  have wnonneg (j : ℕ) : 0 ≤ w j := by
    dsimp [w]; split <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl
  have bounded (j : ℕ) (hj : j ∈ R) : w j ≤ Real.log (n : ℝ) := by
    have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
    dsimp [w]; split
    · rename_i hprime
      exact Real.log_le_log (by exact_mod_cast hprime.pos) (by exact_mod_cast hjn)
    · exact Real.log_natCast_nonneg _
  have theta : (∑ j ∈ R, w j) = Chebyshev.theta n := by
    simp only [R, w, Nat.range_succ_eq_Icc_zero, Chebyshev.theta_eq_sum_Icc,
      Nat.floor_natCast, sum_filter]
  change (∑ p ∈ S, w p.1 * w p.2) ≤ _
  calc
    _ ≤ ∑ b ∈ R ×ˢ (univ : Finset Bool), w b.1 * Real.log n := by
      apply Finset.sum_le_sum_of_injOn tag inj
      · intro x hx
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
        exact mem_product.mpr ⟨(inRange hp).1, mem_univ _⟩
      · intro p hp
        exact mul_le_mul_of_nonneg_left (bounded _ (inRange hp).2) (wnonneg _)
      · intro b _ _
        exact mul_nonneg (wnonneg _) (Real.log_natCast_nonneg _)
    _ = (∑ j ∈ R, w j) * (2 * Real.log n) := by
      rw [sum_product, sum_mul]
      apply sum_congr rfl
      intro j _
      simp only [sum_const, card_univ, Fintype.card_bool, two_nsmul]
      ring
    _ ≤ (Real.log 4 * n) * (2 * Real.log n) := by
      rw [theta]
      exact mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n))
        (mul_nonneg (by norm_num) (Real.log_natCast_nonneg n))
    _ = _ := by ring
end

section
open Finset
namespace SqrtBandPrefixScale


theorem scale (n : ℕ) (hn : 2 ≤ n) :
    let L := Nat.log 2 (n+2)
    let C := ⌊Real.sqrt (n:ℝ) / (L:ℝ)^4⌋₊
    let D := C*L^2
    1 ≤ L ∧ D ≤ n ∧ max C 1 ≤ n ∧ Real.log (n:ℝ) ≤ 2*L ∧
      (C:ℝ)^2 * (L:ℝ)^8 ≤ n := by
  intro L C D
  have hx : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL : 1 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2^1 ≤ n+2)
  have hr : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hl : 0 < (L:ℝ) := by linarith
  have hCL : (C:ℝ) * (L:ℝ)^4 ≤ Real.sqrt n := by
    apply (le_div_iff₀ (pow_pos hl _)).mp
    exact Nat.floor_le (by positivity)
  have hC0 : 0 ≤ (C:ℝ) := by positivity
  have sq := mul_self_le_mul_self (mul_nonneg hC0 (by positivity)) hCL
  have hs : (C:ℝ)^2 * (L:ℝ)^8 ≤ n := by
    rw [Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ n)] at sq
    nlinarith only [sq]
  have hsmall : (L:ℝ)^2 ≤ (L:ℝ)^4 := pow_le_pow_right₀ hr (by decide)
  have hsqrt : Real.sqrt (n:ℝ) ≤ n := by rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg ((n:ℝ)-1)]
  have hD : D ≤ n := by
    change C*L^2 ≤ n
    exact_mod_cast (mul_le_mul_of_nonneg_left hsmall hC0).trans (hCL.trans hsqrt)
  have hC : C ≤ n := le_trans (Nat.le_mul_of_pos_right C (pow_pos hL _)) hD
  have hlog : Real.log (n:ℝ) ≤ 2*(L:ℝ) := by
    have hp : (n:ℝ) ≤ (2:ℝ)^(L+1) := by exact_mod_cast (show n ≤ 2^(L+1) from le_of_lt ((by omega : n < n+2).trans (Nat.lt_pow_succ_log_self (by decide) _)))
    have hg := Real.log_le_log (by linarith : 0 < (n:ℝ)) hp
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hg
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [hg, mul_le_mul_of_nonneg_left h2 (show 0 ≤ (L:ℝ)+1 by positivity),hr]
  exact ⟨hL,hD,max_le hC (by omega),hlog,hs⟩


theorem eventually_budget (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, K*(n:ℝ)/(Nat.log 2 (n+2):ℝ) ≤ ε*n := by
  obtain ⟨t,ht⟩ := exists_nat_gt (K / ε)
  refine ⟨2^(t+1),?_⟩
  intro n hn
  have hL : t+1 ≤ Nat.log 2 (n+2) := Nat.le_log_of_pow_le (by decide) (hn.trans (by omega))
  have hh : (t:ℝ) < (Nat.log 2 (n+2):ℝ) := by exact_mod_cast (show t < Nat.log 2 (n+2) by omega)
  have hp : 0 < (Nat.log 2 (n+2):ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) hh
  apply (div_le_iff₀ hp).mpr
  have hK' := (div_lt_iff₀ hε).mp (ht.trans hh)
  calc
    _ ≤ ((Nat.log 2 (n+2):ℝ) * ε) * (n:ℝ) := mul_le_mul_of_nonneg_right hK'.le (Nat.cast_nonneg _)
    _ = _ := by ring
end SqrtBandPrefixScale
end

section
open Finset

namespace SqrtBandPrefixArithmetic


theorem divisor_prefix (D : ℕ) :
    (∑ k ∈ Icc 1 D, (k.divisors.card : ℝ)) ≤ (D:ℝ) * (1 + Real.log D) := by
  have fiber (d : ℕ) : ((Icc 1 D).filter (fun k => d ∣ k)).card = D / d := by
    rw [← Nat.card_multiples' D d]
    congr 1
    ext k
    simp only [mem_filter,mem_Icc,mem_range]
    constructor <;> intro h
    · exact ⟨by omega, by omega, h.2⟩
    · exact ⟨⟨by omega,by omega⟩,h.2.2⟩
  have expand (k : ℕ) (hk : k ∈ Icc 1 D) :
      (k.divisors.card : ℝ) = ∑ d ∈ Icc 1 D, if d ∣ k then (1 : ℝ) else 0 := by
    have hpk := mem_Icc.mp hk
    have heq : k.divisors = (Icc 1 D).filter (fun d => d ∣ k) := by
      ext d
      simp only [Nat.mem_divisors,mem_filter,mem_Icc]
      constructor
      · rintro ⟨hd,hk0⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hpk.1, (Nat.le_of_dvd hpk.1 hd).trans hpk.2⟩,hd⟩
      · rintro ⟨_,hd⟩
        exact ⟨hd,by omega⟩
    rw [heq, ← Finset.sum_filter]
    simp
  calc
    _ = ∑ d ∈ Icc 1 D, ∑ k ∈ Icc 1 D, (if d ∣ k then (1:ℝ) else 0) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl expand
    _ = ∑ d ∈ Icc 1 D, ((D/d : ℕ) : ℝ) := by
      apply sum_congr rfl; intro d _; rw [← sum_filter]; simp [fiber]
    _ ≤ ∑ d ∈ Icc 1 D, (D:ℝ) * (d:ℝ)⁻¹ := by
      apply sum_le_sum; intro d hd
      rw [← div_eq_mul_inv]; apply (le_div_iff₀ (by exact_mod_cast (mem_Icc.mp hd).1 : (0:ℝ)<d)).mpr
      exact_mod_cast Nat.div_mul_le_self D d
    _ ≤ _ := by
      rw [← mul_sum]; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log D


theorem prefix_product (D : ℕ) (m K : ℕ → ℝ) (P A : ℝ) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hm : ∀ k ∈ Icc 1 D, |m k| ≤ P)
    (hK : ∀ k ∈ Icc 1 D, |K k| ≤ A * k.divisors.card) :
    (∑ k ∈ Icc 1 D, |m k * K k|) ≤ P*A*(D:ℝ)*(1+Real.log D) := by
  calc
    _ ≤ ∑ k ∈ Icc 1 D, P * A * (k.divisors.card : ℝ) := by
      apply sum_le_sum; intro k hk; rw [abs_mul,mul_assoc]
      exact mul_le_mul (hm k hk) (hK k hk) (abs_nonneg _) hP
    _ ≤ _ := by rw [← mul_sum, mul_assoc (P*A)]; exact mul_le_mul_of_nonneg_left (divisor_prefix D) (mul_nonneg hP hA)

end SqrtBandPrefixArithmetic
end

section
open Finset MeasureTheory

namespace SqrtBandEvenPrefixTransfer

noncomputable def cap (n C H : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ C ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * n)}

noncomputable def C₁ (n : ℕ) := ⌊(n : ℝ)^(1/3 : ℝ)⌋₊
noncomputable def C₂ (n : ℕ) := ⌊Real.sqrt (n : ℝ) / ((Nat.log 2 (n+2) : ℝ)^4)⌋₊
def width (n C : ℕ) := 256*C*(Nat.log 2 (n+2))^2
noncomputable def band (n : ℕ) := cap n (C₂ n) (width n (C₂ n)) \ cap n (C₁ n) (width n (C₁ n))

private theorem cap_measurable (n C H : ℕ) : MeasurableSet (cap n C H) := by
  unfold cap
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  simp only [← and_assoc]
  rw [Set.ofPred_and]
  exact (MeasurableSet.const _).inter
    ((isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet)

noncomputable def w (p : ℕ) : ℝ := if p.Prime then Real.log (p : ℝ) else 0
noncomputable def E (x : ℝ) := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
def offset (n : ℕ) (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) + p.2 - n
def distance (n : ℕ) (p : ℕ × ℕ) := (offset n p).natAbs

def pairs (n : ℕ) := ((range (n+1)).product (range (n+1))).filter (fun p => p.1 + p.2 ≠ n)
noncomputable def mass (n k : ℕ) : ℝ :=
  ∑ p ∈ (pairs n).filter (fun p => distance n p = k), w p.1 * w p.2
noncomputable def cosine (k : ℕ) (t : ℝ) := Real.cos ((2 * Real.pi * k) * t)
noncomputable def kernel (M : Set ℝ) (k : ℕ) := ∫ t in (0 : ℝ)..1, M.indicator (cosine k) t


def shortPairs (n D : ℕ) := ((range (n+1)).product (range (n+1))).filter
  (fun p => offset n p ≠ 0 ∧ Even (offset n p) ∧ (offset n p).natAbs ≤ D)
noncomputable def shortEvenOff (n D : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ shortPairs n D, ((w p.1 * w p.2 : ℝ) : ℂ) * E (((p.1 : ℝ) + p.2 - n) * t)

private theorem phase_re (n : ℕ) (p : ℕ × ℕ) (t : ℝ) :
    (E (((p.1 : ℝ) + p.2 - n)*t)).re = cosine (distance n p) t := by
  let j := offset n p
  change (E (((p.1 : ℝ) + p.2 - n)*t)).re = cosine j.natAbs t
  have hj : (j : ℝ) = (p.1 : ℝ) + p.2 - n := by simp [j, offset]
  simp only [E, Complex.exp_ofReal_mul_I_re, cosine, ← hj]
  rcases Int.natAbs_eq j with h | h
  · have he := congrArg (fun z : ℤ => (z : ℝ)) h
    simp only [Int.cast_natCast] at he
    rw [he]; congr 1; ring
  · have he := congrArg (fun z : ℤ => (z : ℝ)) h
    simp only [Int.cast_neg, Int.cast_natCast] at he
    rw [he, show 2*Real.pi*(-(j.natAbs : ℝ)*t) = -((2*Real.pi*j.natAbs)*t) by ring, Real.cos_neg]


private theorem fiber_eq (n D k : ℕ) (hk : k ∈ (Icc 1 D).filter Even) :
    (shortPairs n D).filter (fun p => distance n p = k) =
      (pairs n).filter (fun p => distance n p = k) := by
  obtain ⟨hkI, he⟩ := mem_filter.mp hk
  obtain ⟨hpos, hle⟩ := mem_Icc.mp hkI
  ext p
  simp only [shortPairs, pairs, mem_filter]
  constructor
  · rintro ⟨⟨hp, hn, _, _⟩, hd⟩
    exact ⟨⟨hp, by unfold offset at hn; omega⟩, hd⟩
  · rintro ⟨⟨hp, _⟩, hd⟩
    change (offset n p).natAbs = k at hd
    refine ⟨⟨hp, ?_, Int.natAbs_even.mp (hd.symm ▸ he), hd ▸ hle⟩, hd⟩
    intro hz
    simp [hz] at hd
    omega

private theorem shortEvenOff_re (n D : ℕ) (t : ℝ) :
    (shortEvenOff n D t).re = ∑ k ∈ (Icc 1 D).filter Even, mass n k * cosine k t := by
  have hm : (↑(shortPairs n D) : Set (ℕ × ℕ)).MapsTo (distance n) (↑((Icc 1 D).filter Even) : Set ℕ) := by
    intro p hp
    obtain ⟨_, hn, he, hle⟩ := mem_filter.mp (show p ∈ shortPairs n D from hp)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Int.natAbs_pos.mpr hn, hle⟩, he.natAbs⟩
  simp only [shortEvenOff, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, phase_re]
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro k hk
  rw [fiber_eq n D k hk]
  unfold mass
  rw [sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]


theorem masked_prefix_eq (n D : ℕ) (M : Set ℝ) (hM : MeasurableSet M) :
    (∫ t in (0 : ℝ)..1, M.indicator (shortEvenOff n D) t).re =
      ∑ k ∈ (Icc 1 D).filter Even, mass n k * kernel M k := by
  have hi {V : Type} [NormedAddCommGroup V] {f : ℝ → V} (hf : Continuous f) :
      IntervalIntegrable (M.indicator f) volume 0 1 :=
    ⟨(hf.intervalIntegrable 0 1).1.indicator hM, (hf.intervalIntegrable 0 1).2.indicator hM⟩
  have hc : Continuous (shortEvenOff n D) := by
    unfold shortEvenOff
    exact continuous_finsetSum _ (fun p _ => by unfold E; fun_prop)
  change RCLike.re (∫ t in (0 : ℝ)..1, M.indicator (shortEvenOff n D) t) = _
  rw [← intervalIntegral.intervalIntegral_re (hi hc)]
  have pt (t : ℝ) : RCLike.re (M.indicator (shortEvenOff n D) t) =
      ∑ k ∈ (Icc 1 D).filter Even, mass n k * M.indicator (cosine k) t := by
    rw [RCLike.re_eq_complex_re]
    by_cases ht : t ∈ M
    · simpa only [Set.indicator_of_mem ht] using shortEvenOff_re n D t
    · simp [Set.indicator_of_notMem ht]
  rw [intervalIntegral.integral_congr (fun t _ => pt t), intervalIntegral.integral_finsetSum
    (fun k _ => (hi (f := cosine k) (by unfold cosine; fun_prop)).const_mul (mass n k))]
  simp only [intervalIntegral.integral_const_mul, kernel]


theorem band_prefix_eq (n D : ℕ) :
    (∫ t in (0 : ℝ)..1, (band n).indicator (shortEvenOff n D) t).re =
      ∑ k ∈ (Icc 1 D).filter Even, mass n k * kernel (band n) k :=
  masked_prefix_eq n D _ ((cap_measurable ..).diff (cap_measurable ..))


theorem band_prefix_abs_le (n D : ℕ) :
    |(∫ t in (0 : ℝ)..1, (band n).indicator (shortEvenOff n D) t).re| ≤
      ∑ k ∈ Icc 1 D, |mass n k * kernel (band n) k| := by
  rw [band_prefix_eq]
  exact (abs_sum_le_sum_abs _ _).trans <|
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => abs_nonneg _)

end SqrtBandEvenPrefixTransfer
end

section
open Finset SqrtBandDistanceTransfer

namespace SqrtBandRamanujanBound

private noncomputable abbrev z (k : ℕ) : ℝ := 2 * Real.pi * k
private noncomputable def endpoint (n H k q a : ℕ) : ℝ :=
  (Real.sin (z k * rightEnd n H (q,a)) - Real.sin (z k * leftEnd n H (q,a))) / z k
private def nums (q : ℕ) := (range q).filter (fun a => a.Coprime q)
noncomputable def ram (q k : ℕ) : ℝ :=
  ∑ a ∈ nums q, Real.cos (2*Real.pi*((k:ℝ)*a/q))
private noncomputable def row (n H k q : ℕ) : ℝ :=
  ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q), endpoint n H k q a

private theorem by_rows (n C H k : ℕ) : capSpectrum n C H k = ∑ q ∈ Icc 1 C, row n H k q := by
  classical
  have hmem (i : ℕ × ℕ) : i ∈ centers C ↔ i.1 ∈ Icc 1 C ∧ i.2 ≤ i.1 ∧ i.2.Coprime i.1 := by
    constructor
    · intro hi
      obtain ⟨h,ha,hco⟩ := mem_filter.mp hi
      exact ⟨(mem_product.mp h).1,ha,hco⟩
    · rintro ⟨hq,ha,hco⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,mem_range.mpr (Nat.lt_succ_of_le (ha.trans (mem_Icc.mp hq).2))⟩,ha,hco⟩
  have hm : (↑(centers C) : Set (ℕ × ℕ)).MapsTo Prod.fst (↑(Icc 1 C) : Set ℕ) :=
    fun i hi => ((hmem i).mp hi).1
  change (∑ i ∈ centers C, endpoint n H k i.1 i.2) = _
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro q hq
  unfold row
  apply sum_bij (fun i _ => i.2)
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨_,ha,hco⟩ := (hmem i).mp hi
    exact he ▸ mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha),hco⟩
  · intro i hi j hj h
    exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) h
  · intro a ha
    obtain ⟨ha,hco⟩ := mem_filter.mp ha
    exact ⟨(q,a),mem_filter.mpr ⟨(hmem _).mpr ⟨hq,Nat.lt_succ_iff.mp (mem_range.mp ha),hco⟩,rfl⟩,rfl⟩
  · intro i hi
    rw [(mem_filter.mp hi).2]

private theorem row_factor {n H k q : ℕ} (hn : 0 < n) (hH : H ≤ n) (hq : 0 < q) :
    row n H k q = (2 * Real.sin (z k * radius n H q) / z k) * ram q k := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hHR : (H:ℝ) ≤ n := by exact_mod_cast hH
  have hr0 : 0 ≤ radius n H q := by unfold radius; positivity
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hr : radius n H q ≤ 1/(q:ℝ) := by
    unfold radius
    rw [div_mul_eq_div_div, div_right_comm]
    exact div_le_div_of_nonneg_right ((div_le_one hnR).mpr hHR) hqR.le
  by_cases hq1 : q=1
  · subst q
    let r := radius n H 1
    have hl : 0 ≤ r := hr0
    have hu : r ≤ 1 := by simpa using hr
    have e0 : leftEnd n H (1,0) = 0 := by simpa [leftEnd,center, ← show r = radius n H 1 from rfl] using (max_eq_left (by linarith : 0-r ≤ 0))
    have e1 : rightEnd n H (1,0) = r := by simpa [rightEnd,center, ← show r = radius n H 1 from rfl] using (min_eq_right hu)
    have e2 : leftEnd n H (1,1) = 1-r := by simpa [leftEnd,center, ← show r = radius n H 1 from rfl] using (max_eq_right (by linarith : 0 ≤ 1-r))
    have e3 : rightEnd n H (1,1) = 1 := by simpa [rightEnd,center, ← show r = radius n H 1 from rfl] using (min_eq_left (by linarith : 1 ≤ 1+r))
    have hz : z k = (k:ℝ)*(2*Real.pi) := mul_comm _ _
    have hs : Real.sin (z k) = 0 := by simpa only [zero_add, Real.sin_zero,hz] using Real.sin_add_nat_mul_two_pi 0 k
    have hs' : Real.sin (z k*(1-r)) = - Real.sin (z k*r) := by
      rw [mul_sub, mul_one, hz]; exact Real.sin_nat_mul_two_pi_sub _ _
    unfold row ram nums
    simp only [sum_filter, sum_range_succ, sum_range_zero, zero_add,
      Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one, endpoint, e0, e1, e2, e3,
      Real.sin_zero, hs, hs',sub_zero,sub_neg_eq_add, ← show r = radius n H 1 from rfl]
    norm_num [Nat.Coprime]; ring
  · have hq2 : 1 < q := by omega
    have hset : (range (q+1)).filter (fun a => a.Coprime q) = nums q := by
      ext a
      simp only [nums, mem_filter, mem_range]
      constructor
      · rintro ⟨ha,hc⟩
        have hnq : a ≠ q := by
          intro heq
          have hh : q.Coprime q := heq ▸ hc
          exact hq1 (by simpa [Nat.Coprime] using hh)
        exact ⟨by omega,hc⟩
      · rintro ⟨ha,hc⟩; exact ⟨by omega,hc⟩
    rw [row,hset,ram,mul_sum]
    apply sum_congr rfl
    intro a ha
    obtain ⟨ha,hco⟩ := mem_filter.mp ha
    have hat := mem_range.mp ha
    have hap : 0 < a := by
      by_contra! h
      have heq : a=0 := by omega
      rw [heq] at hco
      exact hq1 (by simpa [Nat.Coprime] using hco)
    have ha1 : (1:ℝ) ≤ a := by exact_mod_cast hap
    have hau : (a:ℝ)+1 ≤ q := by exact_mod_cast (show a+1 ≤ q by omega)
    have hc : radius n H q ≤ center (q,a) := hr.trans (div_le_div_of_nonneg_right ha1 hqR.le)
    have hc' : center (q,a) + radius n H q ≤ 1 := by
      refine (add_le_add le_rfl hr).trans ?_
      change (a:ℝ)/q+1/q ≤ 1
      rw [←add_div,div_le_one hqR]; exact hau
    have angle : z k * center (q,a) = 2*Real.pi*((k:ℝ)*a/q) := by unfold z center; ring
    unfold endpoint rightEnd leftEnd
    rw [min_eq_right hc',max_eq_right (sub_nonneg.mpr hc),mul_add,mul_sub,Real.sin_add,Real.sin_sub,angle]
    ring


theorem capSpectrum_eq_ramanujan {n C H k : ℕ} (hn : 0 < n) (hH : H ≤ n) :
    capSpectrum n C H k = ∑ q ∈ Icc 1 C,
      (2 * Real.sin ((2*Real.pi*k) * radius n H q) / (2*Real.pi*k)) * ram q k := by
  rw [by_rows]; exact sum_congr rfl (fun q hq => row_factor hn hH (mem_Icc.mp hq).1)

private theorem ram_abs {q k : ℕ} (hq : 0 < q) (hk : 0 < k) :
    |ram q k| ≤ ∑ d ∈ k.divisors.filter (fun d => d ∣ q), (d:ℝ) := by
  have he : (q.gcd k).divisors = k.divisors.filter (fun d => d ∣ q) := by
    ext d; simp [Nat.mem_divisors, Nat.dvd_gcd_iff, (Nat.gcd_pos_of_pos_left _ hq).ne',hk.ne', and_comm]
  have h := WideSkirtRamanujan.cos_sum_eq_divisor_sum q (k:ℤ) hq
  simp only [Int.natAbs_natCast,Int.cast_natCast,he] at h
  change |∑ a ∈ (range q).filter (fun a => a.Coprime q), _| ≤ _
  rw [h]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro d _
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg d)]
  have hμ : |((ArithmeticFunction.moebius (q/d) : ℤ):ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  simpa using mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg d : (0:ℝ) ≤ d)


private theorem reindex_multiples (n d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k => d ∣ k), f k =
    ∑ l ∈ Finset.Icc 1 (n/d), f (d*l) := by
  apply Finset.sum_bij (fun k _ => k/d)
  · intro k hk
    obtain ⟨hk, hdiv⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hId : d * (k/d) = k := Nat.mul_div_cancel' hdiv
    have hpos : 1 ≤ k/d := by
      by_contra h
      have hz : k/d = 0 := Nat.eq_zero_of_not_pos h
      exact (Nat.ne_of_gt hk1) (by simpa [hz] using hId.symm)
    exact Finset.mem_Icc.mpr ⟨hpos, Nat.div_le_div_right hkn⟩
  · intro k hk k' hk' h
    have h₁ := Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
    have h₂ := Nat.mul_div_cancel' (Finset.mem_filter.mp hk').2
    rw [h] at h₁
    exact h₁.symm.trans h₂
  · intro l hl
    obtain ⟨hl, hln⟩ := Finset.mem_Icc.mp hl
    have hkn : d*l ≤ n := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hln
    refine ⟨d*l, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hd hl, hkn⟩, Nat.dvd_mul_right d l⟩, ?_⟩
    rw [Nat.mul_comm, Nat.mul_div_cancel _ hd]
  · intro k hk
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2]

private theorem sum_inv_Icc_le (L : ℕ) :
    (∑ d ∈ Finset.Icc 1 L, (d:ℝ)⁻¹) ≤ 1 + Real.log L := by
  have h := harmonic_le_one_add_log L
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using h

theorem weighted_ram_sum (C k : ℕ) (hk : 0 < k) :
    (∑ q ∈ Icc 1 C, |ram q k| / q) ≤ (1+Real.log (max C 1 : ℕ)) * k.divisors.card := by
  calc
    _ ≤ ∑ q ∈ Icc 1 C, ∑ d ∈ k.divisors, if d ∣ q then (d:ℝ)/q else 0 := by
      apply sum_le_sum
      intro q hq
      refine (div_le_div_of_nonneg_right (ram_abs (mem_Icc.mp hq).1 hk) (Nat.cast_nonneg q)).trans_eq ?_
      rw [sum_div,sum_filter]
    _ = ∑ d ∈ k.divisors, ∑ q ∈ (Icc 1 C).filter (fun q => d ∣ q), (d:ℝ)/q := by
      rw [sum_comm]; simp_rw [sum_filter]
    _ ≤ ∑ _d ∈ k.divisors, (1+Real.log (max C 1 : ℕ)) := by
      apply sum_le_sum
      intro d hd
      have hd0 := Nat.pos_of_mem_divisors hd
      rw [reindex_multiples C d hd0]
      calc
        _ = ∑ m ∈ Icc 1 (C/d), (m:ℝ)⁻¹ := by
          apply sum_congr rfl
          intro m hm
          have hdR : (0:ℝ) < d := by exact_mod_cast hd0
          push_cast; rw [div_mul_eq_div_div,div_self hdR.ne',one_div]
        _ ≤ ∑ m ∈ Icc 1 (max C 1), (m:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg
          (fun m hm => mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans ((Nat.div_le_self _ _).trans (le_max_left ..))⟩)
          (fun _ _ _ => by positivity)
        _ ≤ _ := sum_inv_Icc_le _
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]


theorem capSpectrum_abs {n C H k : ℕ} (hn : 0 < n) (hH : H ≤ n) (hk : 0 < k) :
    |capSpectrum n C H k| ≤ (2*(H:ℝ)/n) * (1+Real.log (max C 1 : ℕ)) * k.divisors.card := by
  rw [capSpectrum_eq_ramanujan hn hH]
  have hz : 0 < z k := by unfold z; positivity
  have hf (q : ℕ) : |2 * Real.sin (z k * radius n H q) / z k| ≤ 2 * radius n H q := by
    rw [abs_div,abs_mul,abs_of_pos hz,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ hz).mpr
    have h := Real.abs_sin_le_abs (x := z k * radius n H q)
    have hnn : 0 ≤ z k * radius n H q := mul_nonneg hz.le (by unfold radius; positivity)
    rw [abs_of_nonneg hnn] at h
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ Icc 1 C, (2*(H:ℝ)/n) * (|ram q k|/q) := by
      apply sum_le_sum
      intro q _
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right (hf q) (abs_nonneg _)).trans_eq ?_
      unfold radius; ring
    _ ≤ _ := by rw [←mul_sum,mul_assoc]; gcongr; exact weighted_ram_sum C k hk


theorem double_cap_abs {n A B J H k : ℕ} (hn : 0 < n) (hJ : J ≤ n) (hH : H ≤ n) (hk : 0 < k) :
    |capSpectrum n B H k - capSpectrum n A J k| ≤
      ((2*(H:ℝ)/n)*(1+Real.log (max B 1 : ℕ)) + (2*(J:ℝ)/n)*(1+Real.log (max A 1 : ℕ))) * k.divisors.card := by
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (capSpectrum_abs hn hH hk) (capSpectrum_abs hn hJ hk))


theorem frozen_band_ramanujan_bound : ∃ N : ℕ, ∀ n ≥ N,
    ((∫ t in (0:ℝ)..1, (band n).indicator (off n) t).re = ∑ k ∈ Icc 1 n, mass n k *
      (capSpectrum n (C₂ n) (width n (C₂ n)) k - capSpectrum n (C₁ n) (width n (C₁ n)) k)) ∧
    ∀ k : ℕ, 0 < k → |capSpectrum n (C₂ n) (width n (C₂ n)) k - capSpectrum n (C₁ n) (width n (C₁ n)) k| ≤
      ((2*(width n (C₂ n):ℝ)/n)*(1+Real.log (max (C₂ n) 1 : ℕ)) +
       (2*(width n (C₁ n):ℝ)/n)*(1+Real.log (max (C₁ n) 1 : ℕ))) * k.divisors.card := by
  obtain ⟨N₀,h₀⟩ := eventually_explicit_band
  obtain ⟨N₁,h₁⟩ := Conjectures.Goldbach.SqrtArcSeparationScale
  refine ⟨max N₀ N₁, fun n hn => ⟨h₀ n ((le_max_left ..).trans hn), ?_⟩⟩
  obtain ⟨hC,hsep⟩ := h₁ n ((le_max_right ..).trans hn)
  change C₁ n < C₂ n at hC
  change 2*width n (C₂ n)*C₂ n < n at hsep
  have hB : 1 ≤ C₂ n := by omega
  have hh : width n (C₂ n) ≤ n := by
    calc
      _ ≤ width n (C₂ n) * C₂ n := Nat.le_mul_of_pos_right _ hB
      _ ≤ 2 * width n (C₂ n) * C₂ n := by gcongr; omega
      _ ≤ n := hsep.le
  have hj : width n (C₁ n) ≤ width n (C₂ n) := by unfold width; gcongr
  exact fun k hk => double_cap_abs (by omega) (hj.trans hh) hh hk

end SqrtBandRamanujanBound
end

section
open Finset MeasureTheory
namespace SqrtBandGrowingPrefix
open SqrtBandDistanceTransfer

noncomputable def cutoff (n : ℕ) : ℕ := C₂ n * (Nat.log 2 (n+2))^2


theorem growing_prefix : ∃ N : ℕ, ∀ n ≥ N,
    ∑ k ∈ Icc 1 (cutoff n), |mass n k * kernel (band n) k| ≤
      73728*(n:ℝ) / (Nat.log 2 (n+2) : ℝ) := by
  obtain ⟨N₁,h₁⟩ := SqrtBandRamanujanBound.frozen_band_ramanujan_bound
  obtain ⟨N₂,h₂⟩ := SqrtBandDistanceTransfer.eventually_kernel_eq_capDifference
  obtain ⟨N₃,h₃⟩ := Conjectures.Goldbach.SqrtArcSeparationScale
  refine ⟨max 2 (max N₁ (max N₂ N₃)),?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  let L : ℕ := Nat.log 2 (n+2)
  let C : ℕ := C₂ n
  let D : ℕ := cutoff n
  have hscale := SqrtBandPrefixScale.scale n hn2
  change 1 ≤ L ∧ D ≤ n ∧ max C 1 ≤ n ∧ Real.log (n:ℝ) ≤ 2*(L:ℝ) ∧ (C:ℝ)^2*(L:ℝ)^8 ≤ n at hscale
  obtain ⟨hl,hd,hc,hlog,hpow⟩ := hscale
  have hL : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hLpos : (0:ℝ)<L := by linarith
  have hC : C₁ n ≤ C := (h₃ n (by omega)).1.le
  have hlog' (i : ℕ) (hi : i ≤ n) : 1+Real.log (max i 1 : ℕ) ≤ 3*(L:ℝ) := by
    have hm : 0 < max i 1 := by omega
    have hm' : max i 1 ≤ n := by omega
    have hh := Real.log_le_log (by exact_mod_cast hm : (0:ℝ) < (max i 1 : ℕ)) (by exact_mod_cast hm' : ((max i 1 : ℕ):ℝ) ≤ n)
    linarith
  have hDlog : 1+Real.log (D:ℝ) ≤ 3*(L:ℝ) := by
    rcases eq_or_ne D 0 with hh | hh
    · rw [hh]; simp only [Nat.cast_zero,Real.log_zero]; linarith
    · simpa only [max_eq_left (by omega : 1 ≤ D)] using hlog' D hd
  let P : ℝ := 8*(n:ℝ)*L
  let A : ℝ := 3072*(C:ℝ)*(L:ℝ)^3/n
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hm (k : ℕ) : |mass n k| ≤ P := by
    rw [abs_of_nonneg (mass_nonneg _ _)]
    have ht := Conjectures.Goldbach.SqrtBandPrimeMass n k
    change mass n k ≤ _ at ht
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 2 * Real.log 4 * (n:ℝ) * Real.log n := ht
      _ ≤ 2 * 2 * (n:ℝ) * (2*L) := by gcongr
      _ = _ := by dsimp [P]; ring
  have par (i : ℕ) (hci : i ≤ C) :
      (2*(width n i:ℝ)/n)*(1+Real.log (max i 1 : ℕ)) ≤ 1536*(C:ℝ)*(L:ℝ)^3/n := by
    have hw : (width n i : ℝ) ≤ 256 * (C:ℝ) * (L:ℝ)^2 := by
      unfold width; push_cast; gcongr
    have hn' : C ≤ n := (le_max_left C 1).trans hc
    calc
      _ ≤ (2*(256*(C:ℝ)*(L:ℝ)^2)/n) * (3*(L:ℝ)) := by
        apply mul_le_mul _ (hlog' i (hci.trans hn')) _ _
        · gcongr
        · exact add_nonneg zero_le_one (Real.log_natCast_nonneg _)
        · positivity
      _ = _ := by ring
  have hK (k : ℕ) (hk : k ∈ Icc 1 D) : |kernel (band n) k| ≤ A*k.divisors.card := by
    rw [h₂ n (by omega) k (mem_Icc.mp hk).1]
    apply ((h₁ n (by omega)).2 k (mem_Icc.mp hk).1).trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    dsimp only [A]
    refine (add_le_add (par (C₂ n) le_rfl) (par (C₁ n) hC)).trans_eq ?_
    ring
  have calcSum := SqrtBandPrefixArithmetic.prefix_product D (mass n) (kernel (band n)) P A hP hA (fun k _ => hm k) hK
  apply calcSum.trans
  calc
    _ ≤ P*A*(D:ℝ)*(3*(L:ℝ)) := mul_le_mul_of_nonneg_left hDlog (by positivity)
    _ = 73728*(C:ℝ)^2*(L:ℝ)^7 := by
      change (8*(n:ℝ)*L) * (3072*(C:ℝ)*(L:ℝ)^3/n) * ((C*L^2 : ℕ):ℝ) * (3*(L:ℝ)) = _
      push_cast; field_simp; ring
    _ ≤ _ := by apply (le_div_iff₀ hLpos).mpr; nlinarith only [hpow]

theorem short_even_abs : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    |(∫ t in (0:ℝ)..1, (band n).indicator (SqrtBandEvenPrefixTransfer.shortEvenOff n (cutoff n)) t).re| ≤ ε*n := by
  intro ε he
  obtain ⟨N₀,h₀⟩ := growing_prefix
  obtain ⟨N₁,h₁⟩ := SqrtBandPrefixScale.eventually_budget 73728 (by norm_num) ε he
  exact ⟨max N₀ N₁,fun n hn => (SqrtBandEvenPrefixTransfer.band_prefix_abs_le n (cutoff n)).trans ((h₀ n (by omega)).trans (h₁ n (by omega)))⟩
end SqrtBandGrowingPrefix
end


open Finset SqrtBandDistanceTransfer
namespace SqrtBandHighEndpoint

/-- Number of multiples times their spacing in a terminal interval of length T ≥ d. -/
private theorem multiple_count (n T d : ℕ) (hd : 0<d) (hT : d ≤ T) :
    d * ((Ioc (n-T) n).filter (fun k => d ∣ k)).card ≤ 2*T := by
  let a := n-T
  have hc : ((Ioc a n).filter (fun k => d ∣ k)).card ≤ (Ioc (a/d) (n/d)).card := by
    apply card_le_card_of_injOn (fun k => k/d)
    · intro k hk
      obtain ⟨hi,hv⟩ := mem_filter.mp (mem_coe.mp hk)
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
      have hk' := Nat.mul_div_cancel' hv
      apply mem_Ioc.mpr
      refine ⟨?_,Nat.div_le_div_right hu⟩
      by_contra! h
      have := (Nat.mul_le_mul_left d h).trans (Nat.mul_div_le a d)
      omega
    · intro i hi j hj eq
      have hi' := Nat.mul_div_cancel' (mem_filter.mp (mem_coe.mp hi)).2
      have hj' := Nat.mul_div_cancel' (mem_filter.mp (mem_coe.mp hj)).2
      change i/d = j/d at eq
      rw [eq] at hi'; exact hi'.symm.trans hj'
  rw [Nat.card_Ioc] at hc
  refine (Nat.mul_le_mul_left d hc).trans ?_
  rw [Nat.mul_sub]
  have h₁ := Nat.mul_div_le n d
  have h₂ := Nat.mod_add_div a d
  have h₃ := Nat.mod_lt a hd
  dsimp [a] at *
  omega

private def block (q k : ℕ) : ℝ := ∑ d ∈ q.divisors.filter (fun d => d ∣ k), (d:ℝ)
private theorem block_nonneg (q k : ℕ) : 0 ≤ block q k := sum_nonneg fun _ _ => by positivity
private theorem ram_le_block (q k : ℕ) (hq : 0<q) : |SqrtBandRamanujanBound.ram q k| ≤ block q k := by
  have eq : (q.gcd k).divisors = q.divisors.filter (fun d => d ∣ k) := by
    ext d; simp [Nat.mem_divisors, Nat.dvd_gcd_iff, (Nat.gcd_pos_of_pos_left k hq).ne',hq.ne']
  have h := WideSkirtRamanujan.cos_sum_eq_divisor_sum q (k:ℤ) hq
  simp only [Int.natAbs_natCast,Int.cast_natCast,eq] at h
  change |∑ a ∈ (range q).filter (fun a => a.Coprime q), _| ≤ _
  rw [h]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro d _
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg d)]
  have hμ : |((ArithmeticFunction.moebius (q/d):ℤ):ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  simpa using mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg d : (0:ℝ)≤d)

private theorem block_window (n T C : ℕ) (hc : C ≤ T) :
    (∑ k ∈ Ioc (n-T) n, ∑ q ∈ Icc 1 C, block q k) ≤ 2*T*C*(1+Real.log C) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ q ∈ Icc 1 C, (2*(T:ℝ))*(q.divisors.card:ℝ) := by
      apply sum_le_sum
      intro q hq
      simp only [block,sum_filter]
      rw [sum_comm]
      calc
        _ ≤ ∑ _d ∈ q.divisors, 2*(T:ℝ) := by
          apply sum_le_sum
          intro d hd
          rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
          exact_mod_cast multiple_count n T d (Nat.pos_of_mem_divisors hd)
            ((Nat.le_of_dvd (mem_Icc.mp hq).1 (Nat.dvd_of_mem_divisors hd)).trans ((mem_Icc.mp hq).2.trans hc))
        _ = _ := by simp [nsmul_eq_mul,mul_comm]
    _ ≤ _ := by
      rw [← mul_sum]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (SqrtBandPrefixArithmetic.divisor_prefix C) (by positivity : (0:ℝ) ≤ 2*(T:ℝ))

private theorem cap_high {n H B C k : ℕ} (hn : 0<n) (hh : H ≤ n) (hb : B ≤ C)
    (hk : n ≤ 2*k) : |capSpectrum n B H k| ≤ (4/(n:ℝ)) * ∑ q ∈ Icc 1 C, block q k := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hz : 0 < 2*Real.pi*(k:ℝ) := by positivity
  have hz' : (n:ℝ) ≤ 2*Real.pi*(k:ℝ) := by
    have h := Real.pi_gt_three
    have hnk : (n:ℝ) ≤ 2*k := by exact_mod_cast hk
    nlinarith only [hnk, mul_nonneg (show 0≤Real.pi-1 by linarith) hk'.le]
  rw [SqrtBandRamanujanBound.capSpectrum_eq_ramanujan hn hh]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ Icc 1 B, (4/(n:ℝ))*block q k := by
      apply sum_le_sum
      intro q hq
      rw [abs_mul]
      apply mul_le_mul _ (ram_le_block q k (mem_Icc.mp hq).1) (abs_nonneg _) (by positivity)
      rw [abs_div,abs_mul,abs_of_pos hz,abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply (div_le_div_iff₀ hz hn').mpr
      calc
        _ ≤ 2*1*(n:ℝ) := by gcongr; exact Real.abs_sin_le_one _
        _ ≤ _ := by linarith
    _ ≤ _ := by
      rw [←mul_sum]; apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hb) (fun q _ _ => block_nonneg _ _)

/-- If |a+b-n| is at least n-T then a is within T of an endpoint on the corresponding side. -/
private theorem edge_mass {n k T : ℕ} (hk : n-T < k) :
    mass n k ≤ 2*((T:ℝ)+1)*(Real.log n)^2 := by
  let S := (pairs n).filter (fun p => distance n p = k)
  let tag (p : ℕ × ℕ) : ℕ × Bool :=
    (if n ≤ p.1+p.2 then n-p.1 else p.1, decide (n ≤ p.1+p.2))
  have info {p : ℕ × ℕ} (hp : p ∈ S) : p.1 ≤ n ∧ p.2 ≤ n ∧ ((p.1:ℤ)+p.2-n).natAbs = k := by
    obtain ⟨h,hk⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp h).1
    exact ⟨Nat.lt_succ_iff.mp (mem_range.mp ha),Nat.lt_succ_iff.mp (mem_range.mp hb),hk⟩
  have hc : S.card ≤ ((range (T+1)).product (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn tag
    · intro p hp
      obtain ⟨ha,hb,hk'⟩ := info (mem_coe.mp hp)
      apply mem_product.mpr
      refine ⟨mem_range.mpr ?_,mem_univ _⟩
      dsimp [tag]; split <;> omega
    · intro p hp q hq he
      obtain ⟨ha,hb,hp'⟩ := info (mem_coe.mp hp)
      obtain ⟨hc,hd,hq'⟩ := info (mem_coe.mp hq)
      have hf := congrArg (Prod.fst : ℕ × Bool → ℕ) he
      have hs : n ≤ p.1+p.2 ↔ n ≤ q.1+q.2 := by simpa [tag,decide_eq_decide] using congrArg Prod.snd he
      by_cases ht : n ≤ p.1+p.2
      · simp only [tag,ht,hs.mp ht,ite_true] at hf; exact Prod.ext (by omega) (by omega)
      · simp only [tag,ht,mt hs.mpr ht,ite_false] at hf; exact Prod.ext (by omega) (by omega)
  have cc : (S.card:ℝ) ≤ 2*((T:ℝ)+1) := by simpa [mul_comm] using (show (S.card:ℝ) ≤ (((range (T+1)).product (univ : Finset Bool)).card : ℝ) by exact_mod_cast hc)
  have hw (a : ℕ) : 0 ≤ w a := by unfold w; split <;> positivity
  have hw' (a : ℕ) (ha : a ≤ n) : w a ≤ Real.log n := by
    unfold w; split
    · rename_i h; exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast ha)
    · exact Real.log_natCast_nonneg _
  calc
    _ ≤ ∑ _p ∈ S, (Real.log n)^2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨ha,hb,_⟩ := info hp
      rw [pow_two]; exact mul_le_mul (hw' _ ha) (hw' _ hb) (hw _) (Real.log_natCast_nonneg _)
    _ = (S.card:ℝ)*(Real.log n)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right cc (sq_nonneg _)

/-- A moving terminal window, on the entire frozen mask. -/
theorem terminal_sum : ∃ N : ℕ, ∀ n ≥ N, ∀ T : ℕ, C₂ n ≤ T → 2*T ≤ n →
    (∑ k ∈ Ioc (n-T) n, |mass n k * kernel (band n) k|) ≤
      (2*((T:ℝ)+1)*(Real.log n)^2) * (8/n) * (2*T*C₂ n*(1+Real.log (C₂ n))) := by
  obtain ⟨N,hN⟩ := eventually_kernel_eq_capDifference
  obtain ⟨G,hG⟩ := Conjectures.Goldbach.SqrtArcSeparationScale
  refine ⟨max N G, fun n hn T hCT hT => ?_⟩
  obtain ⟨hC,hs⟩ := hG n ((le_max_right ..).trans hn)
  change C₁ n < C₂ n at hC
  change 2*width n (C₂ n)*C₂ n < n at hs
  have hn₀ : 0 < n := by omega
  have hb : 1 ≤ C₂ n := by omega
  have hh : width n (C₂ n) ≤ n := by
    have hp := Nat.le_mul_of_pos_right (width n (C₂ n)) hb
    nlinarith only [hp,hs]
  have hj : width n (C₁ n) ≤ width n (C₂ n) := by unfold width; gcongr
  let P := 2*((T:ℝ)+1)*(Real.log n)^2
  have per (k : ℕ) (hk : k ∈ Ioc (n-T) n) : |mass n k * kernel (band n) k| ≤
      (P*(8/n))*(∑ q ∈ Icc 1 (C₂ n), block q k) := by
    have hnk : n ≤ 2*k := by have := (mem_Ioc.mp hk).1; omega
    have hkp : 0 < k := (Nat.zero_le _).trans_lt (mem_Ioc.mp hk).1
    rw [abs_mul,abs_of_nonneg (mass_nonneg n k),hN n ((le_max_left ..).trans hn) k hkp]
    have h₁ := cap_high (B:=C₁ n) (C:=C₂ n) hn₀ (hj.trans hh) hC.le hnk
    have h₂ := cap_high (B:=C₂ n) (C:=C₂ n) hn₀ hh le_rfl hnk
    calc
      _ ≤ P * ((4/(n:ℝ))*(∑ q ∈ Icc 1 (C₂ n), block q k) +
               (4/(n:ℝ))*(∑ q ∈ Icc 1 (C₂ n), block q k)) :=
        mul_le_mul (edge_mass (mem_Ioc.mp hk).1) ((abs_sub ..).trans (add_le_add h₂ h₁))
          (abs_nonneg _) (by dsimp [P]; positivity)
      _ = _ := by ring
  refine (sum_le_sum per).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (block_window n T (C₂ n) hCT) (by dsimp [P]; positivity)

/-- A terminal interval of width asymptotic to one half of n^(3/4). -/
noncomputable def tailWidth (n : ℕ) : ℕ := ⌊(n:ℝ)^(3/4:ℝ)/2⌋₊

/-- Absolute endpoint contribution on the frozen sqrt-minus-cube mask. -/
theorem endpoint_budget : ∃ N : ℕ, ∀ n ≥ N,
    (∑ k ∈ Ioc (n-tailWidth n) n, |mass n k * kernel (band n) k|) ≤
      768*(n:ℝ)/(Nat.log 2 (n+2):ℝ) := by
  obtain ⟨N,hN⟩ := terminal_sum
  refine ⟨max 4 N, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := (le_max_left ..).trans hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  let T := tailWidth n
  let C := C₂ n
  let L := Nat.log 2 (n+2)
  have hLnat : 2 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega : 2^2 ≤ n+2)
  have hL : (2:ℝ) ≤ L := by exact_mod_cast hLnat
  have hL0 : (0:ℝ) < L := by linarith
  have hL4 : (2:ℝ) ≤ (L:ℝ)^4 := by calc
    _ ≤ (2:ℝ)^4 := by norm_num
    _ ≤ _ := by gcongr
  have hC : (C:ℝ) ≤ Real.sqrt n/(L:ℝ)^4 := Nat.floor_le (by positivity)
  have hT : (T:ℝ) ≤ (n:ℝ)^(3/4:ℝ)/2 := Nat.floor_le (by positivity)
  have hs : Real.sqrt (n:ℝ) ≤ (n:ℝ)^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow]; apply Real.rpow_le_rpow_of_exponent_le h1; norm_num
  have hlarge : (n:ℝ)^(3/4:ℝ) ≤ n := by
    calc
      _ ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = _ := Real.rpow_one _
  have hct : C ≤ T := by
    apply Nat.le_floor
    exact hC.trans (div_le_div₀ (by positivity) hs (by norm_num) hL4)
  have ht2 : 2*T ≤ n := by exact_mod_cast (show 2*(T:ℝ) ≤ n by linarith)
  have hroot : (2:ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast (show 2^2 ≤ n by omega))
  have ht1 : 1 ≤ T := Nat.le_floor (by push_cast; linarith)
  have htR : (1:ℝ) ≤ T := by exact_mod_cast ht1
  have hC8 := SqrtBandPrefixScale.scale n (by omega)
  have hlog : Real.log n ≤ 2*(L:ℝ) := hC8.2.2.2.1
  have hcn : C ≤ n := (le_max_left C 1).trans hC8.2.2.1
  have hlogC : 1 + Real.log C ≤ 3*(L:ℝ) := by
    by_cases hc0 : C=0
    · simp [hc0]; linarith
    · have hh := Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hc0) : (0:ℝ)<C) (by exact_mod_cast hcn : (C:ℝ) ≤ n)
      linarith
  have hTC : (T:ℝ)^2 * (C:ℝ) * (L:ℝ)^4 ≤ (n:ℝ)^2 := by
    rw [mul_assoc]
    have hc' := (le_div_iff₀ (pow_pos hL0 4)).mp hC
    calc
      _ ≤ ((n:ℝ)^(3/4:ℝ))^2 * Real.sqrt n := by gcongr; linarith
      _ = _ := by rw [Real.sqrt_eq_rpow, ←Real.rpow_natCast, ←Real.rpow_mul hn0.le, ←Real.rpow_add hn0]; norm_num
  refine (hN n ((le_max_right ..).trans hn) T hct ht2).trans ?_
  change (2*((T:ℝ)+1)*(Real.log n)^2)*(8/n)*(2*T*C*(1+Real.log C)) ≤ _
  calc
    _ ≤ (2*(2*(T:ℝ))*(2*(L:ℝ))^2)*(8/n)*(2*T*C*(3*(L:ℝ))) := by
      gcongr; linarith [Real.log_natCast_nonneg C]
    _ = 768*((T:ℝ)^2*(C:ℝ)*(L:ℝ)^4)/(n*L) := by field_simp [hn0.ne',hL0.ne']; ring
    _ ≤ 768*((n:ℝ)^2)/(n*L) := by gcongr
    _ = _ := by change _ = 768*(n:ℝ)/(L:ℝ); field_simp [hn0.ne',hL0.ne']

open MeasureTheory
open scoped Interval

/-- The endpoint window belongs to the strict high-frequency side of the accepted cutoff. -/
theorem cutoff_le_endpoint_start {n : ℕ} (hn : 4 ≤ n) :
    SqrtBandGrowingPrefix.cutoff n ≤ n - tailWidth n := by
  let L := Nat.log 2 (n+2)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL : (2:ℝ) ≤ L := by exact_mod_cast (Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2^2 ≤ n+2))
  have hC : (C₂ n:ℝ)*(L:ℝ)^4 ≤ Real.sqrt n :=
    (le_div_iff₀ (by positivity : 0 < (L:ℝ)^4)).mp (Nat.floor_le (by positivity))
  have hL2 : (2:ℝ) ≤ (L:ℝ)^2 := by nlinarith [sq_nonneg ((L:ℝ)-2)]
  have hc : 2*SqrtBandGrowingPrefix.cutoff n ≤ n := by
    unfold SqrtBandGrowingPrefix.cutoff
    change 2*(C₂ n*L^2) ≤ n
    exact_mod_cast (calc
      2*((C₂ n:ℝ)*(L:ℝ)^2) ≤ (C₂ n:ℝ)*(L:ℝ)^4 := by
        nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (C₂ n) : (0:ℝ) ≤ C₂ n) (sq_nonneg (L:ℝ))) (sub_nonneg.mpr hL2)]
      _ ≤ Real.sqrt n := hC
      _ ≤ (n:ℝ) := by rw [Real.sqrt_le_iff]; exact ⟨h1.trans' (by norm_num), by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]⟩)
  have hT : (tailWidth n:ℝ) ≤ (n:ℝ)^(3/4:ℝ)/2 := Nat.floor_le (by positivity)
  have hr : (n:ℝ)^(3/4:ℝ) ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (3/4:ℝ) ≤ 1)
  have ht : 2*tailWidth n ≤ n := by exact_mod_cast (show 2*(tailWidth n:ℝ) ≤ n by linarith)
  omega

/-- Original signed even-frequency exponential sum restricted to n - T < |a+b-n| ≤ n. -/
noncomputable def endpointEvenOff (n : ℕ) (t : ℝ) : ℂ :=
  SqrtBandEvenPrefixTransfer.shortEvenOff n n t -
    SqrtBandEvenPrefixTransfer.shortEvenOff n (n-tailWidth n) t

private theorem cap_measurable (n C H : ℕ) : MeasurableSet (cap n C H) := by
  unfold cap
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  simp only [← and_assoc]
  rw [Set.ofPred_and]
  exact (MeasurableSet.const _).inter
    ((isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet)

theorem endpoint_even_eq (n : ℕ) :
    (∫ t in (0:ℝ)..1, (band n).indicator (endpointEvenOff n) t).re =
      ∑ k ∈ (Ioc (n-tailWidth n) n).filter Even, mass n k * kernel (band n) k := by
  let m := n-tailWidth n
  let f := SqrtBandEvenPrefixTransfer.shortEvenOff n
  have hm : m ≤ n := Nat.sub_le ..
  have hM : MeasurableSet (band n) := (cap_measurable ..).diff (cap_measurable ..)
  have hi (D : ℕ) : IntervalIntegrable ((band n).indicator (f D)) volume 0 1 := by
    have hc : Continuous (f D) := by
      unfold f SqrtBandEvenPrefixTransfer.shortEvenOff
      exact continuous_finsetSum _ (fun p _ => by unfold SqrtBandEvenPrefixTransfer.E; fun_prop)
    exact ⟨(hc.intervalIntegrable 0 1).1.indicator hM, (hc.intervalIntegrable 0 1).2.indicator hM⟩
  have hp (D : ℕ) : (∫ t in (0:ℝ)..1, (band n).indicator (f D) t).re =
      ∑ k ∈ (Icc 1 D).filter Even, mass n k * kernel (band n) k :=
    SqrtBandEvenPrefixTransfer.band_prefix_eq n D
  have hf (t:ℝ) : (band n).indicator (endpointEvenOff n) t =
      (band n).indicator (f n) t - (band n).indicator (f m) t := by
    by_cases ht : t ∈ band n <;> simp [ht,endpointEvenOff,f,m]
  have hs : (Icc 1 n).filter Even = (Icc 1 m).filter Even ∪ (Ioc m n).filter Even := by
    ext k; by_cases h : Even k <;> simp [h]; omega
  have hd : Disjoint ((Icc 1 m).filter Even) ((Ioc m n).filter Even) := by
    apply Finset.disjoint_left.mpr
    intro k hk hq
    exact (not_lt_of_ge (mem_Icc.mp (mem_filter.mp hk).1).2) (mem_Ioc.mp (mem_filter.mp hq).1).1
  rw [intervalIntegral.integral_congr (fun t _ => hf t),intervalIntegral.integral_sub (hi n) (hi m),
    Complex.sub_re,hp,hp,hs,Finset.sum_union hd]
  abel

/-- The f2ca high leaf's terminal even-frequency component is o(n) on the frozen mask. -/
theorem endpoint_even_o : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    |(∫ t in (0:ℝ)..1, (band n).indicator (endpointEvenOff n) t).re| ≤ ε*n := by
  intro ε hε
  obtain ⟨N,hN⟩ := endpoint_budget
  obtain ⟨M,hM⟩ := SqrtBandPrefixScale.eventually_budget 768 (by norm_num) ε hε
  refine ⟨max N M,fun n hn => ?_⟩
  rw [endpoint_even_eq]
  exact (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun k _ _ => abs_nonneg _)).trans ((hN n ((le_max_left ..).trans hn)).trans (hM n ((le_max_right ..).trans hn)))

end SqrtBandHighEndpoint
open Finset MeasureTheory
namespace SqrtTailPartition
noncomputable def cap (n C H : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ C ∧ a ≤ q ∧ a.Coprime q ∧ |t - (a : ℝ)/q| ≤ (H : ℝ)/((q : ℝ)*n)}
noncomputable def mask (n : ℕ) : Set ℝ :=
  let L := Nat.log 2 (n+2)
  let B := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
  let C := ⌊Real.sqrt (n:ℝ)/(L:ℝ)^4⌋₊
  let H := fun A : ℕ => 256*A*L^2
  cap n C (H C) \ cap n B (H B)
noncomputable def D (n : ℕ) : ℕ :=
  let L := Nat.log 2 (n+2)
  (⌊Real.sqrt (n:ℝ)/(L:ℝ)^4⌋₊ : ℕ) * L^2
noncomputable def E (n : ℕ) : ℕ := n - ⌊(n:ℝ)^(3/4:ℝ)/2⌋₊
noncomputable def weight (k : ℕ) : ℝ := if k.Prime then Real.log k else 0
noncomputable def phase (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
def offset (n : ℕ) (p : ℕ × ℕ) : ℤ := (p.1:ℤ)+p.2-n
def dist (n : ℕ) (p : ℕ × ℕ) : ℕ := (offset n p).natAbs
def base (n : ℕ) := ((range (n+1)).product (range (n+1))).filter (fun p => offset n p ≠ 0 ∧ Even (offset n p))
noncomputable def term (n : ℕ) (p : ℕ × ℕ) (t : ℝ) : ℂ :=
  ((weight p.1 * weight p.2 : ℝ):ℂ)*phase (((p.1:ℝ)+p.2-n)*t)
noncomputable def integralFor (n : ℕ) (P : (ℕ × ℕ) → Prop) [DecidablePred P] : ℝ :=
  (∫ t in (0:ℝ)..1, (mask n).indicator (fun u => ∑ p ∈ (base n).filter P, term n p u) t).re

def floorProperty (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n → -(ε*(n:ℝ)) ≤ f n

private theorem capMeasurable (n C H : ℕ) : MeasurableSet (cap n C H) := by
  unfold cap
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  simp only [← and_assoc]
  rw [Set.ofPred_and]
  exact (MeasurableSet.const _).inter
    ((isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet)

private theorem joinIntegral (n : ℕ) :
    integralFor n (fun p => D n < dist n p) =
      integralFor n (fun p => D n < dist n p ∧ dist n p ≤ E n) +
      integralFor n (fun p => D n < dist n p ∧ E n < dist n p) := by
  let A := (base n).filter (fun p => D n < dist n p ∧ dist n p ≤ E n)
  let B := (base n).filter (fun p => D n < dist n p ∧ E n < dist n p)
  have disj : Disjoint A B := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (not_lt_of_ge (mem_filter.mp hp).2.2) (mem_filter.mp hq).2.2
  have full : (base n).filter (fun p => D n < dist n p) = A ∪ B := by
    ext p
    simp only [A,B,mem_filter,mem_union]
    constructor
    · rintro ⟨ha,hp⟩
      rcases le_or_gt (dist n p) (E n) with h | h
      · exact .inl ⟨ha,hp,h⟩
      · exact .inr ⟨ha,hp,h⟩
    · rintro (⟨ha,hp,_⟩ | ⟨ha,hp,_⟩) <;> exact ⟨ha,hp⟩
  let F (s : Finset (ℕ × ℕ)) (t : ℝ) := (mask n).indicator (fun u => ∑ p ∈ s, term n p u) t
  have int (s : Finset (ℕ × ℕ)) : IntervalIntegrable (F s) volume 0 1 := by
    have hc : Continuous (fun t => ∑ p ∈ s, term n p t) := continuous_finsetSum _ (fun p _ => by unfold term phase; fun_prop)
    have hm : MeasurableSet (mask n) := (capMeasurable ..).diff (capMeasurable ..)
    exact ⟨(hc.intervalIntegrable 0 1).1.indicator hm, (hc.intervalIntegrable 0 1).2.indicator hm⟩
  change (∫ t in (0:ℝ)..1, F _ t).re = (∫ t in (0:ℝ)..1, F A t).re + (∫ t in (0:ℝ)..1, F B t).re
  rw [full, ← Complex.add_re, ← intervalIntegral.integral_add (int A) (int B)]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ mask n
  · simp only [F, Set.indicator_of_mem ht, sum_union disj]
  · simp [F, Set.indicator_of_notMem ht]

end SqrtTailPartition
namespace SqrtTailPartition
open Finset MeasureTheory

private theorem evenEndpoint_eq (n : ℕ) (hn : 4 ≤ n) (t : ℝ) :
    (∑ p ∈ (base n).filter (fun p => D n < dist n p ∧ E n < dist n p), term n p t) =
      SqrtBandHighEndpoint.endpointEvenOff n t := by
  have hDE : D n ≤ E n := SqrtBandHighEndpoint.cutoff_le_endpoint_start hn
  unfold SqrtBandHighEndpoint.endpointEvenOff SqrtBandEvenPrefixTransfer.shortEvenOff
    SqrtBandEvenPrefixTransfer.shortPairs
  simp only [base, filter_filter, sum_filter]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  have hdist : dist n p ≤ n := by
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    have h₁ := mem_range.mp hp₁
    have h₂ := mem_range.mp hp₂
    unfold dist offset
    omega
  change (if (offset n p ≠ 0 ∧ Even (offset n p)) ∧ (D n < dist n p ∧ E n < dist n p) then term n p t else 0) =
    (if offset n p ≠ 0 ∧ Even (offset n p) ∧ dist n p ≤ n then term n p t else 0) -
    (if offset n p ≠ 0 ∧ Even (offset n p) ∧ dist n p ≤ E n then term n p t else 0)
  by_cases ho : offset n p = 0 <;> by_cases hv : Even (offset n p) <;> simp [ho,hv,hdist]
  by_cases hend : dist n p ≤ E n
  · simp [hend]
  · have hd : D n < dist n p := hDE.trans_lt (Nat.lt_of_not_ge hend)
    simp [hend,hd,Nat.lt_of_not_ge hend]

theorem terminal_proved : floorProperty (fun n => integralFor n (fun p => D n < dist n p ∧ E n < dist n p)) := by
  intro ε hε
  obtain ⟨N,hN⟩ := SqrtBandHighEndpoint.endpoint_even_o ε hε
  refine ⟨max 4 N,fun n hn _ => ?_⟩
  have h4 : 4 ≤ n := (le_max_left _ _).trans hn
  have h := hN n ((le_max_right _ _).trans hn)
  have hx := (abs_le.mp h).1
  change -(ε*(n:ℝ)) ≤ integralFor n (fun p => D n < dist n p ∧ E n < dist n p)
  unfold integralFor
  simp_rw [evenEndpoint_eq n h4]
  exact hx

end SqrtTailPartition

theorem Conjectures.Cuts.Task56810b879ba2f247fb42ae60 : (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         Even x4 →           have x7 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ));           have x8 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊;           have x9 : ℕ := ⌊√(↑x4 : ℝ) / (↑x7 : ℝ) ^ (4 : ℕ)⌋₊;           have x10 : ℕ → ℕ := fun (x10 : ℕ) => (256 : ℕ) * x10 * x7 ^ (2 : ℕ);           have x11 : ℕ → ℕ → Set ℝ := fun (x11 x12 : ℕ) => {x13 : ℝ | ∃ (x14 : ℕ) (x15 : ℕ), (1 : ℕ) ≤ x14 ∧ x14 ≤ x11 ∧ x15 ≤ x14 ∧ x15.Coprime x14 ∧ |x13 - (↑x15 : ℝ) / (↑x14 : ℝ)| ≤ (↑x12 : ℝ) / ((↑x14 : ℝ) * (↑x4 : ℝ))};           have x12 : ℕ → ℝ := fun (x12 : ℕ) => if Nat.Prime x12 then Real.log (↑x12 : ℝ) else (0 : ℝ);           have x13 : ℝ → ℂ := fun (x13 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x13) : ℂ) * Complex.I);           have x14 : Finset ℕ := Finset.range (x4 + (1 : ℕ));           have x15 : ℕ × ℕ → ℤ := fun (x15 : ℕ × ℕ) => (↑x15.1 : ℤ) + (↑x15.2 : ℤ) - (↑x4 : ℤ);           have x16 : Finset (ℕ × ℕ) := {x16 ∈ x14.product x14 | x15 x16 ≠ (0 : ℤ) ∧ Even (x15 x16)};           -(x1 * (↑x4 : ℝ)) ≤ (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), (x11 x9 (x10 x9) \ x11 x8 (x10 x8)).indicator (fun (x18 : ℝ) => ∑ x19 ∈ x16 with x9 * x7 ^ (2 : ℕ) < (x15 x19).natAbs ∧ x4 - ⌊(↑x4 : ℝ) ^ (3 / 4 : ℝ) / (2 : ℝ)⌋₊ < (x15 x19).natAbs, (↑(x12 x19.1 * x12 x19.2) : ℂ) * x13 (((↑x19.1 : ℝ) + (↑x19.2 : ℝ) - (↑x4 : ℝ)) * x18)) x17).re) := by
  exact SqrtTailPartition.terminal_proved
