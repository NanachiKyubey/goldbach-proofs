import Mathlib

open scoped BigOperators
open MeasureTheory Set
noncomputable section

namespace MajorArcElementary

def unitMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsFiniteMeasure unitMeasure := by
  unfold unitMeasure
  infer_instance

def approximationSet (k : ℤ) (δ : ℝ) : Set ℝ := {t | ∃ a : ℤ, |(k:ℝ)*t-a| ≤ δ}

def coverInterval (k a : ℤ) (δ : ℝ) : Set ℝ :=
  Icc ((a:ℝ)/k-δ/|(k:ℝ)|) ((a:ℝ)/k+δ/|(k:ℝ)|)

theorem approximation_cover (k : ℤ) (hk : k ≠ 0) (δ : ℝ) (_hδ : 0≤δ) (hδ1 : δ≤1) :
    approximationSet k δ ∩ Ioc 0 1 ⊆
      ⋃ a ∈ Finset.Icc (-(k.natAbs:ℤ)-1) ((k.natAbs:ℤ)+1), coverInterval k a δ := by
  intro t ht
  obtain ⟨⟨a,ha⟩,ht0,ht1⟩ := ht
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hkpos : 0 < |(k:ℝ)| := abs_pos.mpr hkR
  have habs : |(a:ℝ)| ≤ |(k:ℝ)|+1 := by
    have hb : |(a:ℝ)| ≤ |(k:ℝ)*t-(a:ℝ)|+|(k:ℝ)*t| := by
      have he : (a:ℝ)=((k:ℝ)*t)-((k:ℝ)*t-(a:ℝ)) := by ring
      calc
        _ = |((k:ℝ)*t)-((k:ℝ)*t-(a:ℝ))| := congrArg abs he
        _ ≤ |(k:ℝ)*t|+|((k:ℝ)*t)-(a:ℝ)| := by
          simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le ((k:ℝ)*t) 0 ((k:ℝ)*t-(a:ℝ))
        _ = _ := by ring
    rw [abs_mul,abs_of_pos ht0] at hb
    have hm := mul_le_mul_of_nonneg_left ht1 hkpos.le
    nlinarith only [ha,hb,hm,hδ1]
  have haI : a ∈ Finset.Icc (-(k.natAbs:ℤ)-1) ((k.natAbs:ℤ)+1) := by
    apply Finset.mem_Icc.mpr
    have ha' := abs_le.mp habs
    have he : ((k.natAbs:ℤ):ℝ)=|(k:ℝ)| := by norm_cast
    rw [← he] at ha'
    have hlo : -((k.natAbs:ℤ):ℝ)-1 ≤ (a:ℝ) := by linarith only [ha'.1]
    have hhi : (a:ℝ) ≤ ((k.natAbs:ℤ):ℝ)+1 := ha'.2
    exact ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩
  have hd : |t-(a:ℝ)/k| ≤ δ/|(k:ℝ)| := by
    apply (le_div_iff₀ hkpos).mpr
    have he : (t-(a:ℝ)/k)*(k:ℝ)=(k:ℝ)*t-a := by field_simp
    rw [← abs_mul,he]
    exact ha
  apply Set.mem_iUnion.mpr
  refine ⟨a,Set.mem_iUnion.mpr ⟨haI,?_⟩⟩
  change (a:ℝ)/k-δ/|(k:ℝ)| ≤ t ∧ t ≤ (a:ℝ)/k+δ/|(k:ℝ)|
  have hb := abs_le.mp hd
  constructor <;> linarith only [hb.1,hb.2]

theorem cover_interval_volume (k a : ℤ) (hk : k ≠ 0) (δ : ℝ) (hδ : 0≤δ) :
    volume.real (coverInterval k a δ)=2*δ/|(k:ℝ)| := by
  have hkpos : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  unfold coverInterval
  rw [Real.volume_real_Icc_of_le (by have := div_nonneg hδ hkpos.le; linarith)]
  ring

theorem approximation_measure (k : ℤ) (hk : k ≠ 0) (δ : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1) :
    unitMeasure.real (approximationSet k δ) ≤ 10*δ := by
  classical
  let R := Finset.Icc (-(k.natAbs:ℤ)-1) ((k.natAbs:ℤ)+1)
  have hkpos : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  have hN : (1:ℝ) ≤ k.natAbs := by exact_mod_cast (Int.natAbs_pos.mpr hk)
  have habs : (k.natAbs:ℝ)=|(k:ℝ)| := by
    have he := congrArg (fun x : ℤ => (x:ℝ)) (Int.natCast_natAbs k)
    simp at he ⊢
  have hcard : R.card=2*k.natAbs+3 := by
    dsimp [R]
    rw [Int.card_Icc]
    omega
  have hs : unitMeasure.real (approximationSet k δ) =
      unitMeasure.real (approximationSet k δ ∩ Ioc 0 1) := by
    unfold unitMeasure
    simp only [measureReal_restrict_apply' measurableSet_Ioc,inter_assoc,inter_self]
  have hb (a : ℤ) : unitMeasure.real (coverInterval k a δ) ≤ 2*δ/|(k:ℝ)| := by
    unfold unitMeasure
    rw [measureReal_restrict_apply' measurableSet_Ioc]
    calc
      _ ≤ volume.real (coverInterval k a δ) := measureReal_mono inter_subset_left (by
        simp [coverInterval,Real.volume_Icc])
      _ = _ := cover_interval_volume k a hk δ hδ
  calc
    _ = unitMeasure.real (approximationSet k δ ∩ Ioc 0 1) := hs
    _ ≤ unitMeasure.real (⋃ a ∈ R, coverInterval k a δ) :=
      measureReal_mono (approximation_cover k hk δ hδ hδ1) (measure_ne_top _ _)
    _ ≤ ∑ a ∈ R, unitMeasure.real (coverInterval k a δ) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ R, 2*δ/|(k:ℝ)| := Finset.sum_le_sum fun a _ => hb a
    _ = (2*(k.natAbs:ℝ)+3)*(2*δ/|(k:ℝ)|) := by simp [hcard]
    _ ≤ 10*δ := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hkpos).mpr
      rw [← habs]
      nlinarith [mul_nonneg hδ (sub_nonneg.mpr hN)]

def majorSet (L : ℤ) (Q : ℕ) (δ : ℝ) : Set ℝ :=
  {t | ∃ q : ℕ, 1≤q ∧ q≤Q ∧ ∃ a : ℤ, |(q:ℝ)*(L:ℝ)*t-a| ≤ δ}

theorem major_measure (L : ℤ) (hL : L ≠ 0) (Q : ℕ) (δ : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1) :
    unitMeasure.real (majorSet L Q δ) ≤ 10*(Q:ℝ)*δ := by
  classical
  have hs : majorSet L Q δ = ⋃ q ∈ Finset.Icc 1 Q, approximationSet ((q:ℤ)*L) δ := by
    ext t
    simp only [majorSet,approximationSet,mem_ofPred_eq,mem_iUnion,Finset.mem_Icc,Int.cast_mul,Int.cast_natCast]
    aesop
  rw [hs]
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, unitMeasure.real (approximationSet ((q:ℤ)*L) δ) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, 10*δ := by
      apply Finset.sum_le_sum
      intro q hq
      have hq0 : (q:ℤ) ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
      exact approximation_measure _ (mul_ne_zero hq0 hL) δ hδ hδ1
    _ = _ := by simp [Nat.card_Icc]; ring

def polynomialMajor (P : Polynomial ℤ) (M : ℕ) : Set ℝ :=
  majorSet P.leadingCoeff M.sqrt ((M.sqrt:ℝ)/(M:ℝ)^P.natDegree)

theorem polynomial_major_measure (P : Polynomial ℤ) (hP : 1≤P.natDegree)
    (M : ℕ) (hM : 2≤M) : unitMeasure.real (polynomialMajor P M) ≤ 10*(M:ℝ)/(M:ℝ)^P.natDegree := by
  have hL : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro he
    simp [he] at hP)
  have hm : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hm1 : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by omega)
  have hQ : (M.sqrt:ℝ) ≤ M := by exact_mod_cast Nat.sqrt_le_self M
  have hpow : (M:ℝ) ≤ (M:ℝ)^P.natDegree := by
    simpa only [pow_one] using pow_le_pow_right₀ hm1 hP
  have hd : (M.sqrt:ℝ)/(M:ℝ)^P.natDegree ≤ 1 :=
    (div_le_one (pow_pos hm _)).mpr (hQ.trans hpow)
  have hs : (M.sqrt:ℝ)^2 ≤ M := by exact_mod_cast Nat.sqrt_le' M
  have hb := major_measure P.leadingCoeff hL M.sqrt ((M.sqrt:ℝ)/(M:ℝ)^P.natDegree)
    (by positivity) hd
  calc
    _ ≤ 10*(M.sqrt:ℝ)*((M.sqrt:ℝ)/(M:ℝ)^P.natDegree) := hb
    _ = 10*(M.sqrt:ℝ)^2/(M:ℝ)^P.natDegree := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)

end MajorArcElementary

theorem Conjectures.Cuts.Taskfda5c5ecdd97f9f6308a93e2 :
∀ (x1 : Polynomial ℤ), (1 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℕ), (2 : ℕ) ≤ x3 → (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (0 : ℝ) (1 : ℝ))).real {x5 : ℝ | ∃ (x6 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3.sqrt ∧ ∃ (x7 : ℤ), |↑x6 * ↑x1.leadingCoeff * x5 - ↑x7| ≤ ↑x3.sqrt / ↑x3 ^ x1.natDegree} ≤ (10 : ℝ) * ↑x3 / ↑x3 ^ x1.natDegree := by
  exact MajorArcElementary.polynomial_major_measure
