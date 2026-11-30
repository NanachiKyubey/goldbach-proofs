import Mathlib

-- child 1 zh: 证明低段截断素数（立方不超过 n）指数和在单位圆上的 L2 积分最终不超过 n 除以 5933952。
-- child 1 en: Prove that the full-circle L2 energy of the low-prime cutoff exponential sum (primes with cube at most n) is eventually at most n over 5933952.
-- child 2 zh: 在去除低段截断后，证明完整素数对数加权指数和在正共振次弧上的平方积分最终不超过 25n 除以 14688。
-- child 2 en: After removing the low-prime cutoff, prove that the squared L2 energy of the full prime logarithmic exponential sum on the resonant minor arcs is eventually at most 25n over 14688.

theorem Conjectures.Cuts.Cutaab64f03936b3e6c95cb3a1e
    (hLow : ∃ N : ℕ, ∀ n ≥ N, Even n →
      intervalIntegral
        (fun t : ℝ =>
          ‖Finset.sum (Finset.range (n + 1)) (fun k =>
            ((if k ^ 3 ≤ n then if Nat.Prime k then Real.log (k : ℝ) else 0 else 0 : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I))‖ ^ 2)
        (0 : ℝ) 1 MeasureTheory.volume ≤ (n : ℝ) / 5933952)
    (hFull : let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0;
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I);
      let S := fun (n : ℕ) (t : ℝ) =>
        Finset.sum (Finset.range (n + 1)) (fun k => (w k : ℂ) * E ((k : ℝ) * t));
      let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2;
      let arcs := fun n : ℕ =>
        {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))};
      let L := fun n : ℕ => max 1 (Nat.log 2 n / 2);
      let K := fun (n : ℕ) (t : ℝ) =>
        (∑ j ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L n : ℝ);
      let B := fun n : ℕ => {t : ℝ | t ∉ arcs n ∧ (1 : ℝ) / 2 < K n t};
      ∃ N : ℕ, ∀ n ≥ N, Even n →
        intervalIntegral ((B n).indicator (fun t => ‖S n t‖ ^ 2)) (0 : ℝ) 1 MeasureTheory.volume ≤
          (25 : ℝ) * (n : ℝ) / 14688) :
    (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let low := fun (n k : ℕ) => if k^3≤n then w k else 0; let high := fun (n k : ℕ) => w k-low n k; let I := fun (n:ℕ) (a b:ℕ→ℝ) => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume; let L := fun n : ℕ => max 1 (Nat.log 2 n / 2); let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ); let B := fun n : ℕ => {t : ℝ | t ∉ arcs n ∧ (1:ℝ)/2 < K n t}; let U := fun (n : ℕ) (a : ℕ → ℝ) => intervalIntegral ((B n).indicator (fun t => ‖S n a t‖^2)) (0:ℝ) 1 MeasureTheory.volume; ∃ N : ℕ, ∀ n ≥ N, Even n → U n (high n) ≤ (n:ℝ)/576) := by
  let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
  let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let S := fun (n : ℕ) (f : ℕ → ℝ) (t : ℝ) =>
    Finset.sum (Finset.range (n + 1)) (fun k => (f k : ℂ) * E ((k : ℝ) * t))
  let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
  let arcs := fun n : ℕ =>
    {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}
  let low := fun (n k : ℕ) => if k ^ 3 ≤ n then w k else 0
  let high := fun (n k : ℕ) => w k - low n k
  let L := fun n : ℕ => max 1 (Nat.log 2 n / 2)
  let K := fun (n : ℕ) (t : ℝ) =>
    (∑ j ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L n : ℝ)
  let B := fun n : ℕ => {t : ℝ | t ∉ arcs n ∧ (1 : ℝ) / 2 < K n t}
  change ∃ N : ℕ, ∀ n ≥ N, Even n →
    intervalIntegral ((B n).indicator (fun t => ‖S n (high n) t‖ ^ 2)) (0 : ℝ) 1 MeasureTheory.volume ≤
      (n : ℝ) / 576
  rcases hLow with ⟨N1, hN1⟩
  rcases hFull with ⟨N2, hN2⟩
  refine ⟨max N1 N2, fun n hn heven => ?_⟩
  have h1 :
      intervalIntegral (fun t => ‖S n (low n) t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume ≤
        (n : ℝ) / 5933952 :=
    hN1 n (le_trans (le_max_left N1 N2) hn) heven
  have h2 :
      intervalIntegral ((B n).indicator (fun t => ‖S n w t‖ ^ 2)) (0 : ℝ) 1 MeasureTheory.volume ≤
        (25 : ℝ) * (n : ℝ) / 14688 :=
    hN2 n (le_trans (le_max_right N1 N2) hn) heven
  have harcs_eq :
      arcs n = ⋃ (q : ℕ) (a : ℕ) (_ : 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q),
        {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))} := by
    ext t
    constructor
    · rintro ⟨q, a, hq1, hq2, ha, hcop, hle⟩
      exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨⟨hq1, hq2, ha, hcop⟩, hle⟩⟩⟩
    · intro ht
      rcases Set.mem_iUnion.mp ht with ⟨q, ht1⟩
      rcases Set.mem_iUnion.mp ht1 with ⟨a, ht2⟩
      rcases Set.mem_iUnion.mp ht2 with ⟨⟨hq1, hq2, ha, hcop⟩, hle⟩
      exact ⟨q, a, hq1, hq2, ha, hcop, hle⟩
  have harcs_meas : MeasurableSet (arcs n) := by
    rw [harcs_eq]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => ?_
    exact (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet
  have hsum_cont : ∀ {α : Type} [AddCommMonoid α] [TopologicalSpace α] [ContinuousAdd α]
      (s : Finset ℕ) (f : ℕ → ℝ → α),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun t => ∑ i ∈ s, f i t) := by
    intro α _ _ _ s f hf
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hK_cont : Continuous (K n) := by
    refine (hsum_cont (Finset.range (L n))
      (fun j t => Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) fun j _ => ?_).div_const _
    exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hB_eq : B n = (arcs n)ᶜ ∩ {t : ℝ | (1 : ℝ) / 2 < K n t} := rfl
  have hB_meas : MeasurableSet (B n) := by
    rw [hB_eq]
    exact harcs_meas.compl.inter (measurableSet_lt measurable_const hK_cont.measurable)
  have hContS : ∀ a : ℕ → ℝ, Continuous (fun t => ‖S n a t‖ ^ 2) := by
    intro a
    refine (Continuous.norm (hsum_cont (Finset.range (n + 1))
      (fun k t => (a k : ℂ) * E ((k : ℝ) * t)) fun k _ => ?_)).pow 2
    refine continuous_const.mul (Complex.continuous_exp.comp ?_)
    exact (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.mul continuous_id))).mul continuous_const
  have hInt_low :
      IntervalIntegrable (fun t => ‖S n (low n) t‖ ^ 2) MeasureTheory.volume 0 1 :=
    (hContS (low n)).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hInt_w :
      IntervalIntegrable (fun t => ‖S n w t‖ ^ 2) MeasureTheory.volume 0 1 :=
    (hContS w).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hInt_high :
      IntervalIntegrable (fun t => ‖S n (high n) t‖ ^ 2) MeasureTheory.volume 0 1 :=
    (hContS (high n)).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hInt_w_B :
      IntervalIntegrable ((B n).indicator (fun t => ‖S n w t‖ ^ 2)) MeasureTheory.volume 0 1 :=
    ⟨hInt_w.1.indicator hB_meas, hInt_w.2.indicator hB_meas⟩
  have hInt_high_B :
      IntervalIntegrable ((B n).indicator (fun t => ‖S n (high n) t‖ ^ 2)) MeasureTheory.volume 0 1 :=
    ⟨hInt_high.1.indicator hB_meas, hInt_high.2.indicator hB_meas⟩
  have hS_eq : ∀ t : ℝ, S n (high n) t = S n w t - S n (low n) t := by
    intro t
    change Finset.sum (Finset.range (n + 1)) (fun k => ((w k - low n k : ℝ) : ℂ) * E ((k : ℝ) * t)) =
      Finset.sum (Finset.range (n + 1)) (fun k => (w k : ℂ) * E ((k : ℝ) * t)) -
        Finset.sum (Finset.range (n + 1)) (fun k => (low n k : ℂ) * E ((k : ℝ) * t))
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_sub, sub_mul]
  have hpt :
      ∀ t : ℝ,
        (B n).indicator (fun u => ‖S n (high n) u‖ ^ 2) t ≤
          ((101 : ℝ) / 100) * (B n).indicator (fun u => ‖S n w u‖ ^ 2) t +
            101 * ‖S n (low n) t‖ ^ 2 := by
    intro t
    by_cases ht : t ∈ B n
    · simp only [ht, Set.indicator_of_mem]
      rw [hS_eq t]
      have hz_le : ‖S n w t - S n (low n) t‖ ≤ ‖S n w t‖ + ‖S n (low n) t‖ :=
        norm_sub_le (S n w t) (S n (low n) t)
      have hzn : 0 ≤ ‖S n w t - S n (low n) t‖ := norm_nonneg _
      have hxn : 0 ≤ ‖S n w t‖ := norm_nonneg _
      have hyn : 0 ≤ ‖S n (low n) t‖ := norm_nonneg _
      have hsq : ‖S n w t - S n (low n) t‖ ^ 2 ≤ (‖S n w t‖ + ‖S n (low n) t‖) ^ 2 := by
        nlinarith
      have hquad :
          (‖S n w t‖ + ‖S n (low n) t‖) ^ 2 ≤
            ((101 : ℝ) / 100) * ‖S n w t‖ ^ 2 + 101 * ‖S n (low n) t‖ ^ 2 := by
        nlinarith [sq_nonneg (‖S n w t‖ / 10 - 10 * ‖S n (low n) t‖)]
      linarith
    · simp only [ht, not_false_eq_true, Set.indicator_of_notMem]
      nlinarith [sq_nonneg ‖S n (low n) t‖]
  have hmono :
      intervalIntegral ((B n).indicator (fun u => ‖S n (high n) u‖ ^ 2)) (0 : ℝ) 1 MeasureTheory.volume ≤
        intervalIntegral
          (fun t => ((101 : ℝ) / 100) * (B n).indicator (fun u => ‖S n w u‖ ^ 2) t +
            101 * ‖S n (low n) t‖ ^ 2)
          (0 : ℝ) 1 MeasureTheory.volume :=
    intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1) hInt_high_B
      ((hInt_w_B.const_mul ((101 : ℝ) / 100)).add (hInt_low.const_mul 101)) (fun t _ => hpt t)
  rw [intervalIntegral.integral_add (hInt_w_B.const_mul ((101 : ℝ) / 100)) (hInt_low.const_mul 101),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  linarith
