import Mathlib
import Conjectures.Goldbach.PacketMangoldtUniformSpectralError

open Finset Filter MeasureTheory ArithmeticFunction
open scoped Topology ArithmeticFunction

-- child 1 zh: 控制二进余弦掩码内窄弧外的冯·芒戈尔特指数和与 Vaughan 大素因子部分之间的平方积分误差。
-- child 1 en: Control the squared discrepancy between the von Mangoldt sum and the Vaughan sum over large prime factors on the masked narrow-arc exterior.
-- child 2 zh: 在剩余的中段高度上，控制 Vaughan 大素因子部分在相同掩码内的放宽平方高度带。
-- child 2 en: Bound the widened squared-height band of the Vaughan sum over large prime factors on the same mask in the remaining middle heights.

set_option maxHeartbeats 1600000 in
theorem Conjectures.Cuts.Cut59c02dc0be1a0e276e052221
  (approximation :
    let L := fun n : ℕ => max 1 (Nat.log 2 n / 2)
    let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
    let C := fun n b : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / q| ≤ (b : ℝ) / ((q : ℝ) * n)}
    let c := fun n t => (1/2:ℝ) < (∑ j ∈ Finset.range (L n),
      Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t)) / (L n:ℝ)
    let P := fun n : ℕ => ⌊(n:ℝ)^(2/7:ℝ)⌋₊
    let R := fun n : ℕ => {t : ℝ | t ∉ C n (Q n) ∧ c n t ∧
      t ∉ C n (Q n ^ 2)} \ C n (P n)
    let w := fun n m : ℕ =>
      let U := ⌊(n:ℝ)^(1/16:ℝ)⌋₊
      ∑ a ∈ m.divisors.filter (fun a => U < a ∧ U < m/a),
        (∑ d ∈ a.divisors.filter (fun d => U < d), (ArithmeticFunction.moebius d : ℝ)) *
        if (m/a).Prime ∧ n.sqrt < m/a then Real.log ((m/a:ℕ):ℝ) else 0
    let S := fun (n : ℕ) (b : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n + 1), (b k : ℂ) *
        Complex.exp (((2*Real.pi*((k:ℝ)*t):ℝ):ℂ)*Complex.I)
    ∃ N : ℕ, ∀ n ≥ N,
      (∫ t in (0:ℝ)..1, (R n).indicator (fun t =>
        ‖S n ArithmeticFunction.vonMangoldt t - S n (w n) t‖^2) t) ≤
      (n:ℝ)/(25600000*(1+Real.log (n:ℝ))^2))
  (longBudget :
    let L := fun n : ℕ => max 1 (Nat.log 2 n / 2)
    let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
    let C := fun n b : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / q| ≤ (b : ℝ) / ((q : ℝ) * n)}
    let c := fun n t => (1/2:ℝ) < (∑ j ∈ Finset.range (L n),
      Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t)) / (L n:ℝ)
    let P := fun n : ℕ => ⌊(n:ℝ)^(2/7:ℝ)⌋₊
    let R := fun n : ℕ => {t : ℝ | t ∉ C n (Q n) ∧ c n t ∧
      t ∉ C n (Q n ^ 2)} \ C n (P n)
    let w := fun n m : ℕ =>
      let U := ⌊(n:ℝ)^(1/16:ℝ)⌋₊
      ∑ a ∈ m.divisors.filter (fun a => U < a ∧ U < m/a),
        (∑ d ∈ a.divisors.filter (fun d => U < d), (ArithmeticFunction.moebius d : ℝ)) *
        if (m/a).Prime ∧ n.sqrt < m/a then Real.log ((m/a:ℕ):ℝ) else 0
    let S := fun (n : ℕ) (b : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n + 1), (b k : ℂ) *
        Complex.exp (((2*Real.pi*((k:ℝ)*t):ℝ):ℂ)*Complex.I)
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ, 2601*L n < 10000*j →
      let y := (2:ℝ)^j*((n:ℝ)*(1+Real.log (n:ℝ))^4)
      y < (n:ℝ)^(1601/1000:ℝ) →
      y * (∫ t in (0:ℝ)..1, ((R n) ∩
        {t : ℝ | y/2 < ‖S n (w n) t‖^2 ∧ ‖S n (w n) t‖^2 ≤ 4*y}).indicator
          (fun _ => (1:ℝ)) t) ≤ (n:ℝ)/(400000*(1+Real.log (n:ℝ))^2)) :
  (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     Even x2 →       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));       have x6 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);       have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑x7 : ℝ) / ((↑x9 : ℝ) * (↑x2 : ℝ))};       have x8 : ℕ → ℝ := fun (x8 : ℕ) => if Nat.Prime x8 then Real.log (↑x8 : ℝ) else (0 : ℝ);       have x9 : ℝ → ℝ := fun (x9 : ℝ) => ‖∑ x10 ∈ Finset.range (x2 + (1 : ℕ)), (↑(x8 x10 - if x10 ^ (3 : ℕ) ≤ x2 then x8 x10 else (0 : ℝ)) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x10 : ℝ) * x9)) : ℂ) * Complex.I)‖ ^ (2 : ℕ);       have x10 : ℝ := (1 : ℝ) + Real.log (↑x2 : ℝ);       ∀ (x11 : ℕ),         x5 / (4 : ℕ) < x11 →           x11 < Nat.log (2 : ℕ) x2 + (3 : ℕ) →             (259 : ℕ) * x5 < (1000 : ℕ) * x11 →               have x15 : ℝ := (2 : ℝ) ^ x11 * ((↑x2 : ℝ) * x10 ^ (4 : ℕ));               x15 < (4 : ℝ) * (↑x2 : ℝ) ^ (2 : ℕ) → x15 < (↑x2 : ℝ) ^ (7 / 4 : ℝ) → (260 : ℕ) * x5 < (1000 : ℕ) * x11 → x15 < (↑x2 : ℝ) ^ (97 / 56 : ℝ) → (2601 : ℕ) * x5 < (10000 : ℕ) * x11 → x15 < (↑x2 : ℝ) ^ (1601 / 1000 : ℝ) → x15 * ∫ (x22 : ℝ) in (0 : ℝ)..(1 : ℝ), ({x23 : ℝ | x23 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x24 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x24 + (1 : ℕ)) * x23)) / (↑x5 : ℝ) ∧ x23 ∉ x7 (x6 ^ (2 : ℕ)) ∧ x15 < x9 x23 ∧ x9 x23 ≤ (2 : ℝ) * x15} \ x7 ⌊(↑x2 : ℝ) ^ (2 / 7 : ℝ)⌋₊).indicator (fun (x23 : ℝ) => (1 : ℝ)) x22 ≤ (↑x2 : ℝ) / ((200000 : ℝ) * x10 ^ (2 : ℕ))) := by
  let L := fun n : ℕ => max 1 (Nat.log 2 n / 2)
  let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
  let C := fun n b : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ (b : ℝ) / ((q : ℝ) * n)}
  let c := fun n t => (1/2:ℝ) < (∑ j ∈ Finset.range (L n),
    Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t)) / (L n:ℝ)
  let P := fun n : ℕ => ⌊(n:ℝ)^(2/7:ℝ)⌋₊
  let R := fun n : ℕ => {t : ℝ | t ∉ C n (Q n) ∧ c n t ∧
    t ∉ C n (Q n ^ 2)} \ C n (P n)
  let w := fun n m : ℕ =>
    let U := ⌊(n:ℝ)^(1/16:ℝ)⌋₊
    ∑ a ∈ m.divisors.filter (fun a => U < a ∧ U < m/a),
      (∑ d ∈ a.divisors.filter (fun d => U < d), (ArithmeticFunction.moebius d : ℝ)) *
      if (m/a).Prime ∧ n.sqrt < m/a then Real.log ((m/a:ℕ):ℝ) else 0
  let S := fun (n : ℕ) (b : ℕ → ℝ) (t : ℝ) =>
    ∑ k ∈ Finset.range (n + 1), (b k : ℂ) *
      Complex.exp (((2*Real.pi*((k:ℝ)*t):ℝ):ℂ)*Complex.I)
  let primeLog (k : ℕ) : ℝ := if k.Prime then Real.log (k:ℝ) else 0
  let highPrime (n k : ℕ) : ℝ := primeLog k - if k^3 ≤ n then primeLog k else 0
  let bin (F : ℝ → ℂ) (y z : ℝ) : Set ℝ :=
    {t : ℝ | y < ‖F t‖^2 ∧ ‖F t‖^2 ≤ z}
  have measurable_bin {F : ℝ → ℂ} (hF : Continuous F) (y z : ℝ) :
      MeasurableSet (bin F y z) :=
    (measurableSet_lt measurable_const (hF.norm.pow 2).measurable).inter
      (measurableSet_le (hF.norm.pow 2).measurable measurable_const)
  have spectral_error_le_eighth (n : ℕ) (hn : 1 ≤ n)
      (hlog : 32 ≤ Real.log (n : ℝ)) (y : ℝ)
      (hy : (n : ℝ)*(1 + Real.log (n : ℝ))^4 ≤ y) (t : ℝ) :
        ‖S n Λ t - S n (highPrime n) t‖ ≤ Real.sqrt y / 8 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
    have hy0 : 0 ≤ y := (by positivity : 0 ≤ (n : ℝ)*(1 + Real.log (n : ℝ))^4).trans hy
    have hlog_sq : 32 * Real.log (n : ℝ) ≤ (1 + Real.log (n : ℝ))^2 := by
      nlinarith only [hlog0, mul_nonneg hlog0 (sub_nonneg.mpr hlog)]
    have hsqrt : Real.sqrt n * (1 + Real.log (n : ℝ))^2 ≤ Real.sqrt y := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [mul_pow, Real.sq_sqrt hn0, Real.sq_sqrt hy0, ← pow_mul]
      exact hy
    have hspec : ‖S n Λ t - S n (highPrime n) t‖ ≤
        4 * Real.sqrt n * Real.log (n : ℝ) :=
      Conjectures.Goldbach.PacketMangoldtUniformSpectralError n hn t
    linarith only [hspec, hsqrt, mul_le_mul_of_nonneg_left hlog_sq (Real.sqrt_nonneg (n : ℝ))]
  have band_transfer_pointwise (R : Set ℝ) (F V T : ℝ → ℂ) (y : ℝ) (hy : 0 ≤ y)
      (hspec : ∀ t : ℝ, ‖V t - F t‖ ≤ Real.sqrt y / 8) (t : ℝ) :
      y * (R ∩ bin F y (2*y)).indicator (fun _ => (1 : ℝ)) t ≤
        y * (R ∩ bin T (y/2) (4*y)).indicator (fun _ => (1 : ℝ)) t +
          64 * R.indicator (fun x => ‖V x - T x‖^2) t := by
    let A := R ∩ bin F y (2*y)
    let B := R ∩ bin T (y/2) (4*y)
    have hNs (v : ℝ → ℝ) (K : Set ℝ) (hv : ∀ x : ℝ, 0 ≤ v x) :
        0 ≤ K.indicator v t := Set.indicator_nonneg (fun _ _ => hv _) _
    have hB0 : 0 ≤ B.indicator (fun _ => (1:ℝ)) t := hNs _ _ fun _ => zero_le_one
    have hR0 : 0 ≤ R.indicator (fun x => ‖V x - T x‖^2) t := hNs _ _ fun _ => sq_nonneg _
    change y * A.indicator (fun _ => (1:ℝ)) t ≤ y * B.indicator (fun _ => (1:ℝ)) t +
         64 * R.indicator (fun x => ‖V x - T x‖^2) t
    by_cases ht : t ∈ A
    · rw [Set.indicator_of_mem ht, mul_one, Set.indicator_of_mem ht.1]
      by_cases hsmall : ‖V t - T t‖ ≤ Real.sqrt y / 8
      · have hDiff : ‖F t - T t‖ ≤ Real.sqrt y / 4 := by
          have htri : ‖F t - T t‖ ≤ ‖F t - V t‖ + ‖V t - T t‖ := by
            simpa only [sub_add_sub_cancel] using norm_add_le (F t - V t) (V t - T t)
          rw [norm_sub_rev (F t) (V t)] at htri
          linarith only [htri, hspec t, hsmall]
        have hDiff' : ‖T t - F t‖ ≤ Real.sqrt y / 4 := by
          rwa [norm_sub_rev]
        have hAbove : Real.sqrt y < ‖F t‖ :=
          (Real.sqrt_lt hy (norm_nonneg _)).mpr ht.2.1
        have hBelow : ‖F t‖ ≤ 3/2 * Real.sqrt y := by
          apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
          nlinarith only [ht.2.2, Real.sq_sqrt hy, hy]
        have hLow : 3/4 * Real.sqrt y < ‖T t‖ := by
          have hd := norm_sub_le (T t) (T t - F t)
          rw [sub_sub_cancel] at hd
          linarith only [hAbove, hd, hDiff']
        have hHigh : ‖T t‖ ≤ 7/4 * Real.sqrt y := by
          have hd := norm_sub_le (F t) (F t - T t)
          rw [sub_sub_cancel] at hd
          linarith only [hBelow, hd, hDiff]
        have hLowSq : y/2 < ‖T t‖^2 := by
          have hh := pow_lt_pow_left₀ hLow (by positivity) (by decide : (2 : ℕ) ≠ 0)
          nlinarith only [hh, Real.sq_sqrt hy, hy]
        have hHighSq : ‖T t‖^2 ≤ 4*y := by
          have hh := pow_le_pow_left₀ (norm_nonneg _) hHigh 2
          nlinarith only [hh, Real.sq_sqrt hy, hy]
        have hB : t ∈ B := ⟨ht.1, hLowSq, hHighSq⟩
        rw [Set.indicator_of_mem hB, mul_one]
        linarith only [sq_nonneg ‖V t - T t‖]
      · have hh := pow_lt_pow_left₀ (lt_of_not_ge hsmall) (by positivity) (by decide : (2 : ℕ) ≠ 0)
        have hb := mul_nonneg hy hB0
        nlinarith only [hh, Real.sq_sqrt hy, hb]
    · rw [Set.indicator_of_notMem ht, mul_zero]
      exact add_nonneg (mul_nonneg hy hB0) (mul_nonneg (by norm_num) hR0)
  have measurable_C (n b : ℕ) : MeasurableSet (C n b) := by
    let Index := {i : ℕ × ℕ // 1 ≤ i.1 ∧ i.1 ≤ b ∧ i.2 ≤ i.1 ∧ i.2.Coprime i.1}
    have heq : C n b = ⋃ i : Index,
        {t : ℝ | |t-(i.val.2:ℝ)/(i.val.1:ℝ)| ≤ (b:ℝ)/((i.val.1:ℝ)*n)} := by
      ext t
      constructor
      · rintro ⟨q,a,hq,hb,ha,hc,ht⟩
        exact Set.mem_iUnion.mpr ⟨⟨(q,a),hq,hb,ha,hc⟩,ht⟩
      · intro ht
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
        exact ⟨i.val.1,i.val.2,i.property.1,i.property.2.1,i.property.2.2.1,
          i.property.2.2.2,hi⟩
    rw [heq]
    exact MeasurableSet.iUnion fun _ =>
      (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
  have hR (n : ℕ) : MeasurableSet (R n) := by
    have hCos : Continuous (fun t : ℝ =>
      (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t)) / (L n:ℝ)) := by
      fun_prop
    have hCosRegion : MeasurableSet {t : ℝ | c n t} :=
      (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => (1/2:ℝ))) hCos).measurableSet
    exact ((measurable_C n (Q n)).compl.inter
      (hCosRegion.inter (measurable_C n (Q n ^ 2)).compl)).diff (measurable_C n (P n))
  have hS (n : ℕ) (b : ℕ → ℝ) : Continuous (S n b) := by
    dsimp only [S]
    fun_prop
  obtain ⟨N, hN⟩ := approximation
  obtain ⟨M, hM⟩ := longBudget
  have hLog : ∀ᶠ n : ℕ in atTop, 32 ≤ Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 32
  obtain ⟨K, hK⟩ := eventually_atTop.mp hLog
  refine ⟨max (max N M) (max 1 K), ?_⟩
  intro n hn hEven
  dsimp only
  intro j _hQuarter _hTop _hStart _hUpper _hMiddle _hLeft _hRight hLow hHigh
  let y : ℝ := (2:ℝ)^j*((n:ℝ)*(1+Real.log (n:ℝ))^4)
  let F := S n (highPrime n)
  let V := S n ArithmeticFunction.vonMangoldt
  let T := S n (w n)
  let A := R n ∩ bin F y (2*y)
  let B := R n ∩ bin T (y/2) (4*y)
  let D := fun t => ‖V t - T t‖^2
  let target := {t : ℝ | t ∉ C n (Q n) ∧ c n t ∧ t ∉ C n (Q n^2) ∧
    y < ‖F t‖^2 ∧ ‖F t‖^2 ≤ 2*y} \ C n (P n)
  let m := fun f : ℝ → ℝ => ∫ t in (0:ℝ)..1, f t
  have hSet : target = A := by
    ext t
    exact ⟨fun ht => ⟨⟨⟨ht.1.1,ht.1.2.1,ht.1.2.2.1⟩,ht.2⟩,ht.1.2.2.2⟩,
      fun ht => ⟨⟨ht.1.1.1,ht.1.1.2.1,ht.1.1.2.2,ht.2⟩,ht.1.2⟩⟩
  have hn1 : 1 ≤ n := by omega
  have hLogn : 32 ≤ Real.log (n:ℝ) := hK n (by omega)
  have hy : (n:ℝ)*(1+Real.log (n:ℝ))^4 ≤ y :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hy0 : 0 ≤ y := (by positivity : 0 ≤ (n:ℝ)*(1+Real.log (n:ℝ))^4).trans hy
  have hDA : Continuous D := ((hS n _).sub (hS n _)).norm.pow 2
  have hA : MeasurableSet A := (hR n).inter (measurable_bin (hS n _) _ _)
  have hB : MeasurableSet B := (hR n).inter (measurable_bin (hS n _) _ _)
  have hRI : IntervalIntegrable ((R n).indicator D) volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((hDA.intervalIntegrable (0 : ℝ) 1).1.indicator (hR n))
  have hAI : IntervalIntegrable (A.indicator (fun _ => (1:ℝ))) volume 0 1 :=
    ⟨intervalIntegrable_const.1.indicator hA, intervalIntegrable_const.2.indicator hA⟩
  have hBI : IntervalIntegrable (B.indicator (fun _ => (1:ℝ))) volume 0 1 :=
    ⟨intervalIntegrable_const.1.indicator hB, intervalIntegrable_const.2.indicator hB⟩
  have hs := intervalIntegral.integral_mono_on zero_le_one (hAI.const_mul y)
    ((hBI.const_mul y).add (hRI.const_mul (64:ℝ))) (fun t _ =>
      band_transfer_pointwise (R n) F V T y hy0
        (spectral_error_le_eighth n hn1 hLogn y hy) t)
  rw [intervalIntegral.integral_add (hBI.const_mul y) (hRI.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hs
  change y * m (A.indicator (fun _ => (1:ℝ))) ≤
    y*m (B.indicator (fun _ => (1:ℝ))) + 64*m ((R n).indicator D) at hs
  have hErr : m ((R n).indicator D) ≤ (n:ℝ)/(25600000*(1+Real.log (n:ℝ))^2) :=
    hN n (by omega)
  have hBudget : y*m (B.indicator (fun _ => (1:ℝ))) ≤
      (n:ℝ)/(400000*(1+Real.log (n:ℝ))^2) :=
    hM n (by omega) hEven j hLow hHigh
  change y*m (target.indicator (fun _ => (1:ℝ))) ≤ (n:ℝ)/(200000*(1+Real.log (n:ℝ))^2)
  rw [hSet]
  calc
    _ ≤ _ := hs
    _ ≤ (n:ℝ)/(400000*(1+Real.log (n:ℝ))^2) + 64*((n:ℝ)/(25600000*(1+Real.log (n:ℝ))^2)) := by
      exact add_le_add hBudget (mul_le_mul_of_nonneg_left hErr (by norm_num))
    _ = _ := by
      rw [div_mul_eq_div_div, div_mul_eq_div_div, div_mul_eq_div_div]
      ring
