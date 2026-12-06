import Goldbach.Linnik4RegionAuxChain
import Goldbach.LinnikDeviation

/-!
# Module 4R: block deviation on the certified region and the bad-measure bound

Deliverables (namespace `Goldbach`):

* `lk4_block_deviation_of (hpos) (hcw : lk4_cw F) : lk4_block_deviation F`;
* `lk4_bad_measure_of (hpos) (hcw : lk4_cw F) : lk4_bad_measure F`.

Plan §2.8(a), (b). For one half-space `h`, the linear form `h.eval` of the mean of two blocks,
times the total length `m`, is the sum `bsum` of the tilts' exponents along both blocks
(`eval_blocks2`), so on `{h.eval > b}` the product of the two block densities `D` exceeds
`exp (m b)`. The two densities are independent under `haar₂`, and each has integral at most
`K · exp (b - rate log 2)^n` by the alternating transfer chain (`cw_integral`). Markov gives
`K² 2^(-rate m)`; an induction over the list `F` sums the constants. For the bad set, `(u, v)(β)`
is the mean of one block of length `ℓ` at the phase `2β` (`eval_uv`), the density at
`2(α + θ)` has the same integral (periodicity), and the cutoff turns `2^(-rate ℓ)` into
`X^(-rate+ε)` exactly as in `Linnik.Deviation.bad_measure`.

The positivity of the offsets is not needed for either statement; it is accepted as an argument
to match the interface.
-/

namespace Goldbach

open Finset Filter MeasureTheory Topology

noncomputable section

namespace Linnik4.Region

open Linnik Linnik.Deviation

lemma re_e (y : ℝ) : (e y).re = Real.cos (2 * Real.pi * y) := by
  simpa only [e, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.exp_ofReal_mul_I_re (2 * Real.pi * y)

lemma im_e (y : ℝ) : (e y).im = Real.sin (2 * Real.pi * y) := by
  simpa only [e, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.exp_ofReal_mul_I_im (2 * Real.pi * y)

/-- The exponent of the tilt of an element of parity `t`. -/
def lin (h : HalfSpace) (t : ℕ) (x : ℝ) : ℝ :=
  if Even t then h.a1 * Real.cos (2 * Real.pi * x) + h.a2 * Real.sin (2 * Real.pi * x)
  else h.a3 * Real.cos (2 * Real.pi * x) + h.a4 * Real.sin (2 * Real.pi * x)

/-- The exponent of the block density. -/
def bsum (h : HalfSpace) (s n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ range n, lin h (k + s) ((2 : ℝ) ^ k * y)

lemma D_eq_exp (h : HalfSpace) (s n : ℕ) (y : ℝ) : D h s n y = Real.exp (bsum h s n y) := by
  unfold D bsum
  rw [Real.exp_sum]
  refine prod_congr rfl (fun k _ => ?_)
  unfold tiltAt lin tilt
  split_ifs <;> rfl

lemma bsum_zero (h : HalfSpace) (s : ℕ) (y : ℝ) : bsum h s 0 y = 0 := by
  simp [bsum]

/-- The linear form of one block is the exponent of its density. -/
lemma block2_eval (h : HalfSpace) (s n : ℕ) (y : ℝ) :
    h.a1 * (block2 s n y).1.re + h.a2 * (block2 s n y).1.im +
      h.a3 * (block2 s n y).2.re + h.a4 * (block2 s n y).2.im = bsum h s n y := by
  have hodd : (range n).filter (fun k => Odd (k + s)) =
      (range n).filter (fun k => ¬ Even (k + s)) :=
    Finset.filter_congr (fun k _ => Nat.not_even_iff_odd.symm)
  unfold block2 bsum lin
  rw [hodd]
  simp only [Complex.re_sum, Complex.im_sum, re_e, im_e, Finset.sum_ite, Finset.mul_sum,
    Finset.sum_add_distrib]
  ring

/-- The linear form of the mean of two blocks, times the total length. -/
lemma eval_blocks2 (h : HalfSpace) {i j : ℕ} (par : ℕ) (hm : 0 < i + j) (y : ℝ × ℝ) :
    h.eval (blocks2 i j par y) * ((i + j : ℕ) : ℝ) = bsum h 1 i y.1 + bsum h par j y.2 := by
  rw [← block2_eval, ← block2_eval]
  have hm' : ((i + j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [HalfSpace.eval, blocks2, Complex.div_natCast_re, Complex.div_natCast_im,
    Complex.add_re, Complex.add_im]
  field_simp
  ring

/-- Markov for one certified half-space and two independent blocks. -/
lemma half_block (h : HalfSpace) (hc : CWCert h) : ∃ K : ℝ, 0 < K ∧ ∀ i j par : ℕ, 0 < i + j →
    haar₂.real {y | ¬ h.eval (blocks2 i j par y) ≤ 1 * h.b} ≤
      K * (2 : ℝ) ^ (-rate * ((i + j : ℕ) : ℝ)) := by
  obtain ⟨K, hK, hint⟩ := cw_integral h hc
  refine ⟨K ^ 2, by positivity, fun i j par hm => ?_⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = ((i + j : ℕ) : ℝ) := ⟨_, rfl⟩
  have hmpos : 0 < m := by rw [hmdef]; exact_mod_cast hm
  rw [← hmdef]
  set lam := Real.exp (h.b - rate * Real.log 2) with hlam
  set thr := Real.exp (m * h.b) with hthr
  have hthrpos : 0 < thr := Real.exp_pos _
  have hS : {y | ¬ h.eval (blocks2 i j par y) ≤ 1 * h.b} ⊆
      {y : ℝ × ℝ | thr ≤ D h 1 i y.1 * D h par j y.2} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, one_mul, not_le] at hy ⊢
    have h1 : m * h.b < bsum h 1 i y.1 + bsum h par j y.2 := by
      rw [← eval_blocks2 h par hm y, ← hmdef]
      nlinarith
    rw [D_eq_exp, D_eq_exp, ← Real.exp_add]
    exact Real.exp_le_exp.mpr h1.le
  have hQi : Integrable (fun y : ℝ × ℝ => D h 1 i y.1 * D h par j y.2) haar₂ := by
    unfold haar₂
    exact (integrable_haar (continuous_D h 1 i)).mul_prod
      (integrable_haar (continuous_D h par j))
  have hQint : ∫ y, D h 1 i y.1 * D h par j y.2 ∂haar₂ ≤ K ^ 2 * lam ^ (i + j) := by
    unfold haar₂
    rw [integral_prod_mul (D h 1 i) (D h par j), integral_haar_eq, integral_haar_eq]
    have a := hint 1 i
    have b := hint par j
    have a0 : 0 ≤ ∫ y in (0 : ℝ)..1, D h 1 i y :=
      intervalIntegral.integral_nonneg zero_le_one (fun y _ => (D_pos _ _ _ _).le)
    calc (∫ y in (0 : ℝ)..1, D h 1 i y) * ∫ y in (0 : ℝ)..1, D h par j y
        ≤ (K * lam ^ i) * (K * lam ^ j) := mul_le_mul a b
          (intervalIntegral.integral_nonneg zero_le_one (fun y _ => (D_pos _ _ _ _).le))
          (by positivity)
      _ = K ^ 2 * lam ^ (i + j) := by ring
  have hnn : (0 : ℝ × ℝ → ℝ) ≤ᵐ[haar₂] fun y : ℝ × ℝ => D h 1 i y.1 * D h par j y.2 :=
    ae_of_all _ (fun y => (mul_pos (D_pos h 1 i y.1) (D_pos h par j y.2)).le)
  have hmk := mul_meas_ge_le_integral_of_nonneg hnn hQi thr
  have hlamm : lam ^ (i + j) = thr * (2 : ℝ) ^ (-rate * m) := by
    rw [hlam, ← Real.exp_nat_mul, Real.rpow_def_of_pos two_pos, hthr, ← Real.exp_add, hmdef]
    congr 1
    ring
  have hmono : haar₂.real {y | ¬ h.eval (blocks2 i j par y) ≤ 1 * h.b} ≤
      haar₂.real {y : ℝ × ℝ | thr ≤ D h 1 i y.1 * D h par j y.2} :=
    measureReal_mono hS (measure_ne_top _ _)
  have key : thr * haar₂.real {y : ℝ × ℝ | thr ≤ D h 1 i y.1 * D h par j y.2} ≤
      thr * (K ^ 2 * (2 : ℝ) ^ (-rate * m)) := by
    calc _ ≤ _ := hmk
      _ ≤ K ^ 2 * lam ^ (i + j) := hQint
      _ = thr * (K ^ 2 * (2 : ℝ) ^ (-rate * m)) := by rw [hlamm]; ring
  exact hmono.trans (le_of_mul_le_mul_left key hthrpos)

/-- The deviation bound for a certified list, by induction over the list. -/
theorem block_dev : ∀ F : List HalfSpace, lk4_cw F → ∃ C : ℝ, 0 < C ∧ ∀ i j par : ℕ,
    0 < i + j → haar₂.real (productBad2 (region2 F 1) i j par) ≤
      C * (2 : ℝ) ^ (-rate * ((i + j : ℕ) : ℝ))
  | [], _ => ⟨1, one_pos, fun i j par _ => by
      have : productBad2 (region2 [] 1) i j par = ∅ := by
        ext y; simp [productBad2, region2]
      rw [this]
      simp only [measureReal_empty, one_mul]
      positivity⟩
  | h :: F, hcw => by
      obtain ⟨K, hK, hKb⟩ := half_block h (hcw h (by simp))
      obtain ⟨C, hC, hCb⟩ := block_dev F (fun h' hh' => hcw h' (List.mem_cons_of_mem _ hh'))
      refine ⟨K + C, by linarith, fun i j par hm => ?_⟩
      have hsub : productBad2 (region2 (h :: F) 1) i j par ⊆
          {y | ¬ h.eval (blocks2 i j par y) ≤ 1 * h.b} ∪ productBad2 (region2 F 1) i j par := by
        intro y hy
        by_contra hn
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, productBad2,
          region2] at hn
        apply hy
        intro h' hh'
        rcases List.mem_cons.mp hh' with rfl | hh'
        · exact hn.1
        · exact hn.2 h' hh'
      calc haar₂.real (productBad2 (region2 (h :: F) 1) i j par)
          ≤ haar₂.real ({y | ¬ h.eval (blocks2 i j par y) ≤ 1 * h.b} ∪
              productBad2 (region2 F 1) i j par) := measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ haar₂.real {y | ¬ h.eval (blocks2 i j par y) ≤ 1 * h.b} +
              haar₂.real (productBad2 (region2 F 1) i j par) := measureReal_union_le _ _
        _ ≤ K * (2 : ℝ) ^ (-rate * ((i + j : ℕ) : ℝ)) +
              C * (2 : ℝ) ^ (-rate * ((i + j : ℕ) : ℝ)) :=
            add_le_add (hKb i j par hm) (hCb i j par hm)
        _ = (K + C) * (2 : ℝ) ^ (-rate * ((i + j : ℕ) : ℝ)) := by ring

/-! ### The bad set on the circle -/

lemma Ge_eq (l : ℕ) (β : ℝ) : Ge l β = (block2 1 l (2 * β)).1 := by
  unfold Ge evens block2
  simp only
  rw [Finset.sum_filter, Finset.sum_filter, sum_Icc_one]
  refine sum_congr rfl (fun k _ => ?_)
  rw [pow_succ, mul_assoc]

lemma Go_eq (l : ℕ) (β : ℝ) : Go l β = (block2 1 l (2 * β)).2 := by
  unfold Go odds block2
  simp only
  rw [Finset.sum_filter, Finset.sum_filter, sum_Icc_one]
  refine sum_congr rfl (fun k _ => ?_)
  rw [pow_succ, mul_assoc]

/-- `(u, v)(β)` is the mean of one block of length `ℓ` at the phase `2β`. -/
lemma eval_uv (h : HalfSpace) {l : ℕ} (hl : 0 < l) (β : ℝ) :
    h.eval (uv l β) * (l : ℝ) = bsum h 1 l (2 * β) := by
  rw [← block2_eval]
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [HalfSpace.eval, uv, Ge_eq, Go_eq, Complex.div_natCast_re, Complex.div_natCast_im]
  field_simp

/-- The block density at a doubled, shifted phase has the same mean. -/
lemma integral_shift (h : HalfSpace) (s n : ℕ) (c : ℝ) :
    ∫ x in (0 : ℝ)..1, D h s n (2 * x + c) = ∫ x in (0 : ℝ)..1, D h s n x := by
  rw [intervalIntegral.integral_comp_mul_add (D h s n) two_ne_zero c]
  have hp := D_periodic h s n
  have hi : ∀ a b : ℝ, IntervalIntegrable (D h s n) volume a b :=
    fun a b => (continuous_D h s n).intervalIntegrable a b
  rw [show (2 : ℝ) * 0 + c = c by ring, show (2 : ℝ) * 1 + c = c + 1 + 1 by ring,
    ← intervalIntegral.integral_add_adjacent_intervals (hi c (c + 1)) (hi (c + 1) (c + 1 + 1)),
    hp.intervalIntegral_add_eq c 0, hp.intervalIntegral_add_eq (c + 1) 0, zero_add,
    smul_eq_mul]
  ring

/-- Markov for one certified half-space on the circle. -/
lemma half_bad (h : HalfSpace) (hc : CWCert h) : ∃ K : ℝ, 0 < K ∧ ∀ l : ℕ, 0 < l → ∀ θ : ℝ,
    haar.real {α | α ∈ circle ∧ ¬ h.eval (uv l (α + θ)) ≤ 1 * h.b} ≤
      K * Real.exp (-(rate * Real.log 2 * l)) := by
  obtain ⟨K, hK, hint⟩ := cw_integral h hc
  refine ⟨K, hK, fun l hl θ => ?_⟩
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
  set lam := Real.exp (h.b - rate * Real.log 2) with hlam
  set thr := Real.exp ((l : ℝ) * h.b) with hthr
  have hthrpos : 0 < thr := Real.exp_pos _
  have hS : {α | α ∈ circle ∧ ¬ h.eval (uv l (α + θ)) ≤ 1 * h.b} ⊆
      {α : ℝ | thr ≤ D h 1 l (2 * α + 2 * θ)} := by
    intro α hα
    simp only [Set.mem_ofPred_eq, one_mul, not_le] at hα ⊢
    have h1 : (l : ℝ) * h.b < bsum h 1 l (2 * α + 2 * θ) := by
      rw [show 2 * α + 2 * θ = 2 * (α + θ) by ring, ← eval_uv h hl (α + θ)]
      nlinarith [hα.2]
    rw [D_eq_exp]
    exact Real.exp_le_exp.mpr h1.le
  have hcont : Continuous fun α : ℝ => D h 1 l (2 * α + 2 * θ) :=
    (continuous_D h 1 l).comp ((continuous_const.mul continuous_id).add continuous_const)
  have hQint : ∫ α, D h 1 l (2 * α + 2 * θ) ∂haar ≤ K * lam ^ l := by
    rw [integral_haar_eq, integral_shift]
    exact hint 1 l
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun α => (D_pos h 1 l (2 * α + 2 * θ)).le)) (integrable_haar hcont) thr
  have hlaml : lam ^ l = thr * Real.exp (-(rate * Real.log 2 * l)) := by
    rw [hlam, ← Real.exp_nat_mul, hthr, ← Real.exp_add]
    congr 1
    ring
  have hmono : haar.real {α | α ∈ circle ∧ ¬ h.eval (uv l (α + θ)) ≤ 1 * h.b} ≤
      haar.real {α : ℝ | thr ≤ D h 1 l (2 * α + 2 * θ)} :=
    measureReal_mono hS (measure_ne_top _ _)
  have key : thr * haar.real {α : ℝ | thr ≤ D h 1 l (2 * α + 2 * θ)} ≤
      thr * (K * Real.exp (-(rate * Real.log 2 * l))) := by
    calc _ ≤ _ := hmk
      _ ≤ K * lam ^ l := hQint
      _ = thr * (K * Real.exp (-(rate * Real.log 2 * l))) := by rw [hlaml]; ring
  exact hmono.trans (le_of_mul_le_mul_left key hthrpos)

/-- The bad set of a certified list at a positive cutoff, by induction over the list. -/
theorem bad_dev : ∀ F : List HalfSpace, lk4_cw F → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < ell N →
    ∀ θ : ℝ, haar.real (bad2 F 1 N θ) ≤ C * Real.exp (-(rate * Real.log 2 * ell N))
  | [], _ => ⟨1, one_pos, fun N _ θ => by
      have : bad2 [] 1 N θ = ∅ := by
        ext α; simp [bad2, region2]
      rw [this]
      simp only [measureReal_empty, one_mul]
      positivity⟩
  | h :: F, hcw => by
      obtain ⟨K, hK, hKb⟩ := half_bad h (hcw h (by simp))
      obtain ⟨C, hC, hCb⟩ := bad_dev F (fun h' hh' => hcw h' (List.mem_cons_of_mem _ hh'))
      refine ⟨K + C, by linarith, fun N hN θ => ?_⟩
      have hsub : bad2 (h :: F) 1 N θ ⊆
          {α | α ∈ circle ∧ ¬ h.eval (uv (ell N) (α + θ)) ≤ 1 * h.b} ∪ bad2 F 1 N θ := by
        intro α hα
        obtain ⟨hαc, hy⟩ := hα
        by_contra hn
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, bad2, region2, not_and,
          not_not] at hn
        apply hy
        intro h' hh'
        rcases List.mem_cons.mp hh' with rfl | hh'
        · exact hn.1 hαc
        · exact hn.2 hαc h' hh'
      calc haar.real (bad2 (h :: F) 1 N θ)
          ≤ haar.real ({α | α ∈ circle ∧ ¬ h.eval (uv (ell N) (α + θ)) ≤ 1 * h.b} ∪
              bad2 F 1 N θ) := measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ haar.real {α | α ∈ circle ∧ ¬ h.eval (uv (ell N) (α + θ)) ≤ 1 * h.b} +
              haar.real (bad2 F 1 N θ) := measureReal_union_le _ _
        _ ≤ K * Real.exp (-(rate * Real.log 2 * ell N)) +
              C * Real.exp (-(rate * Real.log 2 * ell N)) :=
            add_le_add (hKb (ell N) hN θ) (hCb N hN θ)
        _ = (K + C) * Real.exp (-(rate * Real.log 2 * ell N)) := by ring

/-- The bad set at every cutoff, every translate. -/
lemma bad2_le (F : List HalfSpace) (hcw : lk4_cw F) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ θ : ℝ,
    haar.real (bad2 F 1 N θ) ≤ C * Real.exp (-(rate * Real.log 2 * ell N)) := by
  obtain ⟨C, hC, hb⟩ := bad_dev F hcw
  refine ⟨C + 1, by linarith, fun N θ => ?_⟩
  rcases Nat.eq_zero_or_pos (ell N) with h0 | h0
  · rw [h0]
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    calc haar.real (bad2 F 1 N θ) ≤ haar.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := haar_real_univ
      _ ≤ C + 1 := by linarith
  · refine (hb N h0 θ).trans ?_
    have := Real.exp_pos (-(rate * Real.log 2 * ell N))
    nlinarith

/-- The bad-set measure, for every translate. -/
theorem bad_measure (F : List HalfSpace) (hcw : lk4_cw F) : lk4_bad_measure F := by
  obtain ⟨C, hC, hbound⟩ := bad2_le F hcw
  intro θ ε hε
  have hr : (0 : ℝ) < rate := by norm_num [rate]
  have hl2 := log2_pos
  set δ := ε / (4 * rate) with hδ
  have hδpos : 0 < δ := by positivity
  set K := (2 / ε) * (|Real.log C| + 4 * rate * Real.log 2 + ε * Real.log 2) with hK
  have hlogN : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [loglog_two_mul hδpos, eventually_ge_atTop 1, hlogN.eventually_ge_atTop K]
    with X hX hX1 hXK
  refine (hbound (Y X) θ).trans ?_
  have hX1' : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hXpos : (0 : ℝ) < X := by linarith
  have hlow := ell_two_mul_lower hX1
  unfold Y x
  set LL := Real.log (Real.log 2 + Real.log X)
  set l := ell (2 * X)
  rw [Real.rpow_def_of_pos hXpos, ← Real.exp_log hC, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h2 : rate * (Real.log X - 4 * Real.log 2 - 2 * LL) < rate * ((l : ℝ) * Real.log 2) :=
    mul_lt_mul_of_pos_left hlow hr
  have h3 : rate * LL ≤ rate * (δ * (Real.log 2 + Real.log X)) :=
    mul_le_mul_of_nonneg_left hX hr.le
  have h4 : rate * δ = ε / 4 := by
    rw [hδ]
    field_simp
  have h5 : (ε / 2) * K = |Real.log C| + 4 * rate * Real.log 2 + ε * Real.log 2 := by
    rw [hK]
    field_simp
  have h6 : (ε / 2) * K ≤ (ε / 2) * Real.log X := mul_le_mul_of_nonneg_left hXK (by positivity)
  have h7 := le_abs_self (Real.log C)
  have h8 : rate * (δ * (Real.log 2 + Real.log X)) = ε / 4 * (Real.log 2 + Real.log X) := by
    rw [← h4]
    ring
  nlinarith

end Linnik4.Region

open Linnik4 Linnik4.Region

/-- 4R: the block deviation bound on the certified region `region2 F 1`. -/
theorem lk4_block_deviation_of {F : List HalfSpace} (hpos : ∀ h ∈ F, 0 < h.b)
    (hcw : lk4_cw F) : lk4_block_deviation F :=
  (fun _ => block_dev F hcw) hpos

/-- 4R: the measure of the certified bad set and of all its translates. -/
theorem lk4_bad_measure_of {F : List HalfSpace} (hpos : ∀ h ∈ F, 0 < h.b)
    (hcw : lk4_cw F) : lk4_bad_measure F :=
  (fun _ => bad_measure F hcw) hpos

end

end Goldbach
