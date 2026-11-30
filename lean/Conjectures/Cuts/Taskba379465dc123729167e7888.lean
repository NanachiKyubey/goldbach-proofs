import Mathlib
import Conjectures.Goldbach.ExplicitPsiSubTheta

namespace TransferJs51

private theorem psi_sub_theta_full (x : ℝ) (hx : 2 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) -
      (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) ≤
      Real.log 4 * √x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
  exact (Conjectures.Goldbach.ExplicitPsiSubTheta x hx).2

section abelsec


open MeasureTheory Finset

private noncomputable def abel_class_A (d a : ℕ) (n : ℕ) : ℝ :=
  if Nat.Prime n ∧ n ≡ a [MOD d] then Real.log (n : ℝ) else 0

private theorem abel_class_theta (d a : ℕ) (t : ℝ) :
    (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD d]), Real.log (p : ℝ))
      = ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, abel_class_A d a k := by
  unfold abel_class_A
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨Nat.zero_le _, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h3.1.pos, h2⟩, h3⟩

private theorem abel_class_integrable (d a : ℕ) (x : ℝ) :
    IntegrableOn (fun t : ℝ => (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter
        (fun p => Nat.Prime p ∧ p ≡ a [MOD d]), Real.log (p : ℝ)) / (t * Real.log t ^ 2))
      (Set.Icc 2 x) volume := by
  have h : ∀ t : ℝ, (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter
        (fun p => Nat.Prime p ∧ p ≡ a [MOD d]), Real.log (p : ℝ)) / (t * Real.log t ^ 2)
      = (1 / (t * Real.log t ^ 2)) * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, abel_class_A d a k := by
    intro t
    rw [abel_class_theta, div_eq_mul_one_div, mul_comm]
  simp_rw [h]
  refine integrableOn_mul_sum_Icc _ (by simp) <| ContinuousOn.integrableOn_Icc fun x hx =>
    ContinuousAt.continuousWithinAt ?_
  have : x ≠ 0 := by linarith [hx.1]
  have : x * Real.log x ^ 2 ≠ 0 := mul_ne_zero this <| by
    have := Real.log_pos (by linarith [hx.1] : (1:ℝ) < x)
    positivity
  fun_prop

private theorem abel_class_identity (d a : ℕ) (x : ℝ) (hx : 2 ≤ x) :
    (((Finset.filter (fun p => Nat.Prime p ∧ p ≡ a [MOD d]) (Finset.range (⌊x⌋₊ + 1))).card : ℝ)) =
      (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD d]), Real.log (p : ℝ))
        / Real.log x +
      ∫ t in (2 : ℝ)..x, (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter
        (fun p => Nat.Prime p ∧ p ≡ a [MOD d]), Real.log (p : ℝ)) / (t * Real.log t ^ 2) := by
  rw [card_eq_sum_ones, Nat.range_succ_eq_Icc_zero, sum_filter]
  push_cast
  trans ∑ n ∈ Icc 0 ⌊x⌋₊, (Real.log n)⁻¹ * abel_class_A d a n
  · refine sum_congr rfl fun n hn => ?_
    unfold abel_class_A
    split_ifs with h
    · have : Real.log n ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (mod_cast h.1.pos) (mod_cast h.1.ne_one)
      field_simp
    · simp
  rw [sum_mul_eq_sub_integral_mul₁ (abel_class_A d a) (f := fun n ↦ (Real.log n)⁻¹)
    (by simp [abel_class_A]) (by simp [abel_class_A]),
    ← intervalIntegral.integral_of_le hx]
  · have int_deriv (f : ℝ → ℝ) :
        ∫ u in (2:ℝ)..x, deriv (fun x ↦ (Real.log x)⁻¹) u * f u =
        ∫ u in (2:ℝ)..x, f u * -(u * Real.log u ^ 2)⁻¹ :=
      intervalIntegral.integral_congr fun u _ ↦ by simp [field]
    rw [int_deriv]
    simp only [abel_class_theta]
    have e : ∫ u in (2:ℝ)..x, (∑ k ∈ Icc 0 ⌊u⌋₊, abel_class_A d a k) * -(u * Real.log u ^ 2)⁻¹
        = -∫ u in (2:ℝ)..x, (∑ k ∈ Icc 0 ⌊u⌋₊, abel_class_A d a k) / (u * Real.log u ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [div_eq_mul_inv]; ring
    rw [e, div_eq_inv_mul]
    ring
  · intro z ⟨_, _⟩
    have : z ≠ 0 := by linarith
    have : Real.log z ≠ 0 := by apply Real.log_ne_zero_of_pos_of_ne_one <;> linarith
    fun_prop
  · refine ContinuousOn.integrableOn_Icc fun z ⟨_, _⟩ ↦ ContinuousWithinAt.congr ?_
      (fun _ _ ↦ Real.deriv_inv_log_apply) Real.deriv_inv_log_apply
    have : z ≠ 0 := by linarith
    have : Real.log z ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 <| Real.log_ne_zero_of_pos_of_ne_one ?_ ?_ <;> linarith
    exact ContinuousAt.continuousWithinAt <| by fun_prop


private theorem abel_class (x : ℝ) (hx : 2 ≤ x) (d a : ℕ) (q : ℝ) (hq : 0 < q) (E : ℝ → ℝ)
    (hE : ContinuousOn E (Set.Icc 2 x))
    (hpt : ∀ t ∈ Set.Icc 2 x,
      |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD d]), Real.log (p : ℝ)) -
        t / q| ≤ E t) :
    |((Finset.filter (fun p => Nat.Prime p ∧ p ≡ a [MOD d]) (Finset.range (⌊x⌋₊ + 1))).card : ℝ) -
        (∫ t in (2 : ℝ)..x, 1 / Real.log t) / q| ≤
      E x / Real.log x + (2 / Real.log 2) / q + ∫ t in (2 : ℝ)..x, E t / (t * Real.log t ^ 2) := by
  set T : ℝ → ℝ := fun t => ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter
        (fun p => Nat.Prime p ∧ p ≡ a [MOD d]), Real.log (p : ℝ) with hT
  have hlog (t : ℝ) (ht : t ∈ Set.Icc 2 x) : 0 < Real.log t :=
    Real.log_pos (by linarith [ht.1])
  have hL : 0 < Real.log x := hlog x ⟨hx, le_rfl⟩
  have hF : IntervalIntegrable (fun t => T t / (t * Real.log t ^ 2)) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr (abel_class_integrable d a x)
  have hU : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (continuousAt_const.div (Real.continuousAt_log ht0) (hlog t ht).ne').continuousWithinAt
  have hV : IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) volume 2 x :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  have main := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => t / Real.log t) (f' := fun t => 1 / Real.log t - 1 / Real.log t ^ 2)
    (a := 2) (b := x) (fun t ht => by
      rw [Set.uIcc_of_le hx] at ht
      have hpos : t ≠ 0 := by linarith [ht.1]
      have hl := (hlog t ht).ne'
      have H := (hasDerivAt_id t).div (Real.hasDerivAt_log hpos) hl
      have eq : 1 / Real.log t - 1 / Real.log t ^ 2
          = (1 * Real.log t - id t * t⁻¹) / Real.log t ^ 2 := by
        simp only [id]; field_simp
      rw [eq]
      exact H) (hU.sub hV)
  rw [intervalIntegral.integral_sub hU hV] at main
  have hid := abel_class_identity d a x hx
  have hmajor : IntervalIntegrable (fun t => E t / (t * Real.log t ^ 2)) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    refine hE.div (continuousOn_id.mul ((Real.continuousOn_log.mono ?_).pow 2)) ?_
    · intro t ht
      exact ne_of_gt (by linarith [ht.1] : 0 < t)
    · intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      exact mul_ne_zero (by linarith) (pow_ne_zero _ (Real.log_pos ht1).ne')
  have center : ((Finset.filter (fun p => Nat.Prime p ∧ p ≡ a [MOD d]) (Finset.range (⌊x⌋₊ + 1))).card : ℝ)
        - (∫ t in (2 : ℝ)..x, 1 / Real.log t) / q =
      (T x - x / q) / Real.log x + (2 / Real.log 2) / q +
        ∫ t in (2 : ℝ)..x, (T t - t / q) / (t * Real.log t ^ 2) := by
    have e1 : ∫ t in (2 : ℝ)..x, (T t - t / q) / (t * Real.log t ^ 2) =
        (∫ t in (2 : ℝ)..x, T t / (t * Real.log t ^ 2)) -
          (∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2) / q := by
      rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub hF (hV.div_const q)]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hx] at ht
      have h1 := hlog t ht
      have h0 : t ≠ 0 := by linarith [ht.1]
      field_simp
    have e2 : (∫ t in (2 : ℝ)..x, 1 / Real.log t) =
        x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by
      have : (∫ t in (2 : ℝ)..x, 1 / Real.log t) - (∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2)
          = x / Real.log x - 2 / Real.log 2 := main
      linarith
    rw [e1, e2, hid]
    field_simp
    ring
  rw [center]
  have endpoint : |(T x - x / q) / Real.log x| ≤ E x / Real.log x := by
    rw [abs_div, abs_of_pos hL]
    exact div_le_div_of_nonneg_right (hpt x ⟨hx, le_rfl⟩) hL.le
  have integ : |∫ t in (2 : ℝ)..x, (T t - t / q) / (t * Real.log t ^ 2)| ≤
      ∫ t in (2 : ℝ)..x, E t / (t * Real.log t ^ 2) := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hx _ hmajor
    apply Filter.Eventually.of_forall
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    rw [Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos (by linarith) (sq_pos_of_pos (Real.log_pos ht1)))]
    exact div_le_div_of_nonneg_right (hpt t ⟨ht.1.le, ht.2⟩) (by positivity)
  have h2 : |(2 / Real.log 2) / q| = (2 / Real.log 2) / q := by
    apply abs_of_pos
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    positivity
  have t1 := abs_add_le ((T x - x / q) / Real.log x + (2 / Real.log 2) / q)
    (∫ t in (2 : ℝ)..x, (T t - t / q) / (t * Real.log t ^ 2))
  have t2 := abs_add_le ((T x - x / q) / Real.log x) ((2 / Real.log 2) / q)
  rw [h2] at t2
  linarith

end abelsec



private theorem class_psi_sub_theta_g_nonneg (n : ℕ) :
    0 ≤ ArithmeticFunction.vonMangoldt n - (if Nat.Prime n then Real.log (n : ℝ) else 0) := by
  by_cases hp : Nat.Prime n
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp only [hp, ite_false, sub_zero]
    exact ArithmeticFunction.vonMangoldt_nonneg

private theorem class_psi_sub_theta_theta (N d a : ℕ) :
    (∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD d]), Real.log (p : ℝ)) =
      ∑ n ∈ Finset.Icc 1 N with n ≡ a [MOD d],
        (if Nat.Prime n then Real.log (n : ℝ) else 0) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  by_cases h1 : Nat.Prime n <;> by_cases h2 : n ≡ a [MOD d] <;> simp [h1, h2]

private theorem class_psi_sub_theta (t : ℝ) (ht : 1 ≤ t) (d a : ℕ) :
    0 ≤ (∑ n ∈ Finset.Icc 1 ⌊t⌋₊ with n ≡ a [MOD d], ArithmeticFunction.vonMangoldt n) -
      (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD d]), Real.log (p : ℝ)) ∧
    (∑ n ∈ Finset.Icc 1 ⌊t⌋₊ with n ≡ a [MOD d], ArithmeticFunction.vonMangoldt n) -
      (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD d]), Real.log (p : ℝ)) ≤
    (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) -
      (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) := by
  have h1 : (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) =
      ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (if Nat.Prime n then Real.log (n : ℝ) else 0) := by
    rw [Finset.sum_filter]
  rw [class_psi_sub_theta_theta, h1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg (fun n _ => class_psi_sub_theta_g_nonneg n)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => class_psi_sub_theta_g_nonneg n)




private theorem theta_class_small (t : ℝ) (h2 : 2 ≤ t) (h100 : t ≤ 100) (d a : ℕ) :
    |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD d]), Real.log (p : ℝ)) -
      t / (Nat.totient d : ℝ)| ≤ 500 := by
  have hl2 := Real.log_two_lt_d9
  have hterm : ∀ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD d]),
      Real.log (p : ℝ) ≤ 4.86 := by
    intro p hp
    have hp1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1.1
    have hpt : (p : ℝ) ≤ 100 := by
      have : (p : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast hp1.2
      linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ t)]
    have h1 : Real.log (p : ℝ) ≤ Real.log 128 := Real.log_le_log hp0 (by linarith)
    have h2' : Real.log 128 = 7 * Real.log 2 := by
      rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
    linarith
  have hnn : 0 ≤ ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD d]),
      Real.log (p : ℝ) :=
    Finset.sum_nonneg (fun p _ => Real.log_natCast_nonneg p)
  have hcard : ((Finset.Icc 1 ⌊t⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD d])).card ≤ 100 := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    have : (⌊t⌋₊ : ℝ) ≤ 100 := (Nat.floor_le (by linarith)).trans h100
    exact_mod_cast this
  have hsum : ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD d]),
      Real.log (p : ℝ) ≤ 486 := by
    refine (Finset.sum_le_card_nsmul _ _ 4.86 hterm).trans ?_
    rw [nsmul_eq_mul]
    have : (((Finset.Icc 1 ⌊t⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD d])).card : ℝ) ≤ 100 := by
      exact_mod_cast hcard
    nlinarith
  have hq0 : 0 ≤ t / (Nat.totient d : ℝ) := by positivity
  have hq1 : t / (Nat.totient d : ℝ) ≤ 100 := by
    rcases Nat.eq_zero_or_pos (Nat.totient d) with h | h
    · rw [h]; simp
    · have : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by exact_mod_cast h
      rw [div_le_iff₀ (by linarith)]
      nlinarith
  rw [abs_le]
  constructor <;> linarith




private theorem large_modulus_prod_bound (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, p) ≤ (s.card+1) * ∏ p ∈ s, (p-1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha : 2 ≤ a := hs _ (Finset.mem_insert_self ..)
    have hs' : ∀ p ∈ s, 2 ≤ p := fun p hp => hs _ (Finset.mem_insert_of_mem hp)
    have hnot : a ∉ s := fun h => (lt_irrefl a) (hmax _ h)
    have hsubset : s ⊆ Finset.Ico 2 a := fun p hp => Finset.mem_Ico.mpr ⟨hs' _ hp,hmax _ hp⟩
    have hcard := Finset.card_le_card hsubset
    rw [Nat.card_Ico] at hcard
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot, Finset.card_insert_of_notMem hnot]
    have hprod := Nat.mul_le_mul_left a (ih hs')
    refine hprod.trans ?_
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    have ha' : a = a-1+1 := by omega
    have hnew : s.card+1 ≤ a-1 := by omega
    nlinarith only [hnew, show a*(s.card+1) = (a-1)*(s.card+1)+(s.card+1) by
      conv_lhs => lhs; rw [ha']
      ring]

private theorem large_modulus_totient_lower (q : ℕ) (hq : 0 < q) :
    (q:ℝ) ≤ (q.totient:ℝ)*(1+(3/2)*Real.log q) := by
  let S := q.primeFactors
  have hprime (p) (hp : p ∈ S) := Nat.prime_of_mem_primeFactors hp
  have hprod := large_modulus_prod_bound S (fun p hp => (hprime p hp).two_le)
  have hn : q ≤ q.totient*(S.card+1) := by
    have hpos : 0 < ∏ p ∈ S, (p-1) := Finset.prod_pos (fun p hp => by have := (hprime p hp).two_le; omega)
    apply (Nat.mul_le_mul_right_iff hpos).mp
    rw [Nat.mul_assoc, ← Nat.totient_mul_prod_primeFactors]
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left q.totient hprod
  have hp2 : 2^S.card ≤ q := calc
    2^S.card = ∏ _p ∈ S, 2 := by simp
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod (fun p hp => (hprime p hp).two_le)
    _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hp2' : (2:ℝ)^S.card ≤ q := by exact_mod_cast hp2
  have hlog := Real.log_le_log (by positivity) hp2'
  rw [Real.log_pow] at hlog
  have hcard : (S.card:ℝ) ≤ (3/2)*Real.log q := by
    nlinarith [Real.log_two_gt_d9,
      mul_nonneg (Nat.cast_nonneg S.card (α:=ℝ))
        (show 0 ≤ Real.log 2 - 2/3 by linarith [Real.log_two_gt_d9])]
  have hreal : (q:ℝ) ≤ (q.totient:ℝ)*((S.card:ℝ)+1) := by exact_mod_cast hn
  exact hreal.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))


open ArithmeticFunction in
private theorem large_modulus (x : ℝ) (d a : ℕ) (hx : 100 ≤ x) (hd : √x ≤ (d : ℝ)) :
    |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a), ArithmeticFunction.vonMangoldt n) -
      x / (Nat.totient d : ℝ)| ≤ √x *
        ((Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) := by
  classical
  let y := Real.sqrt x
  have hx0 : 0 < x := by linarith
  have hy : 0 < y := Real.sqrt_pos.mpr hx0
  have hy2 : y^2 = x := Real.sq_sqrt hx0.le
  have hy10 : 10 ≤ y := by nlinarith [sq_nonneg (y-10)]
  have hd0 : 0 < (d:ℝ) := hy.trans_le hd
  have hdN : 0 < d := by exact_mod_cast hd0
  have ly : 2 ≤ Real.log y := by
    have hb : (2:ℝ)^3 ≤ y := by norm_num; linarith
    have h := Real.log_le_log (by norm_num) hb
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_gt_d9]
  have hL : 2*Real.log y = Real.log x := by rw [← hy2, Real.log_pow]; norm_num
  have hlogd := Real.log_le_log hy hd
  have bound_main : x/(d.totient:ℝ) ≤ y*(1+3/4*Real.log x) := by
    let r := (d:ℝ)/y
    have hr : 1 ≤ r := (one_le_div hy).mpr hd
    have hr' : 0 < r := by linarith
    have hrid : (d:ℝ) = r*y := (div_mul_cancel₀ _ hy.ne').symm
    have hlogr : Real.log (d:ℝ) = Real.log r + Real.log y := by
      conv_lhs => rw [hrid, Real.log_mul hr'.ne' hy.ne']
    have hscale : 1+(3/2)*Real.log (d:ℝ) ≤ r*(1+(3/2)*Real.log y) := by
      have hm := mul_le_mul_of_nonneg_left (show (3:ℝ)/2 ≤ 1+(3/2)*Real.log y by linarith) (sub_nonneg.mpr hr)
      calc
        1+(3/2)*Real.log (d:ℝ) ≤ 1+(3/2)*(r-1)+(3/2)*Real.log y := by
          linarith only [hlogr,Real.log_le_sub_one_of_pos hr']
        _ ≤ _ := by nlinarith only [hm]
    have htot := large_modulus_totient_lower d hdN
    have ht0 : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hdN
    have h := htot.trans (mul_le_mul_of_nonneg_left hscale ht0.le)
    rw [hrid] at h
    have hcancel : y ≤ (d.totient:ℝ)*(1+(3/2)*Real.log y) := by
      apply (mul_le_mul_iff_right₀ hr').mp
      nlinarith only [h]
    rw [div_le_iff₀ ht0]
    calc
      x = y*y := by nlinarith only [hy2]
      _ ≤ y*((d.totient:ℝ)*(1+(3/2)*Real.log y)) := mul_le_mul_of_nonneg_left hcancel hy.le
      _ = _ := by rw [← hL]; ring
  let S := (Finset.Icc 1 ⌊x⌋₊).filter fun n => Nat.ModEq d n a
  have hsCard : (S.card:ℝ) ≤ y+2 := by
    let N := ⌊x⌋₊+1
    have hsub : S ⊆ (Finset.range N).filter (fun n => Nat.ModEq d n a) := by
      intro n hn
      obtain ⟨hn',hcon⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn').2),hcon⟩
    have hc := Finset.card_le_card hsub
    rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hdN a] at hc
    have hc' : S.card ≤ N/d+1 := hc.trans (by split_ifs <;> omega)
    have hf : (N:ℝ) ≤ x+1 := by
      dsimp [N]; push_cast; linarith [Nat.floor_le hx0.le]
    have hNd : ((N/d:ℕ):ℝ) ≤ (x+1)/(d:ℝ) := (by exact_mod_cast (Nat.div_mul_le_self N d) :
      ((N/d:ℕ):ℝ)*(d:ℝ) ≤ N) |> fun h => (le_div_iff₀ hd0).mpr (h.trans hf)
    have hcast : (S.card:ℝ) ≤ ((N/d:ℕ):ℝ)+1 := by exact_mod_cast hc'
    have hydiv : (x+1)/(d:ℝ) ≤ y+1 := by
      rw [div_le_iff₀ hd0]
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) (by linarith : 0 ≤ y+1)]
    linarith only [hcast,hNd,hydiv]
  have sum_nonneg : 0 ≤ ∑ n ∈ S, vonMangoldt n := Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
  have sum_le : ∑ n ∈ S, vonMangoldt n ≤ (y+2)*Real.log x := by
    calc
      _ ≤ ∑ _n ∈ S, Real.log x := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn1) ((by exact_mod_cast hn2 : (n:ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx0.le)))
      _ = (S.card:ℝ)*Real.log x := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hsCard (Real.log_nonneg (by linarith))
  let B := (Real.log x)^2/(8*Real.pi) + Real.log (d:ℝ)*Real.log x/(2*Real.pi) +
      (3/4)*Real.log x + (1/2)*Real.log (d:ℝ)
  have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
  have L : 4 ≤ Real.log x := by linarith
  have sqlog : (Real.log x)^2/32 ≤ (Real.log x)^2/(8*Real.pi) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have cross : (Real.log x)^2/16 ≤ Real.log (d:ℝ)*Real.log x/(2*Real.pi) := calc
    _ ≤ Real.log (d:ℝ)*Real.log x/8 := by nlinarith [mul_nonneg (show 0 ≤ Real.log (d:ℝ)-Real.log x/2 by linarith) (by linarith : 0 ≤ Real.log x)]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have Bmain : 1+3/4*Real.log x ≤ B := by dsimp [B]; nlinarith [sq_nonneg (Real.log x)]
  have Bsum : 6/5*Real.log x ≤ B := by
    dsimp [B]
    nlinarith [mul_nonneg (show 0 ≤ Real.log x-4 by linarith) (show 0 ≤ Real.log x by linarith)]
  change |(∑ n ∈ S, vonMangoldt n)- x/(d.totient:ℝ)| ≤ y*B
  rw [abs_le]
  constructor
  · linarith only [sum_nonneg,bound_main,mul_le_mul_of_nonneg_left Bmain hy.le]
  · have hlarge : (y+2)*Real.log x ≤ y*(6/5*Real.log x) := by
      nlinarith [mul_nonneg (show 0 ≤ y-10 by linarith) (show 0 ≤ Real.log x by linarith)]
    linarith only [sum_le,hlarge,mul_le_mul_of_nonneg_left Bsum hy.le,
      div_nonneg hx0.le (Nat.cast_nonneg d.totient (α:=ℝ))]




private theorem integral_bound_cbrt (t : ℝ) (ht : 10 ^ 6 ≤ t) : t ^ (1 / 3 : ℝ) ≤ √t / 10 := by
  have ht0 : 0 < t := by linarith
  have hs : √t = t ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow t
  have h6 : (10 : ℝ) ^ (6 : ℝ) ≤ t := by
    rw [show (10 : ℝ) ^ (6 : ℝ) = 10 ^ (6 : ℕ) by norm_num]; linarith
  have h1 : (10 : ℝ) ≤ t ^ (1 / 6 : ℝ) := by
    have : ((10 : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤ t ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h6 (by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at this
    rw [show (6 : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one] at this
    linarith
  have h2 : t ^ (1 / 2 : ℝ) = t ^ (1 / 3 : ℝ) * t ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add ht0]; norm_num
  rw [hs, h2]
  have : 0 ≤ t ^ (1 / 3 : ℝ) := by positivity
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

private theorem integral_bound_deriv (t a c e : ℝ) (ht : 0 < t) (hu : Real.log t ≠ 0) :
    HasDerivAt (fun t => √t * (a + c / Real.log t + e / Real.log t ^ 2))
      (1 / √t * (a / 2 + c / (2 * Real.log t) + e / (2 * Real.log t ^ 2)
        - c / Real.log t ^ 2 - 2 * e / Real.log t ^ 3)) t := by
  have h1 : HasDerivAt (fun t => √t) (1 / (2 * √t)) t := Real.hasDerivAt_sqrt ht.ne'
  have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
  have h3 : HasDerivAt (fun t => a + c / Real.log t + e / Real.log t ^ 2)
      (-(c * t⁻¹) / Real.log t ^ 2 + -(e * (2 * Real.log t * t⁻¹)) / (Real.log t ^ 2) ^ 2) t := by
    have := ((hasDerivAt_const t a).add ((hasDerivAt_const t c).div h2 hu)).add
      ((hasDerivAt_const t e).div (h2.pow 2) (pow_ne_zero 2 hu))
    convert this using 1
    simp
  have := h1.mul h3
  convert this using 1
  have hs : √t ^ 2 = t := Real.sq_sqrt ht.le
  have hs0 : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  rw [show t⁻¹ = (√t ^ 2)⁻¹ by rw [hs]]
  field_simp
  ring

private theorem integral_bound_point (l t : ℝ) (hl : 0 ≤ l) (ht : 10 ^ 6 ≤ t) :
    (√t * ((Real.log t) ^ 2 / (8 * Real.pi) + l * Real.log t / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log t + (1 / 2 : ℝ) * l) +
        Real.log 4 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t + 500) / (t * Real.log t ^ 2) ≤
      1 / √t * ((2 / 25 : ℝ) / 2 + (0.32 * l + 2) / (2 * Real.log t) + (2.5 * l + 12) / (2 * Real.log t ^ 2)
        - (0.32 * l + 2) / Real.log t ^ 2 - 2 * (2.5 * l + 12) / Real.log t ^ 3) := by
  have ht0 : 0 < t := by linarith
  have hT := integral_bound_cbrt t ht
  have hT0 : 0 ≤ t ^ (1 / 3 : ℝ) := by positivity
  have hs0 : 0 < √t := Real.sqrt_pos.2 ht0
  have hs2 : √t ^ 2 = t := Real.sq_sqrt ht0.le
  have hs1000 : 1000 ≤ √t := by
    rw [show (1000 : ℝ) = √(1000 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hu13 : 13 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le ht0]
    have h : Real.exp 1 ≤ 2.7182818286 := (Real.exp_one_lt_d9).le
    have h13 : Real.exp 13 = Real.exp 1 ^ 13 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h13]
    calc Real.exp 1 ^ 13 ≤ (2.7182818286 : ℝ) ^ 13 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le h 13
      _ ≤ 10 ^ 6 := by norm_num
      _ ≤ t := ht
  have hu0 : 0 < Real.log t := by linarith
  have hpi := Real.pi_gt_d2
  have hl4 : Real.log 4 ≤ 1.39 := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    rw [h]; linarith
  have hl40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  generalize t ^ (1 / 3 : ℝ) = T at hT hT0 ⊢
  generalize hu : Real.log t = u at hu13 hu0 ⊢
  generalize hs : √t = s at hs0 hs2 hs1000 ⊢
  subst hs2
  obtain ⟨v, hv0, rfl⟩ : ∃ v, 0 < v ∧ u = v⁻¹ := ⟨u⁻¹, inv_pos.2 hu0, (inv_inv u).symm⟩
  have hv13 : v ≤ 1 / 13 := by
    rw [le_div_iff₀ (by norm_num)]
    have h := mul_le_mul_of_nonneg_left hu13 hv0.le
    rw [mul_inv_cancel₀ hv0.ne'] at h
    linarith
  rw [hs] at hT
  have e1 : (s * (v⁻¹ ^ 2 / (8 * Real.pi) + l * v⁻¹ / (2 * Real.pi) + 3 / 4 * v⁻¹ + 1 / 2 * l) +
      Real.log 4 * s + 2 * T * v⁻¹ + 500) / (s ^ 2 * v⁻¹ ^ 2) =
      1 / s * (1 / (8 * Real.pi) + l * v / (2 * Real.pi) + 3 / 4 * v + l / 2 * v ^ 2 +
        Real.log 4 * v ^ 2 + 2 * T * v / s + 500 * v ^ 2 / s) := by
    have := hs0.ne'
    have := Real.pi_pos.ne'
    field_simp
  have e2 : (2 / 25 / 2 + (0.32 * l + 2) / (2 * v⁻¹) + (2.5 * l + 12) / (2 * v⁻¹ ^ 2) -
      (0.32 * l + 2) / v⁻¹ ^ 2 - 2 * (2.5 * l + 12) / v⁻¹ ^ 3) =
      (1 / 25 + (0.32 * l + 2) / 2 * v + (2.5 * l + 12) / 2 * v ^ 2 - (0.32 * l + 2) * v ^ 2
        - 2 * (2.5 * l + 12) * v ^ 3) := by
    field_simp
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpi0 := Real.pi_pos
  have h1 : 1 / (8 * Real.pi) ≤ 1 / 25 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2 : l * v / (2 * Real.pi) ≤ 0.16 * (l * v) := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ l * v := by positivity
    nlinarith
  have h3 : 2 * T * v / s ≤ 0.2 * v := by
    rw [div_le_iff₀ hs0]
    have := mul_le_mul_of_nonneg_left hT hv0.le
    nlinarith
  have h4 : 500 * v ^ 2 / s ≤ 0.5 * v ^ 2 := by
    rw [div_le_iff₀ hs0]
    have : 0 ≤ v ^ 2 := by positivity
    nlinarith
  have h5 : Real.log 4 * v ^ 2 ≤ 1.39 * v ^ 2 := by
    have : 0 ≤ v ^ 2 := by positivity
    nlinarith
  have h6 : v ^ 3 ≤ v ^ 2 / 13 := by
    have : 0 ≤ v ^ 2 := by positivity
    nlinarith
  have h7 : l * v ^ 3 ≤ l * (v ^ 2 / 13) := mul_le_mul_of_nonneg_left h6 hl
  nlinarith

private theorem integral_bound_cont (l x : ℝ) :
    ContinuousOn (fun t : ℝ => (√t * ((Real.log t) ^ 2 / (8 * Real.pi) + l * Real.log t / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log t + (1 / 2 : ℝ) * l) +
        Real.log 4 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t + 500) / (t * Real.log t ^ 2))
      (Set.Icc 2 x) := by
  have hne : ∀ t ∈ Set.Icc (2 : ℝ) x, t ≠ 0 := fun t ht => by linarith [ht.1]
  have h1 : ContinuousOn (fun t : ℝ => Real.log t) (Set.Icc 2 x) :=
    Real.continuousOn_log.mono (fun t ht => hne t ht)
  have h3 : ContinuousOn (fun t : ℝ => t ^ (1 / 3 : ℝ)) (Set.Icc 2 x) :=
    continuousOn_id.rpow_const (fun t ht => Or.inl (hne t ht))
  have hnum : ContinuousOn (fun t : ℝ => √t * ((Real.log t) ^ 2 / (8 * Real.pi) + l * Real.log t / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log t + (1 / 2 : ℝ) * l) +
        Real.log 4 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t + 500) (Set.Icc 2 x) := by
    fun_prop
  have hden : ContinuousOn (fun t : ℝ => t * Real.log t ^ 2) (Set.Icc 2 x) :=
    continuousOn_id.mul (h1.pow 2)
  refine hnum.div hden ?_
  intro t ht
  have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  have : 0 < t := by linarith [ht.1]
  positivity

private theorem integral_bound_big (l x : ℝ) (hl : 0 ≤ l) (hx : 10 ^ 6 ≤ x) :
    ∫ t in (10 ^ 6 : ℝ)..x, (√t * ((Real.log t) ^ 2 / (8 * Real.pi) + l * Real.log t / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log t + (1 / 2 : ℝ) * l) +
        Real.log 4 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t + 500) / (t * Real.log t ^ 2) ≤
      √x * ((2 / 25 : ℝ) + (0.32 * l + 2) / Real.log x + (2.5 * l + 12) / Real.log x ^ 2) := by
  have hF : ∀ t ∈ Set.Icc ((10 : ℝ) ^ 6) x, 0 < Real.log t ∧ 0 < t := by
    intro t ht
    have h0 : 0 < t := by linarith [ht.1]
    exact ⟨Real.log_pos (by linarith [ht.1]), h0⟩
  have hder : ∀ t ∈ Set.Icc ((10 : ℝ) ^ 6) x,
      HasDerivAt (fun t => √t * ((2 / 25 : ℝ) + (0.32 * l + 2) / Real.log t + (2.5 * l + 12) / Real.log t ^ 2))
        (1 / √t * ((2 / 25 : ℝ) / 2 + (0.32 * l + 2) / (2 * Real.log t) + (2.5 * l + 12) / (2 * Real.log t ^ 2)
        - (0.32 * l + 2) / Real.log t ^ 2 - 2 * (2.5 * l + 12) / Real.log t ^ 3)) t := fun t ht =>
    integral_bound_deriv t _ _ _ (hF t ht).2 (hF t ht).1.ne'
  have hcont : ContinuousOn (fun t => √t * ((2 / 25 : ℝ) + (0.32 * l + 2) / Real.log t + (2.5 * l + 12) / Real.log t ^ 2))
      (Set.Icc ((10 : ℝ) ^ 6) x) := fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have hcf := (integral_bound_cont l x).mono (Set.Icc_subset_Icc (by norm_num : (2 : ℝ) ≤ 10 ^ 6) le_rfl)
  have := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hx hcont
    (fun t ht => (hder t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt)
    (hcf.integrableOn_Icc)
    (fun t ht => integral_bound_point l t hl ht.1.le)
  have h0 : 0 ≤ √((10 : ℝ) ^ 6) * ((2 / 25 : ℝ) + (0.32 * l + 2) / Real.log ((10 : ℝ) ^ 6) +
      (2.5 * l + 12) / Real.log ((10 : ℝ) ^ 6) ^ 2) := by
    have : 0 < Real.log ((10 : ℝ) ^ 6) := Real.log_pos (by norm_num)
    positivity
  linarith

private theorem integral_bound_small_point (l t : ℝ) (hl : 0 ≤ l) (ht : 2 ≤ t) :
    (√t * ((Real.log t) ^ 2 / (8 * Real.pi) + l * Real.log t / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log t + (1 / 2 : ℝ) * l) +
        Real.log 4 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t + 500) / (t * Real.log t ^ 2) ≤
      (800 + 2 * l) / √t := by
  have ht0 : 0 < t := by linarith
  have hT : t ^ (1 / 3 : ℝ) ≤ √t := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hT0 : 0 ≤ t ^ (1 / 3 : ℝ) := by positivity
  have hs0 : 0 < √t := Real.sqrt_pos.2 ht0
  have hs2 : √t ^ 2 = t := Real.sq_sqrt ht0.le
  have hs14 : 1.4 ≤ √t := by
    rw [show (1.4 : ℝ) = √(1.4 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hu69 : 0.69 ≤ Real.log t := by
    have h1 := Real.log_two_gt_d9
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) ht
    linarith
  have hu0 : 0 < Real.log t := by linarith
  have hpi := Real.pi_gt_d2
  have hl4 : Real.log 4 ≤ 1.39 := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    rw [h]; linarith
  have hl40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  generalize t ^ (1 / 3 : ℝ) = T at hT hT0 ⊢
  generalize hu : Real.log t = u at hu69 hu0 ⊢
  generalize hs : √t = s at hs0 hs2 hs14 hT ⊢
  subst hs2
  obtain ⟨v, hv0, rfl⟩ : ∃ v, 0 < v ∧ u = v⁻¹ := ⟨u⁻¹, inv_pos.2 hu0, (inv_inv u).symm⟩
  have hv : v ≤ 1.45 := by
    have h := mul_le_mul_of_nonneg_left hu69 hv0.le
    rw [mul_inv_cancel₀ hv0.ne'] at h
    nlinarith
  have e1 : (s * (v⁻¹ ^ 2 / (8 * Real.pi) + l * v⁻¹ / (2 * Real.pi) + 3 / 4 * v⁻¹ + 1 / 2 * l) +
      Real.log 4 * s + 2 * T * v⁻¹ + 500) / (s ^ 2 * v⁻¹ ^ 2) =
      1 / s * (1 / (8 * Real.pi) + l * v / (2 * Real.pi) + 3 / 4 * v + l / 2 * v ^ 2 +
        Real.log 4 * v ^ 2 + 2 * T * v / s + 500 * v ^ 2 / s) := by
    have := hs0.ne'
    have := Real.pi_pos.ne'
    field_simp
  rw [e1, div_eq_mul_one_div (800 + 2 * l) s, mul_comm (800 + 2 * l) (1 / s)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpi0 := Real.pi_pos
  have hv2 : v ^ 2 ≤ 2.11 := by nlinarith
  have h1 : 1 / (8 * Real.pi) ≤ 1 / 25 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2 : l * v / (2 * Real.pi) ≤ 0.16 * (l * v) := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ l * v := by positivity
    nlinarith
  have h3 : 2 * T * v / s ≤ 2.9 := by
    rw [div_le_iff₀ hs0]
    have := mul_le_mul hT hv hv0.le hs0.le
    nlinarith
  have h4 : 500 * v ^ 2 / s ≤ 760 := by
    rw [div_le_iff₀ hs0]
    nlinarith
  have h5 : Real.log 4 * v ^ 2 ≤ 1.39 * 2.11 := by
    have : 0 ≤ v ^ 2 := by positivity
    nlinarith
  have h6 : l * v ≤ l * 1.45 := mul_le_mul_of_nonneg_left hv hl
  have h7 : l * v ^ 2 ≤ l * 2.11 := mul_le_mul_of_nonneg_left hv2 hl
  nlinarith

private theorem integral_bound_small (l : ℝ) (hl : 0 ≤ l) :
    ∫ t in (2 : ℝ)..(10 ^ 6 : ℝ), (√t * ((Real.log t) ^ 2 / (8 * Real.pi) + l * Real.log t / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log t + (1 / 2 : ℝ) * l) +
        Real.log 4 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t + 500) / (t * Real.log t ^ 2) ≤
      2000 * (800 + 2 * l) := by
  have hder : ∀ t ∈ Set.Icc (2 : ℝ) (10 ^ 6),
      HasDerivAt (fun t => 2 * (800 + 2 * l) * √t) ((800 + 2 * l) / √t) t := by
    intro t ht
    have h0 : t ≠ 0 := by linarith [ht.1]
    have := (Real.hasDerivAt_sqrt h0).const_mul (2 * (800 + 2 * l))
    convert this using 1
    have : √t ≠ 0 := (Real.sqrt_pos.2 (by linarith [ht.1])).ne'
    field_simp
  have hcont : ContinuousOn (fun t => 2 * (800 + 2 * l) * √t) (Set.Icc (2 : ℝ) (10 ^ 6)) :=
    fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have hcf := integral_bound_cont l (10 ^ 6)
  have := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (by norm_num : (2 : ℝ) ≤ 10 ^ 6) hcont
    (fun t ht => (hder t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt)
    (hcf.integrableOn_Icc)
    (fun t ht => integral_bound_small_point l t hl ht.1.le)
  have h1000 : √((10 : ℝ) ^ 6) = 1000 := by
    rw [show ((10 : ℝ) ^ 6) = 1000 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h2 : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg 2
  rw [h1000] at this
  have : 0 ≤ (800 + 2 * l) * √2 := by positivity
  nlinarith

private theorem integral_bound_logy (y : ℝ) (hy : 0 < y) : Real.log y ≤ y / 10 ^ 8 + 22.2 := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy (by norm_num : (0 : ℝ) < 10 ^ 8))
  rw [Real.log_div hy.ne' (by norm_num)] at h1
  have h2 : Real.log ((10 : ℝ) ^ 8) ≤ Real.log ((2 : ℝ) ^ 32) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow (2 : ℝ) (32 : ℕ)] at h2
  have := Real.log_two_lt_d9
  norm_num at h1 h2 ⊢
  linarith

private theorem integral_bound (x ℓ : ℝ) (hx : 4 * 10 ^ 18 ≤ x) (hℓ0 : 0 ≤ ℓ) (hℓ : 2 * ℓ ≤ Real.log x) :
    ∫ t in (2 : ℝ)..x,
      (√t * ((Real.log t) ^ 2 / (8 * Real.pi) + ℓ * Real.log t / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log t + (1 / 2 : ℝ) * ℓ) +
        Real.log 4 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t + 500) / (t * Real.log t ^ 2)
      ≤ (9 / 20 : ℝ) * √x := by
  have hx0 : 0 < x := by linarith
  have hx6 : (10 : ℝ) ^ 6 ≤ x := by linarith
  have hL : 42 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    have h : Real.exp 1 ≤ 2.7182818286 := (Real.exp_one_lt_d9).le
    have h42 : Real.exp 42 = Real.exp 1 ^ 42 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h42]
    calc Real.exp 1 ^ 42 ≤ (2.7182818286 : ℝ) ^ 42 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le h 42
      _ ≤ 4 * 10 ^ 18 := by norm_num
      _ ≤ x := hx
  have hy : (2 * 10 ^ 9 : ℝ) ≤ √x := by
    rw [show (2 * 10 ^ 9 : ℝ) = √((2 * 10 ^ 9) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog : ℓ ≤ √x / 10 ^ 8 + 22.2 := by
    have := integral_bound_logy (√x) (by linarith)
    rw [Real.log_sqrt hx0.le] at this
    linarith
  have hc := integral_bound_cont ℓ x
  have i1 : IntervalIntegrable (fun t : ℝ => (√t * ((Real.log t) ^ 2 / (8 * Real.pi) + ℓ * Real.log t / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log t + (1 / 2 : ℝ) * ℓ) +
        Real.log 4 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t + 500) / (t * Real.log t ^ 2))
      MeasureTheory.volume 2 (10 ^ 6) :=
    (hc.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by norm_num)
  have i2 : IntervalIntegrable (fun t : ℝ => (√t * ((Real.log t) ^ 2 / (8 * Real.pi) + ℓ * Real.log t / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log t + (1 / 2 : ℝ) * ℓ) +
        Real.log 4 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t + 500) / (t * Real.log t ^ 2))
      MeasureTheory.volume (10 ^ 6) x :=
    (hc.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc hx6
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have p1 := integral_bound_small ℓ hℓ0
  have p2 := integral_bound_big ℓ x hℓ0 hx6
  have hL0 : 0 < Real.log x := by linarith
  have q1 : (0.32 * ℓ + 2) / Real.log x ≤ 0.21 := by
    rw [div_le_iff₀ hL0]; linarith
  have q2 : (2.5 * ℓ + 12) / Real.log x ^ 2 ≤ 0.04 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hsn : 0 ≤ √x := Real.sqrt_nonneg x
  have q3 : √x * ((2 / 25 : ℝ) + (0.32 * ℓ + 2) / Real.log x + (2.5 * ℓ + 12) / Real.log x ^ 2)
      ≤ √x * 0.33 := mul_le_mul_of_nonneg_left (by linarith) hsn
  nlinarith




private theorem li2_nonneg :
    0 ≤ Real.eulerMascheroniConstant + Real.log (Real.log 2) +
      ∑' k : ℕ, Real.log 2 ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) := by
  have h1 := Real.one_half_lt_eulerMascheroniConstant
  have h2 := Real.log_two_gt_d9
  have h3 : 1 - (Real.log 2)⁻¹ ≤ Real.log (Real.log 2) :=
    Real.one_sub_inv_le_log_of_pos (by linarith)
  have h4 : (Real.log 2)⁻¹ < 3 / 2 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  have h5 : 0 ≤ ∑' k : ℕ, Real.log 2 ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) :=
    tsum_nonneg (fun k => by positivity)
  linarith




private theorem numeric_facts (x : ℝ) (hx : 4 * 10 ^ 18 ≤ x) :
    42 ≤ Real.log x ∧ x ^ (1 / 3 : ℝ) ≤ √x / 1000 := by
  have hx0 : 0 < x := by linarith
  constructor
  · rw [Real.le_log_iff_exp_le hx0]
    have h : Real.exp 1 ≤ 2.7182818286 := (Real.exp_one_lt_d9).le
    have h42 : Real.exp 42 = Real.exp 1 ^ 42 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h42]
    calc Real.exp 1 ^ 42 ≤ (2.7182818286 : ℝ) ^ 42 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le h 42
      _ ≤ 4 * 10 ^ 18 := by norm_num
      _ ≤ x := hx
  · have hs : √x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
    have h6 : (10 : ℝ) ^ (18 : ℝ) ≤ x := by
      rw [show (10 : ℝ) ^ (18 : ℝ) = 10 ^ (18 : ℕ) by norm_num]; linarith
    have h1 : (1000 : ℝ) ≤ x ^ (1 / 6 : ℝ) := by
      have : ((10 : ℝ) ^ (18 : ℝ)) ^ (1 / 6 : ℝ) ≤ x ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h6 (by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at this
      rw [show (18 : ℝ) * (1 / 6) = (3 : ℕ) by norm_num, Real.rpow_natCast] at this
      linarith
    have h2 : x ^ (1 / 2 : ℝ) = x ^ (1 / 3 : ℝ) * x ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    rw [hs, h2]
    have : 0 ≤ x ^ (1 / 3 : ℝ) := by positivity
    rw [le_div_iff₀ (by norm_num)]
    nlinarith


end TransferJs51

set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Taskba379465dc123729167e7888 :
    (∀ (x1 : ℝ) (x2 x3 : ℕ), (100 : ℝ) ≤ x1 → (3 : ℕ) ≤ x2 → ↑x2 < √x1 → x3.Coprime x2 → |∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊ with x8 ≡ x3 [MOD x2], ArithmeticFunction.vonMangoldt x8 - x1 / ↑x2.totient| ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2)) →   have x2 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log (2 : ℝ)) + ∑' (x2 : ℕ), Real.log (2 : ℝ) ^ (x2 + (1 : ℕ)) / (↑(x2 + (1 : ℕ)) * ↑(x2 + (1 : ℕ)).factorial);   ∀ (x3 : ℝ),     (4 : ℝ) * (10 : ℝ) ^ (18 : ℕ) ≤ x3 →       have x5 : ℝ := (3 : ℝ) / ((8 : ℝ) * Real.pi) + ((6 : ℝ) + (1 : ℝ) / Real.pi) / ((4 : ℝ) * Real.log x3) + (6 : ℝ) / Real.log x3 ^ (2 : ℕ) + x2 / (√x3 * Real.log x3);       ∀ (x6 : ℝ), x3 ≤ x6 → ∀ (x8 x9 : ℕ), (3 : ℕ) ≤ x8 → ↑x8 ≤ √x6 → x9.Coprime x8 → |↑{x13 ∈ Finset.range (⌊x6⌋₊ + (1 : ℕ)) | Nat.Prime x13 ∧ x13 ≡ x9 [MOD x8]}.card - (∫ (x13 : ℝ) in (2 : ℝ)..x6, (1 : ℝ) / Real.log x13) / ↑x8.totient| ≤ x5 * √x6 * Real.log x6 := by
  intro H li2 X2 hX2 c_pi x hx d a hd hdx hcop
  have hli : 0 ≤ li2 := TransferJs51.li2_nonneg
  have hxX : (4 * 10 ^ 18 : ℝ) ≤ x := hX2.trans hx
  obtain ⟨hL42, hcube⟩ := TransferJs51.numeric_facts x hxX
  obtain ⟨hY42, -⟩ := TransferJs51.numeric_facts X2 hX2
  have hx0 : 0 < x := by linarith
  have hs : (2 * 10 ^ 9 : ℝ) ≤ √x := by
    rw [show (2 * 10 ^ 9 : ℝ) = √((2 * 10 ^ 9) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hℓ0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
  have hℓL : 2 * Real.log (d : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < d) hdx
    rw [Real.log_sqrt hx0.le] at h
    linarith
  have hφ1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφ : (0 : ℝ) < (Nat.totient d : ℝ) := by linarith
  let E : ℝ → ℝ := fun t =>
    √t * ((Real.log t) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log t / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log t + (1 / 2 : ℝ) * Real.log (d : ℝ)) +
        Real.log 4 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t + 500
  have hEc : ContinuousOn E (Set.Icc 2 x) := by
    have hne : ∀ t ∈ Set.Icc (2 : ℝ) x, t ≠ 0 := fun t ht => by linarith [ht.1]
    have h1 : ContinuousOn (fun t : ℝ => Real.log t) (Set.Icc 2 x) :=
      Real.continuousOn_log.mono (fun t ht => hne t ht)
    have h3 : ContinuousOn (fun t : ℝ => t ^ (1 / 3 : ℝ)) (Set.Icc 2 x) :=
      continuousOn_id.rpow_const (fun t ht => Or.inl (hne t ht))
    simp only [E]
    fun_prop
  have hpt : ∀ t ∈ Set.Icc 2 x,
      |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD d]), Real.log (p : ℝ)) -
        t / (Nat.totient d : ℝ)| ≤ E t := by
    intro t ht
    obtain ⟨ht2, htx⟩ := ht
    have ht0 : 0 < t := by linarith
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
    have hn1 : 0 ≤ √t := Real.sqrt_nonneg t
    have hn2 : 0 ≤ t ^ (1 / 3 : ℝ) := Real.rpow_nonneg ht0.le _
    have hpi := Real.pi_pos
    have hG : 0 ≤ (Real.log t) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log t / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log t + (1 / 2 : ℝ) * Real.log (d : ℝ) := by positivity
    have hG' := mul_nonneg hn1 hG
    have hl4 : 0 ≤ Real.log 4 * √t := mul_nonneg (Real.log_nonneg (by norm_num)) hn1
    have hr : 0 ≤ 2 * t ^ (1 / 3 : ℝ) * Real.log t := by positivity
    by_cases h100 : t ≤ 100
    · have h := TransferJs51.theta_class_small t ht2 h100 d a
      show _ ≤ E t
      simp only [E]
      linarith
    · replace h100 := not_le.mp h100
      have hψ : |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊ with n ≡ a [MOD d], ArithmeticFunction.vonMangoldt n) -
          t / (Nat.totient d : ℝ)| ≤ √t * ((Real.log t) ^ 2 / (8 * Real.pi) +
            Real.log (d : ℝ) * Real.log t / (2 * Real.pi) +
            (3 / 4 : ℝ) * Real.log t + (1 / 2 : ℝ) * Real.log (d : ℝ)) := by
        by_cases hdt : (d : ℝ) < √t
        · exact H t d a h100.le hd hdt hcop
        · exact TransferJs51.large_modulus t d a h100.le (not_lt.mp hdt)
      obtain ⟨c1, c2⟩ := TransferJs51.class_psi_sub_theta t (by linarith) d a
      have c3 := TransferJs51.psi_sub_theta_full t ht2
      rw [abs_le] at hψ ⊢
      simp only [E]
      constructor <;> linarith [hψ.1, hψ.2]
  have key := TransferJs51.abel_class x (by linarith) d a _ hφ E hEc hpt
  have hI := TransferJs51.integral_bound x (Real.log (d : ℝ)) hxX hℓ0 hℓL
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have hL0 : 0 < Real.log x := by linarith
  have hsn : 0 ≤ √x := Real.sqrt_nonneg x
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h2 : (2 / Real.log 2) / (Nat.totient d : ℝ) ≤ 3 := by
    calc (2 / Real.log 2) / (Nat.totient d : ℝ) ≤ 2 / Real.log 2 :=
          div_le_self (by positivity) hφ1
      _ ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hl4 : Real.log 4 ≤ 1.39 := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    rw [h]; linarith
  have hk : Real.log (d : ℝ) * Real.log x / (2 * Real.pi) ≤ Real.log x * Real.log x / (4 * Real.pi) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_nonneg (mul_nonneg hpi.le hL0.le) (sub_nonneg.2 hℓL)
    linear_combination 2 * this
  have hEx : E x / Real.log x ≤ 3 / (8 * Real.pi) * √x * Real.log x + 1.05 * √x := by
    rw [div_le_iff₀ hL0]
    simp only [E]
    have e1 : √x * ((Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi))
        ≤ 3 / (8 * Real.pi) * √x * Real.log x * Real.log x := by
      have : (Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) ≤
          3 / (8 * Real.pi) * Real.log x * Real.log x := by
        have e : Real.log x * Real.log x / (4 * Real.pi) = 2 * (Real.log x ^ 2 / (8 * Real.pi)) := by
          field_simp; ring
        have e' : 3 / (8 * Real.pi) * Real.log x * Real.log x = 3 * (Real.log x ^ 2 / (8 * Real.pi)) := by
          field_simp
        rw [e']; linarith
      calc _ ≤ √x * (3 / (8 * Real.pi) * Real.log x * Real.log x) :=
            mul_le_mul_of_nonneg_left this hsn
        _ = _ := by ring
    have e2 : √x * ((3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) ≤ √x * Real.log x :=
      mul_le_mul_of_nonneg_left (by linarith) hsn
    have e3 : Real.log 4 * √x ≤ 0.04 * √x * Real.log x := by
      have h := mul_le_mul_of_nonneg_right hl4 hsn
      have h' := mul_le_mul_of_nonneg_right (by linarith : (1.39 : ℝ) ≤ 0.04 * Real.log x) hsn
      linarith
    have e4 : 2 * x ^ (1 / 3 : ℝ) * Real.log x ≤ 2 * (√x / 1000) * Real.log x := by
      apply mul_le_mul_of_nonneg_right _ hL0.le
      linarith
    have e5 : (500 : ℝ) ≤ 0.001 * √x * Real.log x := by
      have h := mul_le_mul hs hL42 (by norm_num) hsn
      linarith
    linarith
  have hY0 : 0 < Real.log X2 := by linarith
  have hYL : Real.log X2 ≤ Real.log x := Real.log_le_log (by linarith) hx
  have h1pi : (0.317 : ℝ) < 1 / Real.pi := by
    rw [lt_div_iff₀ hpi]; linarith
  have hA : 1.57 ≤ (6 + 1 / Real.pi) / (4 * Real.log X2) * Real.log x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hB : 0 ≤ 6 / Real.log X2 ^ 2 := by positivity
  have hC : 0 ≤ li2 / (√X2 * Real.log X2) := div_nonneg hli (by positivity)
  have e : c_pi * √x * Real.log x = 3 / (8 * Real.pi) * √x * Real.log x +
      ((6 + 1 / Real.pi) / (4 * Real.log X2) * Real.log x) * √x +
      (6 / Real.log X2 ^ 2) * (√x * Real.log x) + (li2 / (√X2 * Real.log X2)) * (√x * Real.log x) := by
    simp only [c_pi]; ring
  have hA' := mul_le_mul_of_nonneg_right hA hsn
  have hB' := mul_nonneg hB (mul_nonneg hsn hL0.le)
  have hC' := mul_nonneg hC (mul_nonneg hsn hL0.le)
  calc _ ≤ _ := key
    _ ≤ (3 / (8 * Real.pi) * √x * Real.log x + 1.05 * √x) + 3 + (9 / 20 : ℝ) * √x := by
        refine add_le_add (add_le_add hEx h2) hI
    _ ≤ _ := by rw [e]; linarith
