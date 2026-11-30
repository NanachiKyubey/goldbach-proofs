import Mathlib
import Conjectures.Goldbach.BinaryShiftExceptionUnion

section

namespace DigitBox

open intervalIntegral

-- The exponential-integral computation follows Mathlib's SpecialFunctions.Integrals.Basic.
private theorem expIntegral {a b : ℝ} {c : ℂ} (hc : c ≠ 0) :
    (∫ x in a..b, Complex.exp (c * x)) = (Complex.exp (c * b) - Complex.exp (c * a)) / c := by
  have D : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (c * y) / c) (Complex.exp (c * x)) x := by
    intro x
    conv => congr
    rw [← mul_div_cancel_right₀ (Complex.exp (c * x)) hc]
    apply ((Complex.hasDerivAt_exp _).comp x _).div_const c
    simpa only [mul_one] using! ((hasDerivAt_id (x : ℂ)).const_mul _).comp_ofReal
  rw [integral_deriv_eq_sub' _ (funext fun x => (D x).deriv) fun x _ => (D x).differentiableAt]
  · ring
  · fun_prop

noncomputable def phase (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * n * t)

-- Adapted to a separate digit set at each position from community cut 5947aca0.
theorem phase_orth (k j : ℕ) :
    (∫ t in (0 : ℝ)..1, phase k t * star (phase j t)) = if k = j then 1 else 0 := by
  let a : ℂ := ((k : ℂ) - j) * (2 * (Real.pi : ℂ) * Complex.I)
  have h (t : ℝ) : phase k t * star (phase j t) = Complex.exp (a * t) := by
    dsimp only [phase]
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := by
      simpa only [Nat.cast_ofNat] using (map_natCast (starRingEnd ℂ) 2)
    simp [a, map_mul, htwo]
    ring
  simp_rw [h]
  by_cases hk : k = j
  · subst k
    simp [a]
  · have ha : a ≠ 0 := by
      dsimp [a]
      exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hk))
        (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have he : Complex.exp a = 1 := by
      simpa [a] using Complex.exp_int_mul_two_pi_mul_I ((k : ℤ) - j)
    rw [expIntegral ha]
    simp [hk, he]

theorem digit_pairing (b k : ℕ) (D : ℕ → Finset ℕ) (R : Finset ℕ) :
    (∫ t in (0 : ℝ)..1, (∏ i : Fin k, ∑ d ∈ D i, phase (d*b^(i:ℕ)) t) *
      star (∑ n ∈ R, phase n t)) =
    (((Fintype.piFinset (fun i : Fin k => D i)).filter
      (fun w => (∑ i : Fin k, w i * b ^ (i : ℕ)) ∈ R)).card : ℂ) := by
  classical
  let B := Fintype.piFinset (fun i : Fin k => D i)
  let v (w : Fin k → ℕ) := ∑ i, w i * b ^ (i : ℕ)
  have prod_phase (w : Fin k → ℕ) (t : ℝ) :
      (∏ i, phase (w i * b ^ (i : ℕ)) t) = phase (v w) t := by
    dsimp only [phase, v]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  have expand (t : ℝ) :
      (∏ i : Fin k, ∑ d ∈ D i, phase (d*b^(i:ℕ)) t) * star (∑ n ∈ R, phase n t) =
      ∑ s ∈ B, ∑ n ∈ R, phase (v s) t * star (phase n t) := by
    rw [Finset.prod_univ_sum]
    simp_rw [prod_phase]
    rw [star_sum, Finset.sum_mul_sum]
  have hint (s : Fin k → ℕ) (n : ℕ) :
      IntervalIntegrable (fun t => phase (v s) t * star (phase n t)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp only [phase]
    fun_prop
  have outer (s : Fin k → ℕ) :
      IntervalIntegrable (fun t => ∑ n ∈ R, phase (v s) t * star (phase n t))
        MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp only [phase]
    fun_prop
  change (∫ t in (0 : ℝ)..1, (∏ i : Fin k, ∑ d ∈ D i, phase (d*b^(i:ℕ)) t) *
    star (∑ n ∈ R, phase n t)) = ((B.filter (fun s => v s ∈ R)).card : ℂ)
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (fun s _ => outer s)]
  simp_rw [intervalIntegral.integral_finsetSum (fun n _ => hint _ n), phase_orth]
  simp

-- Taking the image of all exceptional words attains the largest correlation.
theorem uniform_bound_iff (b k : ℕ) (D : ℕ → Finset ℕ) (P : ℕ → Prop)
    [DecidablePred P] (B : ℝ) :
    (∀ R : Finset ℕ, (∀ n ∈ R, P n) →
      ‖∫ t in (0 : ℝ)..1, (∏ i : Fin k, ∑ d ∈ D i, phase (d*b^(i:ℕ)) t) *
        star (∑ n ∈ R, phase n t)‖ ≤ B) ↔
      (((Fintype.piFinset (fun i : Fin k => D i)).filter
        (fun w => P (∑ i : Fin k, w i * b ^ (i : ℕ)))).card : ℝ) ≤ B := by
  classical
  let W := Fintype.piFinset (fun i : Fin k => D i)
  let v (w : Fin k → ℕ) := ∑ i, w i * b ^ (i : ℕ)
  let bad := W.filter (fun w => P (v w))
  change _ ↔ (bad.card : ℝ) ≤ B
  have count (R : Finset ℕ) :
      ‖∫ t in (0 : ℝ)..1, (∏ i : Fin k, ∑ d ∈ D i, phase (d*b^(i:ℕ)) t) *
        star (∑ n ∈ R, phase n t)‖ = ((W.filter (fun w => v w ∈ R)).card : ℝ) := by
    rw [digit_pairing]; simp [W, v]
  simp_rw [count]
  constructor
  · intro h
    let R := bad.image v
    have hg : ∀ n ∈ R, P n := by
      intro n hn
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hn
      exact (Finset.mem_filter.mp hw).2
    have hincl : bad ⊆ W.filter (fun w => v w ∈ R) := by
      intro w hw
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, Finset.mem_image_of_mem v hw⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hincl)).trans (h R hg)
  · intro h R hR
    have hincl : W.filter (fun w => v w ∈ R) ⊆ bad := by
      intro w hw
      obtain ⟨hW, hm⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hW, hR _ hm⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hincl)).trans h

/-- A target with no representation as a sum of two primes has vanishing full-circle
coefficient for every finitely supported, complex-weighted prime sum. -/
theorem prime_pair_coefficient_zero (P : Finset ℕ) (weight : ℕ → ℂ) (n : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hn : ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) :
    (∫ x in (0 : ℝ)..1, (∑ p ∈ P, weight p * phase p x)^2 * star (phase n x)) = 0 := by
  classical
  have hadd (p q : ℕ) (x : ℝ) : phase (p + q) x = phase p x * phase q x := by
    unfold phase
    rw [← Complex.exp_add, Nat.cast_add]
    congr 1
    ring
  let term (p q : ℕ) (x : ℝ) :=
    (weight p * weight q) * (phase (p + q) x * star (phase n x))
  have expand (x : ℝ) :
      (∑ p ∈ P, weight p * phase p x)^2 * star (phase n x) =
        ∑ p ∈ P, ∑ q ∈ P, term p q x := by
    rw [pow_two, Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    simp only [term, hadd]
    ring
  have hi (p q : ℕ) : IntervalIntegrable (term p q) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp only [term, phase]
    fun_prop
  have ho (p : ℕ) : IntervalIntegrable (fun x => ∑ q ∈ P, term p q x)
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp only [term, phase]
    fun_prop
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (fun p _ => ho p)]
  refine Finset.sum_eq_zero (fun p hp => ?_)
  rw [intervalIntegral.integral_finsetSum (fun q _ => hi p q)]
  refine Finset.sum_eq_zero (fun q hq => ?_)
  dsimp only [term]
  rw [intervalIntegral.integral_const_mul, phase_orth]
  simp [show p + q ≠ n from fun h => hn ⟨p, q, hP p hp, hP q hq, h⟩]

end DigitBox

end

section

namespace DigitBoxValues

def value (b : ℕ) {k : ℕ} (w : Fin k → ℕ) : ℕ := ∑ i, w i * b ^ (i : ℕ)

private theorem value_succ (b : ℕ) {k : ℕ} (w : Fin (k+1) → ℕ) :
    value b w = w 0 + value b (fun i : Fin k => w i.succ) * b := by
  unfold value
  rw [Fin.sum_univ_succ, Finset.sum_mul]
  simp [pow_succ, Nat.mul_assoc]

theorem value_injective (b : ℕ) (hb : 0 < b) {k : ℕ} (u v : Fin k → ℕ)
    (hu : ∀ i, u i < b) (hv : ∀ i, v i < b) (h : value b u = value b v) : u = v := by
  induction k with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ k ih =>
    rw [value_succ, value_succ] at h
    have hd : u 0 = v 0 := by
      have hm := congrArg (fun n => n % b) h
      simpa [Nat.add_mod, Nat.mod_eq_of_lt (hu 0), Nat.mod_eq_of_lt (hv 0)] using hm
    rw [hd] at h
    have ht := ih (fun i => u i.succ) (fun i => v i.succ)
      (fun i => hu i.succ) (fun i => hv i.succ)
      (Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel h))
    funext i
    exact Fin.cases hd (fun j => congrFun ht j) i

theorem value_lt (b : ℕ) {k : ℕ}
    (w : Fin k → ℕ) (hw : ∀ i, w i < b) : value b w < b ^ k := by
  induction k with
  | zero => simp [value]
  | succ k ih =>
    have h := ih (fun i => w i.succ) (fun i => hw i.succ)
    have hp := Nat.mul_le_mul_right b (Nat.succ_le_of_lt h)
    have hsum : value b w = w 0 + value b (fun i : Fin k => w i.succ) * b := by
      unfold value
      rw [Fin.sum_univ_succ, Finset.sum_mul]
      simp [pow_succ, Nat.mul_assoc]
    rw [hsum, pow_succ]
    rw [Nat.succ_mul] at hp
    exact (Nat.add_lt_add_right (hw 0) _).trans_le ((Nat.add_comm _ _).le.trans hp)

end DigitBoxValues

end

section

namespace DigitBoxOfficialReduction

open scoped Classical
open DigitBoxValues

def exceptional (n : ℕ) : Prop :=
  Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

noncomputable def bad (b k : ℕ) (D : ℕ → Finset ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun i : Fin k => D i)).filter (fun w => exceptional (value b w))

/-- The only analytic premise here concerns a single annulus of represented
values, with constants uniform in the original box and in the annulus. -/
def shellSaving (b : ℕ) (δ C : ℝ) : Prop :=
  ∀ (k : ℕ) (D : ℕ → Finset ℕ),
    (∀ i < k, D i ⊆ Finset.range b ∧ (D i).card = 2) →
    ∀ j < k, (((bad b k D).filter
      (fun w => b^j ≤ value b w ∧ value b w < b^(j+1))).card : ℝ) ≤
        C * ((2 : ℝ) ^ (1 - δ)) ^ j

private theorem total_of_shell {b k : ℕ} (hb : 2 ≤ b) (D : ℕ → Finset ℕ)
    (hD : ∀ i < k, D i ⊆ Finset.range b ∧ (D i).card = 2)
    {δ C : ℝ} (hδ : δ < 1) (hC : 0 < C) (hs : shellSaving b δ C) :
    ((bad b k D).card : ℝ) ≤ (1 + C / ((2 : ℝ) ^ (1-δ) - 1)) *
      ((2 : ℝ) ^ (1-δ)) ^ k := by
  classical
  let r : ℝ := (2 : ℝ) ^ (1-δ)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hδ)
  let A := C / (r-1)
  have hA : 0 < A := div_pos hC (sub_pos.mpr hr)
  have hAeq : A * (r-1) = C := div_mul_cancel₀ _ (sub_ne_zero.mpr hr.ne')
  let W := bad b k D
  let P (j : ℕ) := W.filter (fun w => value b w < b^j)
  have hdigit {w : Fin k → ℕ} (hw : w ∈ W) (i : Fin k) : w i < b :=
    Finset.mem_range.mp ((hD i i.isLt).1 ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw).1) i))
  have base : (P 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu', h0⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv', h1⟩ := Finset.mem_filter.mp hv
    apply value_injective b (by omega) u v (hdigit hu') (hdigit hv')
    simp only [pow_zero] at h0 h1
    omega
  have prefixBound (j : ℕ) (hj : j ≤ k) : ((P j).card : ℝ) ≤ (1+A) * r^j - A := by
    induction j with
    | zero => simpa using (show ((P 0).card : ℝ) ≤ 1 by exact_mod_cast base)
    | succ j ih =>
      have hj' : j < k := by omega
      let S := W.filter (fun w => b^j ≤ value b w ∧ value b w < b^(j+1))
      have hsub : P (j+1) ⊆ P j ∪ S := by
        intro w hw
        obtain ⟨hwW, hwt⟩ := Finset.mem_filter.mp hw
        by_cases hlt : value b w < b^j
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwW,hlt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwW,le_of_not_gt hlt,hwt⟩)
      have hnat := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hsum : ((P (j+1)).card : ℝ) ≤ (P j).card + (S.card : ℝ) := by exact_mod_cast hnat
      have hstep : (S.card : ℝ) ≤ C * r^j := hs k D hD j hj'
      have hrem := mul_nonneg (sub_nonneg.mpr hr.le) (pow_nonneg (zero_le_one.trans hr.le) j)
      have he := congrArg (fun x : ℝ => x * r^j) hAeq
      rw [pow_succ]
      nlinarith only [hsum, hstep, ih hj'.le, he, hrem]
  have hall : P k = W := Finset.filter_true_of_mem (fun w hw => value_lt b w (hdigit hw))
  have hh := prefixBound k le_rfl
  rw [hall] at hh
  exact hh.trans (sub_le_self _ hA.le)

def officialStatement : Prop := (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); have x2 : ℕ → ℕ → (ℕ → Finset ℕ) → Finset ℕ → ℂ := fun (x2 x3 : ℕ) (x4 : ℕ → Finset ℕ) (x5 : Finset ℕ) => ∫ (x6 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x7 : Fin x3, ∑ x8 ∈ x4 (↑x7 : ℕ), x1 (x8 * x2 ^ (↑x7 : ℕ)) x6) * Star.star (∑ x7 ∈ x5, x1 x7 x6); ∀ (x3 : ℕ), (2 : ℕ) ≤ x3 → ∃ (x5 : ℝ) (x6 : ℝ), (0 : ℝ) < x5 ∧ x5 < (1 : ℝ) ∧ (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ) (x8 : ℕ → Finset ℕ), (∀ x9 < x7, x8 x9 ⊆ Finset.range x3 ∧ (x8 x9).card = (2 : ℕ)) → ∀ (x10 : Finset ℕ), (∀ x11 ∈ x10, Even x11 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ x13 + x14 = x11) → ‖x2 x3 x7 x8 x10‖ ≤ x6 * (2 : ℝ) ^ x7 / ((2 : ℝ) ^ x7) ^ x5)

theorem original_of_shells
    (H : ∀ b : ℕ, 2 ≤ b → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ shellSaving b δ C) :
    officialStatement := by
  classical
  intro b hb
  obtain ⟨δ, C, h0, h1, hC, hs⟩ := H b hb
  let r : ℝ := (2 : ℝ) ^ (1-δ)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (sub_pos.mpr h1)
  let K := 1 + C / (r-1)
  have hK : 0 < K := add_pos zero_lt_one (div_pos hC (sub_pos.mpr hr))
  refine ⟨δ,K,h0,h1,hK,?_⟩
  intro k D hD
  apply (DigitBox.uniform_bound_iff b k D exceptional _).2
  change ((bad b k D).card : ℝ) ≤ K * (2:ℝ)^k / ((2:ℝ)^k)^δ
  have hp : r ^ k = (2:ℝ)^k / ((2:ℝ)^k)^δ := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm (1-δ), Real.rpow_natCast_mul (by norm_num)]
    rw [Real.rpow_sub (by positivity), Real.rpow_one]
  calc
    _ ≤ K * r^k := total_of_shell hb D hD h1 hC hs
    _ = _ := by rw [hp, mul_div_assoc]
end DigitBoxOfficialReduction

end

section

namespace DigitBoxCentralCover

open Finset Filter DigitBoxOfficialReduction DigitBoxValues
open scoped Classical

def centralSaving (b : ℕ) (a K : ℝ) (X₀ : ℕ) : Prop :=
  ∀ (k : ℕ) (D : ℕ → Finset ℕ),
    (∀ i < k, D i ⊆ range b ∧ (D i).card = 2) →
    ∀ X : ℕ, X₀ ≤ X → X ≤ b^k →
      (((bad b k D).filter (fun w => 5*X ≤ 2*value b w ∧ 2*value b w ≤ 7*X)).card : ℝ)
        ≤ K * (2:ℝ)^k * (X:ℝ)^(-a)

private theorem shell_bound {α : Type*} (W : Finset α) (v : α → ℕ)
    (u N : ℕ) (a B : ℝ) (hu : 0 < u) (ha : 0 < a) (hB : 0 ≤ B)
    (hv : ∀ w ∈ W, v w < N)
    (hc : ∀ X, u ≤ X → X ≤ N →
      ((W.filter (fun w => 5*X ≤ 2*v w ∧ 2*v w ≤ 7*X)).card : ℝ) ≤ B*(X:ℝ)^(-a)) :
    ((W.filter (fun w => 20*u ≤ v w ∧ v w < 40*u)).card : ℝ) ≤ 3*B*(u:ℝ)^(-a) := by
  classical
  let T := W.filter (fun w => 20*u ≤ v w ∧ v w < 40*u)
  let C (X : ℕ) := W.filter (fun w => 5*X ≤ 2*v w ∧ 2*v w ≤ 7*X)
  by_cases h : 20*u ≤ N
  · have cover : T ⊆ C (8*u) ∪ C (10*u) ∪ C (13*u) := by
      intro w hw
      obtain ⟨hw,hl,hh⟩ := mem_filter.mp hw
      simp only [mem_union, C, mem_filter, hw, true_and]
      omega
    have hcard := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have hsum : (T.card : ℝ) ≤ (C (8*u)).card + (C (10*u)).card + (C (13*u)).card := by
      exact_mod_cast hcard
    have H (X : ℕ) (huX : u ≤ X) (hX : X ≤ N) : ((C X).card : ℝ) ≤ B*(u:ℝ)^(-a) :=
      (hc X huX hX).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hu) (by exact_mod_cast huX) (by linarith)) hB)
    linarith only [hsum, H (8*u) (by omega) (by omega), H (10*u) (by omega) (by omega),
      H (13*u) (by omega) (by omega)]
  · have ht : T = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro w hw
      obtain ⟨hw,hl,_⟩ := mem_filter.mp hw
      have := hv w hw
      omega)
    change (T.card : ℝ) ≤ _
    rw [ht,card_empty,Nat.cast_zero]
    positivity

private theorem count_from_central (b : ℕ) (hb : 2 ≤ b) (a K : ℝ) (X₀ : ℕ)
    (ha : 0 < a) (hK : 0 < K) (hc : centralSaving b a K X₀) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k (D : ℕ → Finset ℕ),
      (∀ i < k, D i ⊆ range b ∧ (D i).card = 2) →
      ((bad b k D).card : ℝ) ≤ C * (2:ℝ)^k / ((2:ℝ)^k)^δ := by
  classical
  let r := (2:ℝ)^(-a)
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let A := 3*K/(1-r)
  have hA : 0 < A := div_pos (by positivity) (by linarith)
  have hAr : A*(1-r) = 3*K := div_mul_cancel₀ _ (by linarith)
  let δ := min (1/2:ℝ) (a/2)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd1 : δ ≤ 1/2 := min_le_left _ _
  have hda : δ ≤ a/2 := min_le_right _ _
  refine ⟨δ,20*(2:ℝ)^(X₀+1)+A,hd,by linarith,by positivity,?_⟩
  intro k D hD
  let W := bad b k D
  let v : (Fin k → ℕ) → ℕ := value b
  let l := k/2 + (X₀+1)
  let P (j : ℕ) := W.filter (fun w => v w < 20*2^(l+j))
  have hdigit (w) (hw : w ∈ W) (i : Fin k) : w i < b :=
    mem_range.mp ((hD i i.isLt).1 (Fintype.mem_piFinset.mp (mem_filter.mp hw).1 i))
  have hv (w) (hw : w ∈ W) : v w < b^k := DigitBoxValues.value_lt b w (hdigit w hw)
  have hsmall : (P 0).card ≤ 20*2^l := by
    apply (card_le_card_of_injOn v (t:=range (20*2^l)) ?_ ?_).trans_eq (card_range _)
    · intro w hw
      exact mem_range.mpr (by simpa only [Nat.add_zero] using (mem_filter.mp hw).2)
    · intro u hu w hw huv
      exact value_injective b (by omega) u w (hdigit u (mem_filter.mp hu).1) (hdigit w (mem_filter.mp hw).1) huv
  have step (j : ℕ) : ((P (j+1)).card : ℝ) ≤ (P j).card + 3*(K*(2:ℝ)^k)*r^(l+j) := by
    let u := 2^(l+j)
    let T := W.filter (fun w => 20*u ≤ v w ∧ v w < 40*u)
    have hu : 0 < u := by dsimp [u]; positivity
    have huX : X₀ ≤ u := by
      apply (Nat.lt_two_pow_self (n:=l+j)).le.trans' (show X₀ ≤ l+j by dsimp [l]; omega)
    have hs := shell_bound W v u (b^k) a (K*(2:ℝ)^k) hu ha (by positivity) hv
      (fun X hx hXN => hc k D hD X (huX.trans hx) hXN)
    have hpow : (u:ℝ)^(-a) = r^(l+j) := by
      dsimp [u,r]
      push_cast
      rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
    rw [hpow] at hs
    have cov : P (j+1) ⊆ P j ∪ T := by
      intro w hw
      obtain ⟨hw,hh⟩ := mem_filter.mp hw
      change v w < 20*2^(l+(j+1)) at hh
      rw [← Nat.add_assoc, pow_succ] at hh
      change v w < 20*(u*2) at hh
      by_cases h : v w < 20*u
      · exact mem_union_left _ (mem_filter.mpr ⟨hw,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,by omega,by omega⟩)
    have hn := (card_le_card cov).trans (card_union_le _ _)
    exact (show ((P (j+1)).card : ℝ) ≤ (P j).card + (T.card:ℝ) by exact_mod_cast hn).trans
      (add_le_add le_rfl hs)
  have allj (j : ℕ) : ((P j).card : ℝ) ≤ 20*(2:ℝ)^l + A*((2:ℝ)^k*r^l)*(1-r^j) := by
    induction j with
    | zero =>
      simp only [pow_zero, sub_self, mul_zero, add_zero]
      exact_mod_cast hsmall
    | succ j ih =>
      apply (step j).trans
      apply (add_le_add ih le_rfl).trans_eq
      rw [pow_succ r j, pow_add r l j]
      have H := congrArg (fun z : ℝ => z * ((2:ℝ)^k * r^l * r^j)) hAr
      linear_combination -H
  have heq : P (b^k) = W := filter_true_of_mem (by
    intro w hw
    have h1 := Nat.lt_two_pow_self (n:=l+b^k)
    have h2 := hv w hw
    omega)
  have H := allj (b^k)
  rw [heq] at H
  have H' : (W.card:ℝ) ≤ 20*(2:ℝ)^l + A*((2:ℝ)^k*r^l) := H.trans (by
    have hle : 1-r^(b^k) ≤ 1 := sub_le_self _ (pow_nonneg hr.le _)
    simpa using add_le_add (le_refl (20*(2:ℝ)^l)) (mul_le_mul_of_nonneg_left hle
      (show 0 ≤ A*((2:ℝ)^k*r^l) by positivity)))
  have hf : 2*((k/2:ℕ):ℝ) ≤ k := by exact_mod_cast (show 2*(k/2) ≤ k by omega)
  have hg : (k:ℝ) ≤ 2*(l:ℝ) := by exact_mod_cast (show k ≤ 2*l by dsimp [l]; omega)
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hl : 0 ≤ (l:ℝ) := Nat.cast_nonneg _
  have hdK : (k:ℝ)*δ ≤ (k:ℝ)/2 := by nlinarith only [mul_nonneg hk (sub_nonneg.mpr hd1)]
  have hdL : (k:ℝ)*δ ≤ (l:ℝ)*a := by
    nlinarith only [mul_nonneg hk (sub_nonneg.mpr hda), mul_nonneg ha.le (sub_nonneg.mpr hg)]
  have pos : (0:ℝ) < 2 := by norm_num
  have eqR : (2:ℝ)^k / ((2:ℝ)^k)^δ = (2:ℝ)^((k:ℝ)-(k:ℝ)*δ) := by
    rw [← Real.rpow_natCast_mul pos.le, Real.rpow_sub pos, Real.rpow_natCast]
  have small : (2:ℝ)^(k/2) ≤ (2:ℝ)^k / ((2:ℝ)^k)^δ := by
    rw [eqR, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hdK,hf])
  have large : (2:ℝ)^k*r^l ≤ (2:ℝ)^k / ((2:ℝ)^k)^δ := by
    dsimp [r]
    rw [eqR, ← Real.rpow_mul_natCast pos.le, ← Real.rpow_natCast (2:ℝ) k, ← Real.rpow_add pos]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hdL])
  calc
    _ ≤ 20*(2:ℝ)^l + A*((2:ℝ)^k*r^l) := H'
    _ = (20*(2:ℝ)^(X₀+1)) * (2:ℝ)^(k/2) + A*((2:ℝ)^k*r^l) := by dsimp [l]; rw [pow_add]; ring
    _ ≤ (20*(2:ℝ)^(X₀+1)) * ((2:ℝ)^k / ((2:ℝ)^k)^δ) + A*((2:ℝ)^k / ((2:ℝ)^k)^δ) := by
      exact add_le_add (mul_le_mul_of_nonneg_left small (by positivity)) (mul_le_mul_of_nonneg_left large hA.le)
    _ = _ := by ring

theorem original_of_central
    (H : ∀ b : ℕ, 2 ≤ b → ∃ (a K : ℝ) (X₀ : ℕ), 0 < a ∧ 0 < K ∧ centralSaving b a K X₀) :
    officialStatement := by
  intro b hb
  obtain ⟨a,K,X₀,ha,hK,hc⟩ := H b hb
  obtain ⟨δ,C,hδ,hδ1,hC,h⟩ := count_from_central b hb a K X₀ ha hK hc
  refine ⟨δ,C,hδ,hδ1,hC,?_⟩
  intro k D hd
  exact (DigitBox.uniform_bound_iff b k D exceptional _).2 (h k D hd)

end DigitBoxCentralCover

end

section

namespace DigitBoxLargeClass

open DigitBoxValues
open scoped Classical

/-- The common modulus used in the signed-pair floor. -/
noncomputable def classModulus {ι : Type*} (S : Finset ι) (r : ι → ℕ) (H m : ℕ) : ℕ :=
  (S.filter (fun i => r i ∣ H * m)).lcm r

/-- An exceptional word is determined by its upper digits and the subset of
levels dividing H times its represented value. -/
theorem card_large_class {ι : Type*} (S : Finset ι) (r : ι → ℕ)
    {H b l h : ℕ} (hH : 0 < H) (hb : 0 < b)
    (D : Fin (l+h) → Finset ℕ) (valid : ∀ i, D i ⊆ Finset.range b)
    (two : ∀ i, (D i).card = 2) (T : ℝ) (hT : ((H*b^l : ℕ):ℝ) ≤ T) :
    ((Fintype.piFinset D).filter (fun w =>
      T < (classModulus S r H (value b w) : ℝ))).card ≤ 2^S.card * 2^h := by
  classical
  let low (w : Fin (l+h) → ℕ) := fun i : Fin l => w (Fin.castAdd h i)
  let high (w : Fin (l+h) → ℕ) := fun j : Fin h => w (Fin.natAdd l j)
  let key (w : Fin (l+h) → ℕ) := S.filter (fun i => r i ∣ H * value b w)
  let upper := Fintype.piFinset (fun j : Fin h => D (Fin.natAdd l j))
  let bad := (Fintype.piFinset D).filter (fun w => T < (classModulus S r H (value b w):ℝ))
  have digits {w : Fin (l+h) → ℕ} (hw : w ∈ bad) (i : Fin l) : low w i < b :=
    Finset.mem_range.mp (valid _ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw).1 _))
  have split (w : Fin (l+h) → ℕ) : value b w =
      value b (low w) + ∑ j : Fin h, high w j * b ^ (Fin.natAdd l j).val := by
    simp only [value, Fin.sum_univ_add, low, high, Fin.val_castAdd]
  have inj : bad.card ≤ (S.powerset ×ˢ upper).card := by
    apply Finset.card_le_card_of_injOn (fun w => (key w, high w))
    · intro w hw
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        Fintype.mem_piFinset.mpr (fun j => Fintype.mem_piFinset.mp
          (Finset.mem_filter.mp hw).1 (Fin.natAdd l j))⟩
    · intro u hu v hv hp
      have hk : key u = key v := congrArg Prod.fst hp
      have hh : high u = high v := congrArg Prod.snd hp
      let q := (key u).lcm r
      have hq (w : Fin (l+h) → ℕ) (hw : key w = key u) : q ∣ H * value b w := by
        dsimp only [q]
        rw [← hw]
        exact Finset.lcm_dvd (fun _ hi => (Finset.mem_filter.mp hi).2)
      have hmod := (Nat.modEq_zero_iff_dvd.mpr (hq u rfl)).trans
        (Nat.modEq_zero_iff_dvd.mpr (hq v hk.symm)).symm
      rw [split u, split v, Nat.mul_add, Nat.mul_add, hh] at hmod
      have hlow := Nat.ModEq.add_right_cancel' _ hmod
      have hbig : H*b^l < q := by
        exact_mod_cast hT.trans_lt (Finset.mem_filter.mp hu).2
      have bound (w : Fin (l+h) → ℕ) (hw : w ∈ bad) : H * value b (low w) < q :=
        (Nat.mul_lt_mul_of_pos_left (value_lt b _ (digits hw)) hH).trans hbig
      rw [Nat.ModEq, Nat.mod_eq_of_lt (bound u hu), Nat.mod_eq_of_lt (bound v hv)] at hlow
      have he := value_injective b hb (low u) (low v) (digits hu) (digits hv)
        (Nat.eq_of_mul_eq_mul_left hH hlow)
      funext i
      exact Fin.addCases (fun j => congrFun he j) (fun j => congrFun hh j) i
  simpa [upper, Fintype.card_piFinset, two] using inj

/-- The coefficient H is fixed. At all sufficiently large heights, one
eleventh of the base-b length can be determined from the upper digits and
the class. This gives a relative power saving uniform in the digit sets. -/
theorem card_large_class_power {ι : Type*} (S : Finset ι) (r : ι → ℕ)
    {H b k X M : ℕ} (hH : 0 < H) (hb : 1 < b) (hM : S.card ≤ M)
    (hXlarge : b^(11*H) ≤ X) (hXsmall : X ≤ b^k)
    (D : Fin k → Finset ℕ) (valid : ∀ i, D i ⊆ Finset.range b)
    (two : ∀ i, (D i).card = 2) :
    (((Fintype.piFinset D).filter (fun w => (X:ℝ)^(81/400:ℝ) <
      (classModulus S r H (value b w):ℝ))).card:ℝ) ≤
      (2:ℝ)^(M+1) * 2^k / (X:ℝ)^(1/(11*(b:ℝ))) := by
  have hX : 0 < X := (Nat.pow_pos (by omega : 0 < b)).trans_le hXlarge
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast hX
  let l := Nat.log b X / 11
  have hlog := Nat.le_log_of_pow_le hb hXlarge
  have hHl : H ≤ l := by dsimp [l]; omega
  have hlk : l ≤ k := by
    have h := Nat.log_mono_right (b:=b) hXsmall
    rw [Nat.log_pow hb] at h
    dsimp [l]
    omega
  have hl : H ≤ b^l := hHl.trans <| l.lt_two_pow_self.le.trans <|
    Nat.pow_le_pow_left hb _
  have hplace : (H*b^l)^5 ≤ X := calc
    _ ≤ (b^l * b^l)^5 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hl) _
    _ = b^(10*l) := by rw [← pow_add, ← pow_mul]; congr 1; omega
    _ ≤ b^(Nat.log b X) := Nat.pow_le_pow_right (by omega) (by dsimp [l]; omega)
    _ ≤ X := Nat.pow_log_le_self _ hX.ne'
  have hthreshold : ((H*b^l:ℕ):ℝ) ≤ (X:ℝ)^(81/400:ℝ) := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le h1
      (by norm_num : (5:ℝ)⁻¹ ≤ 81/400))
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity)
      (by norm_num : (0:ℝ)<5)).mpr
    norm_cast
  have hsize : X ≤ (2^(l+1))^(11*b) := calc
    X ≤ b^(Nat.log b X + 1) := (Nat.lt_pow_succ_log_self hb X).le
    _ ≤ b^(11*(l+1)) := Nat.pow_le_pow_right (by omega) (by dsimp [l]; omega)
    _ ≤ (2^b)^(11*(l+1)) := Nat.pow_le_pow_left b.lt_two_pow_self.le _
    _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hs : (X:ℝ)^(1/(11*(b:ℝ))) ≤ (2:ℝ)^(l+1) := by
    rw [one_div]
    apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity)).mpr
    have he : 11*(b:ℝ) = ((11*b:ℕ):ℝ) := by norm_num
    rw [he, Real.rpow_natCast]
    exact_mod_cast hsize
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le hlk
  have hcount := card_large_class S r hH (by omega : 0 < b) D valid two _ hthreshold
  have hcount' : (((Fintype.piFinset D).filter (fun w => (X:ℝ)^(81/400:ℝ) <
      (classModulus S r H (value b w):ℝ))).card:ℝ) ≤ (2:ℝ)^M * 2^h := by
    exact_mod_cast hcount.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hM))
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hX) _)).mpr
  calc
    _ ≤ ((2:ℝ)^M*2^h)*2^(l+1) := mul_le_mul hcount' hs (by positivity) (by positivity)
    _ = _ := by simp only [pow_add, pow_one]; ring

open Filter

/-- The uniform eventual form used for the height-dependent capped spectrum. -/
theorem eventually_large_class {ι : Type*} (spectrum : ℕ → Finset ι) (r : ι → ℕ)
    {b H : ℕ} (hb : 1 < b) (hH : 0 < H)
    (bounded : ∃ M : ℕ, ∀ᶠ X : ℕ in atTop, (spectrum X).card ≤ M) :
    ∃ M : ℕ, ∀ᶠ X : ℕ in atTop, ∀ (k : ℕ), X ≤ b^k →
      ∀ D : Fin k → Finset ℕ, (∀ i, D i ⊆ Finset.range b) →
      (∀ i, (D i).card = 2) →
      (((Fintype.piFinset D).filter (fun w => (X:ℝ)^(81/400:ℝ) <
        (classModulus (spectrum X) r H (value b w):ℝ))).card:ℝ) ≤
        (2:ℝ)^(M+1)*2^k / (X:ℝ)^(1/(11*(b:ℝ))) := by
  obtain ⟨M,hM⟩ := bounded
  refine ⟨M, ?_⟩
  filter_upwards [hM, eventually_ge_atTop (b^(11*H))] with X hMX hX
  intro k hk D valid two
  exact card_large_class_power (spectrum X) r hH hb hMX hX hk D valid two

end DigitBoxLargeClass

end

section

namespace DigitBoxLargeClass

open Filter DigitBoxValues GoldbachSignedPairs
open scoped Classical

/-- The exceptional set for the signed major-arc coefficient intersected
with an arbitrary two-choice digit box has relative power-saving size. -/
theorem spectral_discard [GoldbachMajorCutoff] {b H : ℕ} (hb : 1 < b)
    (hH : 0 < H) (L : ℝ) :
    ∃ M : ℕ, ∀ᶠ X : ℕ in atTop, ∀ (k : ℕ), X ≤ b^k →
      ∀ D : Fin k → Finset ℕ, (∀ i, D i ⊆ Finset.range b) →
      (∀ i, (D i).card = 2) →
      (((Fintype.piFinset D).filter (fun w => (X:ℝ)^(81/400:ℝ) <
        (GoldbachSignedPairs.classModulus (cappedGlobalModes X L) globalLevel H
          (value b w):ℝ))).card:ℝ) ≤
        (2:ℝ)^(M+1)*2^k / (X:ℝ)^(1/(11*(b:ℝ))) := by
  exact eventually_large_class (fun X => cappedGlobalModes X L) globalLevel hb hH
    (eventually_capped_mode_card_bounded L)

end DigitBoxLargeClass

end

section

/-!
The signed-floor calculation is adapted from
`GoldbachSignedPairs.signed_floor_from_fixed_modulus_bound` in the imported
Goldbach project (Apache-2.0). The modulus bound is kept explicit so that the
arithmetic exceptional set can be counted inside each two-digit box.
-/

namespace DigitBoxGenuineMajor

open Finset Filter Complex GoldbachSignedPairs GoldbachWeightedMajorResidual
open scoped Classical Topology

private theorem norm_sub_triangle (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖+‖b-c‖ := by
  rw [show a-c = (a-b)+(b-c) by ring]
  exact norm_add_le _ _

set_option maxHeartbeats 3500000 in
private theorem signed_floor (C : GoldbachMajorCutoff) :
    let _ : GoldbachMajorCutoff := C
    ∀ {θ η L : ℝ}, 0 ≤ θ → θ < 1 → FixedModulusClassBound θ →
    0 < η → 0 ≤ L → SeparatedSpectralCutoff η L →
    (∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → Even m →
      ‖shortSmoothCoefficient X m-cappedSmoothCoefficient X m L‖ ≤
        ((1-θ)/40)*(X:ℝ)*globalOrdinarySingularSeries m) →
    ∃ (H : ℕ) (c : ℝ), 0 < H ∧ 0 < c ∧
      ∀ᶠ X : ℕ in atTop, ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
        (classModulus (cappedGlobalModes X L) globalLevel H m : ℝ) ≤ (X : ℝ)^(81/400:ℝ) →
          c*(X:ℝ) ≤ (shortSignedCoefficient X m).re := by
  let _ : GoldbachMajorCutoff := C
  intro _ θ η L hθ hθ₁ hSharp hη hL hSep hCapped
  let ε := (1-θ)/40
  have hε : 0 < ε := div_pos (sub_pos.mpr hθ₁) (by norm_num)
  obtain ⟨K,H,hK,hH,hSupport⟩ := eventually_norm_capped_sub_supported_le hε L
  obtain ⟨A,hA,hFull⟩ := eventually_norm_supportedSmooth_sub_full_le hη hSep (H:=H) hK
  obtain ⟨T,hT,hCompact⟩ := eventually_norm_supportedFull_sub_compact_le hε L K H
  obtain ⟨s,hs,hSing⟩ := globalOrdinarySingularSeries_pos_uniform
  have hSharp' := eventually_compact_class_mass_bound (K:=K) hθ hSharp hH hL
    (zero_le_one.trans hT)
  refine ⟨H,((1-θ)/8)*s,hH,mul_pos (by linarith only [hθ₁]) hs,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_norm_shortSigned_sub_smooth_le hε,
    hCapped,hSupport,hFull,hCompact,hSharp',
    eventually_const_mul_neg_power_le (div_pos hη (by norm_num : (0:ℝ)<16)) hε A,
    eventually_compactFullCoefficient_re_lower hK hH hL (zero_le_one.trans hT) hθ₁.le]
    with X hX hsmooth hcap hsupp hfull hcompact hsharp hSmall hP m hm he hMod
  obtain ⟨hm₁,hm₂⟩ := GoldbachCenterWindows.mem_centralWindow.mp hm
  have hm0 : 0 < m := by omega
  have hmX : m ≤ 4*X := by omega
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0<X from hX)
  have hLeft : (5/2:ℝ)*(X:ℝ) ≤ (m:ℝ) := by
    have h' : (5:ℝ)*(X:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hm₁
    linarith only [h']
  have hRight : (m:ℝ) ≤ (7/2:ℝ)*(X:ℝ) := by
    have h' : (2:ℝ)*(m:ℝ) ≤ 7*(X:ℝ) := by exact_mod_cast hm₂
    linarith only [h']
  let S := globalOrdinarySingularSeries m
  have hS : 0 ≤ S := (hs.trans (hSing m hm0 he)).le
  have a₁ := hsmooth m hm0 he
  have a₂ := hcap m hm0 he
  have a₃ := hsupp m hm0 he
  have a₄ : ‖supportedSmoothCoefficient X m L K H-supportedFullCoefficient X m L K H‖ ≤
      ε*(X:ℝ)*S := (hfull m hm0 hmX he hLeft hRight).trans (by
    change A*(X:ℝ)*S*(X:ℝ)^(-(η/16)) ≤ ε*(X:ℝ)*S
    calc
      _ = (A*(X:ℝ)^(-(η/16)))*((X:ℝ)*S) := by ring
      _ ≤ ε*((X:ℝ)*S) := mul_le_mul_of_nonneg_right hSmall (mul_nonneg hx.le hS)
      _ = _ := by ring)
  have a₅ := hcompact m hm0 hLeft hRight
  have hErr : ‖shortSignedCoefficient X m-compactFullCoefficient X m L T K H‖ ≤
      5*ε*(X:ℝ)*S := by
    calc
      _ ≤ ‖shortSignedCoefficient X m-shortSmoothCoefficient X m‖+
        ‖shortSmoothCoefficient X m-cappedSmoothCoefficient X m L‖+
        ‖cappedSmoothCoefficient X m L-supportedSmoothCoefficient X m L K H‖+
        ‖supportedSmoothCoefficient X m L K H-supportedFullCoefficient X m L K H‖+
        ‖supportedFullCoefficient X m L K H-compactFullCoefficient X m L T K H‖ := by
          have h₁ := norm_sub_triangle (shortSignedCoefficient X m) (supportedFullCoefficient X m L K H)
            (compactFullCoefficient X m L T K H)
          have h₂ := norm_sub_triangle (shortSignedCoefficient X m) (supportedSmoothCoefficient X m L K H)
            (supportedFullCoefficient X m L K H)
          have h₃ := norm_sub_triangle (shortSignedCoefficient X m) (cappedSmoothCoefficient X m L)
            (supportedSmoothCoefficient X m L K H)
          have h₄ := norm_sub_triangle (shortSignedCoefficient X m) (shortSmoothCoefficient X m)
            (cappedSmoothCoefficient X m L)
          linarith only [h₁,h₂,h₃,h₄]
      _ ≤ _ := by linarith only [a₁,a₂,a₃,a₄,a₅,
        show (1-θ)/40*(X:ℝ)*S = ε*(X:ℝ)*S by rfl]
  have hRe : (compactFullCoefficient X m L T K H).re-5*ε*(X:ℝ)*S ≤ (shortSignedCoefficient X m).re := by
    have hh := (neg_le_neg (Complex.abs_re_le_norm
      (shortSignedCoefficient X m-compactFullCoefficient X m L T K H))).trans
      (neg_abs_le (shortSignedCoefficient X m-compactFullCoefficient X m L T K H).re)
    rw [Complex.sub_re] at hh
    linarith only [hErr,hh]
  have hFloor := hP m hm0 he hLeft hRight (hsharp m hm0 hMod)
  calc
    _ ≤ ((1-θ)/8)*(X:ℝ)*S := by
      have hs' := (hSing m hm0 he).le
      have hfac : 0 ≤ ((1-θ)/8)*(X:ℝ) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hθ₁.le) (by norm_num)) hx.le
      calc
        _ = ((1-θ)/8)*(X:ℝ)*s := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs' hfac
    _ ≤ _ := by
      have hr : ((1-θ)/8)*(X:ℝ)*S = (1-θ)*((X:ℝ)/4)*S-5*ε*(X:ℝ)*S := by
        dsimp only [ε]; ring
      linarith only [hFloor,hRe,hr]


private theorem portable_nominal_cutoff_bounds (X : ℕ) (hX : 2^200≤4*X) :
    let x := (((4*X:ℕ):ℝ))
    let y := x^(41/200:ℝ)
    x^(203/1000:ℝ)≤2*(⌊y⌋₊:ℝ) ∧ x^(1/5:ℝ)≤(⌊y⌋₊:ℝ) ∧ (⌊y⌋₊:ℝ)≤y := by
  intro x y
  have hXr : (2:ℝ)^200≤x := by
    change (2:ℝ)^200≤((4*X:ℕ):ℝ)
    exact_mod_cast hX
  have hx1 : 1≤x := (show (1:ℝ)≤(2:ℝ)^200 by norm_num).trans hXr
  have hx0 : 0<x := zero_lt_one.trans_le hx1
  have ha := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤(2:ℝ)^200) hXr
    (by norm_num : (0:ℝ)≤1/200)
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)] at ha
  norm_num at ha
  have hm : 2*x^(1/5:ℝ)≤y := calc
    _ ≤ x^(1/200:ℝ)*x^(1/5:ℝ) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = y := by rw [←Real.rpow_add hx0]; norm_num [y]
  have hy0 : 0≤y := Real.rpow_nonneg hx0.le _
  have h1 : 1≤x^(1/5:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hfloor : y < (⌊y⌋₊:ℝ)+1 := Nat.lt_floor_add_one y
  have hpow : x^(203/1000:ℝ)≤y := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  refine ⟨hpow.trans ?_,?_,Nat.floor_le hy0⟩
  · linarith only [hfloor,hm,h1]
  · linarith only [hfloor,hm,h1]

private noncomputable abbrev initialCutoff : GoldbachMajorCutoff where
  value X := ⌊((4*X:ℕ):ℝ)^(41/200:ℝ)⌋₊
  lower X hX := (portable_nominal_cutoff_bounds X hX).1
  principalLower X hX := (portable_nominal_cutoff_bounds X hX).2.1
  upper X hX := (portable_nominal_cutoff_bounds X hX).2.2

/-- A single choice of cutoff gives an actual smooth-prime major-arc lower bound,
outside the divisibility families formed from boundedly many near-zero modes. -/
theorem major_floor :
    ∃ (C : GoldbachMajorCutoff) (L : ℝ) (H M : ℕ) (c : ℝ),
      0 < H ∧ 0 < c ∧ ∀ᶠ X : ℕ in atTop,
        (@cappedGlobalModes C X L).card ≤ M ∧
        ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
          (classModulus (@cappedGlobalModes C X L) globalLevel H m : ℝ) ≤ (X:ℝ)^(81/400:ℝ) →
          c*(X:ℝ) ≤ (@GoldbachWeightedException.majorCoefficient C X m).re := by
  let _ : GoldbachMajorCutoff := initialCutoff
  obtain ⟨θ,hθ,hθ₁,hSharp⟩ := fixedModulusClassBound_via_public_square
  have hε : 0 < (1-θ)/40 := div_pos (sub_pos.mpr hθ₁) (by norm_num)
  obtain ⟨L,hL,hCap⟩ := exists_uniform_gap_cap hε
  obtain ⟨C,η,hη,hSep⟩ := exists_majorCutoff_separated L
  let _ : GoldbachMajorCutoff := C
  obtain ⟨H,c,hH,hc,hFloor⟩ :=
    signed_floor C hθ hθ₁ hSharp hη hL hSep (hCap.mono fun _ h => h C)
  obtain ⟨M,hM⟩ := eventually_capped_mode_card_bounded L
  have hErr := signed_coefficient_error_le_eventually shortNearArcCorrection
    continuous_shortNearArcCorrection short_near_model_remainder_log_saving hc
  refine ⟨C,L,H,M,c/2,hH,by positivity,?_⟩
  filter_upwards [hM,hFloor,hErr] with X hM hFloor hErr
  refine ⟨hM,?_⟩
  intro m hm he hg
  have hf := hFloor m hm he hg
  have hdiff := hErr m
  change ‖GoldbachWeightedException.majorCoefficient X m - shortSignedCoefficient X m‖ ≤
    c * (X:ℝ) / 2 at hdiff
  have hreal := (abs_le.mp (Complex.abs_re_le_norm
    (GoldbachWeightedException.majorCoefficient X m-shortSignedCoefficient X m))).1
  rw [Complex.sub_re] at hreal
  linarith only [hf,hdiff,hreal]

end DigitBoxGenuineMajor

end

section

namespace DigitBoxBlockMoment

/-- Only a bounded number of characters can be constant on the lowest digit pair. -/
theorem exceptional_card (q h : ℕ) (hq : 0 < q) (hh : 0 < h) :
    ((Finset.univ : Finset (Fin q)).filter (fun i => q ∣ i.val * h)).card ≤ h := by
  classical
  apply le_trans _ (Finset.card_range h).le
  apply Finset.card_le_card_of_injOn (fun i : Fin q => (i.val * h) / q)
  · intro i _
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    simpa [mul_comm h q] using Nat.mul_lt_mul_of_pos_right i.isLt hh
  · intro i hi j hj eq
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_right hh
    have hi' := Nat.div_mul_cancel (Finset.mem_filter.mp hi).2
    have hj' := Nat.div_mul_cancel (Finset.mem_filter.mp hj).2
    exact hi'.symm.trans ((congrArg (fun n : ℕ => n * q) eq).trans hj')

private theorem chord_lt_one {z : ℂ} (hu : ‖z‖ = 1) (hne : z ≠ 1) :
    ‖(1 + z) / 2‖ < 1 := by
  have h := parallelogram_law_with_norm ℂ (1 : ℂ) z
  have hs : 0 < ‖(1 : ℂ) - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  rw [norm_one, hu] at h
  rw [norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  nlinarith [norm_nonneg ((1 : ℂ) + z)]

/-- A single chord bound strictly below one applies to every nontrivial power
of a fixed primitive root, regardless of the digit difference. -/
theorem uniform_chord_gap {q : ℕ} {ζ : ℂ} (hq : 0 < q) (hζ : IsPrimitiveRoot ζ q) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ n : ℕ, ¬ q ∣ n → ‖(1 + ζ ^ n) / 2‖ ≤ r := by
  classical
  let E := (Finset.range q).filter (fun j => ¬ q ∣ j)
  have red (n : ℕ) : ζ ^ (n % q) = ζ ^ n := by rw [hζ.eq_orderOf, pow_mod_orderOf]
  have mem (n : ℕ) (hn : ¬ q ∣ n) : n % q ∈ E := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq),
      fun hd => hn ((hζ.pow_eq_one_iff_dvd n).mp ((red n).symm.trans
        ((hζ.pow_eq_one_iff_dvd _).mpr hd)))⟩
  by_cases h : E.Nonempty
  · obtain ⟨j, hj, hmax⟩ := E.exists_max_image (fun j => ‖(1 + ζ ^ j) / 2‖) h
    refine ⟨_, norm_nonneg _, chord_lt_one (by simp [norm_pow, hζ.norm'_eq_one hq.ne'])
      (fun he => (Finset.mem_filter.mp hj).2 ((hζ.pow_eq_one_iff_dvd _).mp he)), ?_⟩
    intro n hn
    simpa only [red] using hmax _ (mem n hn)
  · exact ⟨0, le_rfl, zero_lt_one, fun n hn => (h ⟨_, mem n hn⟩).elim⟩

/-- The discrete Fourier average splits into the exceptional frequencies and the
frequencies on which the normalized transform is uniformly less than one. -/
theorem average_even_power_le {q e : ℕ} (hq : 0 < q)
    (f : Fin q → ℂ) (E : Finset (Fin q)) (hE : E.card ≤ e)
    (bounded : ∀ t, ‖f t‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r)
    (gap : ∀ t ∉ E, ‖f t‖ ≤ r) (s : ℕ) :
    (∑ t, ‖f t‖ ^ (2 * s)) / q ≤ (e : ℝ) / q + r ^ (2 * s) := by
  classical
  have hsum : (∑ t, ‖f t‖ ^ (2 * s)) ≤
      ∑ t : Fin q, ((if t ∈ E then 1 else 0 : ℝ) + r ^ (2 * s)) := by
    apply Finset.sum_le_sum
    intro t ht
    by_cases h : t ∈ E
    · simp only [ite_eq_left h]
      calc
        _ ≤ 1 ^ (2 * s) := pow_le_pow_left₀ (norm_nonneg _) (bounded _) _
        _ ≤ _ := by simp [pow_nonneg hr]
    · simpa only [ite_eq_right h, zero_add] using pow_le_pow_left₀ (norm_nonneg _) (gap t h) (2 * s)
  have hcount : (E.card : ℝ) ≤ e := by exact_mod_cast hE
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hsum' : (∑ t, ‖f t‖ ^ (2 * s)) ≤ (E.card : ℝ) + q * r ^ (2 * s) := by
    simpa [Finset.sum_add_distrib] using hsum
  rw [div_le_iff₀ hq', add_mul, div_mul_cancel₀ _ hq'.ne']
  simpa only [mul_comm (r ^ (2 * s))] using hsum'.trans (add_le_add_left hcount _)

/-- A single positive even exponent works simultaneously for every function
with the same gap and the same bound on the exceptional set size. -/
theorem exists_uniform_even_power {q e : ℕ} (hq : 0 < q)
    {r ε : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hε : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ ∀ (f : Fin q → ℂ) (E : Finset (Fin q)), E.card ≤ e →
      (∀ t, ‖f t‖ ≤ 1) → (∀ t ∉ E, ‖f t‖ ≤ r) →
      (∑ t, ‖f t‖ ^ (2 * s)) / q < (e : ℝ) / q + ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hr'
  refine ⟨n + 1, Nat.succ_pos _, ?_⟩
  intro f E hE bounded gap
  apply (average_even_power_le hq f E hE bounded hr gap (n + 1)).trans_lt
  apply add_lt_add_right
  exact (pow_le_pow_of_le_one hr hr'.le (by omega : n ≤ 2 * (n + 1))).trans_lt hn

/-- After translating away the smaller digit at each position, the normalized
binary block has one chord factor for every position. The exponent here is
uniform even in the number and sizes of the higher digit differences. -/
theorem binary_block_moment {q e : ℕ} (hq : 0 < q) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ ∀ (d : ℕ), 0 < d → d ≤ e → ∀ (m : ℕ) (a : Fin m → ℕ),
      (∑ r : Fin q, ‖((1 + ζ ^ (r.val * d)) / 2) *
        ∏ j, ((1 + ζ ^ (r.val * a j)) / 2)‖ ^ (2 * s)) / q < (e : ℝ) / q + ε := by
  classical
  obtain ⟨ρ, hρ, hρ1, hgap⟩ := uniform_chord_gap hq hζ
  obtain ⟨s, hs, havg⟩ := exists_uniform_even_power (e := e) hq hρ hρ1 hε
  refine ⟨s, hs, ?_⟩
  intro d hd hde m a
  let c (n : ℕ) := ((1 + ζ ^ n) / 2 : ℂ)
  have hc (n : ℕ) : ‖c n‖ ≤ 1 := by
    have ht := norm_add_le (1 : ℂ) (ζ ^ n)
    rw [norm_one, norm_pow, hζ.norm'_eq_one hq.ne', one_pow] at ht
    dsimp [c]
    rw [norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    linarith
  have hprod (r : Fin q) : ‖∏ j, c (r.val * a j)‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hc _)
  let E := Finset.univ.filter (fun r : Fin q => q ∣ r.val * d)
  apply havg (fun r => c (r.val * d) * ∏ j, c (r.val * a j)) E ((exceptional_card q d hq hd).trans hde)
  · intro r
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hprod r)).trans (hc _)
  · intro r hr
    rw [norm_mul]
    apply (mul_le_of_le_one_right (norm_nonneg _) (hprod r)).trans
    exact hgap _ (fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

end DigitBoxBlockMoment

end

section

namespace DigitBoxBinaryTransform

/-- Evaluate the Fourier transform on a product of two-element digit sets.
Translation by the smaller digit at every position only changes the phase. -/
theorem binary_transform_norm {q : ℕ} (hq : 0 < q) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q)
    {n : ℕ} (lo g u : Fin n → ℕ) (hg : ∀ i, 0 < g i) (r : ℕ) :
    let D := fun i : Fin n => ({lo i, lo i + g i} : Finset ℕ)
    let W := Fintype.piFinset D
    let V := fun x : Fin n → ℕ => ∑ i, x i * u i
    ‖∑ x ∈ W, (ζ ^ (V x : ℤ)) ^ r‖ =
      ‖∏ i, ((1 + ζ ^ (r * (g i * u i))) / 2)‖ * (W.card : ℝ) := by
  classical
  intro D W V
  let c (v : ℕ) := ((1 + ζ ^ v) / 2 : ℂ)
  have hne (i : Fin n) : lo i ≠ lo i + g i := by have := hg i; omega
  have hcD (i : Fin n) : (D i).card = 2 := Finset.card_pair_eq_two_iff.mpr (hne i)
  have hW : W.card = 2^n := by simp [W, Fintype.card_piFinset, hcD]
  have hterm (x : Fin n → ℕ) : (ζ ^ (V x : ℤ)) ^ r = ∏ i, ζ ^ (r * (x i * u i)) := by
    rw [zpow_natCast, ← pow_mul, Nat.mul_comm]
    simp only [V, Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
  have coord (i : Fin n) :
      ∑ x ∈ D i, ζ ^ (r * (x * u i)) = (ζ ^ (r * (lo i * u i)) * 2) * c (r * (g i * u i)) := by
    have hnot : lo i ∉ ({lo i + g i} : Finset ℕ) := by simpa using hne i
    dsimp only [D, c]
    rw [Finset.sum_insert hnot, Finset.sum_singleton, Nat.add_mul, Nat.mul_add, pow_add]
    ring
  simp_rw [hterm]
  change ‖∑ x ∈ Fintype.piFinset D, ∏ i, ζ ^ (r * (x i * u i))‖ = _
  rw [← Finset.prod_univ_sum D (fun i x => ζ ^ (r * (x * u i)))]
  simp_rw [coord]
  rw [Finset.prod_mul_distrib, norm_mul]
  have ha : ‖∏ i, ζ ^ (r * (lo i * u i)) * 2‖ = (W.card : ℝ) := by
    rw [norm_prod, hW]
    simp [norm_pow, hζ.norm'_eq_one hq.ne']
  rw [ha, mul_comm]

/-- Supplies the unnormalized local moment estimate used by the block transfer.
The moment exponent works for all blocks with bounded lowest digit gap. -/
theorem raw_binary_transform_bound {q e : ℕ} (hq : 0 < q) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ ∀ (m : ℕ) (lo g u : Fin (m+1) → ℕ),
      (∀ i, 0 < g i) → 0 < g 0 * u 0 → g 0 * u 0 ≤ e →
      let W := Fintype.piFinset (fun i : Fin (m+1) => ({lo i, lo i + g i} : Finset ℕ))
      let V := fun x : Fin (m+1) → ℕ => ∑ i, x i * u i
      (∑ r ∈ Finset.range q, ‖∑ x ∈ W, (ζ ^ (V x : ℤ)) ^ r‖ ^ (2*s)) / q ≤
        ((e : ℝ)/q + ε) * (W.card : ℝ) ^ (2*s) := by
  classical
  obtain ⟨s, hs, H⟩ := DigitBoxBlockMoment.binary_block_moment (e := e) hq hζ hε
  refine ⟨s, hs, ?_⟩
  intro m lo g u hg hd he W V
  let c (v : ℕ) := ((1 + ζ ^ v) / 2 : ℂ)
  let f (r : ℕ) := ‖∏ i, c (r * (g i * u i))‖ ^ (2*s)
  have hsum : (∑ r ∈ Finset.range q, f r) / q ≤ (e : ℝ)/q + ε := by
    rw [← Fin.sum_univ_eq_sum_range]
    dsimp only [f, c]
    simp_rw [Fin.prod_univ_succ]
    exact (H _ hd he m (fun i => g i.succ * u i.succ)).le
  have hterm (r : ℕ) : ‖∑ x ∈ W, (ζ ^ (V x : ℤ)) ^ r‖ ^ (2*s) =
      f r * (W.card : ℝ) ^ (2*s) := by
    rw [binary_transform_norm hq hζ lo g u hg r, mul_pow]
  simp_rw [hterm]
  rw [← Finset.sum_mul, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hsum (by positivity)

/-- Specialization to the original per-position digit sets and base-b weights. -/
theorem digit_set_local_bound {q b : ℕ} (hq : 0 < q) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ ∀ (m : ℕ) (D : Fin (m+1) → Finset ℕ),
      (∀ i, D i ⊆ Finset.range b ∧ (D i).card = 2) →
      let W := Fintype.piFinset D
      let V := fun x : Fin (m+1) → ℕ => ∑ i, x i * b ^ i.val
      (∑ r ∈ Finset.range q, ‖∑ x ∈ W, (ζ ^ (V x : ℤ)) ^ r‖ ^ (2*s)) / q ≤
        (((b-1 : ℕ) : ℝ)/q + ε) * (W.card : ℝ) ^ (2*s) := by
  classical
  obtain ⟨s, hs, H⟩ := raw_binary_transform_bound (e := b-1) hq hζ hε
  refine ⟨s, hs, ?_⟩
  intro m D hD
  have atPlace (i : Fin (m+1)) :
      ∃ l g : ℕ, 0 < g ∧ g ≤ b-1 ∧ D i = {l, l+g} := by
    obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp (hD i).2
    have hxlt : x < b := Finset.mem_range.mp ((hD i).1 (by simp [he]))
    have hylt : y < b := Finset.mem_range.mp ((hD i).1 (by simp [he]))
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y-x, by omega, by omega, by simpa [Nat.add_sub_of_le h.le] using he⟩
    · exact ⟨y, x-y, by omega, by omega, by
        simpa [Nat.add_sub_of_le h.le, Finset.pair_comm y x] using he⟩
  choose lo g hg hg' hset using atPlace
  have hd : D = fun i => ({lo i, lo i + g i} : Finset ℕ) := funext hset
  rw [hd]
  exact H m lo g (fun i => b ^ i.val) hg (by simpa using hg 0) (by simpa using hg' 0)

end DigitBoxBinaryTransform

end

section

namespace DigitBoxCarry

/-- A choice can represent a tuple of positive and negative summands in an entire
digit block. Its contribution is signed; distinct choices may have the same value. -/
def blockSum {α : Type*} {k : ℕ} (q : ℤ) (f : Fin k → α → ℤ) (w : Fin k → α) : ℤ :=
  ∑ i, f i (w i) * q ^ i.val

private theorem blockSum_succ {α : Type*} {k : ℕ} (q : ℤ)
    (f : Fin (k+1) → α → ℤ) (w : Fin (k+1) → α) :
    blockSum q f w = f 0 (w 0) +
      blockSum q (fun i : Fin k => f i.succ) (fun i => w i.succ) * q := by
  unfold blockSum
  rw [Fin.sum_univ_succ, Finset.sum_mul]
  simp [pow_succ, mul_assoc]

/-- A uniform bound on every residue fiber of every block multiplies across
successive blocks. The target is arbitrary, so a fixed shorter top block can
be absorbed into the target before applying this estimate. -/
theorem card_blockSum_fiber_le {α : Type*} [DecidableEq α] (q : ℤ) (hq : q ≠ 0)
    {k : ℕ} (D : Fin k → Finset α) (f : Fin k → α → ℤ) (M : Fin k → ℕ)
    (hM : ∀ i r, ((D i).filter (fun a => f i a % q = r % q)).card ≤ M i) (target : ℤ) :
    ((Fintype.piFinset D).filter (fun w => blockSum q f w = target)).card ≤ ∏ i, M i := by
  classical
  induction k generalizing target with
  | zero =>
      simpa using (Finset.card_filter_le (Fintype.piFinset D) (fun w => blockSum q f w = target))
  | succ k ih =>
      let heads := (D 0).filter (fun a => f 0 a % q = target % q)
      let tails (a : α) := (Fintype.piFinset (fun j : Fin k => D j.succ)).filter
        (fun v => blockSum q (fun j => f j.succ) v = (target - f 0 a) / q)
      have hsplit : ((Fintype.piFinset D).filter (fun w => blockSum q f w = target)).card ≤
          (heads.sigma tails).card := by
        apply Finset.card_le_card_of_injOn (fun w => ⟨w 0, fun j : Fin k => w j.succ⟩)
        · intro w hw
          obtain ⟨hwD, hsum⟩ := Finset.mem_filter.mp hw
          rw [blockSum_succ] at hsum
          have hwD' := Fintype.mem_piFinset.mp hwD
          apply Finset.mem_sigma.mpr
          constructor
          · apply Finset.mem_filter.mpr
            exact ⟨hwD' 0, by rw [← hsum, Int.add_mul_emod_self_right]⟩
          · apply Finset.mem_filter.mpr
            refine ⟨Fintype.mem_piFinset.mpr (fun j => hwD' j.succ), ?_⟩
            simp [← hsum, hq]
        · intro w hw v hv heq
          have hh : w 0 = v 0 := congrArg Sigma.fst heq
          have ht : (fun j : Fin k => w j.succ) = (fun j : Fin k => v j.succ) :=
            congrArg (fun p : Sigma (fun _ : α => Fin k → α) => p.2) heq
          funext i
          exact Fin.cases hh (fun j => congrFun ht j) i
      have htail (a : α) : (tails a).card ≤ ∏ j : Fin k, M j.succ :=
        ih (fun j => D j.succ) (fun j => f j.succ) (fun j => M j.succ)
          (fun j => hM j.succ) _
      calc
        _ ≤ _ := hsplit
        _ = ∑ a ∈ heads, (tails a).card := Finset.card_sigma _ _
        _ ≤ ∑ _a ∈ heads, ∏ j : Fin k, M j.succ := Finset.sum_le_sum (fun a _ => htail a)
        _ = heads.card * ∏ j : Fin k, M j.succ := by simp
        _ ≤ M 0 * ∏ j : Fin k, M j.succ := Nat.mul_le_mul_right _ (hM 0 target)
        _ = _ := (Fin.prod_univ_succ M).symm

/-- If each block puts at most a fraction r of its choices into any single
residue class, each complete target represents at most a fraction r^k. -/
theorem block_fiber_fraction {α : Type*} [DecidableEq α] (q : ℤ) (hq : q ≠ 0)
    {k : ℕ} (D : Fin k → Finset α) (f : Fin k → α → ℤ) (r : ℝ) (hr : 0 ≤ r)
    (hD : ∀ i z, (((D i).filter (fun a => f i a % q = z % q)).card : ℝ)
      ≤ r * (D i).card) (target : ℤ) :
    (((Fintype.piFinset D).filter (fun w => blockSum q f w = target)).card : ℝ)
      ≤ r ^ k * (Fintype.piFinset D).card := by
  classical
  let M (i : Fin k) := ⌊r * ((D i).card : ℝ)⌋₊
  have hM (i : Fin k) : (M i : ℝ) ≤ r * (D i).card :=
    Nat.floor_le (mul_nonneg hr (Nat.cast_nonneg _))
  have hc := card_blockSum_fiber_le q hq D f M (fun i z => Nat.le_floor (hD i z)) target
  calc
    _ ≤ ((∏ i, M i : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ∏ i, (M i : ℝ) := Nat.cast_prod _ _
    _ ≤ ∏ i, (r * ((D i).card : ℝ)) :=
      Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hM i)
    _ = _ := by simp [Finset.prod_mul_distrib, Fintype.card_piFinset]

end DigitBoxCarry

end

section

namespace DigitBox

/-- Fourier orthogonality for a polynomial with repeated frequencies and
complex coefficients of modulus at most one. -/
theorem weighted_square_le_collisions {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (v : ι → ℕ) (w : ι → ℂ) (hw : ∀ a ∈ A, ‖w a‖ ≤ 1) :
    (∫ x in (0 : ℝ)..1, ‖∑ a ∈ A, w a * phase (v a) x‖ ^ 2) ≤
      (((A ×ˢ A).filter (fun p => v p.1 = v p.2)).card : ℝ) := by
  classical
  let F (x : ℝ) := ∑ a ∈ A, w a * phase (v a) x
  let K (p : ι × ι) (x : ℝ) := (w p.1 * star (w p.2)) *
      (phase (v p.1) x * star (phase (v p.2) x))
  have expand (x : ℝ) : ((‖F x‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ A ×ˢ A, K p x := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    unfold F
    simp only [← Complex.star_def, star_sum, star_mul, Finset.sum_mul_sum, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    dsimp only [K]
    ring
  have hi (p : ι × ι) : IntervalIntegrable (K p) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold K phase
    fun_prop
  let good := (A ×ˢ A).filter (fun p => v p.1 = v p.2)
  have he : ((∫ x in (0 : ℝ)..1, ‖F x‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ good, w p.1 * star (w p.2) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [expand]
    rw [intervalIntegral.integral_finsetSum (fun p _ => hi p)]
    unfold K good
    simp_rw [intervalIntegral.integral_const_mul, phase_orth]
    simp [Finset.sum_filter, mul_ite]
  have hn := norm_sum_le good (fun p => w p.1 * star (w p.2))
  rw [← he, Complex.norm_real, Real.norm_eq_abs] at hn
  apply (le_abs_self _).trans (hn.trans _)
  calc
    _ ≤ ∑ _p ∈ good, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      rw [norm_mul, norm_star]
      exact (mul_le_mul_of_nonneg_right (hw _ ha) (norm_nonneg _)).trans (by simpa using hw _ hb)
    _ = _ := by simp [good]

/-- An even continuous moment of a signed digital polynomial is bounded by
the number of pairs of s-tuples with the same total value. -/
theorem weighted_even_moment_le_collisions {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (v : ι → ℕ) (w : ι → ℂ) (hw : ∀ a ∈ A, ‖w a‖ ≤ 1) (s : ℕ) :
    let W := Fintype.piFinset (fun _ : Fin s => A)
    (∫ x in (0 : ℝ)..1, ‖∑ a ∈ A, w a * phase (v a) x‖ ^ (2 * s)) ≤
      (((W ×ˢ W).filter (fun p => (∑ i, v (p.1 i)) = ∑ i, v (p.2 i))).card : ℝ) := by
  classical
  intro W
  let V (u : Fin s → ι) := ∑ i, v (u i)
  let C (u : Fin s → ι) := ∏ i, w (u i)
  have hexp (x : ℝ) : (∑ a ∈ A, w a * phase (v a) x)^s =
      ∑ u ∈ W, C u * phase (V u) x := by
    rw [Finset.sum_pow']
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.prod_mul_distrib]
    congr 1
    unfold phase V
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  have hnorm (x : ℝ) : ‖∑ a ∈ A, w a * phase (v a) x‖ ^ (2 * s) =
       ‖∑ u ∈ W, C u * phase (V u) x‖ ^ 2 := by
    rw [mul_comm 2 s, pow_mul, ← norm_pow, hexp]
  simp_rw [hnorm]
  apply weighted_square_le_collisions W V C
  intro u hu
  unfold C
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i _ => hw _ (Fintype.mem_piFinset.mp hu i))

end DigitBox

end

section

namespace DigitBoxInversion

/-- The finite character kernel detects divisibility of an integer, including
negative differences of block sums. -/
theorem character_sum {q : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q) (z : ℤ) :
    ∑ r ∈ Finset.range q, (ζ ^ z) ^ r = if (q : ℤ) ∣ z then (q : ℂ) else 0 := by
  classical
  by_cases h : (q : ℤ) ∣ z
  · simp [h, (hζ.zpow_eq_one_iff_dvd z).mpr h]
  · rw [ite_eq_right h]
    have hne : ζ ^ z ≠ 1 := fun he => h ((hζ.zpow_eq_one_iff_dvd z).mp he)
    have hpow : (ζ ^ z) ^ q = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    have hm := geom_sum_mul (ζ ^ z) q
    rw [hpow, sub_self] at hm
    exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hne)

/-- The size of every residue fiber is bounded by the average of the magnitudes
of the Fourier coefficients of the integer-valued statistic on all choices. -/
theorem fiber_le_fourier_mean {α : Type*} (S : Finset α) (v : α → ℤ) (a : ℤ)
    {q : ℕ} (hq : 0 < q) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q) :
    (((S.filter (fun x => v x % q = a % q)).card : ℝ)) ≤
      (∑ r ∈ Finset.range q, ‖∑ x ∈ S, (ζ ^ v x) ^ r‖) / q := by
  classical
  let T := S.filter (fun x => v x % q = a % q)
  have det (x : α) : (q : ℤ) ∣ v x - a ↔ v x % q = a % q := by
    rw [← Int.modEq_iff_dvd]
    exact eq_comm
  have ident : ∑ r ∈ Finset.range q, ∑ x ∈ S, (ζ ^ (v x - a)) ^ r =
      (T.card : ℂ) * q := by
    rw [Finset.sum_comm]
    simp only [character_sum hζ, det]
    simp [T, ← Finset.sum_filter]
  have hphase (r : ℕ) :
      ‖∑ x ∈ S, (ζ ^ (v x - a)) ^ r‖ = ‖∑ x ∈ S, (ζ ^ v x) ^ r‖ := by
    simp_rw [zpow_sub₀ (hζ.ne_zero hq.ne'), div_pow]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, norm_mul, norm_inv, norm_pow, norm_zpow, hζ.norm'_eq_one hq.ne']
    simp
  have ht := norm_sum_le (Finset.range q) (fun r => ∑ x ∈ S, (ζ ^ (v x - a)) ^ r)
  rw [ident, norm_mul] at ht
  simp only [hphase, Complex.norm_natCast] at ht
  apply (le_div_iff₀ (show 0 < (q : ℝ) by exact_mod_cast hq)).mpr
  exact ht

/-- Each complete signed block consists of two independent lists of s choices.
Orthogonality bounds each residue fiber by the even moment of the original
one-choice transform. -/
theorem signed_fiber_le_even_moment {α : Type*} [DecidableEq α]
    (S : Finset α) (v : α → ℤ) (s : ℕ) (a : ℤ)
    {q : ℕ} (hq : 0 < q) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q) :
    let W := Fintype.piFinset (fun _ : Fin s => S)
    let V := fun w : Fin s → α => ∑ i, v (w i)
    ((((W ×ˢ W).filter (fun x => (V x.1 - V x.2) % q = a % q)).card : ℝ)) ≤
      (∑ r ∈ Finset.range q, ‖∑ x ∈ S, (ζ ^ v x) ^ r‖ ^ (2 * s)) / q := by
  classical
  intro W V
  apply (fiber_le_fourier_mean (W ×ˢ W) (fun x => V x.1 - V x.2) a hq hζ).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro r _
  let χ (z : ℤ) := (ζ ^ z) ^ r
  have hadd (u t : ℤ) : χ (u+t) = χ u * χ t := by
    simp [χ, zpow_add₀ (hζ.ne_zero hq.ne'), mul_pow]
  have hsum (w : Fin s → α) (J : Finset (Fin s)) :
      χ (∑ i ∈ J, v (w i)) = ∏ i ∈ J, χ (v (w i)) := by
    induction J using Finset.induction_on with
    | empty => simp [χ]
    | insert i J hi ih => simp [hi, hadd, ih]
  have hW : ∑ w ∈ W, χ (V w) = (∑ x ∈ S, χ (v x)) ^ s := by
    dsimp only [V, W]
    simp_rw [hsum]
    exact (Finset.sum_pow' S (fun x => χ (v x)) s).symm
  have hsub (u t : ℤ) : χ (u-t) = χ u * (starRingEnd ℂ) (χ t) := by
    have hn : ‖χ t‖ = 1 := by simp [χ, norm_pow, norm_zpow, hζ.norm'_eq_one hq.ne']
    rw [sub_eq_add_neg, hadd, ← Complex.inv_eq_conj hn]
    simp [χ, zpow_neg]
  change ‖∑ w ∈ W ×ˢ W, χ (V w.1 - V w.2)‖ ≤ ‖∑ x ∈ S, χ (v x)‖ ^ (2*s)
  simp_rw [hsub]
  rw [Finset.sum_product]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, hW]
  rw [norm_mul, Complex.norm_conj, norm_pow, two_mul, pow_add]

/-- Normalized form: the mean over frequencies of the normalized block moment
controls the fraction of all draws in every residue class. -/
theorem signed_fiber_fraction {α : Type*} [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (v : α → ℤ) (s : ℕ) (a : ℤ)
    {q : ℕ} (hq : 0 < q) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q) {δ : ℝ}
    (hδ : (∑ r ∈ Finset.range q, (‖∑ x ∈ S, (ζ ^ v x) ^ r‖ / S.card) ^ (2*s)) / q ≤ δ) :
    let W := Fintype.piFinset (fun _ : Fin s => S)
    let V := fun w : Fin s → α => ∑ i, v (w i)
    ((((W ×ˢ W).filter (fun x => (V x.1 - V x.2) % q = a % q)).card : ℝ)) ≤
      δ * ((W ×ˢ W).card : ℝ) := by
  classical
  intro W V
  apply (signed_fiber_le_even_moment S v s a hq hζ).trans
  have hcard : (((W ×ˢ W).card : ℕ) : ℝ) = (S.card : ℝ) ^ (2*s) := by
    simp [W, Finset.card_product, Fintype.card_piFinset, two_mul, pow_add]
  rw [hcard]
  have hp : 0 < (S.card : ℝ) ^ (2*s) :=
    pow_pos (Nat.cast_pos.mpr hS.card_pos) _
  apply (div_le_iff₀ hp).mp
  convert hδ using 1
  simp_rw [div_pow, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  ring

end DigitBoxInversion

end

section

namespace DigitBox

/-- A local bound on the average cyclic even moment of each block gives a
continuous moment bound for arbitrary bounded weights on full words. -/
theorem continuous_moment_of_block_transforms {α : Type*} [DecidableEq α]
    (q : ℕ) (hq : 0 < q) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ q) (k s : ℕ)
    (D : Fin k → Finset α) (u : Fin k → α → ℕ) (r : ℝ) (hr : 0 ≤ r)
    (localBound : ∀ i, (∑ t ∈ Finset.range q,
      ‖∑ d ∈ D i, (ζ ^ (u i d : ℤ)) ^ t‖ ^ (2*s)) / q ≤
          r * ((D i).card : ℝ) ^ (2*s))
    (w : (Fin k → α) → ℂ) (hw : ∀ a ∈ Fintype.piFinset D, ‖w a‖ ≤ 1) :
    let W := Fintype.piFinset D
    let value := fun x : Fin k → α => ∑ i, u i (x i) * q ^ i.val
    (∫ t in (0 : ℝ)..1, ‖∑ x ∈ W, w x * phase (value x) t‖ ^ (2*s)) ≤
      r ^ k * (W.card : ℝ) ^ (2*s) := by
  classical
  intro W value
  let T := Fintype.piFinset (fun _ : Fin s => W)
  let P (i : Fin k) := Fintype.piFinset (fun _ : Fin s => D i)
  let B (i : Fin k) := P i ×ˢ P i
  let V (i : Fin k) (a : Fin s → α) : ℤ := ∑ j, (u i (a j) : ℤ)
  let f (i : Fin k) (p : (Fin s → α) × (Fin s → α)) := V i p.1 - V i p.2
  let transpose (p : (Fin s → Fin k → α) × (Fin s → Fin k → α)) (i : Fin k) :=
    (fun j : Fin s => p.1 j i, fun j : Fin s => p.2 j i)
  have cardB (i : Fin k) : (B i).card = (D i).card ^ (2*s) := by
    simp [B, P, two_mul, pow_add]
  have hlocal (i : Fin k) (a : ℤ) :
      (((B i).filter (fun x => f i x % q = a % q)).card : ℝ) ≤ r * (B i).card := by
    have h := DigitBoxInversion.signed_fiber_le_even_moment (D i) (fun d => (u i d : ℤ))
      s a hq hζ
    rw [cardB, Nat.cast_pow]
    exact h.trans (localBound i)
  have castTotal (x : Fin s → Fin k → α) :
      (∑ i, V i (fun j => x j i) * (q : ℤ) ^ i.val) = ((∑ j, value (x j) : ℕ) : ℤ) := by
    simp only [V, value, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_mul]
    rw [Finset.sum_comm]
  have injCount :
      ((T ×ˢ T).filter (fun p => (∑ j, value (p.1 j)) = ∑ j, value (p.2 j))).card ≤
        ((Fintype.piFinset B).filter (fun x => DigitBoxCarry.blockSum q f x = 0)).card := by
    apply Finset.card_le_card_of_injOn transpose
    · intro p hp
      obtain ⟨hpT, heq⟩ := Finset.mem_filter.mp hp
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hpT
      apply Finset.mem_filter.mpr
      constructor
      · apply Fintype.mem_piFinset.mpr
        intro i
        apply Finset.mem_product.mpr
        exact ⟨Fintype.mem_piFinset.mpr (fun j =>
          Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp h₁ j) i),
          Fintype.mem_piFinset.mpr (fun j =>
          Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp h₂ j) i)⟩
      · simp only [DigitBoxCarry.blockSum, f, transpose, sub_mul, Finset.sum_sub_distrib]
        rw [castTotal, castTotal, heq, sub_self]
    · intro x _ y _ h
      apply Prod.ext
      · funext j i
        exact congrArg (fun z => (z i).1 j) h
      · funext j i
        exact congrArg (fun z => (z i).2 j) h
  apply (weighted_even_moment_le_collisions W value w hw s).trans
  apply (Nat.cast_le.mpr injCount).trans
  have h := DigitBoxCarry.block_fiber_fraction (q : ℤ) (by exact_mod_cast hq.ne') B f r hr hlocal 0
  convert h using 1
  simp [W, Fintype.card_piFinset, cardB, Nat.cast_prod, ← Finset.prod_pow]

end DigitBox

end

section

namespace DigitBox

/-- For any positive moment loss ε one block length and one even moment
work uniformly in all choices of digits, bounded weights, and block counts. -/
theorem uniform_full_blocks (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ m s : ℕ, 0 < s ∧ ∀ k (D : Fin k → Fin (m+1) → Finset ℕ),
      (∀ i j, D i j ⊆ Finset.range b ∧ (D i j).card = 2) →
      let block := fun i => Fintype.piFinset (D i)
      let W := Fintype.piFinset block
      let q := b^(m+1)
      let v := fun x : Fin k → Fin (m+1) → ℕ =>
        ∑ i, (∑ j, x i j * b ^ j.val) * q ^ i.val
      ∀ w : (Fin k → Fin (m+1) → ℕ) → ℂ, (∀ x ∈ W, ‖w x‖ ≤ 1) →
        (∫ t in (0 : ℝ)..1, ‖∑ x ∈ W, w x * phase (v x) t‖ ^ (2*s)) ≤
          ((q : ℝ)^k) ^ (-1+ε) * (W.card : ℝ) ^ (2*s) := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  let q := b^(m+1)
  have hb0 : 0 < b := by omega
  have hq : 0 < q := pow_pos hb0 _
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  let ζ := Complex.exp (2 * Real.pi * Complex.I / q)
  have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq.ne'
  obtain ⟨s, hs, H⟩ := DigitBoxBinaryTransform.digit_set_local_bound (b := b) hq hζ
    (one_div_pos.mpr hqR)
  refine ⟨m, s, hs, ?_⟩
  intro k D hD blocks W _ v w hw
  let r := (((b-1 : ℕ) : ℝ)/q + 1/q)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have aux := continuous_moment_of_block_transforms q hq ζ hζ k s blocks
    (fun _ x => ∑ j, x j * b ^ j.val) r hr (fun i => H m (D i) (hD i)) w hw
  apply aux.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hmε : 1 ≤ ((m+1 : ℕ) : ℝ) * ε := by
    have hx := (div_lt_iff₀ hε).mp hm
    push_cast
    linarith
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hscale : (b : ℝ) ≤ (q : ℝ) ^ ε := by
    dsimp [q]
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ b)]
    simpa using Real.rpow_le_rpow_of_exponent_le hbr hmε
  have hr' : r ≤ (q : ℝ) ^ (-1+ε) := by
    have hsub : ((b-1 : ℕ) : ℝ) = (b:ℝ)-1 := Nat.cast_sub (by omega : 1 ≤ b)
    rw [Real.rpow_add hqR, Real.rpow_neg_one]
    dsimp [r]
    rw [hsub, ← add_div, sub_add_cancel, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hscale (inv_nonneg.mpr hqR.le)
  rw [← Real.rpow_natCast_mul hqR.le, mul_comm (k:ℝ), Real.rpow_mul hqR.le,
    Real.rpow_natCast]
  exact pow_le_pow_left₀ hr hr' k

end DigitBox

end

section

namespace DigitBoxPadding

def value {k : ℕ} (b : ℕ) (x : Fin k → ℕ) := ∑ i, x i * b ^ i.val

def padDigits {k : ℕ} (h : ℕ) (D : Fin k → Finset ℕ) : Fin (k+h) → Finset ℕ :=
  Fin.append D (fun _ : Fin h => {0, 1})

noncomputable def padWeight {k : ℕ} (h : ℕ) (w : (Fin k → ℕ) → ℂ)
    (x : Fin (k+h) → ℕ) : ℂ :=
  if ∀ j : Fin h, x (Fin.natAdd k j) = 0 then w (fun i => x (Fin.castAdd h i)) else 0

theorem pad_valid {k b : ℕ} (hb : 2 ≤ b) (h : ℕ) (D : Fin k → Finset ℕ)
    (hd : ∀ i, D i ⊆ Finset.range b ∧ (D i).card = 2) :
    ∀ i, padDigits h D i ⊆ Finset.range b ∧ (padDigits h D i).card = 2 := by
  apply Fin.addCases
  · intro i
    simpa [padDigits] using hd i
  · intro j
    simp only [padDigits, Fin.append_right]
    refine ⟨?_, by decide⟩
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    exact Finset.mem_range.mpr (by omega)

theorem pad_weight_bounded {k : ℕ} (h : ℕ) (D : Fin k → Finset ℕ)
    (w : (Fin k → ℕ) → ℂ) (hw : ∀ x ∈ Fintype.piFinset D, ‖w x‖ ≤ 1) :
    ∀ y ∈ Fintype.piFinset (padDigits h D), ‖padWeight h w y‖ ≤ 1 := by
  intro y hy
  unfold padWeight
  split_ifs
  · apply hw
    exact Fintype.mem_piFinset.mpr fun i => by
      simpa [padDigits] using Fintype.mem_piFinset.mp hy (Fin.castAdd h i)
  · simp

/-- Extending all high positions by the digits 0 and 1 preserves a polynomial
when the extended weight vanishes off the all-zero padded slice. -/
theorem pad_polynomial {k : ℕ} (h b : ℕ) (D : Fin k → Finset ℕ)
    (w : (Fin k → ℕ) → ℂ) (f : ℕ → ℂ) :
    (∑ y ∈ Fintype.piFinset (padDigits h D), padWeight h w y * f (value b y)) =
    ∑ x ∈ Fintype.piFinset D, w x * f (value b x) := by
  classical
  let S := Fintype.piFinset (padDigits h D)
  let pred := fun y : Fin (k+h) → ℕ => ∀ j : Fin h, y (Fin.natAdd k j) = 0
  let pad := fun x : Fin k → ℕ => Fin.append x (fun _ : Fin h => 0)
  let take := fun y : Fin (k+h) → ℕ => fun i : Fin k => y (Fin.castAdd h i)
  have hval (x : Fin k → ℕ) : value b (pad x) = value b x := by
    simp [value, Fin.sum_univ_add, pad]
  calc
    _ = ∑ y ∈ S.filter pred, padWeight h w y * f (value b y) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro y hy hnot
      have hn : ¬ pred y := fun h => hnot (Finset.mem_filter.mpr ⟨hy,h⟩)
      simp [padWeight, pred] at hn ⊢
      grind
    _ = _ := by
      symm
      apply Finset.sum_bij' (fun x _ => pad x) (fun y _ => take y)
      · intro x hx
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
        · apply Fin.addCases
          · intro i
            simpa [padDigits, pad] using Fintype.mem_piFinset.mp hx i
          · intro j
            simp [padDigits, pad]
        · simp [pred, pad]
      · intro y hy
        apply Fintype.mem_piFinset.mpr
        intro i
        simpa [take, padDigits] using Fintype.mem_piFinset.mp
          (Finset.mem_filter.mp hy).1 (Fin.castAdd h i)
      · intro x _
        funext i
        simp [take, pad]
      · intro y hy
        have hzero := (Finset.mem_filter.mp hy).2
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp [pad, take]
        · simpa [pad] using (hzero j).symm
      · intro x hx
        rw [hval]
        simp [padWeight, pad]

def reshape {m L : ℕ} (x : Fin (m*L) → ℕ) (i : Fin m) (j : Fin L) : ℕ :=
  x (finProdFinEquiv (i,j))

def flatten {m L : ℕ} (y : Fin m → Fin L → ℕ) (i : Fin (m*L)) : ℕ :=
  y (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem flatten_reshape {m L : ℕ} (x : Fin (m*L) → ℕ) : flatten (reshape x) = x := by
  funext i
  exact congrArg x (finProdFinEquiv.apply_symm_apply i)

theorem reshape_flatten {m L : ℕ} (y : Fin m → Fin L → ℕ) : reshape (flatten y) = y := by
  funext i j
  simp [flatten,reshape]

theorem value_blocks {m L : ℕ} (b : ℕ) (x : Fin (m*L) → ℕ) :
    value b x = ∑ i, value b (reshape x i) * (b^L)^i.val := by
  unfold value
  rw [← finProdFinEquiv.sum_comp (fun j => x j * b ^ j.val), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  change x _ * b ^ (j.val + L * i.val) = (x _ * b^j.val) * (b^L)^i.val
  rw [pow_add, pow_mul, mul_assoc]

def blocks {m L : ℕ} (D : Fin (m*L) → Finset ℕ) (i : Fin m) : Finset (Fin L → ℕ) :=
  Fintype.piFinset (fun j : Fin L => D (finProdFinEquiv (i,j)))

theorem reshape_mem_iff {m L : ℕ} (D : Fin (m*L) → Finset ℕ) (x : Fin (m*L) → ℕ) :
    reshape x ∈ Fintype.piFinset (blocks D) ↔ x ∈ Fintype.piFinset D := by
  constructor
  · intro hx
    apply Fintype.mem_piFinset.mpr
    intro j
    obtain ⟨⟨i,l⟩,rfl⟩ := finProdFinEquiv.surjective j
    exact Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hx i) l
  · intro hx
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mp hx (finProdFinEquiv (i,j))

theorem blocks_polynomial {m L : ℕ} (b : ℕ) (D : Fin (m*L) → Finset ℕ)
    (w : (Fin (m*L) → ℕ) → ℂ) (f : ℕ → ℂ) :
    (∑ x ∈ Fintype.piFinset D, w x * f (value b x)) =
    ∑ y ∈ Fintype.piFinset (blocks D), w (flatten y) * f (∑ i, value b (y i) * (b^L)^i.val) := by
  classical
  apply Finset.sum_bij' (fun x _ => reshape x) (fun y _ => flatten y)
  · exact fun x hx => (reshape_mem_iff D x).2 hx
  · intro y hy
    exact (reshape_mem_iff D _).1 (by simpa [reshape_flatten] using hy)
  · exact fun x _ => flatten_reshape x
  · exact fun y _ => reshape_flatten y
  · intro x _
    rw [flatten_reshape, value_blocks]

end DigitBoxPadding

end

section

namespace DigitBox
open DigitBoxPadding

/-- The continuous weighted high-moment estimate for the original, unpadded
digit sets. The constant and moment order are chosen before the word length,
the position-dependent alphabets, and the complex weights. -/
theorem uniform_flat_moment (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) (he1 : ε ≤ 1) :
    ∃ s : ℕ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∀ k (D : Fin k → Finset ℕ),
    (∀ i, D i ⊆ Finset.range b ∧ (D i).card = 2) →
    ∀ w : (Fin k → ℕ) → ℂ, (∀ x ∈ Fintype.piFinset D, ‖w x‖ ≤ 1) →
    (∫ t in (0 : ℝ)..1, ‖∑ x ∈ Fintype.piFinset D,
      w x * phase (value b x) t‖ ^ (2*s)) ≤
      C * ((b : ℝ)^k) ^ (-1+ε) * ((2 : ℝ)^k) ^ (2*s) := by
  classical
  obtain ⟨m,s,hs,H⟩ := uniform_full_blocks b hb ε hε
  let L := m+1
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have multBound (n z : ℕ) (hn : n = z * L) (D : Fin n → Finset ℕ)
      (hd : ∀ i, D i ⊆ Finset.range b ∧ (D i).card = 2)
      (w : (Fin n → ℕ) → ℂ) (hw : ∀ x ∈ Fintype.piFinset D, ‖w x‖ ≤ 1) :
      (∫ t in (0 : ℝ)..1, ‖∑ x ∈ Fintype.piFinset D,
        w x * phase (value b x) t‖ ^ (2*s)) ≤
        ((b : ℝ)^n)^(-1+ε) * ((2 : ℝ)^n)^(2*s) := by
    subst n
    let E (i : Fin z) (j : Fin L) := D (finProdFinEquiv (i,j))
    have hnested := H z E (fun i j => hd _) (fun y => w (flatten y)) (by
      intro y hy
      apply hw
      apply (reshape_mem_iff D _).mp
      rw [reshape_flatten]
      exact hy)
    have hcard : (Fintype.piFinset (blocks D)).card = 2^(z*L) := by
      simp [blocks, Fintype.card_piFinset, fun i => (hd i).2, ← pow_mul, Nat.mul_comm L z]
    have heq (t : ℝ) := blocks_polynomial b D w (fun n => phase n t)
    simp_rw [heq]
    change _ ≤ ((b : ℝ)^(z*L))^(-1+ε) * ((2 : ℝ)^(z*L))^(2*s)
    change (∫ t in (0 : ℝ)..1, ‖∑ x ∈ Fintype.piFinset (blocks D), w (flatten x) *
        phase (∑ i, value b (x i) * (b^L)^i.val) t‖ ^ (2*s))
        ≤ (((b^L : ℕ) : ℝ)^z)^(-1+ε) *
       ((Fintype.piFinset (blocks D)).card : ℝ)^(2*s) at hnested
    simpa only [hcard, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm L z] using hnested
  refine ⟨s, hs, ((2 : ℝ)^L)^(2*s), by positivity, ?_⟩
  intro k D hd w hw
  let h := L - k % L
  have hL : 0 < L := Nat.succ_pos _
  have hlen : k+h = (k/L+1)*L := by
    have hm := Nat.mod_add_div k L
    have hmod := Nat.mod_lt k hL
    rw [Nat.mul_comm L _] at hm
    rw [Nat.add_mul, Nat.one_mul]
    dsimp [h]
    omega
  have Hpad := multBound (k+h) (k/L+1) hlen (padDigits h D) (pad_valid hb h D hd)
    (padWeight h w) (pad_weight_bounded h D w hw)
  have heq (t : ℝ) := pad_polynomial h b D w (fun n => phase n t)
  simp_rw [heq] at Hpad
  apply Hpad.trans
  have small : ((b : ℝ)^(k+h))^(-1+ε) ≤ ((b : ℝ)^k)^(-1+ε) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (pow_le_pow_right₀ hb1 (Nat.le_add_right _ _)) (by linarith)
  have hc : ((2 : ℝ)^h)^(2*s) ≤ ((2 : ℝ)^L)^(2*s) :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) _
  rw [pow_add (2 : ℝ), mul_pow]
  calc
    _ ≤ ((b : ℝ)^k)^(-1+ε) * (((2 : ℝ)^k)^(2*s) * ((2 : ℝ)^L)^(2*s)) :=
      mul_le_mul small (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

end DigitBox

end

section

open MeasureTheory
namespace DigitBox

/-- On an arbitrary minor-arc measure, a sum of absolute coefficient values
has an exact witness among weighted digit polynomials. Finite indices may
carry identical frequencies. The weight is zero outside the selected shell. -/
theorem minor_dual_witness {α : Type*} (A T : Finset α) (hTA : T ⊆ A)
    (v : α → ℕ) (μ : Measure ℝ) (S : ℝ → ℂ)
    (hi : ∀ a ∈ T, Integrable (fun t => S t ^ 2 * star (phase (v a) t)) μ) :
    ∃ w : α → ℂ, (∀ a, ‖w a‖ ≤ 1) ∧ (∀ a ∉ T, w a = 0) ∧
      ∑ a ∈ T, ‖∫ t, S t ^ 2 * star (phase (v a) t) ∂μ‖ =
        ‖∫ t, S t ^ 2 * star (∑ a ∈ A, w a * phase (v a) t) ∂μ‖ := by
  classical
  let R (a : α) := ∫ t, S t ^ 2 * star (phase (v a) t) ∂μ
  let w (a : α) := if a ∈ T then R a / (‖R a‖ : ℂ) else 0
  have outside (a : α) (ha : a ∉ T) : w a = 0 := by simp [w, ha]
  have coeff (a : α) (ha : a ∈ T) : star (w a) * R a = (‖R a‖ : ℂ) := by
    by_cases h : R a = 0
    · simp [w, ha, h]
    · change (starRingEnd ℂ) (w a) * R a = _
      simp only [w, ite_eq_left ha, map_div₀, Complex.conj_ofReal]
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq]
      exact mul_div_cancel_right₀ _ (by exact_mod_cast (norm_ne_zero_iff.mpr h))
  refine ⟨w, ?_, outside, ?_⟩
  · intro a
    by_cases ha : a ∈ T
    · by_cases hz : R a = 0
      · simp [w, ha, hz]
      · simp [w, ha, norm_ne_zero_iff.mpr hz]
    · simp [outside a ha]
  have expand (t : ℝ) : S t ^ 2 * star (∑ a ∈ A, w a * phase (v a) t) =
      ∑ a ∈ T, star (w a) * (S t ^ 2 * star (phase (v a) t)) := by
    have support : ∑ a ∈ T, w a * phase (v a) t = ∑ a ∈ A, w a * phase (v a) t :=
      Finset.sum_subset hTA fun a _ ha => by simp [outside a ha]
    rw [← support, star_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [star_mul]
    ring
  change ∑ a ∈ T, ‖R a‖ = _
  simp_rw [expand]
  rw [integral_finsetSum T (fun a ha => (hi a ha).const_mul (star (w a)))]
  simp_rw [integral_const_mul]
  change _ = ‖∑ a ∈ T, star (w a) * R a‖
  have he := Finset.sum_congr (s₁ := T) rfl coeff
  rw [he, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg]
  exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

/-- Its norm estimate has exactly the positive integrand for the minor-arc
Hölder bound and the same weighted polynomial as the flat-box moment theorem. -/
theorem minor_sum_le_weighted_integral {α : Type*} (A T : Finset α) (hTA : T ⊆ A)
    (v : α → ℕ) (μ : Measure ℝ) (S : ℝ → ℂ)
    (hi : ∀ a ∈ T, Integrable (fun t => S t ^ 2 * star (phase (v a) t)) μ) :
    ∃ w : α → ℂ, (∀ a, ‖w a‖ ≤ 1) ∧ (∀ a ∉ T, w a = 0) ∧
      ∑ a ∈ T, ‖∫ t, S t ^ 2 * star (phase (v a) t) ∂μ‖ ≤
        ∫ t, ‖S t‖ ^ 2 * ‖∑ a ∈ A, w a * phase (v a) t‖ ∂μ := by
  obtain ⟨w, hw, hzero, he⟩ := minor_dual_witness A T hTA v μ S hi
  refine ⟨w, hw, hzero, ?_⟩
  rw [he]
  apply (norm_integral_le_integral_norm (μ := μ)
    (fun t => S t ^ 2 * star (∑ a ∈ A, w a * phase (v a) t))).trans_eq
  apply integral_congr_ae
  filter_upwards with t
  rw [norm_mul, norm_pow, norm_star]

end DigitBox

end

section

open MeasureTheory Filter

namespace DigitBoxMinorHolder

/-- With F the squared norm of the prime sum and G the norm of a signed
digit polynomial, this is the interpolation step on the minor arcs. -/
theorem minor_product_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℝ} {H p q : ℝ} (hpq : p.HolderConjugate q)
    (hF : 0 ≤ᵐ[μ] F) (hG : 0 ≤ᵐ[μ] G) (hH : ∀ᵐ x ∂μ, F x ≤ H)
    (hFi : Integrable F μ) (hFp : MemLp F (ENNReal.ofReal p) μ)
    (hGq : MemLp G (ENNReal.ofReal q) μ) :
    ∫ x, F x * G x ∂μ ≤
      (H ^ (p - 1) * (∫ x, F x ∂μ)) ^ (1 / p) * (∫ x, G x ^ q ∂μ) ^ (1 / q) := by
  have hpoint : ∀ᵐ x ∂μ, F x ^ p ≤ H ^ (p - 1) * F x := by
    filter_upwards [hF, hH] with x hx hxH
    calc
      F x ^ p = F x ^ ((p - 1) + 1) := by rw [sub_add_cancel]
      _ = F x ^ (p - 1) * F x := by
        rw [Real.rpow_add_of_nonneg hx (sub_nonneg.mpr hpq.lt.le) zero_le_one, Real.rpow_one]
      _ ≤ H ^ (p - 1) * F x :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hxH (sub_nonneg.mpr hpq.lt.le)) hx
  have hpow : 0 ≤ᵐ[μ] fun x => F x ^ p :=
    hF.mono fun x hx => Real.rpow_nonneg hx _
  have hm := integral_mono_of_nonneg hpow (hFi.const_mul (H ^ (p - 1))) hpoint
  rw [integral_const_mul] at hm
  apply (integral_mul_le_Lp_mul_Lq_of_nonneg hpq hF hG hFp hGq).trans
  apply mul_le_mul_of_nonneg_right
  · exact Real.rpow_le_rpow (integral_nonneg_of_ae hpow) hm (one_div_nonneg.mpr hpq.pos.le)
  · apply Real.rpow_nonneg
    exact integral_nonneg_of_ae (hG.mono fun x hx => Real.rpow_nonneg hx _)

end DigitBoxMinorHolder

end

section

open MeasureTheory Filter

namespace DigitBox

theorem wave_neg_eq_star_phase (n : ℕ) (t : ℝ) :
    Complex.exp (((2*Real.pi*(-(n:ℝ)*t):ℝ):ℂ)*Complex.I) = star (phase n t) := by
  unfold phase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
  push_cast
  ring

theorem minor_indicator_integral (A : Set ℝ) (hA : MeasurableSet A) (f : ℝ → ℂ) :
    (∫ x in (0:ℝ)..1, Aᶜ.indicator f x) =
    ∫ x, f x ∂((volume.restrict (Set.Ioc (0:ℝ) 1)).restrict Aᶜ) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_indicator hA.compl]

theorem restrict_minor_sup {A : Set ℝ} (hA : MeasurableSet A) {S : ℝ → ℂ} {H : ℝ}
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, x ∉ A → ‖S x‖ ≤ H) :
    ∀ᵐ x ∂((volume.restrict (Set.Ioc (0:ℝ) 1)).restrict Aᶜ), ‖S x‖ ≤ H := by
  have hI := ae_mono (Measure.restrict_le_self (μ := volume.restrict (Set.Ioc (0:ℝ) 1)) (s := Aᶜ))
    (ae_restrict_mem (μ := volume) (s := Set.Ioc (0:ℝ) 1) measurableSet_Ioc)
  filter_upwards [hI, ae_restrict_mem (μ := volume.restrict (Set.Ioc (0:ℝ) 1)) hA.compl] with t ht hc
  exact h t (Set.Ioc_subset_Icc_self ht) hc

theorem phase_periodic_energy {S : ℝ → ℂ} (hS : Function.Periodic S 1) :
    (∫ t in (0:ℝ)..1, ‖S t‖^2) = ∫ t in (-(1/2:ℝ))..(1/2:ℝ), ‖S t‖^2 := by
  have hh : Function.Periodic (fun t => ‖S t‖^2) 1 :=
    fun t => congrArg (fun z : ℂ => ‖z‖^2) (hS t)
  have hi := hh.intervalIntegral_add_eq 0 (-(1/2:ℝ))
  norm_num at hi
  exact hi

private theorem local_memLp {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} (hμ : μ ≤ volume.restrict (Set.Ioc (0 : ℝ) 1))
    {f : ℝ → E} (hc : Continuous f) (p : ENNReal) : MemLp f p μ := by
  let _ : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hμ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hc.continuousOn
  apply MemLp.of_bound hc.aestronglyMeasurable C
  apply ae_mono hμ
  filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc] with x hx
  exact hC _ (Set.Ioc_subset_Icc_self hx)

/-- Minor-arc bound for actual Fourier coefficients. The global even moment
is an interval integral and the prime supremum only applies on the submeasure. -/
theorem minor_sum_holder_of_interval_moment {α : Type*} (A T : Finset α) (hTA : T ⊆ A)
    (v : α → ℕ) {μ : Measure ℝ} (hμ : μ ≤ volume.restrict (Set.Ioc (0 : ℝ) 1))
    (S : ℝ → ℂ) (hS : Continuous S) {H B M p : ℝ} (s : ℕ)
    (hpq : p.HolderConjugate ((2*s : ℕ) : ℝ))
    (minorSup : ∀ᵐ x ∂μ, ‖S x‖ ≤ H)
    (energy : (∫ x in (0 : ℝ)..1, ‖S x‖ ^ 2) ≤ B)
    (mom : ∀ w : α → ℂ, (∀ a ∈ A, ‖w a‖ ≤ 1) →
        (∫ t in (0 : ℝ)..1, ‖∑ a ∈ A, w a * phase (v a) t‖ ^ (2*s)) ≤ M) :
    ∑ a ∈ T, ‖∫ x, S x ^ 2 * star (phase (v a) x) ∂μ‖ ≤
      ((H ^ 2) ^ (p-1) * B) ^ (1/p) * M ^ (1 / ((2*s : ℕ) : ℝ)) := by
  have hi (a : α) (_ : a ∈ T) : Integrable (fun x => S x ^ 2 * star (phase (v a) x)) μ := by
    apply memLp_one_iff_integrable.mp
    apply local_memLp hμ
    unfold phase
    fun_prop
  obtain ⟨w, hw, _, hsum⟩ := minor_sum_le_weighted_integral A T hTA v μ S hi
  let F := fun x => ‖S x‖ ^ 2
  let G := fun t => ‖∑ a ∈ A, w a * phase (v a) t‖
  have fcont : Continuous F := by dsimp [F]; fun_prop
  have gcont : Continuous G := by dsimp [G,phase]; fun_prop
  have posF : 0 ≤ᵐ[μ] F := Eventually.of_forall fun x => sq_nonneg _
  have posG : 0 ≤ᵐ[μ] G := Eventually.of_forall fun x => norm_nonneg _
  have hf : ∀ᵐ x ∂μ, F x ≤ H^2 := minorSup.mono fun x hx => pow_le_pow_left₀ (norm_nonneg _) hx 2
  apply hsum.trans
  apply (DigitBoxMinorHolder.minor_product_bound hpq posF posG hf
    (memLp_one_iff_integrable.mp (local_memLp hμ fcont 1)) (local_memLp hμ fcont _)
    (local_memLp hμ gcont _)).trans
  have transfer {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) :
      (∫ x, f x ∂μ) ≤ ∫ x in (0 : ℝ)..1, f x := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply integral_mono_measure hμ (Eventually.of_forall hn)
    exact hc.integrableOn_Ioc
  have ef : (∫ x, F x ∂μ) ≤ B := (transfer fcont (fun _ => sq_nonneg _)).trans energy
  have eg : (∫ x, G x ^ ((2*s : ℕ) : ℝ) ∂μ) ≤ M := by
    simp only [Real.rpow_natCast]
    exact (transfer (gcont.pow _) (fun x => pow_nonneg (norm_nonneg _) _)).trans
      (mom w (fun a _ => hw a))
  have Hpos : 0 ≤ (H ^ 2) ^ (p-1) := Real.rpow_nonneg (sq_nonneg _) _
  have fi0 := integral_nonneg_of_ae posF
  have gi0 : 0 ≤ ∫ x, G x ^ ((2*s : ℕ) : ℝ) ∂μ :=
    integral_nonneg_of_ae (posG.mono fun x hx => Real.rpow_nonneg hx _)
  exact mul_le_mul (Real.rpow_le_rpow (mul_nonneg Hpos fi0)
    (mul_le_mul_of_nonneg_left ef Hpos) (one_div_nonneg.mpr hpq.pos.le))
    (Real.rpow_le_rpow gi0 eg (one_div_nonneg.mpr hpq.symm.pos.le))
    (Real.rpow_nonneg gi0 _) (Real.rpow_nonneg (mul_nonneg Hpos (fi0.trans ef)) _)

end DigitBox

end

section

namespace DigitBoxMinorPower
open Filter

theorem scale_le {n P : ℝ} (hn : 1 ≤ n) (hP : n ^ (1/5 : ℝ) ≤ P) :
    n / Real.sqrt P + n ^ (4/5 : ℝ) ≤ 2 * n ^ (9/10 : ℝ) := by
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hp0 := (Real.rpow_pos_of_pos hn0 (1/5 : ℝ)).trans_le hP
  have hr : n ^ (1/10 : ℝ) ≤ Real.sqrt P := by
    have h := Real.sqrt_le_sqrt hP
    rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le,
      show (1/5 : ℝ) * (1/2) = 1/10 by norm_num] at h
  have hd : n / Real.sqrt P ≤ n ^ (9/10 : ℝ) := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hp0)).2
    calc
      n = n ^ (9/10 : ℝ) * n ^ (1/10 : ℝ) := by rw [← Real.rpow_add hn0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)
  linarith only [hd, Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (4/5 : ℝ) ≤ 9/10)]

private theorem eventually_scaled_log {e : ℝ} (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, Real.log (4*x) ≤ x^e := by
  let z := e/2
  have hz : 0 < z := half_pos he
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hz).eventually_ge_atTop ((4:ℝ)^z/z)] with x hx hc
  have hx0 := zero_lt_one.trans_le hx
  have h := Real.log_le_rpow_div (by positivity : 0 ≤ 4*x) hz
  rw [Real.mul_rpow (by norm_num) hx0.le] at h
  calc
    _ ≤ (4:ℝ)^z / z * x^z := h.trans_eq (by ring)
    _ ≤ x^z * x^z := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0, show z + z = e by dsimp [z]; ring]

theorem eventually_prime_budget (D : ℝ) (_hD : 0 ≤ D) :
    ∀ᶠ x : ℝ in atTop, D*(100000*Real.log (4*x)^4*(2*(4*x)^(9/10:ℝ))) ≤ x^(19/20:ℝ) := by
  filter_upwards [eventually_scaled_log (by norm_num : (0:ℝ) < 1/200),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/100)).eventually_ge_atTop
      (D * 200000 * (4:ℝ)^(9/10:ℝ)), eventually_ge_atTop (1:ℝ)] with x hl hc hx
  have hx0 := zero_lt_one.trans_le hx
  have hl0 := Real.log_nonneg (show 1 ≤ 4*x by linarith)
  have hpow := pow_le_pow_left₀ hl0 hl 4
  have hcoef := mul_le_mul hc hpow (pow_nonneg hl0 4) (by positivity)
  have hat := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hx0.le (9/10:ℝ))
  rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0, ← Real.rpow_add hx0] at hat
  rw [Real.mul_rpow (by norm_num) hx0.le]
  convert hat using 1 <;> ring_nf

theorem eventually_energy {q : ℝ} (hq : 0 < q) :
    ∀ᶠ x : ℝ in atTop, Real.log 4 * (4*x) * Real.log (4*x) ≤ x^(1+1/(100*q)) := by
  let z := 1/(200*q)
  have hz : 0 < z := by dsimp [z]; positivity
  filter_upwards [eventually_scaled_log hz, (tendsto_rpow_atTop hz).eventually_ge_atTop
    (Real.log 4 * 4), eventually_ge_atTop (1:ℝ)] with x hl hc hx
  have hx0 := zero_lt_one.trans_le hx
  have h := mul_le_mul hc hl (Real.log_nonneg (show 1 ≤ 4*x by linarith)) (by positivity)
  calc
    _ = x * ((Real.log 4 * 4) * Real.log (4*x)) := by ring
    _ ≤ x * (x^z*x^z) := mul_le_mul_of_nonneg_left h hx0.le
    _ = _ := by
      rw [show 1/(100*q) = z+z by dsimp [z]; ring,
        Real.rpow_add hx0 1 (z+z), Real.rpow_one, Real.rpow_add hx0 z z]

theorem holder_power {p q H B C N V x : ℝ} (h : p.HolderConjugate q)
    (hx : 1 ≤ x) (hxV : x ≤ V) (hH : 0 ≤ H) (hB : 0 ≤ B) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hHS : H ≤ x^(19/20 : ℝ)) (hBS : B ≤ x^(1+1/(100*q))) :
    ((H^2)^(p-1)*B)^(1/p) * (C*V^(-1+1/100:ℝ)*N^q)^(1/q)
    ≤ C^(1/q)*N*x^(1-1/(20*q)) := by
  have hx0 := zero_lt_one.trans_le hx
  have v0 := hx0.trans_le hxV
  have hc := Real.rpow_le_rpow_of_nonpos hx0 hxV (by norm_num : (-1+1/100:ℝ) ≤ 0)
  have hs := Real.rpow_le_rpow (sq_nonneg H) (pow_le_pow_left₀ hH hHS 2) h.sub_one_pos.le
  have hl := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) hB)
    (mul_le_mul hs hBS hB (by positivity)) h.one_div_nonneg
  have hr := Real.rpow_le_rpow (by positivity : 0 ≤ C*V^(-1+1/100:ℝ)*N^q)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hC) (Real.rpow_nonneg hN _))
    h.symm.one_div_nonneg
  apply (mul_le_mul hl hr (by positivity) (by positivity)).trans
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hC (by positivity), ← Real.rpow_mul hN, show q*(1/q) = 1 by field_simp [h.symm.ne_zero],
    Real.rpow_one, ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le,
    ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
  let e := (19/20*(2:ℕ)*(p-1))*(1/p) + (1+1/(100*q))*(1/p) + (-1+1/100)*(1/q)
  have hpq : (p-1)*(1/p) = 1/q := by
    rw [← h.div_conj_eq_sub_one]
    field_simp [h.ne_zero,h.symm.ne_zero]
  have hpi : 1/p ≤ 1 := by rw [div_le_one h.pos]; exact h.lt.le
  have he : e ≤ 1-1/(20*q) := by
    dsimp [e]
    have hi := h.one_div_add_one_div
    norm_num at hi
    have hj := mul_le_mul_of_nonneg_left hpi
      (div_nonneg zero_le_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) h.symm.pos.le))
    have hk : 0 ≤ 1/q := h.symm.one_div_nonneg
    rw [show 19/20*(2:ℝ)*(p-1)*(1/p) = (19/10)*((p-1)*(1/p)) by ring, hpq]
    simp only [one_div] at *
    ring_nf at hi hj hk ⊢
    linarith
  calc
    _ = C^(1/q)*N*x^e := by dsimp [e]; rw [Real.rpow_add hx0,Real.rpow_add hx0]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx he) (by positivity)

end DigitBoxMinorPower

end

section

namespace DigitBoxMinorSummation
open Finset Filter MeasureTheory
noncomputable section

def scale (n P : ℕ) : ℝ := (n:ℝ) / Real.sqrt P + (n:ℝ)^(4/5:ℝ)

def primeBudget (cutoff : ℕ → ℕ) (D : ℝ) (X : ℕ) : ℝ :=
  D * (100000 * Real.log (4*X : ℕ)^4 * scale (4*X) (cutoff X))

variable (cutoff : ℕ → ℕ) (minorCoefficient : ℕ → ℕ → ℂ)
variable (primeSeries : ℕ → ℝ → ℂ) (minorMeasure : ℕ → Measure ℝ)

theorem summed_minor (b : ℕ) (hb : 2 ≤ b)
    (hSup : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ᵐ t ∂(minorMeasure X), ‖primeSeries X t‖ ≤ primeBudget cutoff D X)
    (hEnergy : ∀ X, (∫ x in (0:ℝ)..1, ‖primeSeries X x‖ ^ 2) ≤
      Real.log 4 * ((4*X:ℕ):ℝ) * Real.log ((4*X:ℕ):ℝ))
    (hMeasure : ∀ X, minorMeasure X ≤ volume.restrict (Set.Ioc (0:ℝ) 1))
    (hContinuous : ∀ X, Continuous (primeSeries X))
    (hCoeff : ∀ X n, minorCoefficient X n =
      ∫ t, primeSeries X t ^ 2 * star (DigitBox.phase n t) ∂(minorMeasure X)) :
    ∃ s : ℕ, 0 < s ∧ ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (k : ℕ) (digits : Fin k → Finset ℕ),
    (∀ i, digits i ⊆ Finset.range b ∧ (digits i).card = 2) →
    let A := Fintype.piFinset digits
    ∀ T ⊆ A, ∀ p : ℝ, p.HolderConjugate ((2*s : ℕ):ℝ) →
    ∑ a ∈ T, ‖minorCoefficient X (DigitBoxPadding.value b a)‖ ≤
      (((primeBudget cutoff D X)^2) ^ (p-1) *
        (Real.log 4 * ((4*X:ℕ):ℝ) * Real.log ((4*X:ℕ):ℝ))) ^ (1/p) *
      (C * ((b:ℝ)^k)^(-1+1/100:ℝ) * ((2:ℝ)^k)^(2*s))^(1/((2*s:ℕ):ℝ)) := by
  obtain ⟨s,hs,C,hC,hM⟩ := DigitBox.uniform_flat_moment b hb (1/100) (by norm_num) (by norm_num)
  obtain ⟨D,hD,hSup⟩ := hSup
  refine ⟨s,hs,D,C,hD,hC,?_⟩
  filter_upwards [hSup] with X hX
  intro k digits hDigits A T hT p hp
  simp_rw [hCoeff]
  exact DigitBox.minor_sum_holder_of_interval_moment A T hT (DigitBoxPadding.value b)
    (hMeasure X) (primeSeries X) (hContinuous X) s hp hX
    (hEnergy X) (hM k digits hDigits)

theorem summed_minor_power (b : ℕ)
    (hCut : ∀ X : ℕ, 2^200 ≤ 4*X → ((4*X:ℕ):ℝ)^(1/5:ℝ) ≤ (cutoff X : ℝ))
    (hRaw : ∃ s : ℕ, 0 < s ∧ ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (k : ℕ) (digits : Fin k → Finset ℕ),
    (∀ i, digits i ⊆ Finset.range b ∧ (digits i).card = 2) →
    let A := Fintype.piFinset digits
    ∀ T ⊆ A, ∀ p : ℝ, p.HolderConjugate ((2*s : ℕ):ℝ) →
    ∑ a ∈ T, ‖minorCoefficient X (DigitBoxPadding.value b a)‖ ≤
      (((primeBudget cutoff D X)^2) ^ (p-1) *
        (Real.log 4 * ((4*X:ℕ):ℝ) * Real.log ((4*X:ℕ):ℝ))) ^ (1/p) *
      (C * ((b:ℝ)^k)^(-1+1/100:ℝ) * ((2:ℝ)^k)^(2*s))^(1/((2*s:ℕ):ℝ))) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (k : ℕ) (digits : Fin k → Finset ℕ),
    X ≤ b^k → (∀ i, digits i ⊆ Finset.range b ∧ (digits i).card = 2) →
    ∀ T ⊆ Fintype.piFinset digits,
    ∑ a ∈ T, ‖minorCoefficient X (DigitBoxPadding.value b a)‖ ≤
      C * (2:ℝ)^k * (X:ℝ)^(1-δ) := by
  obtain ⟨s,hs,D,C,hD,hC,hRaw⟩ := hRaw
  let q : ℝ := ((2*s:ℕ):ℝ)
  have hq : 1 < q := by
    dsimp [q]
    exact_mod_cast (show 1 < 2*s by omega)
  let p := Real.conjExponent q
  have hp : p.HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨1/(20*q),C^(1/q),by positivity, by positivity,?_⟩
  filter_upwards [hRaw, ht.eventually (DigitBoxMinorPower.eventually_prime_budget D hD.le),
    ht.eventually (DigitBoxMinorPower.eventually_energy hp.symm.pos),
    eventually_ge_atTop (2^200:ℕ)] with X hSum hSup hEnergy hX
  have hX1 : 1 ≤ X := (by norm_num : 1 ≤ (2:ℕ)^200).trans hX
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX1
  have hn : 2^200 ≤ 4*X := by omega
  have hP := hCut X hn
  have hc : ((4*X:ℕ):ℝ) = 4*(X:ℝ) := by norm_num
  have hscale : scale (4*X) (cutoff X) ≤ 2*(4*(X:ℝ))^(9/10:ℝ) := by
    unfold scale
    rw [hc]
    apply DigitBoxMinorPower.scale_le (by linarith)
    simpa only [hc] using hP
  have hbudget : primeBudget cutoff D X ≤ (X:ℝ)^(19/20:ℝ) := by
    unfold primeBudget
    rw [hc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale (by positivity)) hD.le).trans hSup
  intro k digits hXk hDig T hT
  apply (hSum k digits hDig T hT p hp).trans
  have hV : (X:ℝ) ≤ (b:ℝ)^k := by exact_mod_cast hXk
  have hb0 : 0 ≤ primeBudget cutoff D X := by unfold primeBudget scale; positivity
  have hB0 : 0 ≤ Real.log 4 * ((4*X:ℕ):ℝ) * Real.log ((4*X:ℕ):ℝ) :=
    mul_nonneg (mul_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
  have hm := DigitBoxMinorPower.holder_power hp hx hV hb0 hB0 hC.le
    (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) k) hbudget (by simpa only [hc] using hEnergy)
  simpa only [q,Real.rpow_natCast] using hm

end
end DigitBoxMinorSummation

end

section

/- The smoothed energy and Abel variation bounds and the initial-sum estimate argument
are adapted from GoldbachWeightedException in the imported project, Apache-2.0. -/

namespace DigitBoxGenuineMinor

open Finset Filter MeasureTheory
open GoldbachSmoothWindow GoldbachPrincipalSeries GoldbachWeightedException
open GoldbachPolynomialMinor205 (series wave scale)
open GoldbachMovingWindows (primeLog primeLog_energy)
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped Topology

noncomputable section

variable [GoldbachMajorCutoff]

private theorem weight_energy (X : ℕ) :
    (∑ k ∈ Finset.range (4 * X + 1), (primeWeight X k)^2) ≤
      Real.log 4 * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ) := by
  refine (Finset.sum_le_sum (g := fun k => (primeLog k)^2) fun k _ => ?_).trans (primeLog_energy (4 * X))
  obtain ⟨hl, hu⟩ := weight_range ((k : ℝ) / (X : ℝ))
  rw [primeWeight, mul_pow]
  have hw : (scaledWeight (X : ℝ) (k : ℝ)) ^ 2 ≤ 1 := by
    simpa only [scaledWeight, one_pow] using pow_le_pow_left₀ hl hu 2
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (sq_nonneg (primeLog k))

open Set in
private theorem smooth_weight_variation : ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℕ, 0 < X →
    totalVariation (fun j => scaledWeight (X : ℝ) (j : ℝ)) (2 * X) ≤ 4 * K := by
  obtain ⟨M, hM, hderiv⟩ := weight_derivative_bound 1
  refine ⟨M, hM, ?_⟩
  intro X hX
  have hXR : 0 < (X : ℝ) := by exact_mod_cast hX
  have hLip (x y : ℝ) : |weight y - weight x| ≤ M * |y - x| := by
    have hb (t : ℝ) : ‖deriv weight t‖ ≤ M := by
      simpa only [iteratedDeriv_one] using hderiv t
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (weight_smooth (n := 1)).differentiable (by norm_num) t)
      (fun t _ => hb t) (mem_univ x) (mem_univ y)
  have h0 : scaledWeight (X : ℝ) ((0 : ℕ) : ℝ) = 0 := by
    apply weight_zero
    left
    norm_num
  have h2 : scaledWeight (X : ℝ) ((2 * X : ℕ) : ℝ) = 0 := by
    apply weight_zero
    right
    push_cast
    exact (le_div_iff₀ hXR).mpr (by linarith)
  have hs (j : ℕ) :
      |scaledWeight (X : ℝ) ((j + 1 : ℕ) : ℝ) - scaledWeight (X : ℝ) (j : ℝ)| ≤ M / (X : ℝ) := by
    unfold scaledWeight
    have he : ((j + 1 : ℕ) : ℝ) / (X : ℝ) - (j : ℝ) / (X : ℝ) = 1 / (X : ℝ) := by
      push_cast
      rw [← sub_div]
      ring
    simpa only [he, abs_of_pos (one_div_pos.mpr hXR), mul_one_div] using
      hLip ((j : ℝ) / (X : ℝ)) (((j + 1 : ℕ) : ℝ) / (X : ℝ))
  unfold totalVariation
  dsimp only
  rw [h0, h2, abs_zero, zero_add, add_zero]
  calc
    _ ≤ ∑ _j ∈ Finset.range (2 * X), M / (X : ℝ) := Finset.sum_le_sum fun j _ => hs j
    _ = 2 * M := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      field_simp
    _ ≤ _ := by linarith

private theorem weight_variation : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X →
    GoldbachNarrowMajor.abelVariation X (2 * X - 1)
       (fun k => (scaledWeight (X : ℝ) (k : ℝ) : ℂ)) ≤ C := by
  obtain ⟨K, hK, hvar⟩ := smooth_weight_variation
  refine ⟨1 + 4 * K, by positivity, ?_⟩
  intro X hX
  let w (k : ℕ) := scaledWeight (X : ℝ) (k : ℝ)
  have hw (k : ℕ) : 0 ≤ w k ∧ w k ≤ 1 := weight_range ((k : ℝ) / (X : ℝ))
  have hsub : Finset.Ioc X (2 * X - 1 - 1) ⊆ Finset.range (2 * X) := by
    intro k hk
    have hh := (mem_Ioc.mp hk).2
    exact mem_range.mpr (by omega)
  have hterm (k : ℕ) : ‖((w k : ℝ) : ℂ) - ((w (k + 1) : ℝ) : ℂ)‖ = |w (k + 1) - w k| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  change ‖(w (2 * X - 1) : ℂ)‖ + ∑ j ∈ Finset.Ioc X (2 * X - 1 - 1),
    ‖(w j : ℂ) - (w (j + 1) : ℂ)‖ ≤ 1 + 4 * K
  simp_rw [hterm]
  refine add_le_add ?_ ?_
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _).1]
    exact (hw _).2
  · apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans
    have hh := hvar X hX
    change |w 0| + (∑ j ∈ Finset.range (2 * X), |w (j + 1) - w j|) + |w (2 * X)| ≤ 4 * K at hh
    linarith only [hh, abs_nonneg (w 0), abs_nonneg (w (2 * X))]

private theorem arc_measurable (X : ℕ) : MeasurableSet (GoldbachNarrowMajor.arcs (4 * X) (cutoff X)) :=
  GoldbachEstermann.measurable_block_arcs (cutoff X) (4 * X)

def primeBudget (D : ℝ) (X : ℕ) : ℝ :=
  D * (100000 * Real.log (4*X : ℕ)^4 * scale (4*X) (cutoff X))

theorem prime_sup : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ GoldbachNarrowMajor.arcs (4*X) (cutoff X) →
    ‖primeSeries X t‖ ≤ primeBudget D X := by
  obtain ⟨D, hD, hvar⟩ := weight_variation
  obtain ⟨N, hN⟩ := eventually_atTop.1 GoldbachNarrowMajor.weighted_minor_prefix
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_ge_atTop (max N (2 ^ 200))] with X hX
  let n := 4 * X
  let P := cutoff X
  have hX0 : 0 < X := by
    have h := (le_max_right N (2 ^ 200)).trans hX
    exact (by positivity : 0 < (2 ^ 200 : ℕ)).trans_le h
  have hn : 2 ^ 200 ≤ n := ((le_max_right N _).trans hX).trans (by dsimp [n]; omega)
  have hnN : N ≤ n := ((le_max_left N _).trans hX).trans (by dsimp [n]; omega)
  obtain ⟨hP, _, _, hPn, _⟩ := GoldbachWeightedException.chosen_cutoff_bounds (X:=X) hn
  have hPN : P ≤ n := by change 2 * P ≤ n at hPn; omega
  have hP' : 1 ≤ P := hP
  let B := 100000 * Real.log (n : ℝ) ^ 4 * scale n P
  have hB : 0 ≤ B := by unfold B scale; positivity
  have hminor : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ GoldbachNarrowMajor.arcs n P →
      ‖series n (primeWeight X) t‖ ≤ D * B := by
    intro t ht hnot
    change ‖primeSeries X t‖ ≤ D * B
    rw [primeSeries_eq_block hX0]
    have hab : X < 2 * X - 1 := by
      have h : 2 ≤ X := (by norm_num : 2 ≤ 2 ^ (200 : ℕ)).trans ((le_max_right N _).trans hX)
      omega
    have h := hN n hnN P hP' hPN t ht hnot X (2 * X - 1) hab (by dsimp [n]; omega)
      (fun k => (scaledWeight (X : ℝ) (k : ℝ) : ℂ))
    exact h.trans (mul_le_mul_of_nonneg_right (hvar X hX0) hB)
  exact hminor

theorem prime_energy (X : ℕ) :
    (∫ t in (0:ℝ)..1, ‖primeSeries X t‖ ^ 2) ≤
      Real.log 4 * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ) := by
  let n := 4*X
  have hper : Function.Periodic (primeSeries X) 1 := finiteModel_periodic _ _
  rw [DigitBox.phase_periodic_energy hper]
  exact (finiteModel_energy (primeWeight X) n).le.trans (weight_energy X)

def minorMeasure (X : ℕ) : Measure ℝ :=
  (volume.restrict (Set.Ioc (0:ℝ) 1)).restrict (GoldbachNarrowMajor.arcs (4*X) (cutoff X))ᶜ

theorem minor_measure_le (X : ℕ) : minorMeasure X ≤ volume.restrict (Set.Ioc (0:ℝ) 1) :=
  Measure.restrict_le_self

private theorem phase_neg (n : ℕ) (t : ℝ) : wave (-(n:ℝ)*t) = star (DigitBox.phase n t) := by
  exact DigitBox.wave_neg_eq_star_phase n t

theorem coefficient_eq_integral (X n : ℕ) :
    minorCoefficient X n = ∫ t, primeSeries X t ^ 2 * star (DigitBox.phase n t) ∂(minorMeasure X) := by
  unfold minorCoefficient
  rw [DigitBox.minor_indicator_integral _ (arc_measurable X)]
  simp only [minorMeasure, integrand, phase_neg]

theorem summed_minor (b : ℕ) (hb : 2 ≤ b) :
    ∃ s : ℕ, 0 < s ∧ ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (k : ℕ) (digits : Fin k → Finset ℕ),
    (∀ i, digits i ⊆ Finset.range b ∧ (digits i).card = 2) →
    let A := Fintype.piFinset digits
    ∀ T ⊆ A, ∀ p : ℝ, p.HolderConjugate ((2*s : ℕ):ℝ) →
    ∑ a ∈ T, ‖minorCoefficient X (DigitBoxPadding.value b a)‖ ≤
      (((primeBudget D X)^2) ^ (p-1) *
        (Real.log 4 * ((4*X:ℕ):ℝ) * Real.log ((4*X:ℕ):ℝ))) ^ (1/p) *
      (C * ((b:ℝ)^k)^(-1+1/100:ℝ) * ((2:ℝ)^k)^(2*s))^(1/((2*s:ℕ):ℝ)) := by
  refine DigitBoxMinorSummation.summed_minor cutoff minorCoefficient primeSeries minorMeasure b hb
    ?_ prime_energy minor_measure_le (fun X => finiteModel_continuous (primeWeight X) (4*X))
    coefficient_eq_integral
  obtain ⟨D,hD,hSup⟩ := prime_sup
  refine ⟨D,hD,?_⟩
  filter_upwards [hSup] with X hX
  exact DigitBox.restrict_minor_sup (arc_measurable X) hX

/-- All subfamilies of the digit box satisfy a uniform power saving at
every sufficiently large central-window scale below the positional ambient size. -/
theorem summed_minor_power (b : ℕ) (hb : 2 ≤ b) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (k : ℕ) (digits : Fin k → Finset ℕ),
    X ≤ b^k → (∀ i, digits i ⊆ Finset.range b ∧ (digits i).card = 2) →
    ∀ T ⊆ Fintype.piFinset digits,
    ∑ a ∈ T, ‖minorCoefficient X (DigitBoxPadding.value b a)‖ ≤
      C * (2:ℝ)^k * (X:ℝ)^(1-δ) := by
  exact DigitBoxMinorSummation.summed_minor_power cutoff minorCoefficient b
    (fun _ hX => (chosen_cutoff_bounds hX).2.1) (summed_minor b hb)

end
end DigitBoxGenuineMinor

end

section

namespace DigitBoxShell

/-- Only residue classes of divisors exceeding the cutoff contribute to
the exceptional-modulus discard. This also applies to digit boxes supported
entirely on one small residue class. -/
theorem gcd_discards_le (shell : Finset ℕ) {r : ℕ} (hr : r ≠ 0) (Y : ℝ)
    (cap : ℕ → ℝ)
    (fiber : ∀ d ∈ r.divisors, Y < d →
      ((shell.filter (fun n => d ∣ n)).card : ℝ) ≤ cap d) :
    ((shell.filter (fun n => Y < (n.gcd r : ℝ))).card : ℝ) ≤
      ∑ d ∈ r.divisors.filter (fun (d : ℕ) => Y < (d : ℝ)), cap d := by
  classical
  let D := r.divisors.filter (fun (d : ℕ) => Y < (d : ℝ))
  let S (d : ℕ) := shell.filter (fun n => d ∣ n)
  have cover : shell.filter (fun n => Y < (n.gcd r : ℝ)) ⊆ D.biUnion S := by
    intro n hn
    obtain ⟨hnS, large⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_biUnion.mpr ⟨n.gcd r, Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n r, hr⟩, large⟩,
      Finset.mem_filter.mpr ⟨hnS, Nat.gcd_dvd_left n r⟩⟩
  have natBound := (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have realBound : ((shell.filter (fun n => Y < (n.gcd r : ℝ))).card : ℝ) ≤
      ∑ d ∈ D, ((S d).card : ℝ) := by exact_mod_cast natBound
  exact realBound.trans (Finset.sum_le_sum fun d hd => fiber d
    (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)

/-- On a shell of targets, remove the exceptional-modulus set. Every remaining
target with zero full coefficient must pay the major-arc floor out of the
available minor-arc mass. -/
theorem exception_count_le {α : Type*} (shell exceptions discarded : Finset α)
    (major minor : α → ℂ) {threshold discardBound minorBudget : ℝ}
    (positive : 0 < threshold)
    (inShell : exceptions ⊆ shell)
    (cancel : ∀ n ∈ exceptions, major n + minor n = 0)
    (floorBound : ∀ n ∈ shell, n ∉ discarded → threshold ≤ ‖major n‖)
    (discards : (discarded.card : ℝ) ≤ discardBound)
    (budget : ∑ n ∈ shell, ‖minor n‖ ≤ minorBudget) :
    (exceptions.card : ℝ) ≤ discardBound + minorBudget / threshold := by
  classical
  have charge (n : α) (hn : n ∈ exceptions \ discarded) : threshold ≤ ‖minor n‖ := by
    obtain ⟨he, hd⟩ := Finset.mem_sdiff.mp hn
    have hz : major n = -minor n := eq_neg_of_add_eq_zero_left (cancel n he)
    simpa [hz] using floorBound n (inShell he) hd
  have paid : ((exceptions \ discarded).card : ℝ) ≤ minorBudget / threshold := by
    apply (le_div_iff₀ positive).mpr
    calc
      ((exceptions \ discarded).card : ℝ) * threshold =
          ∑ n ∈ exceptions \ discarded, threshold := by simp
      _ ≤ ∑ n ∈ exceptions \ discarded, ‖minor n‖ := Finset.sum_le_sum charge
      _ ≤ ∑ n ∈ shell, ‖minor n‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn => inShell (Finset.mem_sdiff.mp hn).1) (fun n _ _ => norm_nonneg _)
      _ ≤ minorBudget := budget
  have meet : ((exceptions ∩ discarded).card : ℝ) ≤ discardBound :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans discards
  have hcount := Finset.card_sdiff_add_card_inter exceptions discarded
  rw [← hcount, Nat.cast_add, add_comm]
  exact add_le_add meet paid

/-- The shell estimate in terms of congruence-fiber budgets, the minor-arc
budget and a pointwise major-arc floor away from a single modulus. -/
theorem exception_count_le_divisor_sum (shell exceptions : Finset ℕ)
    (major minor : ℕ → ℂ) {r : ℕ} (hr : r ≠ 0) (Y : ℝ)
    (cap : ℕ → ℝ) {threshold minorBudget : ℝ} (positive : 0 < threshold)
    (inShell : exceptions ⊆ shell)
    (fiber : ∀ d ∈ r.divisors, Y < d →
      ((shell.filter (fun n => d ∣ n)).card : ℝ) ≤ cap d)
    (cancel : ∀ n ∈ exceptions, major n + minor n = 0)
    (floorBound : ∀ n ∈ shell, (n.gcd r : ℝ) ≤ Y → threshold ≤ ‖major n‖)
    (budget : ∑ n ∈ shell, ‖minor n‖ ≤ minorBudget) :
    (exceptions.card : ℝ) ≤
      (∑ d ∈ r.divisors.filter (fun (d : ℕ) => Y < (d : ℝ)), cap d) +
        minorBudget / threshold := by
  refine exception_count_le shell exceptions _ major minor positive inShell cancel
    (fun n hn hnd => floorBound n hn ?_) (gcd_discards_le shell hr Y cap fiber) budget
  exact le_of_not_gt fun h => hnd (Finset.mem_filter.mpr ⟨hn, h⟩)

end DigitBoxShell

end

section

namespace DigitBox

/-- Divide the minor-arc budget by the actual coefficient floor and add
the words discarded by the spectral divisibility condition. -/
theorem combine_central_bounds {x c N D K a d B : ℝ} (hx : 1 ≤ x)
    (hc : 0 < c) (hN : 0 ≤ N) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (h : B ≤ D*N / x^d + K*N*x^(1-a)/(c*x)) :
    B ≤ (D+K/c)*N*x^(-min d a) := by
  have hx0 : 0 < x := by linarith
  have h1 : x^(-d) ≤ x^(-min d a) :=
    Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg (min_le_left _ _))
  have h2 : x^(-a) ≤ x^(-min d a) :=
    Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg (min_le_right _ _))
  apply h.trans
  calc
    _ = D*N*x^(-d) + ((K/c)*N)*x^(-a) := by
      rw [Real.rpow_sub hx0,Real.rpow_one,Real.rpow_neg hx0.le,Real.rpow_neg hx0.le]
      field_simp
    _ ≤ D*N*x^(-min d a) + ((K/c)*N)*x^(-min d a) := by
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (mul_nonneg hD hN))
        (mul_le_mul_of_nonneg_left h2 (mul_nonneg (div_nonneg hK hc.le) hN))
    _ = _ := by ring

end DigitBox

namespace DigitBoxCentralCover

open DigitBoxValues DigitBoxOfficialReduction Filter
open scoped Classical

/-- Central-window counting for a single choice of major/minor decomposition,
with positive saving from both its bad moduli and its minor coefficients. -/
theorem central_of_coefficients {b : ℕ} {d a c K D : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hc : 0 < c) (hK : 0 < K) (hD : 0 < D)
    (major minor : ℕ → ℕ → ℂ) (discard : ℕ → ℕ → Prop) [DecidableRel discard]
    (cancel : ∀ X m, exceptional m → major X m + minor X m = 0)
    (floor : ∀ᶠ X : ℕ in atTop, ∀ m, 5*X ≤ 2*m ∧ 2*m ≤ 7*X →
      Even m → ¬discard X m → c*(X:ℝ) ≤ (major X m).re)
    (discards : ∀ᶠ X : ℕ in atTop, ∀ k (f : Fin k → Finset ℕ), X ≤ b^k →
      (∀ i, f i ⊆ Finset.range b ∧ (f i).card = 2) →
      (((Fintype.piFinset f).filter (fun w => discard X (value b w))).card : ℝ) ≤
        D*(2:ℝ)^k/(X:ℝ)^d)
    (budget : ∀ᶠ X : ℕ in atTop, ∀ k (f : Fin k → Finset ℕ), X ≤ b^k →
      (∀ i, f i ⊆ Finset.range b ∧ (f i).card = 2) → ∀ T ⊆ Fintype.piFinset f,
      ∑ w ∈ T, ‖minor X (value b w)‖ ≤ K*(2:ℝ)^k*(X:ℝ)^(1-a)) :
    ∃ (η B : ℝ) (X₀ : ℕ), 0 < η ∧ 0 < B ∧ centralSaving b η B X₀ := by
  obtain ⟨X₀,hlarge⟩ := eventually_atTop.1
    ((floor.and discards).and (budget.and (eventually_ge_atTop (1:ℕ))))
  refine ⟨min d a,D+K/c,X₀,lt_min hd ha,by positivity,?_⟩
  intro k f hf X hX hXk
  obtain ⟨⟨hmajor,hdiscard⟩,hminor,hX1⟩ := hlarge X hX
  let digits (i : Fin k) := f i.val
  let A := Fintype.piFinset digits
  let T := (bad b k f).filter (fun w => 5*X ≤ 2*value b w ∧ 2*value b w ≤ 7*X)
  let Z := A.filter (fun w => discard X (value b w))
  have valid (i : Fin k) := hf i i.isLt
  have hTA : T ⊆ A := fun _ hw => (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
  have hex {w : Fin k → ℕ} (hw : w ∈ T) : exceptional (value b w) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
  have hfloor (w : Fin k → ℕ) (hw : w ∈ T) (hz : w ∉ Z) :
      c*(X:ℝ) ≤ ‖major X (value b w)‖ := by
    have hg := fun hh => hz (Finset.mem_filter.mpr ⟨hTA hw,hh⟩)
    exact (hmajor _ (Finset.mem_filter.mp hw).2 (hex hw).1 hg).trans (Complex.re_le_norm _)
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hX1
  have hx : (0:ℝ) < X := zero_lt_one.trans_le hx1
  have hcount := DigitBoxShell.exception_count_le T T Z
    (fun w => major X (value b w)) (fun w => minor X (value b w))
    (mul_pos hc hx) (fun _ h => h) (fun _ h => cancel X _ (hex h)) hfloor
    (hdiscard k digits hXk valid) (hminor k digits hXk valid T hTA)
  exact DigitBox.combine_central_bounds hx1 hc (by positivity) hD.le hK.le hcount

end DigitBoxCentralCover

end

section

namespace DigitBoxSignedEndgame

open Filter MeasureTheory DigitBoxValues DigitBoxOfficialReduction
open GoldbachWeightedException GoldbachSignedPairs
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped Classical

/-- At a Goldbach exception every pair term in the genuine prime polynomial
vanishes, and its complementary arc coefficients cancel. -/
private theorem cancel [GoldbachMajorCutoff] (X m : ℕ)
    (hm : ¬∃ i j : ℕ, i.Prime ∧ j.Prime ∧ i+j=m) :
    majorCoefficient X m + minorCoefficient X m = 0 := by
  have hp (i j : ℕ) (h : i+j=m) : primeWeight X i * primeWeight X j = 0 := by
    by_cases hi : i.Prime
    · have hj : ¬j.Prime := fun hj => hm ⟨i,j,hi,hj,h⟩
      simp [primeWeight,GoldbachMovingWindows.primeLog,hj]
    · simp [primeWeight,GoldbachMovingWindows.primeLog,hi]
  have hz := WindowBessel.ExceptionalCoefficients.zero_from_pairs (primeWeight X) m (4*X) hp
  have hf : Continuous (integrand X m) := by
    unfold integrand primeSeries GoldbachPolynomialMinor205.series GoldbachPolynomialMinor205.wave
    fun_prop
  rw [major_eq_indicator]
  exact (WindowBessel.ExceptionalCoefficients.indicator_integral_split
    (GoldbachEstermann.measurable_block_arcs (cutoff X) (4*X)) (hf.intervalIntegrable 0 1)).trans hz

theorem original : officialStatement := by
  apply DigitBoxCentralCover.original_of_central
  intro b hb
  obtain ⟨C,L,H,_M,c,hH,hc,hMajor⟩ := DigitBoxGenuineMajor.major_floor
  letI : GoldbachMajorCutoff := C
  obtain ⟨M,hDiscard⟩ := DigitBoxLargeClass.spectral_discard (b:=b) (by omega) hH L
  obtain ⟨a,K,ha,hK,hMinor⟩ := DigitBoxGenuineMinor.summed_minor_power b hb
  let d : ℝ := 1/(11*(b:ℝ))
  have hbpos : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hd : 0 < d := by dsimp [d]; positivity
  let discard (X m : ℕ) := (X:ℝ)^(81/400:ℝ) <
    (GoldbachSignedPairs.classModulus (cappedGlobalModes X L) globalLevel H m:ℝ)
  apply DigitBoxCentralCover.central_of_coefficients hd ha hc hK
    (show 0 < (2:ℝ)^(M+1) by positivity) majorCoefficient minorCoefficient discard
  · exact fun X m h => cancel X m h.2
  · filter_upwards [hMajor] with X hx
    intro m hm he hg
    exact hx.2 m (GoldbachCenterWindows.mem_centralWindow.mpr hm) he (le_of_not_gt hg)
  · filter_upwards [hDiscard] with X hx
    exact fun k f hk hf => hx k hk f (fun i => (hf i).1) (fun i => (hf i).2)
  · exact hMinor

end DigitBoxSignedEndgame

end

theorem Conjectures.Cuts.Taskc498ad5f91db46b6f87b2554 : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); have x2 : ℕ → ℕ → (ℕ → Finset ℕ) → Finset ℕ → ℂ := fun (x2 x3 : ℕ) (x4 : ℕ → Finset ℕ) (x5 : Finset ℕ) => ∫ (x6 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x7 : Fin x3, ∑ x8 ∈ x4 (↑x7 : ℕ), x1 (x8 * x2 ^ (↑x7 : ℕ)) x6) * Star.star (∑ x7 ∈ x5, x1 x7 x6); ∀ (x3 : ℕ), (2 : ℕ) ≤ x3 → ∃ (x5 : ℝ) (x6 : ℝ), (0 : ℝ) < x5 ∧ x5 < (1 : ℝ) ∧ (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ) (x8 : ℕ → Finset ℕ), (∀ x9 < x7, x8 x9 ⊆ Finset.range x3 ∧ (x8 x9).card = (2 : ℕ)) → ∀ (x10 : Finset ℕ), (∀ x11 ∈ x10, Even x11 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ x13 + x14 = x11) → ‖x2 x3 x7 x8 x10‖ ≤ x6 * (2 : ℝ) ^ x7 / ((2 : ℝ) ^ x7) ^ x5) := by
  exact DigitBoxSignedEndgame.original
