import Mathlib
import Conjectures.Goldbach.BinaryShiftExceptionUnion
import Conjectures.Cuts.Task31fe9acc26f773926db0e226

-- Local mathematical target extracted from the fourth premise of the published
-- Cut031217652ef81e752af5ab9f. This file does not assert a task assignment.
-- The exact double integral identity uses the community theorem
-- Task31fe9acc26f773926db0e226, commit 7a5f9edc3c5855adf51b41f57ae3200809b1ef34.
-- Smooth prime estimates and divisor classes use BinaryShiftExceptionUnion,
-- including adaptations from commit 95e6a12b38ad50f4ab7d1b22ef41cff1a7f82ee6.
-- That Apache-2.0 source and its analytical and arithmetic credits apply.
-- The signed floor and cutoff construction follow lines 21304-21397 and
-- 21612-21640 of that source. One common prime weight is retained on both arcs.
-- Public method observations: https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5940

-- Component BernoulliWords
section

namespace CentralWeight.BernoulliBlock

open Finset
open scoped Classical

abbrev Word (L : ℕ) := Fin L → Bool

def weight {L : ℕ} (p : ℝ) (w : Word L) : ℝ :=
  ∏ i, if w i then p else 1 - p

def value {L : ℕ} (b : ℕ) (w : Word L) : ℕ :=
  ∑ i, if w i then b ^ i.val else 0

theorem weight_nonneg {L : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (w : Word L) : 0 ≤ weight p w := by
  apply prod_nonneg
  intro i _
  split_ifs <;> linarith

theorem weight_pos {L : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (w : Word L) : 0 < weight p w := by
  apply prod_pos
  intro i _
  split_ifs <;> linarith

theorem weight_total (L : ℕ) (p : ℝ) : ∑ w : Word L, weight p w = 1 := by
  unfold weight
  calc
    _ = ∏ _i : Fin L, ∑ d : Bool, if d then p else 1-p :=
      (Fintype.prod_sum (fun (_i : Fin L) (d : Bool) => if d then p else 1-p)).symm
    _ = 1 := by simp

end CentralWeight.BernoulliBlock

end

-- Component WeightedEvenMoment
section

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace DigitBlocks.WeightedEvenMoment

noncomputable def phase (n : ℤ) (t : ℝ) : ℂ := fourier n (t : AddCircle (1 : ℝ))

lemma phase_zero (t : ℝ) : phase 0 t = 1 := by simp [phase]
lemma phase_add (n m : ℤ) (t : ℝ) : phase (n + m) t = phase n t * phase m t := by
  exact fourier_add
lemma phase_neg (n : ℤ) (t : ℝ) : phase (-n) t = conj (phase n t) := by
  exact fourier_neg
lemma phase_continuous (n : ℤ) : Continuous (phase n) := by
  unfold phase
  exact (fourier n).continuous.comp (AddCircle.continuous_mk' (1 : ℝ))

lemma phase_integral (n : ℤ) :
    (∫ t in (0 : ℝ)..1, phase n t) = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) n) 0
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at h
  simpa [phase, Pi.single_apply, eq_comm] using h

lemma phase_pair_integral (n m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase n t * conj (phase m t)) =
      if n = m then 1 else 0 := by
  simp_rw [← phase_neg, ← phase_add]
  simpa only [sub_eq_add_neg, add_neg_eq_zero] using phase_integral (n - m)

lemma square_integral {ι : Type*} [Fintype ι]
    (n : ι → ℤ) (c : ι → ℂ) :
    ((∫ t in (0 : ℝ)..1, ‖∑ i, c i * phase (n i) t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, if n i = n j then c i * conj (c j) else 0 := by
  classical
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  have hc (i j : ι) : Continuous (fun t =>
      c i * phase (n i) t * (conj (c j) * conj (phase (n j) t))) := by
    exact (continuous_const.mul (phase_continuous _)).mul
      (continuous_const.mul (continuous_star.comp (phase_continuous _)))
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ (fun j _ => hc i j)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hc i j).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro j hj
  have he : (fun t => c i * phase (n i) t * (conj (c j) * conj (phase (n j) t))) =
      (fun t => (c i * conj (c j)) * (phase (n i) t * conj (phase (n j) t))) := by
    funext t
    ring
  rw [he, intervalIntegral.integral_const_mul, phase_pair_integral]
  split_ifs <;> simp

lemma square_integral_re {ι : Type*} [Fintype ι]
    (n : ι → ℤ) (c : ι → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖∑ i, c i * phase (n i) t‖ ^ 2) =
      ∑ i, ∑ j, if n i = n j then (c i * conj (c j)).re else 0 := by
  have h := congrArg Complex.re (square_integral n c)
  simpa [apply_ite] using h

lemma square_integral_le {ι : Type*} [Fintype ι]
    (n : ι → ℤ) (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
    (∫ t in (0 : ℝ)..1, ‖∑ i, c i * phase (n i) t‖ ^ 2) ≤
      (∫ t in (0 : ℝ)..1, ‖∑ i, phase (n i) t‖ ^ 2) := by
  classical
  rw [square_integral_re]
  have h := square_integral_re n (fun _ => (1 : ℂ))
  simp only [one_mul, map_one, Complex.one_re] at h
  rw [h]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  split_ifs
  · calc
      (c i * conj (c j)).re ≤ ‖c i * conj (c j)‖ := Complex.re_le_norm _
      _ = ‖c i‖ * ‖c j‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ 1 := by nlinarith [norm_nonneg (c i), norm_nonneg (c j), hc i, hc j]
  · exact le_rfl

lemma phase_sum {ι : Type*} (S : Finset ι) (n : ι → ℤ) (t : ℝ) :
    phase (∑ i ∈ S, n i) t = ∏ i ∈ S, phase (n i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert i S hi ih => simp [hi, phase_add, ih]

lemma sum_power {ι : Type*} [Fintype ι]
    (n : ι → ℤ) (c : ι → ℂ) (s : ℕ) (t : ℝ) :
    (∑ i, c i * phase (n i) t) ^ s =
      ∑ p : Fin s → ι, (∏ a, c (p a)) * phase (∑ a, n (p a)) t := by
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.prod_mul_distrib, phase_sum]

lemma norm_even_power (z : ℂ) (s : ℕ) : ‖z‖ ^ (2 * s) = ‖z ^ s‖ ^ 2 := by
  rw [norm_pow, ← pow_mul]
  congr 1
  omega

theorem fintype_even_moment_le {ι : Type*} [Fintype ι]
    (n : ι → ℤ) (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) (s : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖∑ i, c i * phase (n i) t‖ ^ (2 * s)) ≤
      (∫ t in (0 : ℝ)..1, ‖∑ i, phase (n i) t‖ ^ (2 * s)) := by
  classical
  calc
    _ = ∫ t in (0 : ℝ)..1,
        ‖∑ p : Fin s → ι, (∏ a, c (p a)) * phase (∑ a, n (p a)) t‖ ^ 2 := by
      congr 1
      funext t
      rw [norm_even_power, sum_power]
    _ ≤ ∫ t in (0 : ℝ)..1,
        ‖∑ p : Fin s → ι, phase (∑ a, n (p a)) t‖ ^ 2 := by
      apply square_integral_le
      intro p
      exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun a _ => norm_nonneg _) (fun a _ => hc (p a)))
    _ = _ := by
      congr 1
      funext t
      have h := sum_power n (fun _ => (1 : ℂ)) s t
      simp only [one_mul, Finset.prod_const_one] at h
      rw [← h, ← norm_even_power]

theorem finset_even_moment_le (A : Finset ℕ) (w : ℕ → ℂ)
    (hw : ∀ n ∈ A, ‖w n‖ ≤ 1) (s : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖∑ n ∈ A, w n * phase (n : ℤ) t‖ ^ (2 * s)) ≤
      (∫ t in (0 : ℝ)..1, ‖∑ n ∈ A, phase (n : ℤ) t‖ ^ (2 * s)) := by
  have h := fintype_even_moment_le (ι := A) (fun n => (n.val : ℤ))
    (fun n => w n.val) (fun n => hw n.val n.property) s
  simpa only [Finset.sum_subtype A (fun _ => Iff.rfl)] using h

lemma phase_eq_exp (n : ℤ) (t : ℝ) :
    phase n t = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
  simp [phase]

theorem fintype_even_moment_eq_collisions {ι : Type*} [Fintype ι]
    (n : ι → ℤ) (s : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖∑ i, phase (n i) t‖ ^ (2 * s)) =
      ∑ p : Fin s → ι, ∑ q : Fin s → ι,
        if (∑ a, n (p a)) = ∑ a, n (q a) then (1 : ℝ) else 0 := by
  classical
  have hp (t : ℝ) :
      (∑ i, phase (n i) t) ^ s = ∑ p : Fin s → ι, phase (∑ a, n (p a)) t := by
    simpa only [one_mul, Finset.prod_const_one] using sum_power n (fun _ => 1) s t
  simp_rw [norm_even_power, hp]
  simpa only [one_mul, map_one, Complex.one_re] using
    square_integral_re (fun p : Fin s → ι => ∑ a, n (p a)) (fun _ => 1)

theorem finset_exp_even_moment_le (A : Finset ℕ) (w : ℕ → ℂ)
    (hw : ∀ n ∈ A, ‖w n‖ ≤ 1) (s : ℕ) :
    (∫ t in (0 : ℝ)..1,
      ‖∑ n ∈ A, w n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))‖ ^
        (2 * s)) ≤
    (∫ t in (0 : ℝ)..1,
      ‖∑ n ∈ A, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))‖ ^
        (2 * s)) := by
  simpa only [phase_eq_exp, Int.cast_natCast] using finset_even_moment_le A w hw s

end DigitBlocks.WeightedEvenMoment

end

-- Component CollisionMoment
section

namespace DigitCollisionMoment
open Finset MeasureTheory DigitBlocks.WeightedEvenMoment
open scoped Classical

abbrev Index (s : ℕ) := Fin s ⊕ Fin s

def sign (s : ℕ) : Index s → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)

def signedValue {ι : Type*} (f : ι → ℤ) (s : ℕ) (w : Index s → ι) : ℤ :=
  ∑ i, sign s i * f (w i)

theorem signedValue_eq {ι : Type*} (f : ι → ℤ) (s : ℕ) (w : Index s → ι) :
    signedValue f s w = (∑ i : Fin s, f (w (.inl i))) - ∑ i : Fin s, f (w (.inr i)) := by
  simp [signedValue, Fintype.sum_sum_type, sign, sub_eq_add_neg]

theorem moment_eq_signed_count {ι : Type*} [Fintype ι] (f : ι → ℤ) (s : ℕ) :
    (∫ t in (0:ℝ)..1, ‖∑ i, phase (f i) t‖^(2*s)) =
      ∑ w : Index s → ι, if signedValue f s w = 0 then (1:ℝ) else 0 := by
  classical
  rw [fintype_even_moment_eq_collisions,
    ← Fintype.sum_prod_type (fun pq : (Fin s → ι) × (Fin s → ι) =>
      if (∑ i, f (pq.1 i)) = ∑ i, f (pq.2 i) then (1:ℝ) else 0)]
  apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin s) (Fin s) ι).symm
  rintro ⟨p,q⟩
  simp only [signedValue_eq, Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr, sub_eq_zero]

theorem moment_le_cover (A : Finset ℕ) {ι : Type*} [Fintype ι]
    (f : ι → ℤ) (hcover : ∀ n : A, ∃ i, f i = (n.val:ℤ)) (s : ℕ) :
    (∫ t in (0:ℝ)..1, ‖∑ n ∈ A, phase (n:ℤ) t‖^(2*s)) ≤
      (∫ t in (0:ℝ)..1, ‖∑ i, phase (f i) t‖^(2*s)) := by
  classical
  choose lift hlift using hcover
  have hinj : Function.Injective lift := by
    intro n m he
    apply Subtype.ext
    exact_mod_cast (hlift n).symm.trans ((congrArg f he).trans (hlift m))
  let S : Finset ι := univ.image lift
  let w : ι → ℂ := fun i => if i ∈ S then 1 else 0
  have hw : ∀ i, ‖w i‖ ≤ 1 := by intro i; dsimp [w]; split_ifs <;> norm_num
  have he (t : ℝ) : (∑ i, w i*phase (f i) t) = ∑ n ∈ A, phase (n:ℤ) t := by
    calc
      _ = ∑ i ∈ S, phase (f i) t := by
        simp only [w, ite_mul, one_mul, zero_mul, ← sum_filter]
        simp
      _ = ∑ n : A, phase (n.val:ℤ) t := by
        dsimp only [S]
        rw [sum_image (fun n _ m _ h => hinj h)]
        simp only [hlift]
      _ = _ := sum_coe_sort A (fun n : ℕ => phase (n:ℤ) t)
  have h := fintype_even_moment_le f w hw s
  simpa only [he] using h

end DigitCollisionMoment

end

-- Component BinomialModeMass
section

open scoped BigOperators

namespace CentralWeight

def binomialMass (k : ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  (Nat.choose k i : ℝ) * p ^ i * (1 - p) ^ (k - i)

lemma binomialMass_nonneg (k i : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomialMass k p i := by
  unfold binomialMass
  positivity

lemma binomialMass_successor (k i : ℕ) (hi : i < k) (p : ℝ) :
    binomialMass k p (i + 1) * ((i + 1 : ℕ) : ℝ) * (1 - p) =
      binomialMass k p i * ((k - i : ℕ) : ℝ) * p := by
  have hc : (Nat.choose k (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
      (Nat.choose k i : ℝ) * ((k - i : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq k i
  have he : k - i = (k - (i + 1)) + 1 := by omega
  unfold binomialMass
  rw [he, pow_succ, pow_succ]
  calc
    _ = ((Nat.choose k (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) *
        p ^ i * p * (1 - p) ^ (k - (i + 1)) * (1 - p) := by ring
    _ = _ := by rw [hc, he]; ring

lemma binomialMass_step_up {k j i : ℕ} {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hkp : (k : ℝ) * p = j)
    (hij : i < j) (hjk : j < k) :
    binomialMass k p i ≤ binomialMass k p (i + 1) := by
  have hik : i < k := hij.trans hjk
  have hrec := binomialMass_successor k i hik p
  have hcoef : ((i + 1 : ℕ) : ℝ) * (1 - p) ≤ ((k - i : ℕ) : ℝ) * p := by
    rw [Nat.cast_sub hik.le]
    have hijR : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    push_cast
    nlinarith
  have hpos : 0 < ((i + 1 : ℕ) : ℝ) * (1 - p) := by positivity
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  calc
    _ ≤ binomialMass k p i * (((k - i : ℕ) : ℝ) * p) :=
      mul_le_mul_of_nonneg_left hcoef (binomialMass_nonneg k i hp.le hp1.le)
    _ = _ := by nlinarith [hrec]

lemma binomialMass_step_down {k j i : ℕ} {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hkp : (k : ℝ) * p = j)
    (hji : j ≤ i) (hik : i < k) :
    binomialMass k p (i + 1) ≤ binomialMass k p i := by
  have hrec := binomialMass_successor k i hik p
  have hcoef : ((k - i : ℕ) : ℝ) * p ≤ ((i + 1 : ℕ) : ℝ) * (1 - p) := by
    rw [Nat.cast_sub hik.le]
    have hjiR : (j : ℝ) ≤ i := by exact_mod_cast hji
    push_cast
    nlinarith
  have hpos : 0 < ((i + 1 : ℕ) : ℝ) * (1 - p) := by positivity
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  calc
    _ = binomialMass k p i * (((k - i : ℕ) : ℝ) * p) := by nlinarith [hrec]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcoef (binomialMass_nonneg k i hp.le hp1.le)

theorem binomialMass_mode {k j : ℕ} (hj : 0 < j) (hjk : j < k)
    (i : ℕ) (hik : i ≤ k) :
    binomialMass k ((j : ℝ) / k) i ≤ binomialMass k ((j : ℝ) / k) j := by
  let p : ℝ := (j : ℝ) / k
  have hkR : (0 : ℝ) < k := by exact_mod_cast hj.trans hjk
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hjkR : (j : ℝ) < k := by exact_mod_cast hjk
  have hp : 0 < p := div_pos hjR hkR
  have hp1 : p < 1 := (div_lt_one hkR).mpr hjkR
  have hkp : (k : ℝ) * p = j := by dsimp [p]; field_simp
  have hinc : MonotoneOn (binomialMass k p) (Set.Iic j) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Iic
    intro a ha haj ha1
    exact binomialMass_step_up hp hp1 hkp (by simpa using ha1) hjk
  have hdec : AntitoneOn (binomialMass k p) (Set.Icc j k) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Icc
    intro a ha haj ha1
    exact binomialMass_step_down hp hp1 hkp haj.1 (by simpa using ha1.2)
  by_cases hij : i ≤ j
  · exact hinc hij (by simp) hij
  · exact hdec ⟨le_rfl, hjk.le⟩ ⟨by omega, hik⟩ (by omega)

lemma binomialMass_sum (k : ℕ) (p : ℝ) :
    (∑ i ∈ Finset.range (k + 1), binomialMass k p i) = 1 := by
  have h := (add_pow p (1 - p) k).symm
  simpa [binomialMass, mul_comm, mul_left_comm, mul_assoc] using h

theorem binomial_mode_mass_lower_bound {k j : ℕ} (hj : 0 < j) (hjk : j < k) :
    ((k + 1 : ℕ) : ℝ)⁻¹ ≤
      (Nat.choose k j : ℝ) * ((j : ℝ) / k) ^ j * (1 - (j : ℝ) / k) ^ (k - j) := by
  have hm : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * binomialMass k ((j : ℝ) / k) j := by
    calc
      _ = ∑ i ∈ Finset.range (k + 1), binomialMass k ((j : ℝ) / k) i :=
        (binomialMass_sum _ _).symm
      _ ≤ ∑ _i ∈ Finset.range (k + 1), binomialMass k ((j : ℝ) / k) j :=
        Finset.sum_le_sum (fun i hi => binomialMass_mode hj hjk i (by
          have hh := Finset.mem_range.mp hi
          omega))
      _ = _ := by simp
  have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h := (div_le_iff₀ hkpos).mpr (by simpa only [mul_comm] using hm)
  simpa only [one_div, binomialMass] using h

theorem binary_word_weight {k j : ℕ} (w : Fin k → Bool) (p : ℝ)
    (hj : (Finset.univ.filter (fun i => w i = true)).card = j) :
    (∏ i : Fin k, if w i = true then p else 1 - p) = p ^ j * (1 - p) ^ (k - j) := by
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun i => w i = true)
  have hn : (Finset.univ.filter (fun i => ¬w i = true)).card = k - j := by
    rw [hj, Finset.card_univ, Fintype.card_fin] at hc
    omega
  rw [hj, hn]

end CentralWeight

end

-- Component LayerMomentRestriction
section

namespace CentralWeight.LayerMomentRestriction
open Finset MeasureTheory DigitBlocks.WeightedEvenMoment
noncomputable section

def moment {U : Type*} [Fintype U] (n : U → ℤ) (w : U → ℝ) (s : ℕ) : ℝ :=
  ∫ t in (0:ℝ)..1, ‖∑ u, (w u : ℂ)*phase (n u) t‖^(2*s)

theorem moment_eq {U : Type*} [Fintype U] (n : U → ℤ) (w : U → ℝ) (s : ℕ) :
    moment n w s = ∑ p : Fin s → U, ∑ q : Fin s → U,
      if (∑ i, n (p i)) = ∑ i, n (q i) then
        (∏ i, w (p i))*(∏ i, w (q i)) else 0 := by
  classical
  unfold moment
  simp_rw [norm_even_power, sum_power]
  rw [square_integral_re]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  split_ifs
  · rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  · rfl

theorem monotone {U : Type*} [Fintype U] (n : U → ℤ) (s : ℕ)
    {w v : U → ℝ} (h0 : ∀ i, 0 ≤ w i) (h : ∀ i, w i ≤ v i) :
    moment n w s ≤ moment n v s := by
  rw [moment_eq, moment_eq]
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro q _
  split_ifs
  · have hp (r : Fin s → U) := prod_le_prod₀ (s := (univ : Finset (Fin s)))
        (fun i _ => h0 (r i)) (fun i _ => h (r i))
    exact mul_le_mul (hp p) (hp q) (prod_nonneg (fun i _ => h0 (q i)))
      (prod_nonneg (fun i _ => (h0 (p i)).trans (h (p i))))
  · rfl

theorem scale {U : Type*} [Fintype U] (n : U → ℤ) (s : ℕ) (v : ℝ) (w : U → ℝ) :
    moment n (fun u => v*w u) s = v^(2*s)*moment n w s := by
  rw [moment_eq, moment_eq, mul_sum]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  split_ifs <;> simp [prod_mul_distrib, two_mul, pow_add] <;> ring

theorem restrict {U : Type*} [Fintype U] (n : U → ℤ) (s : ℕ) (A : Finset U)
    (w : U → ℝ) (hw : ∀ i, 0 ≤ w i) {v : ℝ} (hv : 0 ≤ v) (hA : ∀ i ∈ A, v ≤ w i) :
    v^(2*s)*(∫ t in (0:ℝ)..1, ‖∑ u ∈ A, phase (n u) t‖^(2*s)) ≤ moment n w s := by
  classical
  let ind (u : U) : ℝ := if u ∈ A then 1 else 0
  have he : moment n ind s = (∫ t in (0:ℝ)..1, ‖∑ u ∈ A, phase (n u) t‖^(2*s)) := by
    unfold moment
    congr 1
    funext t
    have hterm (u : U) : (ind u : ℂ)*phase (n u) t =
        if u ∈ A then phase (n u) t else 0 := by
      by_cases hu : u ∈ A <;> simp [ind, hu]
    simp_rw [hterm]
    simp
  rw [← he, ← scale]
  apply monotone
  · intro i
    dsimp [ind]
    split_ifs <;> simp [hv]
  · intro u
    by_cases hu : u ∈ A
    · simpa [ind,hu] using hA u hu
    · simpa [ind,hu] using hw u

end
end CentralWeight.LayerMomentRestriction

end

-- Component BernoulliCollision
section

namespace CentralWeight.BernoulliIteration
open Finset BernoulliBlock DigitCollisionMoment DigitBlocks.WeightedEvenMoment
open scoped Classical

abbrev Tuple (ι : Type*) (k : ℕ) := ι → Word k

def signature {ι : Type*} [Fintype ι] (b : ℕ) (σ : ι → ℤ) {k : ℕ} (w : Tuple ι k) : ℤ :=
  ∑ i, σ i * (value b (w i) : ℤ)

def tupleWeight {ι : Type*} [Fintype ι] {k : ℕ} (p : ℝ) (w : Tuple ι k) : ℝ :=
  ∏ i, weight p (w i)

noncomputable def count {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ℕ) (σ : ι → ℤ) (p : ℝ)
    (k : ℕ) (t : ℤ) : ℝ :=
  ∑ w : Tuple ι k, if signature b σ w = t then tupleWeight p w else 0

noncomputable def residue {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ℕ) (σ : ι → ℤ) (p : ℝ)
    (L : ℕ) (t : ℤ) : ℝ :=
  ∑ w : Tuple ι L, if signature b σ w % (b:ℤ)^L = t % (b:ℤ)^L then tupleWeight p w else 0

theorem tuple_nonneg {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ} (w : Tuple ι k) : 0 ≤ tupleWeight p w :=
  prod_nonneg (fun i _ => weight_nonneg hp hp1 (w i))

theorem tuple_total {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) (p : ℝ) :
    ∑ w : Tuple ι k, tupleWeight p w = 1 := by
  classical
  rw [show (∑ w : Tuple ι k, tupleWeight p w) = ∏ _i : ι, ∑ u : Word k, weight p u from
    (Fintype.prod_sum (fun (_i : ι) (u : Word k) => weight p u)).symm]
  simp [weight_total]

theorem count_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ℕ) (σ : ι → ℤ) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) (t : ℤ) : count b σ p k t ≤ 1 := by
  rw [← tuple_total (ι := ι) k p]
  apply sum_le_sum
  intro w _
  split_ifs
  · rfl
  · exact tuple_nonneg hp hp1 w

theorem moment_eq_count (b k s : ℕ) (p : ℝ) :
    LayerMomentRestriction.moment (fun w : Word k => (value b w : ℤ)) (weight p) s =
      count b (sign s) p k 0 := by
  rw [LayerMomentRestriction.moment_eq, count]
  let E := (Equiv.sumArrowEquivProdArrow (Fin s) (Fin s) (Word k)).symm
  rw [← Fintype.sum_prod_type (fun pq : (Fin s → Word k) × (Fin s → Word k) =>
    if (∑ i, (value b (pq.1 i) : ℤ)) = ∑ i, (value b (pq.2 i) : ℤ) then
      (∏ i, weight p (pq.1 i))*(∏ i, weight p (pq.2 i)) else 0)]
  apply Fintype.sum_equiv E
  rintro ⟨u,v⟩
  have hs : signature b (sign s) (E (u,v)) = (∑ i, (value b (u i) : ℤ)) - ∑ i, (value b (v i) : ℤ) := by
    simp [signature, Fintype.sum_sum_type, sign, E, sub_eq_add_neg]
  have hw : tupleWeight p (E (u,v)) = (∏ i, weight p (u i))*(∏ i, weight p (v i)) := by
    simp [tupleWeight, Fintype.prod_sum_type, E]
  simp only [hs,hw,sub_eq_zero]
end CentralWeight.BernoulliIteration

end

-- Component BernoulliSplit
section

open scoped BigOperators
namespace CentralWeight.BernoulliBlock

abbrev joinEquiv (r k : ℕ) : (Word r × Word k) ≃ Word (r + k) := Fin.appendEquiv r k

lemma weight_append {r k : ℕ} (p : ℝ) (u : Word r) (v : Word k) :
    weight p (Fin.append u v) = weight p u * weight p v := by
  simp only [weight, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

lemma value_append {r k : ℕ} (b : ℕ) (u : Word r) (v : Word k) :
    value b (Fin.append u v) = value b u + b ^ r * value b v := by
  simp only [value, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Fin.val_castAdd, Fin.val_natAdd, pow_add]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  cases v i <;> simp

private def digits {k : ℕ} (b : ℕ) (hb : 2 ≤ b) (w : Word k) : Fin k → Fin b :=
  fun i => ⟨if w i then 1 else 0, by cases w i <;> simp <;> omega⟩

private lemma fin_value {k : ℕ} (b : ℕ) (hb : 2 ≤ b) (w : Word k) :
    (finFunctionFinEquiv (digits b hb w) : ℕ) = value b w := by
  simp only [finFunctionFinEquiv_apply, digits, value]
  apply Finset.sum_congr rfl
  intro i hi
  cases w i <;> simp

lemma value_lt_pow {k : ℕ} (b : ℕ) (hb : 2 ≤ b) (w : Word k) : value b w < b ^ k := by
  rw [← fin_value b hb w]
  exact (finFunctionFinEquiv (digits b hb w)).isLt

lemma value_injective {k : ℕ} (b : ℕ) (hb : 2 ≤ b) : Function.Injective (@value k b) := by
  intro u v huv
  have he : finFunctionFinEquiv (digits b hb u) = finFunctionFinEquiv (digits b hb v) := by
    apply Fin.ext
    simpa only [fin_value] using huv
  have hd := finFunctionFinEquiv.injective he
  funext i
  have hh := congrArg (fun f => (f i).val) hd
  cases hu : u i <;> cases hv : v i <;> simp [digits, hu, hv] at hh ⊢

end CentralWeight.BernoulliBlock

end

-- Component IntegerCarry
section

namespace CentralWeight.IntegerCarry

theorem carry_iff {a B z t : ℤ} (hB : B ≠ 0) :
    a + B * z = t ↔ a % B = t % B ∧ z = (t - a) / B := by
  constructor
  · intro h
    have he : t - a = B * z := by linarith
    constructor
    · rw [← h]
      simp [Int.add_emod]
    · rw [he, Int.mul_ediv_cancel_left _ hB]
  · rintro ⟨hr, rfl⟩
    have hz : (t - a) % B = 0 := by rw [Int.sub_emod, ← hr]; simp
    have hd := Int.emod_add_mul_ediv (t - a) B
    rw [hz, zero_add] at hd
    linarith

end CentralWeight.IntegerCarry

end

-- Component BlockParameters
section

namespace DigitBlockParameters

open Finset Filter

theorem resonant_card (B K : ℕ) [NeZero B] (hK : 0 < K) :
    ((univ : Finset (ZMod B)).filter (fun j => B ∣ j.val * K)).card ≤ K := by
  classical
  let S := (univ : Finset (ZMod B)).filter (fun j => B ∣ j.val*K)
  let f (j : ZMod B) := j.val*K/B
  have hB : 0 < B := Nat.pos_of_ne_zero (NeZero.ne B)
  have hmap : (S : Set (ZMod B)).MapsTo f (range K) := by
    intro j _
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hB).2
    simpa only [Nat.mul_comm K B] using Nat.mul_lt_mul_of_pos_right j.val_lt hK
  have hinj : Set.InjOn f S := by
    intro u hu v hv h
    have h' := congrArg (fun t => t*B) h
    dsimp [f] at h'
    rw [Nat.div_mul_cancel (mem_filter.mp hu).2, Nat.div_mul_cancel (mem_filter.mp hv).2] at h'
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_right hK h')
  simpa using card_le_card_of_injOn f hmap hinj

theorem choose_length {b : ℕ} (hb : 2 ≤ b) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 3 ≤ L ∧ (K:ℝ)+1 ≤ ((b^L:ℕ):ℝ)^ε := by
  have hb' : 1 < (b:ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hh := (tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow hb' hε)).eventually_ge_atTop
    ((K:ℝ)+1)
  obtain ⟨L,hL,hk⟩ := (eventually_ge_atTop (3:ℕ)).and hh |>.exists
  refine ⟨L,hL,?_⟩
  push_cast
  rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity)]
  exact hk

theorem choose_copies {B : ℕ} (hB : 0 < B) {ρ : ℝ} (hρ : 0 ≤ ρ) (h1 : ρ < 1) :
    ∃ s : ℕ, 0 < s ∧ (B:ℝ)*ρ^(2*s) ≤ 1 := by
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hmix := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ)
    (show ρ^2 < 1 by nlinarith [mul_pos (sub_pos.mpr h1) (by linarith : 0 < 1+ρ)])
  have hsmall := hmix.eventually (gt_mem_nhds (one_div_pos.mpr hB'))
  obtain ⟨s,hs,hz⟩ := ((eventually_ge_atTop (1:ℕ)).and hsmall).exists
  refine ⟨s,hs,?_⟩
  rw [pow_mul,mul_comm]
  exact (le_div_iff₀ hB').mp (le_of_lt hz)

theorem single_block {B K : ℕ} (hB : 0 < B) {ρ ε : ℝ} {s : ℕ}
    (hlen : (K:ℝ)+1 ≤ (B:ℝ)^ε) (hcopies : (B:ℝ)*ρ^(2*s) ≤ 1) :
    ((K:ℝ)+(B:ℝ)*ρ^(2*s)) / B ≤ (B:ℝ)^(-1+ε) := by
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  apply (div_le_iff₀ hB').2
  calc
    _ ≤ (B:ℝ)^ε := by linarith only [hcopies,hlen]
    _ = (B:ℝ)^(-1+ε) * B := by
      rw [← Real.rpow_add_one hB'.ne', show -1+ε+1=ε by ring]

theorem discard_residual {b L : ℕ} (hb : 1 ≤ b) (hL : 0 < L) {ε : ℝ} (hε : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      ((((b^L:ℕ):ℝ)^(-1+ε))^(k/L)) ≤ C * (((b^k:ℕ):ℝ)^(-1+ε)) := by
  let R := (b:ℝ)^(-1+ε)
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have hR : 0 < R := Real.rpow_pos_of_pos (zero_lt_one.trans_le hb') _
  have hR1 : R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb' (by linarith)
  have hswitch (l : ℕ) : ((b^l:ℕ):ℝ)^(-1+ε) = R^l := by
    push_cast
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity)]
  refine ⟨(R^L)⁻¹, by positivity, fun k => ?_⟩
  rw [hswitch,hswitch,mul_comm ((R^L)⁻¹),← div_eq_mul_inv,le_div_iff₀ (pow_pos hR _),
    ← pow_mul,← pow_add]
  apply pow_le_pow_of_le_one hR.le hR1
  have hbound := Nat.lt_mul_div_succ k hL
  nlinarith only [hbound]

end DigitBlockParameters

end

-- Component BernoulliCarry
section

namespace CentralWeight.BernoulliIteration
open Finset BernoulliBlock
open scoped Classical

def appendEquiv (ι : Type*) (L k : ℕ) : Tuple ι L × Tuple ι k ≃ Tuple ι (L+k) :=
  (Equiv.arrowProdEquivProdArrow ι (fun _ => Word L) (fun _ => Word k)).symm.trans
    (Equiv.piCongrRight (fun _ => joinEquiv L k))

theorem signature_append {ι : Type*} [Fintype ι] {L k : ℕ}
    (b : ℕ) (σ : ι → ℤ) (u : Tuple ι L) (v : Tuple ι k) :
    signature b σ (appendEquiv ι L k (u,v)) =
      signature b σ u + (b:ℤ)^L*signature b σ v := by
  change (∑ i, σ i * (value b (Fin.append (u i) (v i)) : ℤ)) = _
  simp only [value_append, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, signature, mul_add,
    sum_add_distrib, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem weight_append_tuple {ι : Type*} [Fintype ι] {L k : ℕ}
    (p : ℝ) (u : Tuple ι L) (v : Tuple ι k) :
    tupleWeight p (appendEquiv ι L k (u,v)) = tupleWeight p u * tupleWeight p v := by
  change (∏ i, weight p (Fin.append (u i) (v i))) = _
  simp only [weight_append, prod_mul_distrib, tupleWeight]

theorem count_split {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ℕ} (hb : 0 < b)
    (σ : ι → ℤ) (p : ℝ) (L k : ℕ) (t : ℤ) :
    count b σ p (L+k) t = ∑ u : Tuple ι L,
      if signature b σ u % (b:ℤ)^L = t % (b:ℤ)^L then
        tupleWeight p u * count b σ p k ((t-signature b σ u)/(b:ℤ)^L) else 0 := by
  have hB : (b:ℤ)^L ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb.ne')
  unfold count
  rw [← (appendEquiv ι L k).sum_comp
    (fun w => if signature b σ w = t then tupleWeight p w else 0), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  simp_rw [signature_append, weight_append_tuple, CentralWeight.IntegerCarry.carry_iff hB]
  by_cases hr : signature b σ u % (b:ℤ)^L = t % (b:ℤ)^L
  · simp only [hr, true_and, ↓reduceIte, mul_sum, mul_ite, mul_zero]
  · simp only [hr, false_and, ↓reduceIte, sum_const_zero]

theorem count_step {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ℕ} (hb : 0 < b)
    (σ : ι → ℤ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (L k : ℕ) (t : ℤ) {C : ℝ}
    (hhi : ∀ z, count b σ p k z ≤ C) :
    count b σ p (L+k) t ≤ residue b σ p L t * C := by
  rw [count_split hb, residue, sum_mul]
  apply sum_le_sum
  intro u _
  split_ifs
  · exact mul_le_mul_of_nonneg_left (hhi _) (tuple_nonneg hp hp1 _)
  · simp

theorem count_iterate {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ℕ} (hb : 0 < b)
    (σ : ι → ℤ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ)
    {Q : ℝ} (hQ : 0 ≤ Q) (hres : ∀ t, residue b σ p L t ≤ Q) (r q : ℕ) (t : ℤ) :
    count b σ p (L*q+r) t ≤ Q^q := by
  induction q generalizing t with
  | zero => simpa using count_le_one b σ hp hp1 r t
  | succ q ih =>
    rw [show L*(q+1)+r=L+(L*q+r) by ring]
    refine (count_step hb σ hp hp1 L (L*q+r) t ih).trans ?_
    simpa [pow_succ, mul_comm] using mul_le_mul_of_nonneg_right (hres t) (pow_nonneg hQ q)

theorem all_lengths {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ℕ} (hb : 1 ≤ b)
    (σ : ι → ℤ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {L : ℕ} (hL : 0 < L)
    {ε : ℝ} (hε : ε ≤ 1)
    (hres : ∀ t, residue b σ p L t ≤ ((b^L:ℕ):ℝ)^(-1+ε)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k t, count b σ p k t ≤ C*((b^k:ℕ):ℝ)^(-1+ε) := by
  obtain ⟨C,hC,h⟩ := DigitBlockParameters.discard_residual hb hL hε
  refine ⟨C,hC,fun k t => ?_⟩
  have hcount := count_iterate (by omega : 0 < b) σ hp hp1 L
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) hres (Nat.mod k L) (k/L) t
  have hdiv : L*(k/L) + Nat.mod k L = k := Nat.div_add_mod k L
  rw [hdiv] at hcount
  exact hcount.trans (h k)

end CentralWeight.BernoulliIteration

end

-- Component BlockMass
section

namespace DigitBlockMass
open Finset

variable {B : ℕ} [NeZero B]

noncomputable def charMean (f : ZMod B → ℝ) (j : ZMod B) : ℂ :=
  ∑ x, (f x : ℂ) * ZMod.stdAddChar (x*j)

private theorem orthog (t : ZMod B) :
    ∑ j : ZMod B, ZMod.stdAddChar (t*j) = if t=0 then (B:ℂ) else 0 := by
  by_cases h : t = 0
  · simp [h]
  · simpa only [h, ite_false, AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar B h)

private theorem char_norm (t : ZMod B) : ‖ZMod.stdAddChar t‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem mean_norm_le_one (f : ZMod B → ℝ) (hf : ∀ x, 0 ≤ f x) (ht : ∑ x, f x = 1)
    (j : ZMod B) : ‖charMean f j‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans_eq ?_
  simpa only [norm_mul, char_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hf _)] using ht

theorem residue_mass {m : ℕ} (f : Fin m → ZMod B → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (ht : ∀ i, ∑ x, f i x = 1) (S : Finset (ZMod B)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hcontract : ∀ j ∉ S, ∀ i, ‖charMean (f i) j‖ ≤ ρ) (r : ZMod B) :
    (∑ w : Fin m → ZMod B, if ∑ i, w i = r then ∏ i, f i (w i) else 0) ≤
      ((S.card:ℝ) + (B:ℝ)*ρ^m) / B := by
  classical
  let M := ∑ w : Fin m → ZMod B, if ∑ i, w i = r then ∏ i, f i (w i) else 0
  have hM : 0 ≤ M := sum_nonneg (fun w _ => ite_nonneg (prod_nonneg (fun i _ => hf i (w i))) le_rfl)
  have hphase (w : Fin m → ZMod B) (j : ZMod B) :
      (∏ i, ZMod.stdAddChar (w i*j)) * ZMod.stdAddChar (-r*j) =
        ZMod.stdAddChar (((∑ i, w i)-r)*j) := by
    have hsum (T : Finset (Fin m)) :
        ZMod.stdAddChar (∑ i ∈ T, w i*j) = ∏ i ∈ T, ZMod.stdAddChar (w i*j) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert i T hi ih => simp only [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]
    rw [sub_eq_add_neg, add_mul, AddChar.map_add_eq_mul, sum_mul, hsum]
  have he (j : ZMod B) :
      (∏ i, charMean (f i) j) * ZMod.stdAddChar (-r*j) =
      ∑ w : Fin m → ZMod B, (∏ i, (f i (w i):ℂ)) * ZMod.stdAddChar (((∑ i, w i)-r)*j) := by
    simp only [charMean, Fintype.prod_sum, sum_mul, prod_mul_distrib, mul_assoc, hphase]
  have horth :
      ∑ j : ZMod B, (∏ i, charMean (f i) j) * ZMod.stdAddChar (-r*j) = (M:ℂ) * B := by
    simp_rw [he]
    rw [sum_comm]
    simp_rw [← mul_sum, orthog, sub_eq_zero]
    dsimp only [M]
    push_cast
    rw [sum_mul]
    apply sum_congr rfl
    intro w _
    split_ifs <;> simp
  have hbound (j : ZMod B) : ‖(∏ i, charMean (f i) j) * ZMod.stdAddChar (-r*j)‖ ≤
      (if j ∈ S then (1:ℝ) else 0) + ρ^m := by
    rw [norm_mul, char_norm, mul_one, norm_prod]
    by_cases hj : j ∈ S
    · rw [if_pos hj]
      have ht1 : (∏ i, ‖charMean (f i) j‖) ≤ ∏ _i : Fin m, (1:ℝ) :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => mean_norm_le_one _ (hf i) (ht i) j)
      simpa using ht1.trans (by simp; positivity : (∏ _i : Fin m, (1:ℝ)) ≤ 1+ρ^m)
    · rw [if_neg hj,zero_add]
      have htρ : (∏ i, ‖charMean (f i) j‖) ≤ ∏ _i : Fin m, ρ :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hcontract j hj i)
      simpa using htρ
  apply (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B) : 0 < (B:ℝ))).2
  calc
    _ = ‖(M:ℂ)*(B:ℂ)‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM]; simp [M]
    _ ≤ ∑ j : ZMod B, ‖(∏ i, charMean (f i) j) * ZMod.stdAddChar (-r*j)‖ := by
      rw [← horth]; apply norm_sum_le
    _ ≤ ∑ j : ZMod B, ((if j ∈ S then (1:ℝ) else 0) + ρ^m) := sum_le_sum (fun j _ => hbound j)
    _ = _ := by simp [sum_add_distrib]

theorem residue_mass_family {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ZMod B → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (ht : ∀ i, ∑ x, f i x = 1) (S : Finset (ZMod B)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hcontract : ∀ j ∉ S, ∀ i, ‖charMean (f i) j‖ ≤ ρ) (r : ZMod B) :
    (∑ w : ι → ZMod B, if ∑ i, w i = r then ∏ i, f i (w i) else 0) ≤
      ((S.card:ℝ) + (B:ℝ)*ρ^Fintype.card ι) / B := by
  classical
  let M := ∑ w : ι → ZMod B, if ∑ i, w i = r then ∏ i, f i (w i) else 0
  have hM : 0 ≤ M := sum_nonneg (fun w _ => ite_nonneg (prod_nonneg (fun i _ => hf i (w i))) le_rfl)
  have hphase (w : ι → ZMod B) (j : ZMod B) :
      (∏ i, ZMod.stdAddChar (w i*j)) * ZMod.stdAddChar (-r*j) =
        ZMod.stdAddChar (((∑ i, w i)-r)*j) := by
    have hsum (T : Finset ι) :
        ZMod.stdAddChar (∑ i ∈ T, w i*j) = ∏ i ∈ T, ZMod.stdAddChar (w i*j) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert i T hi ih => simp only [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]
    rw [sub_eq_add_neg, add_mul, AddChar.map_add_eq_mul, sum_mul, hsum]
  have he (j : ZMod B) :
      (∏ i, charMean (f i) j) * ZMod.stdAddChar (-r*j) =
      ∑ w : ι → ZMod B, (∏ i, (f i (w i):ℂ)) * ZMod.stdAddChar (((∑ i, w i)-r)*j) := by
    simp only [charMean, Fintype.prod_sum, sum_mul, prod_mul_distrib, mul_assoc, hphase]
  have horth :
      ∑ j : ZMod B, (∏ i, charMean (f i) j) * ZMod.stdAddChar (-r*j) = (M:ℂ) * B := by
    simp_rw [he]
    rw [sum_comm]
    simp_rw [← mul_sum, orthog, sub_eq_zero]
    dsimp only [M]
    push_cast
    rw [sum_mul]
    apply sum_congr rfl
    intro w _
    split_ifs <;> simp
  have hbound (j : ZMod B) : ‖(∏ i, charMean (f i) j) * ZMod.stdAddChar (-r*j)‖ ≤
      (if j ∈ S then (1:ℝ) else 0) + ρ^Fintype.card ι := by
    rw [norm_mul, char_norm, mul_one, norm_prod]
    by_cases hj : j ∈ S
    · rw [if_pos hj]
      have ht1 : (∏ i, ‖charMean (f i) j‖) ≤ ∏ _i : ι, (1:ℝ) :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => mean_norm_le_one _ (hf i) (ht i) j)
      simpa using ht1.trans (by simp; positivity : (∏ _i : ι, (1:ℝ)) ≤ 1+ρ^Fintype.card ι)
    · rw [if_neg hj,zero_add]
      have htρ : (∏ i, ‖charMean (f i) j‖) ≤ ∏ _i : ι, ρ :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hcontract j hj i)
      simpa using htρ
  apply (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B) : 0 < (B:ℝ))).2
  calc
    _ = ‖(M:ℂ)*(B:ℂ)‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM]; simp [M]
    _ ≤ ∑ j : ZMod B, ‖(∏ i, charMean (f i) j) * ZMod.stdAddChar (-r*j)‖ := by
      rw [← horth]; apply norm_sum_le
    _ ≤ ∑ j : ZMod B, ((if j ∈ S then (1:ℝ) else 0) + ρ^Fintype.card ι) := sum_le_sum (fun j _ => hbound j)
    _ = _ := by simp [sum_add_distrib]

end DigitBlockMass

end

-- Component BernoulliBlock
section

namespace CentralWeight.BernoulliBlock

open Finset
open scoped Classical

noncomputable def law (b L : ℕ) (p : ℝ) (z : ZMod (b ^ L)) : ℝ :=
  ∑ w : Word L, if (value b w : ZMod (b ^ L)) = z then weight p w else 0

theorem law_nonneg (b L : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (z : ZMod (b ^ L)) : 0 ≤ law b L p z := by
  apply sum_nonneg
  intro w _
  split_ifs
  · exact weight_nonneg hp hp1 w
  · exact le_rfl

theorem law_total (b L : ℕ) [NeZero (b ^ L)] (p : ℝ) :
    ∑ z, law b L p z = 1 := by
  unfold law
  rw [sum_comm]
  simpa using weight_total L p

theorem charMean_law (b L : ℕ) [NeZero (b ^ L)] (p : ℝ) (j : ZMod (b ^ L)) :
    DigitBlockMass.charMean (law b L p) j =
      ∑ w : Word L, (weight p w : ℂ) * ZMod.stdAddChar ((value b w : ZMod (b ^ L)) * j) := by
  unfold DigitBlockMass.charMean law
  push_cast
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_eq_single (value b w : ZMod (b ^ L))]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

theorem norm_weighted_mean_lt_one {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (ht : ∑ i, w i = 1)
    (f : ι → ℂ) (hf : ∀ i, ‖f i‖ = 1) {a c : ι} (hne : f a ≠ f c) :
    ‖∑ i, (w i : ℂ) * f i‖ < 1 := by
  have hn (i : ι) : ‖(w i : ℂ) * f i‖ = w i := by
    rw [norm_mul, hf, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw i)]
  have hs : (∑ i, ‖(w i : ℂ) * f i‖) = 1 := by simp_rw [hn]; exact ht
  have hle : ‖∑ i, (w i : ℂ) * f i‖ ≤ 1 := (norm_sum_le _ _).trans_eq hs
  refine lt_of_le_of_ne hle ?_
  intro he
  have he' : ‖∑ i, (w i : ℂ) * f i‖ = ∑ i, ‖(w i : ℂ) * f i‖ := he.trans hs.symm
  obtain ⟨z, hz⟩ := norm_sum_eq_iff_exists_smul.mp he'
  have hconst (i : ι) : f i = z := by
    have hi := hz i (mem_univ i)
    rw [hn, Complex.real_smul] at hi
    exact mul_left_cancel₀ (show (w i : ℂ) ≠ 0 by exact_mod_cast (hw i).ne') hi
  exact hne ((hconst a).trans (hconst c).symm)

theorem charMean_strict (b L : ℕ) [NeZero (b ^ L)] (hL : 0 < L)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (j : ZMod (b ^ L)) (hj : j ≠ 0) :
    ‖DigitBlockMass.charMean (law b L p) j‖ < 1 := by
  let zeroWord : Word L := fun _ => false
  let oneWord : Word L := fun i => decide (i.val = 0)
  have hv0 : value b zeroWord = 0 := by simp [value, zeroWord]
  have hv1 : value b oneWord = 1 := by
    simp only [value, oneWord, decide_eq_true_eq]
    rw [sum_eq_single (⟨0, hL⟩ : Fin L)]
    · simp
    · intro i _ hi
      have hi' : i.val ≠ 0 := fun he => hi (Fin.ext he)
      simp [hi']
    · simp
  rw [charMean_law]
  apply norm_weighted_mean_lt_one (weight p) (weight_pos hp hp1) (weight_total L p)
    (fun w => ZMod.stdAddChar ((value b w : ZMod (b ^ L)) * j))
    (fun w => by rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _) (a := zeroWord) (c := oneWord)
  rw [hv0, hv1]
  simp only [Nat.cast_zero, zero_mul, AddChar.map_zero_eq_one, Nat.cast_one, one_mul]
  intro h
  exact hj (ZMod.injective_stdAddChar (h.symm.trans (AddChar.map_zero_eq_one _).symm))

theorem continuous_mean_norm (b L : ℕ) [NeZero (b ^ L)] (j : ZMod (b ^ L)) :
    Continuous (fun p : ℝ => ‖DigitBlockMass.charMean (law b L p) j‖) := by
  have hw (w : Word L) : Continuous (fun p : ℝ => weight p w) := by
    unfold weight
    apply continuous_finsetProd
    intro i _
    split_ifs <;> fun_prop
  simp only [charMean_law]
  apply Continuous.norm
  apply continuous_finsetSum
  intro w _
  exact (Complex.continuous_ofReal.comp (hw w)).mul continuous_const

private theorem finite_uniform_bound {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, f i < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ i ∈ S, f i ≤ ρ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨max (f a) ρ, lt_max_of_lt_right hρ0,
      max_lt (hf a (Finset.mem_insert_self a S)) hρ1, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact le_max_left _ _
    · exact (hρ i hi).trans (le_max_right _ _)

theorem uniform_contraction (b L : ℕ) [NeZero (b ^ L)] (hL : 0 < L) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ p ∈ Set.Icc (1/4 : ℝ) (3/4), ∀ j : ZMod (b ^ L), j ≠ 0 →
        ‖DigitBlockMass.charMean (law b L p) j‖ ≤ ρ := by
  have hmax (j : ZMod (b ^ L)) : ∃ p ∈ Set.Icc (1/4 : ℝ) (3/4),
      ∀ q ∈ Set.Icc (1/4 : ℝ) (3/4),
        ‖DigitBlockMass.charMean (law b L q) j‖ ≤
          ‖DigitBlockMass.charMean (law b L p) j‖ :=
    isCompact_Icc.exists_isMaxOn (by exact ⟨1/2, by norm_num⟩)
      (continuous_mean_norm b L j).continuousOn
  choose p hp hmax using hmax
  obtain ⟨ρ,hρ0,hρ1,hρ⟩ := finite_uniform_bound
    (univ.filter (fun j : ZMod (b ^ L) => j ≠ 0))
    (fun j => ‖DigitBlockMass.charMean (law b L (p j)) j‖) (by
      intro j hj
      exact charMean_strict b L hL (by linarith [(hp j).1])
        (by linarith [(hp j).2]) j (mem_filter.mp hj).2)
  refine ⟨ρ,hρ0,hρ1,?_⟩
  intro q hq j hj
  exact (hmax j q hq).trans (hρ j (mem_filter.mpr ⟨mem_univ j,hj⟩))

noncomputable def signedLaw (b L : ℕ) (p : ℝ) (negative : Bool)
    (z : ZMod (b ^ L)) : ℝ :=
  ∑ w : Word L,
    if (if negative then -(value b w : ZMod (b ^ L)) else (value b w : ZMod (b ^ L))) = z
      then weight p w else 0

theorem signedLaw_nonneg (b L : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (negative : Bool) (z : ZMod (b ^ L)) : 0 ≤ signedLaw b L p negative z := by
  exact sum_nonneg (fun w _ => ite_nonneg (weight_nonneg hp hp1 w) le_rfl)

theorem signedLaw_total (b L : ℕ) [NeZero (b ^ L)] (p : ℝ) (negative : Bool) :
    ∑ z, signedLaw b L p negative z = 1 := by
  unfold signedLaw
  rw [sum_comm]
  simpa using weight_total L p

theorem charMean_signedLaw (b L : ℕ) [NeZero (b ^ L)] (p : ℝ)
    (negative : Bool) (j : ZMod (b ^ L)) :
    DigitBlockMass.charMean (signedLaw b L p negative) j =
      DigitBlockMass.charMean (law b L p) (if negative then -j else j) := by
  rw [charMean_law]
  unfold DigitBlockMass.charMean signedLaw
  push_cast
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_eq_single (if negative then -(value b w : ZMod (b ^ L)) else (value b w : ZMod (b ^ L)))]
  · cases negative <;> simp [mul_neg, neg_mul]
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

theorem exists_single_block (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ s : ℕ, 0 < s ∧
      ∀ p ∈ Set.Icc (1/4 : ℝ) (3/4),
      letI : NeZero (b ^ L) := ⟨pow_ne_zero _ (by omega)⟩
      ∀ r : ZMod (b ^ L),
        (∑ z : (Fin s ⊕ Fin s) → ZMod (b ^ L),
          if ∑ i, z i = r then
            ∏ i, signedLaw b L p (Sum.elim (fun _ => false) (fun _ => true) i) (z i)
          else 0) ≤ ((b ^ L : ℕ) : ℝ) ^ (-1 + ε) := by
  obtain ⟨L,hL,hlen⟩ := DigitBlockParameters.choose_length hb 1 hε
  have hB : 0 < b ^ L := pow_pos (by omega) _
  letI : NeZero (b ^ L) := ⟨by omega⟩
  obtain ⟨ρ,hρ0,hρ1,hρ⟩ := uniform_contraction b L (by omega)
  obtain ⟨s,hs,hcopies⟩ := DigitBlockParameters.choose_copies hB hρ0.le hρ1
  refine ⟨L,by omega,s,hs,?_⟩
  intro p hp r
  have hm := DigitBlockMass.residue_mass_family
    (fun i : Fin s ⊕ Fin s => signedLaw b L p (Sum.elim (fun _ => false) (fun _ => true) i))
    (fun _ => signedLaw_nonneg b L (by linarith [hp.1]) (by linarith [hp.2]) _)
    (fun _ => signedLaw_total b L p _) ({0} : Finset (ZMod (b ^ L))) hρ0.le
    (by
      intro j hj i
      rw [charMean_signedLaw]
      apply hρ p hp
      have hj' : j ≠ 0 := by simpa using hj
      cases i <;> simpa using hj') r
  have hn := DigitBlockParameters.single_block hB hlen hcopies
  calc
    _ ≤ (1 + (b ^ L : ℕ) * ρ ^ (2*s)) / (b ^ L : ℕ) := by
      simpa [Fintype.card_sum, Fintype.card_fin, two_mul] using hm
    _ ≤ _ := hn

end CentralWeight.BernoulliBlock

end

-- Component WeightedProductPushforward
section

namespace CentralWeight.ProductPushforward

open Finset

theorem mass_eq_weighted_sum {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid G] [Fintype G] [DecidableEq G]
    {U : ι → Type*} [∀ i, Fintype (U i)]
    (g : ∀ i, U i → G) (weight : ∀ i, U i → ℝ) (r : G) :
    (∑ z : ι → G, if ∑ i, z i = r then
      ∏ i, (∑ u : U i, if g i u = z i then weight i u else 0) else 0) =
    ∑ u : ∀ i, U i, if ∑ i, g i (u i) = r then ∏ i, weight i (u i) else 0 := by
  classical
  let vec (u : ∀ i, U i) : ι → G := fun i => g i (u i)
  have hprod (z : ι → G) :
      (∏ i, ∑ u : U i, if g i u = z i then weight i u else 0) =
      ∑ u : ∀ i, U i, if vec u = z then ∏ i, weight i (u i) else 0 := by
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro u _
    by_cases hu : vec u = z
    · subst z
      simp [vec]
    · rw [if_neg hu]
      obtain ⟨i, hi⟩ : ∃ i, g i (u i) ≠ z i := by
        by_contra! hall
        exact hu (funext hall)
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp_rw [hprod]
  have hd (z : ι → G) :
      (if ∑ i, z i = r then
        ∑ u : ∀ i, U i, if vec u = z then ∏ i, weight i (u i) else 0 else 0) =
      ∑ u : ∀ i, U i, if vec u = z then
        (if ∑ i, g i (u i) = r then ∏ i, weight i (u i) else 0) else 0 := by
    by_cases hz : ∑ i, z i = r
    · rw [if_pos hz]
      apply sum_congr rfl
      intro u _
      by_cases h : vec u = z
      · subst z
        change ∑ i, g i (u i) = r at hz
        simp only [ite_true, hz, ↓reduceIte]
      · simp [h]
    · rw [if_neg hz]
      symm
      apply sum_eq_zero
      intro u _
      by_cases h : vec u = z
      · subst z
        change ¬ ∑ i, g i (u i) = r at hz
        simp only [hz, ↓reduceIte]
      · simp [h]
  simp_rw [hd]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]

end CentralWeight.ProductPushforward

end

-- Component BernoulliLeaf
section

namespace CentralWeight.BernoulliBlock

open Finset
open scoped Classical

theorem law_mass_eq_word_mass (b L : ℕ) [NeZero (b ^ L)] (p : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (negative : ι → Bool) (r : ZMod (b ^ L)) :
    (∑ z : ι → ZMod (b ^ L), if ∑ i, z i = r then
      ∏ i, signedLaw b L p (negative i) (z i) else 0) =
    ∑ w : ι → Word L,
      if (∑ i, if negative i then -(value b (w i) : ZMod (b ^ L))
        else (value b (w i) : ZMod (b ^ L))) = r
      then ∏ i, weight p (w i) else 0 :=
  CentralWeight.ProductPushforward.mass_eq_weighted_sum
    (fun i (w : Word L) => if negative i then -(value b w : ZMod (b ^ L))
      else (value b w : ZMod (b ^ L))) (fun _ => weight p) r

theorem exists_word_block (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ s : ℕ, 0 < s ∧
      ∀ p ∈ Set.Icc (1/4 : ℝ) (3/4),
      letI : NeZero (b ^ L) := ⟨pow_ne_zero _ (by omega)⟩
      ∀ r : ZMod (b ^ L),
        (∑ w : (Fin s ⊕ Fin s) → Word L,
          if (∑ i, if Sum.elim (fun _ => false) (fun _ => true) i
              then -(value b (w i) : ZMod (b ^ L))
              else (value b (w i) : ZMod (b ^ L))) = r
            then ∏ i, weight p (w i) else 0) ≤ ((b ^ L : ℕ) : ℝ) ^ (-1 + ε) := by
  obtain ⟨L,hL,s,hs,h⟩ := exists_single_block b hb ε hε
  refine ⟨L,hL,s,hs,?_⟩
  intro p hp r
  letI : NeZero (b ^ L) := ⟨pow_ne_zero _ (by omega)⟩
  rw [← law_mass_eq_word_mass]
  exact h p hp r

end CentralWeight.BernoulliBlock

end

-- Component BernoulliResidueLeaf
section

namespace CentralWeight.BernoulliIteration

open Finset BernoulliBlock DigitCollisionMoment
open scoped Classical

theorem residue_eq_word_mass (b L s : ℕ) [NeZero (b ^ L)] (p : ℝ) (t : ℤ) :
    residue b (sign s) p L t =
      ∑ w : (Fin s ⊕ Fin s) → Word L,
        if (∑ i, if Sum.elim (fun _ => false) (fun _ => true) i
            then -(value b (w i) : ZMod (b ^ L))
            else (value b (w i) : ZMod (b ^ L))) = (t : ZMod (b ^ L))
          then ∏ i, weight p (w i) else 0 := by
  unfold residue tupleWeight
  apply sum_congr rfl
  intro w _
  have hcast : (signature b (sign s) w : ZMod (b ^ L)) =
      ∑ i, if Sum.elim (fun _ => false) (fun _ => true) i
        then -(value b (w i) : ZMod (b ^ L))
        else (value b (w i) : ZMod (b ^ L)) := by
    unfold signature
    push_cast
    apply sum_congr rfl
    intro i _
    cases i <;> simp [sign]
  have he : signature b (sign s) w % (b : ℤ)^L = t % (b : ℤ)^L ↔
      (signature b (sign s) w : ZMod (b ^ L)) = (t : ZMod (b ^ L)) := by
    rw [ZMod.intCast_eq_intCast_iff']
    simp
  simp only [he, hcast]

theorem exists_residue_block (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ s : ℕ, 0 < s ∧
      ∀ p ∈ Set.Icc (1/4 : ℝ) (3/4), ∀ t : ℤ,
        residue b (sign s) p L t ≤ ((b ^ L : ℕ) : ℝ) ^ (-1 + ε) := by
  obtain ⟨L,hL,s,hs,h⟩ := BernoulliBlock.exists_word_block b hb ε hε
  refine ⟨L,hL,s,hs,?_⟩
  intro p hp t
  letI : NeZero (b ^ L) := ⟨pow_ne_zero _ (by omega)⟩
  rw [residue_eq_word_mass]
  exact h p hp (t : ZMod (b ^ L))

end CentralWeight.BernoulliIteration

end

-- Component BernoulliLayerMoment
section

namespace CentralWeight
open Finset BernoulliBlock DigitBlocks.WeightedEvenMoment
open scoped Classical

def wordsOfWeight (k j : ℕ) : Finset (Word k) :=
  univ.filter (fun w => (univ.filter (fun i => w i = true)).card = j)

theorem conditioned_moment {k j : ℕ} (hj : 0 < j) (hjk : j < k)
    (n : Word k → ℤ) (s : ℕ) :
    (∫ t in (0:ℝ)..1, ‖∑ w ∈ wordsOfWeight k j, phase (n w) t‖^(2*s)) ≤
      ((((k+1:ℕ):ℝ)*(k.choose j:ℝ))^(2*s)) *
        LayerMomentRestriction.moment n (weight ((j:ℝ)/k)) s := by
  let p : ℝ := (j:ℝ)/k
  let v : ℝ := p^j*(1-p)^(k-j)
  let M : ℝ := ((k+1:ℕ):ℝ)*(k.choose j:ℝ)
  let I := ∫ t in (0:ℝ)..1, ‖∑ w ∈ wordsOfWeight k j, phase (n w) t‖^(2*s)
  have hk : (0:ℝ) < k := by exact_mod_cast hj.trans hjk
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := (div_le_one hk).2 (by exact_mod_cast hjk.le)
  have hv : 0 ≤ v := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) (by
    intro t ht; positivity)
  have h1 : 1 ≤ M*v := by
    have h := binomial_mode_mass_lower_bound hj hjk
    rw [← one_div] at h
    have hh := (div_le_iff₀ (show (0:ℝ) < ((k+1:ℕ):ℝ) by positivity)).mp h
    dsimp [M,v,p]
    linarith only [hh]
  have hw := LayerMomentRestriction.restrict n s (wordsOfWeight k j) (weight p)
    (weight_nonneg hp hp1) hv (fun w hw => by
      have he := binary_word_weight w p (mem_filter.mp hw).2
      exact le_of_eq he.symm)
  change I ≤ M^(2*s)*_
  calc
    I = 1^(2*s)*I := by simp
    _ ≤ (M*v)^(2*s)*I := by gcongr
    _ = M^(2*s)*(v^(2*s)*I) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (pow_nonneg hM _)

end CentralWeight

end

-- Component UniformLayerMoment
section

namespace CentralWeight
open Finset BernoulliBlock BernoulliIteration DigitCollisionMoment DigitBlocks.WeightedEvenMoment
open scoped Classical

theorem uniform_bernoulli_moment (b : ℕ) (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ s : ℕ, 0 < s ∧ ∃ K : ℝ, 0 < K ∧ ∀ p ∈ Set.Icc (1/4:ℝ) (3/4), ∀ k : ℕ,
      LayerMomentRestriction.moment (fun w : Word k => (value b w : ℤ)) (weight p) s ≤
        K*((b^k:ℕ):ℝ)^(-1+ε) := by
  obtain ⟨L,hL,s,hs,hres⟩ := exists_residue_block b hb ε hε
  obtain ⟨K,hK,hdiscard⟩ := DigitBlockParameters.discard_residual
    (by omega : 1 ≤ b) (by omega : 0 < L) hε1
  refine ⟨s,hs,K,hK,?_⟩
  intro p hp k
  obtain ⟨hp0,hp1⟩ := hp
  have h := count_iterate (by omega : 0 < b) (sign s) (by linarith : 0 ≤ p)
    (by linarith : p ≤ 1) L (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (hres p ⟨hp0,hp1⟩) (Nat.mod k L) (k/L) 0
  have hdiv : L*(k/L) + Nat.mod k L = k := Nat.div_add_mod k L
  rw [hdiv] at h
  rw [moment_eq_count]
  exact h.trans (hdiscard k)

theorem uniform_layer_moment (b : ℕ) (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ s : ℕ, 0 < s ∧ ∃ K : ℝ, 0 < K ∧ ∀ k j : ℕ, 0 < k → k ≤ 4*j → 4*j ≤ 3*k →
      (∫ t in (0:ℝ)..1, ‖∑ w ∈ wordsOfWeight k j, phase (value b w:ℤ) t‖^(2*s)) ≤
        K*((((k+1:ℕ):ℝ)*(k.choose j:ℝ))^(2*s))*((b^k:ℕ):ℝ)^(-1+ε) := by
  obtain ⟨s,hs,K,hK,h⟩ := uniform_bernoulli_moment b hb hε hε1
  refine ⟨s,hs,K,hK,?_⟩
  intro k j hk hj hj'
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hp : (j:ℝ)/k ∈ Set.Icc (1/4:ℝ) (3/4) := by
    constructor
    · apply (le_div_iff₀ hkR).2
      have h' : (k:ℝ) ≤ 4*(j:ℝ) := by exact_mod_cast hj
      linarith
    · apply (div_le_iff₀ hkR).2
      have h' : 4*(j:ℝ) ≤ 3*(k:ℝ) := by exact_mod_cast hj'
      linarith
  have hm := conditioned_moment (by omega : 0 < j) (by omega : j < k)
    (fun w : Word k => (value b w : ℤ)) s
  refine hm.trans ?_
  calc
    _ ≤ ((((k+1:ℕ):ℝ)*(k.choose j:ℝ))^(2*s)) *
        (K*((b^k:ℕ):ℝ)^(-1+ε)) :=
      mul_le_mul_of_nonneg_left (h _ hp k) (by positivity)
    _ = _ := by ring

end CentralWeight

end

-- Component BernoulliLayerEncoding
section

open Finset
open scoped BigOperators
namespace CentralWeight.BernoulliBlock

def positions {k : ℕ} (w : Word k) : Finset ℕ :=
  (univ.filter (fun i => w i = true)).image Fin.val

def ofSubset (k : ℕ) (s : Finset ℕ) : Word k := fun i => decide (i.val ∈ s)

lemma positions_ofSubset (k : ℕ) (s : Finset ℕ) (hs : s ⊆ range k) :
    positions (ofSubset k s) = s := by
  ext n
  constructor
  · intro hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    have hh := (mem_filter.mp hi).2
    simpa only [ofSubset, decide_eq_true_eq] using hh
  · intro hn
    apply mem_image.mpr
    refine ⟨⟨n, mem_range.mp (hs hn)⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    simpa only [ofSubset, decide_eq_true_eq] using hn

lemma positions_card {k : ℕ} (w : Word k) :
    (positions w).card = (univ.filter (fun i => w i = true)).card := by
  unfold positions
  exact card_image_of_injective _ Fin.val_injective

lemma value_eq_positions_sum {k : ℕ} (b : ℕ) (w : Word k) :
    value b w = ∑ i ∈ positions w, b ^ i := by
  rw [positions, sum_image (fun _ _ _ _ h => Fin.val_injective h), sum_filter]
  rfl

lemma value_ofSubset (b k : ℕ) (s : Finset ℕ) (hs : s ⊆ range k) :
    value b (ofSubset k s) = ∑ i ∈ s, b ^ i := by
  rw [value_eq_positions_sum, positions_ofSubset k s hs]

lemma ofSubset_injective {k : ℕ} {s t : Finset ℕ}
    (hs : s ⊆ range k) (ht : t ⊆ range k) (he : ofSubset k s = ofSubset k t) : s = t := by
  have h := congrArg positions he
  simpa only [positions_ofSubset k s hs, positions_ofSubset k t ht] using h

lemma weight_ofSubset (k j : ℕ) (p : ℝ) (s : Finset ℕ)
    (hs : s ∈ (range k).powersetCard j) :
    weight p (ofSubset k s) = p ^ j * (1 - p) ^ (k - j) := by
  have hcard : (univ.filter (fun i => ofSubset k s i = true)).card = j := by
    rw [← positions_card, positions_ofSubset k s (mem_powersetCard.mp hs).1]
    exact (mem_powersetCard.mp hs).2
  exact CentralWeight.binary_word_weight (ofSubset k s) p hcard

theorem layer_multiples_weight_le (b k j m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ((((range k).powersetCard j).filter (fun s => m ∣ ∑ i ∈ s, b ^ i)).card : ℝ) *
        (p ^ j * (1 - p) ^ (k - j)) ≤
      ∑ w : Word k, if m ∣ value b w then weight p w else 0 := by
  classical
  let S := ((range k).powersetCard j).filter (fun s => m ∣ ∑ i ∈ s, b ^ i)
  have hinj : Set.InjOn (ofSubset k) (S : Set (Finset ℕ)) := by
    intro s hs t ht he
    exact ofSubset_injective (mem_powersetCard.mp (mem_filter.mp hs).1).1
      (mem_powersetCard.mp (mem_filter.mp ht).1).1 he
  have hsub : S.image (ofSubset k) ⊆ (univ : Finset (Word k)).filter (fun w => m ∣ value b w) := by
    intro w hw
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hw
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [value_ofSubset b k s (mem_powersetCard.mp (mem_filter.mp hs).1).1]
    exact (mem_filter.mp hs).2
  calc
    _ = ∑ s ∈ S, weight p (ofSubset k s) := by
      rw [sum_congr rfl (fun s hs => weight_ofSubset k j p s (mem_filter.mp hs).1)]
      simp
    _ = ∑ w ∈ S.image (ofSubset k), weight p w := (sum_image hinj).symm
    _ ≤ ∑ w ∈ (univ : Finset (Word k)).filter (fun w => m ∣ value b w), weight p w :=
      sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => weight_nonneg hp hp1 w)
    _ = _ := by rw [sum_filter]

lemma positions_subset {k : ℕ} (w : Word k) : positions w ⊆ range k := by
  intro n hn
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
  exact mem_range.mpr i.isLt

@[simp] lemma val_mem_positions {k : ℕ} (w : Word k) (i : Fin k) :
    i.val ∈ positions w ↔ w i = true := by
  simp [positions, Fin.val_inj]

lemma ofSubset_positions {k : ℕ} (w : Word k) : ofSubset k (positions w) = w := by
  funext i
  simp [ofSubset]

def layerEquiv (k j : ℕ) : ((range k).powersetCard j) ≃
    {w : Word k // (univ.filter (fun i => w i = true)).card = j} where
  toFun s := ⟨ofSubset k s.val, by
    rw [← positions_card, positions_ofSubset k s.val (mem_powersetCard.mp s.property).1]
    exact (mem_powersetCard.mp s.property).2⟩
  invFun w := ⟨positions w.val, mem_powersetCard.mpr
    ⟨positions_subset w.val, (positions_card w.val).trans w.property⟩⟩
  left_inv s := Subtype.ext (positions_ofSubset k s.val (mem_powersetCard.mp s.property).1)
  right_inv w := Subtype.ext (ofSubset_positions w.val)

lemma subset_value_injective {b k : ℕ} (hb : 2 ≤ b) {s t : Finset ℕ}
    (hs : s ⊆ range k) (ht : t ⊆ range k)
    (he : (∑ i ∈ s, b ^ i) = ∑ i ∈ t, b ^ i) : s = t := by
  apply ofSubset_injective hs ht
  apply value_injective b hb
  simpa only [value_ofSubset b k s hs, value_ofSubset b k t ht] using he

lemma layer_image_card (b k j : ℕ) (hb : 2 ≤ b) :
    (((range k).powersetCard j).image (fun s => ∑ i ∈ s, b ^ i)).card = k.choose j := by
  rw [card_image_of_injOn, card_powersetCard, card_range]
  intro s hs t ht he
  exact subset_value_injective hb (mem_powersetCard.mp hs).1 (mem_powersetCard.mp ht).1 he

end CentralWeight.BernoulliBlock

end

-- Component SmoothMinorInputs
section

namespace DigitSmoothMinor
open Finset Set Filter MeasureTheory
open GoldbachSmoothWindow GoldbachPrincipalSeries GoldbachWeightedException
open GoldbachPolynomialMinor205 (series wave scale representations)
open GoldbachMovingWindows (primeLog primeLog_energy)
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped Topology

noncomputable section
variable [GoldbachMajorCutoff]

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

private theorem weight_energy (X : ℕ) :
    (∑ k ∈ Finset.range (4 * X + 1), (primeWeight X k)^2) ≤
      Real.log 4 * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ) := by
  refine (Finset.sum_le_sum (g := fun k => (primeLog k)^2) fun k _ => ?_).trans (primeLog_energy (4 * X))
  obtain ⟨hl, hu⟩ := weight_range ((k : ℝ) / (X : ℝ))
  rw [primeWeight, mul_pow]
  have hw : (scaledWeight (X : ℝ) (k : ℝ)) ^ 2 ≤ 1 := by
    simpa only [scaledWeight, one_pow] using pow_le_pow_left₀ hl hu 2
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (sq_nonneg (primeLog k))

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

private theorem integrand_continuous (X m : ℕ) : Continuous (integrand X m) := by
  unfold integrand primeSeries series wave
  fun_prop

theorem coefficients_cancel {X m : ℕ} (hm : representations m = 0) :
    majorCoefficient X m + minorCoefficient X m = 0 := by
  have hpairs (i j : ℕ) (he : i + j = m) : primeWeight X i * primeWeight X j = 0 := by
    have hn : ¬ (i.Prime ∧ j.Prime) := by
      intro h
      have hf : i ∈ (Finset.range (m + 1)).filter (fun p => p.Prime ∧ (m - p).Prime) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h.1, ?_⟩
        rw [show m - i = j by omega]
        exact h.2
      exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨i, hf⟩)) hm
    by_cases hi : i.Prime
    · have hj : ¬ j.Prime := fun h => hn ⟨hi, h⟩
      simp [primeWeight, primeLog, hj]
    · simp [primeWeight, primeLog, hi]
  have hz : (∫ t in (0 : ℝ)..1, integrand X m t) = 0 :=
    WindowBessel.ExceptionalCoefficients.zero_from_pairs (primeWeight X) m (4 * X) hpairs
  rw [major_eq_indicator]
  exact (WindowBessel.ExceptionalCoefficients.indicator_integral_split
    (arc_measurable X) ((integrand_continuous X m).intervalIntegrable 0 1)).trans hz

theorem energy (X : ℕ) :
    (∫ t in (0:ℝ)..1, ‖primeSeries X t‖ ^ 2) ≤
    Real.log 4 * ((4*X:ℕ):ℝ) * Real.log ((4*X:ℕ):ℝ) := by
  have h := Conjectures.Goldbach.ContinuousParseval (4*X) (primeWeight X)
  exact h.le.trans (weight_energy X)

theorem minor_supremum :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ t ∈ Set.Icc (0:ℝ) 1, t ∉ GoldbachNarrowMajor.arcs (4*X) (cutoff X) →
      ‖primeSeries X t‖ ≤ D * (100000 * (Real.log ((4*X:ℕ):ℝ)) ^ 4 *
        scale (4*X) (cutoff X)) := by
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

theorem scale_bound {n P : ℕ} (hn : 1 ≤ (n:ℝ)) (hP : (n:ℝ)^(1/5:ℝ) ≤ P) :
    scale n P ≤ 2 * (n:ℝ)^(9/10:ℝ) := by
  have hpos : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have hs := Real.sqrt_le_sqrt hP
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show (1/5:ℝ)*(1/2)=1/10 by norm_num] at hs
  have hden : 0 < Real.sqrt P := (Real.rpow_pos_of_pos hpos (1/10:ℝ)).trans_le hs
  have hfirst : (n:ℝ) / Real.sqrt P ≤ (n:ℝ)^(9/10:ℝ) := by
    apply (div_le_iff₀ hden).2
    calc
      _ = (n:ℝ)^(9/10:ℝ) * (n:ℝ)^(1/10:ℝ) := by rw [← Real.rpow_add hpos]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have hsecond := Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (4/5:ℝ) ≤ 9/10)
  change (n:ℝ)/Real.sqrt P + (n:ℝ)^(4/5:ℝ) ≤ _
  linarith

theorem log_le_power {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ) ≤ (n:ℝ)^a := by
  have h := ((isLittleO_log_rpow_atTop ha).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [h] with n hn
  simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg n),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a), one_mul] using hn

theorem minor_power :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ t ∈ Set.Icc (0:ℝ) 1, t ∉ GoldbachNarrowMajor.arcs (4*X) (cutoff X) →
      ‖primeSeries X t‖ ≤ D * ((4*X:ℕ):ℝ)^(19/20:ℝ) := by
  obtain ⟨D,hD,hU⟩ := minor_supremum
  obtain ⟨N,hN⟩ := eventually_atTop.mp (log_le_power (by norm_num : (0:ℝ) < 1/80))
  refine ⟨200000*D, by positivity, ?_⟩
  filter_upwards [hU,eventually_ge_atTop (max N (2^200:ℕ))] with X hU hX
  intro t ht hminor
  let n := 4*X
  have hbig : 2^200 ≤ n := by dsimp [n]; have := (le_max_right N (2^200:ℕ)).trans hX; omega
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnpos : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have hlog := hN n (by dsimp [n]; have := (le_max_left N (2^200:ℕ)).trans hX; omega)
  have hp := pow_le_pow_left₀ (Real.log_natCast_nonneg n) hlog 4
  rw [← Real.rpow_mul_natCast hnpos.le, show (1/80:ℝ)*(4:ℕ)=1/20 by norm_num] at hp
  have hscale := scale_bound hn (chosen_cutoff_bounds (X:=X) hbig).2.1
  have hs : 0 ≤ scale n (cutoff X) := by unfold scale; positivity
  calc
    _ ≤ D * (100000 * (Real.log (n:ℝ))^4 * scale n (cutoff X)) := hU t ht hminor
    _ ≤ D * (100000 * (n:ℝ)^(1/20:ℝ) * (2*(n:ℝ)^(9/10:ℝ))) := by gcongr
    _ = 200000*D*((n:ℝ)^(1/20:ℝ)*(n:ℝ)^(9/10:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hnpos, show (1/20:ℝ) + 9/10 = 19/20 by norm_num]

end
end DigitSmoothMinor

end

-- Component ExceptionTest
section

namespace DigitExceptionTest

open Finset MeasureTheory

theorem count_le_minor_sum {ι : Type*} (E : Finset ι) (major minor : ι → ℂ) {H : ℝ}
    (hcancel : ∀ n ∈ E, major n + minor n = 0)
    (hfloor : ∀ n ∈ E, H ≤ (major n).re) :
    (E.card : ℝ) * H ≤ ‖∑ n ∈ E, minor n‖ := by
  have hneg : ∑ n ∈ E, minor n = -(∑ n ∈ E, major n) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl (fun n hn => ?_)
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hcancel n hn)
  rw [hneg, norm_neg]
  calc
    _ = ∑ _ ∈ E, H := by simp
    _ ≤ ∑ n ∈ E, (major n).re := sum_le_sum hfloor
    _ = (∑ n ∈ E, major n).re := (Complex.re_sum ..).symm
    _ ≤ _ := (le_abs_self _).trans (Complex.abs_re_le_norm _)

theorem sum_coefficients_eq_test {ι α : Type*} [MeasurableSpace α]
    (μ : Measure α) (E : Finset ι) (P : α → ℂ) (e : ι → α → ℂ)
    (h : ∀ n ∈ E, Integrable (fun t => P t ^ 2 * e n t) μ) :
    (∑ n ∈ E, ∫ t, P t ^ 2 * e n t ∂μ) =
      ∫ t, P t ^ 2 * (∑ n ∈ E, e n t) ∂μ := by
  rw [← integral_finsetSum E h]
  simp only [mul_sum]

theorem count_le_test_integral {ι α : Type*} [MeasurableSpace α]
    (μ : Measure α) (E : Finset ι) (P : α → ℂ) (e : ι → α → ℂ)
    (major : ι → ℂ) {H : ℝ}
    (hint : ∀ n ∈ E, Integrable (fun t => P t ^ 2 * e n t) μ)
    (hcancel : ∀ n ∈ E, major n + (∫ t, P t ^ 2 * e n t ∂μ) = 0)
    (hfloor : ∀ n ∈ E, H ≤ (major n).re) :
    (E.card : ℝ) * H ≤ ‖∫ t, P t ^ 2 * (∑ n ∈ E, e n t) ∂μ‖ := by
  rw [← sum_coefficients_eq_test μ E P e hint]
  exact count_le_minor_sum E major _ hcancel hfloor

end DigitExceptionTest

end

-- Component MinorArcHolder
section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace DigitBlocks.MinorArcHolder

theorem holder_sup_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q U : ℝ} (hpq : p.HolderConjugate q) (hU : 0 ≤ U)
    (P F J : α → ℂ) (hP : AEStronglyMeasurable P μ)
    (hP2 : Integrable (fun x => ‖P x‖ ^ 2) μ)
    (hF : MemLp F (ENNReal.ofReal p) μ)
    (hPsup : ∀ᵐ x ∂μ, ‖P x‖ ≤ U)
    (hJ : ∀ᵐ x ∂μ, ‖J x‖ ≤ ‖P x‖ ^ 2 * ‖F x‖) :
    ‖∫ x, J x ∂μ‖ ≤
      (∫ x, ‖F x‖ ^ p ∂μ) ^ (1 / p) *
      (∫ x, ‖P x‖ ^ 2 ∂μ) ^ (1 / q) * U ^ (2 / p) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  let f : α → ℝ := fun x => ‖F x‖
  let g : α → ℝ := fun x => ‖P x‖ ^ (2 / q)
  have hg_nonneg (x : α) : 0 ≤ g x := Real.rpow_nonneg (norm_nonneg _) _
  have hg_meas : AEStronglyMeasurable g μ :=
    (hP.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hg_power (x : α) : ‖g x‖ ^ q = ‖P x‖ ^ 2 := by
    rw [Real.norm_of_nonneg (hg_nonneg x)]
    dsimp [g]
    rw [← Real.rpow_mul (norm_nonneg _)]
    have he : 2 / q * q = 2 := by field_simp [hpq.symm.pos.ne']
    rw [he, Real.rpow_two]
  have hg : MemLp g (ENNReal.ofReal q) μ := by
    rw [← integrable_norm_rpow_iff hg_meas (by simp [hpq.symm.pos]) (by simp)]
    simpa only [ENNReal.toReal_ofReal hpq.symm.nonneg, hg_power] using hP2
  have hf : MemLp f (ENNReal.ofReal p) μ := hF.norm
  let : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    hpq.ennrealOfReal
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall (fun x => norm_nonneg (F x)))
    (Eventually.of_forall hg_nonneg) hf hg
  have hgp : (fun x => g x ^ q) = (fun x => ‖P x‖ ^ 2) := by
    funext x
    simpa only [Real.norm_of_nonneg (hg_nonneg x)] using hg_power x
  rw [hgp] at hholder
  have hexp : 2 / p + 2 / q = 2 := by
    simp only [div_eq_mul_inv]
    nlinarith [hpq.inv_add_inv_eq_one]
  have hdom : ∀ᵐ x ∂μ, ‖J x‖ ≤ U ^ (2 / p) * (f x * g x) := by
    filter_upwards [hPsup, hJ] with x hx hxJ
    have hsplit : ‖P x‖ ^ 2 = ‖P x‖ ^ (2 / p) * g x := by
      dsimp [g]
      rw [← Real.rpow_add' (norm_nonneg _) (by linarith [hexp]), hexp, Real.rpow_two]
    calc
      ‖J x‖ ≤ ‖P x‖ ^ 2 * ‖F x‖ := hxJ
      _ = (‖P x‖ ^ (2 / p)) * (f x * g x) := by rw [hsplit]; dsimp [f]; ring
      _ ≤ U ^ (2 / p) * (f x * g x) := by
        apply mul_le_mul_of_nonneg_right
        · exact Real.rpow_le_rpow (norm_nonneg _) hx (by positivity)
        · exact mul_nonneg (norm_nonneg _) (hg_nonneg _)
  calc
    ‖∫ x, J x ∂μ‖ ≤ ∫ x, U ^ (2 / p) * (f x * g x) ∂μ :=
      norm_integral_le_of_norm_le (hfg.const_mul _) hdom
    _ = U ^ (2 / p) * ∫ x, f x * g x ∂μ := integral_const_mul _ _
    _ ≤ U ^ (2 / p) * ((∫ x, ‖F x‖ ^ p ∂μ) ^ (1 / p) *
        (∫ x, ‖P x‖ ^ 2 ∂μ) ^ (1 / q)) := by
      exact mul_le_mul_of_nonneg_left hholder (Real.rpow_nonneg hU _)
    _ = _ := by ring

theorem even_moment_sup_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : ℕ) (hs : 1 ≤ s) {U V W : ℝ} (hU : 0 ≤ U)
    (P F J : α → ℂ) (hP : AEStronglyMeasurable P μ)
    (hF : AEStronglyMeasurable F μ)
    (hP2 : Integrable (fun x => ‖P x‖ ^ 2) μ)
    (hF2s : Integrable (fun x => ‖F x‖ ^ (2 * s)) μ)
    (hPsup : ∀ᵐ x ∂μ, ‖P x‖ ≤ U)
    (hV : (∫ x, ‖P x‖ ^ 2 ∂μ) ≤ V)
    (hW : (∫ x, ‖F x‖ ^ (2 * s) ∂μ) ≤ W)
    (hJ : ∀ᵐ x ∂μ, ‖J x‖ ≤ ‖P x‖ ^ 2 * ‖F x‖) :
    ‖∫ x, J x ∂μ‖ ≤
      W ^ (1 / (2 * (s : ℝ))) * V ^ (1 - 1 / (2 * (s : ℝ))) * U ^ (1 / (s : ℝ)) := by
  have hsR : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  let p : ℝ := 2 * (s : ℝ)
  let q : ℝ := Real.conjExponent p
  have hp1 : 1 < p := by dsimp [p]; linarith
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hpc : p = ((2 * s : ℕ) : ℝ) := by dsimp [p]; push_cast; rfl
  have hFmem : MemLp F (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff hF (by simp [hp0]) (by simp)]
    rw [ENNReal.toReal_ofReal hp0.le]
    simpa only [hpc, Real.rpow_natCast] using hF2s
  have hraw := holder_sup_bound hpq hU P F J hP hP2 hFmem hPsup hJ
  have hW' : (∫ x, ‖F x‖ ^ p ∂μ) ≤ W := by
    simpa only [hpc, Real.rpow_natCast] using hW
  have hP0 : 0 ≤ ∫ x, ‖P x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hF0 : 0 ≤ ∫ x, ‖F x‖ ^ p ∂μ :=
    integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hW0 : 0 ≤ W := hF0.trans hW'
  have hV0 : 0 ≤ V := hP0.trans hV
  have hbound : (∫ x, ‖F x‖ ^ p ∂μ) ^ (1 / p) *
      (∫ x, ‖P x‖ ^ 2 ∂μ) ^ (1 / q) * U ^ (2 / p) ≤
      W ^ (1 / p) * V ^ (1 / q) * U ^ (2 / p) := by
    have hq0 := hpq.symm.pos
    gcongr
  have heq : 1 / q = 1 - 1 / p := by
    simpa only [one_div] using hpq.one_sub_inv.symm
  have heu : 2 / p = 1 / (s : ℝ) := by
    dsimp [p]
    field_simp
  simpa only [heq, heu, p] using hraw.trans hbound

theorem small_arc_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (M : Set α) (s : ℕ) (hs : 1 ≤ s) {U V W : ℝ} (hU : 0 ≤ U)
    (P F J : α → ℂ) (hP : AEStronglyMeasurable P μ)
    (hF : AEStronglyMeasurable F μ)
    (hP2 : Integrable (fun x => ‖P x‖ ^ 2) μ)
    (hF2s : Integrable (fun x => ‖F x‖ ^ (2 * s)) μ)
    (hPsup : ∀ᵐ x ∂μ.restrict M, ‖P x‖ ≤ U)
    (hV : (∫ x, ‖P x‖ ^ 2 ∂μ) ≤ V)
    (hW : (∫ x, ‖F x‖ ^ (2 * s) ∂μ) ≤ W)
    (hJ : ∀ᵐ x ∂μ.restrict M, ‖J x‖ ≤ ‖P x‖ ^ 2 * ‖F x‖) :
    ‖∫ x in M, J x ∂μ‖ ≤
      W ^ (1 / (2 * (s : ℝ))) * V ^ (1 - 1 / (2 * (s : ℝ))) * U ^ (1 / (s : ℝ)) := by
  apply even_moment_sup_bound s hs hU P F J hP.restrict hF.restrict
    (hP2.mono_measure Measure.restrict_le_self)
    (hF2s.mono_measure Measure.restrict_le_self) hPsup
  · exact (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (fun _ => sq_nonneg _)) hP2).trans hV
  · exact (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (fun _ => pow_nonneg (norm_nonneg _) _)) hF2s).trans hW
  · exact hJ

theorem small_arc_square_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (M : Set α) (s : ℕ) (hs : 1 ≤ s) {U V W : ℝ} (hU : 0 ≤ U)
    (P F : α → ℂ) (hP : AEStronglyMeasurable P μ)
    (hF : AEStronglyMeasurable F μ)
    (hP2 : Integrable (fun x => ‖P x‖ ^ 2) μ)
    (hF2s : Integrable (fun x => ‖F x‖ ^ (2 * s)) μ)
    (hPsup : ∀ᵐ x ∂μ.restrict M, ‖P x‖ ≤ U)
    (hV : (∫ x, ‖P x‖ ^ 2 ∂μ) ≤ V)
    (hW : (∫ x, ‖F x‖ ^ (2 * s) ∂μ) ≤ W) :
    ‖∫ x in M, P x ^ 2 * F x ∂μ‖ ≤
      W ^ (1 / (2 * (s : ℝ))) * V ^ (1 - 1 / (2 * (s : ℝ))) * U ^ (1 / (s : ℝ)) := by
  apply small_arc_bound M s hs hU P F _ hP hF hP2 hF2s hPsup hV hW
  exact Eventually.of_forall (fun x => by simp only [norm_mul, norm_pow]; exact le_rfl)

theorem small_arc_square_conj_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (M : Set α) (s : ℕ) (hs : 1 ≤ s) {U V W : ℝ} (hU : 0 ≤ U)
    (P F : α → ℂ) (hP : AEStronglyMeasurable P μ)
    (hF : AEStronglyMeasurable F μ)
    (hP2 : Integrable (fun x => ‖P x‖ ^ 2) μ)
    (hF2s : Integrable (fun x => ‖F x‖ ^ (2 * s)) μ)
    (hPsup : ∀ᵐ x ∂μ.restrict M, ‖P x‖ ≤ U)
    (hV : (∫ x, ‖P x‖ ^ 2 ∂μ) ≤ V)
    (hW : (∫ x, ‖F x‖ ^ (2 * s) ∂μ) ≤ W) :
    ‖∫ x in M, P x ^ 2 * (starRingEnd ℂ) (F x) ∂μ‖ ≤
      W ^ (1 / (2 * (s : ℝ))) * V ^ (1 - 1 / (2 * (s : ℝ))) * U ^ (1 / (s : ℝ)) := by
  apply small_arc_bound M s hs hU P F _ hP hF hP2 hF2s hPsup hV hW
  exact Eventually.of_forall (fun x => by
    simp only [norm_mul, norm_pow, Complex.norm_conj]; exact le_rfl)

end DigitBlocks.MinorArcHolder

end

-- Component CentralMinorTransfer
section

open Finset Set MeasureTheory Filter
open scoped BigOperators ComplexConjugate

namespace DigitCentralMinor
open GoldbachWeightedException
open GoldbachPolynomialMinor205 (series wave representations)
open DigitBlocks.WeightedEvenMoment
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

noncomputable section

def unitMeasure : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
def smallArcs [GoldbachMajorCutoff] (Y : ℕ) : Set ℝ := (GoldbachNarrowMajor.arcs (4 * Y) (cutoff Y))ᶜ

def digitSeries (A : Finset ℕ) (t : ℝ) : ℂ := ∑ n ∈ A, wave ((n : ℝ) * t)
def negativeTest (E : Finset ℕ) (t : ℝ) : ℂ := ∑ n ∈ E, wave (-(n : ℝ) * t)
def moment (A : Finset ℕ) (s : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖digitSeries A t‖ ^ (2 * s)

lemma unit_integral {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (f : ℝ → B) :
    (∫ t, f t ∂unitMeasure) = ∫ t in (0 : ℝ)..1, f t := by
  exact (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm

lemma smallArcs_measurable [GoldbachMajorCutoff] (Y : ℕ) : MeasurableSet (smallArcs Y) :=
  (GoldbachEstermann.measurable_block_arcs (cutoff Y) (4 * Y)).compl

lemma wave_nat (n : ℕ) (t : ℝ) : wave ((n : ℝ) * t) = phase (n : ℤ) t := by
  rw [phase_eq_exp]
  unfold wave
  congr 1
  push_cast
  ring

lemma wave_neg_nat (n : ℕ) (t : ℝ) : wave (-(n : ℝ) * t) = conj (phase (n : ℤ) t) := by
  rw [← phase_neg, phase_eq_exp]
  unfold wave
  congr 1
  push_cast
  ring

lemma negativeTest_eq_conj (E : Finset ℕ) (t : ℝ) :
    negativeTest E t = conj (digitSeries E t) := by
  simp only [negativeTest, digitSeries, wave_neg_nat, wave_nat, map_sum]

lemma digitSeries_continuous (A : Finset ℕ) : Continuous (digitSeries A) := by
  unfold digitSeries wave
  fun_prop

lemma negativeTest_continuous (E : Finset ℕ) : Continuous (negativeTest E) := by
  unfold negativeTest wave
  fun_prop

lemma primeSeries_continuous (Y : ℕ) : Continuous (primeSeries Y) := by
  unfold primeSeries series wave
  fun_prop

lemma subset_moment_le {E A : Finset ℕ} (hEA : E ⊆ A) (s : ℕ) :
    moment E s ≤ moment A s := by
  classical
  let w : ℕ → ℂ := fun n => if n ∈ E then 1 else 0
  have hw (n : ℕ) (_hn : n ∈ A) : ‖w n‖ ≤ 1 := by
    dsimp [w]
    split_ifs <;> norm_num
  have he (t : ℝ) : (∑ n ∈ A, w n * phase (n : ℤ) t) =
      ∑ n ∈ E, phase (n : ℤ) t := by
    symm
    calc
      _ = ∑ n ∈ E, w n * phase (n : ℤ) t := by
        apply Finset.sum_congr rfl
        intro n hn
        simp [w, hn]
      _ = _ := Finset.sum_subset hEA (fun n _ hn => by simp [w, hn])
  have h := finset_even_moment_le A w hw s
  simpa only [moment, digitSeries, wave_nat, he] using h

lemma negative_moment_le {E A : Finset ℕ} (hEA : E ⊆ A) (s : ℕ) :
    (∫ t, ‖negativeTest E t‖ ^ (2 * s) ∂unitMeasure) ≤ moment A s := by
  rw [unit_integral]
  simp_rw [negativeTest_eq_conj, Complex.norm_conj]
  exact subset_moment_le hEA s

lemma minorCoefficient_eq [GoldbachMajorCutoff] (Y n : ℕ) :
    minorCoefficient Y n =
      ∫ t in smallArcs Y, primeSeries Y t ^ 2 * wave (-(n : ℝ) * t) ∂unitMeasure := by
  unfold minorCoefficient
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  change (∫ t, (smallArcs Y).indicator (integrand Y n) t ∂unitMeasure) = _
  rw [integral_indicator (smallArcs_measurable Y)]
  rfl

theorem bad_targets_bound [GoldbachMajorCutoff] (Y : ℕ) (A E : Finset ℕ) (hEA : E ⊆ A)
    (s : ℕ) (hs : 1 ≤ s) {H U V W : ℝ} (hU : 0 ≤ U)
    (hbad : ∀ n ∈ E, representations n = 0)
    (hmajor : ∀ n ∈ E, H ≤ (majorCoefficient Y n).re)
    (hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ smallArcs Y → ‖primeSeries Y t‖ ≤ U)
    (henergy : (∫ t in (0 : ℝ)..1, ‖primeSeries Y t‖ ^ 2) ≤ V)
    (hmoment : moment A s ≤ W) :
    (E.card : ℝ) * H ≤
      W ^ (1 / (2 * (s : ℝ))) * V ^ (1 - 1 / (2 * (s : ℝ))) * U ^ (1 / (s : ℝ)) := by
  have hP := primeSeries_continuous Y
  have hF := negativeTest_continuous E
  have hP2 : Integrable (fun t => ‖primeSeries Y t‖ ^ 2) unitMeasure :=
    ((hP.norm.pow 2).intervalIntegrable 0 1).1
  have hF2s : Integrable (fun t => ‖negativeTest E t‖ ^ (2 * s)) unitMeasure :=
    ((hF.norm.pow (2 * s)).intervalIntegrable 0 1).1
  have hsupa : ∀ᵐ t ∂unitMeasure.restrict (smallArcs Y), ‖primeSeries Y t‖ ≤ U := by
    rw [unitMeasure, Measure.restrict_restrict (smallArcs_measurable Y)]
    filter_upwards [ae_restrict_mem ((smallArcs_measurable Y).inter measurableSet_Ioc)] with t ht
    exact hsup t ⟨ht.2.1.le, ht.2.2⟩ ht.1
  have hupper := DigitBlocks.MinorArcHolder.small_arc_square_bound
    (μ := unitMeasure) (smallArcs Y) s hs hU (primeSeries Y) (negativeTest E)
    hP.aestronglyMeasurable hF.aestronglyMeasurable hP2 hF2s hsupa
    (by simpa only [unit_integral] using henergy) ((negative_moment_le hEA s).trans hmoment)
  have hint (n : ℕ) (_hn : n ∈ E) :
      Integrable (fun t => primeSeries Y t ^ 2 * wave (-(n : ℝ) * t))
        (unitMeasure.restrict (smallArcs Y)) := by
    have hc : Continuous (fun t => primeSeries Y t ^ 2 * wave (-(n : ℝ) * t)) := by
      unfold primeSeries series wave
      fun_prop
    have hi : Integrable (fun t => primeSeries Y t ^ 2 * wave (-(n : ℝ) * t)) unitMeasure :=
      (hc.intervalIntegrable (μ := volume) 0 1).1
    exact Integrable.mono_measure hi Measure.restrict_le_self
  have hcancel (n : ℕ) (hn : n ∈ E) : majorCoefficient Y n +
      (∫ t, primeSeries Y t ^ 2 * wave (-(n : ℝ) * t)
        ∂unitMeasure.restrict (smallArcs Y)) = 0 := by
    rw [← minorCoefficient_eq]
    exact DigitSmoothMinor.coefficients_cancel (hbad n hn)
  have hlower := DigitExceptionTest.count_le_test_integral
    (unitMeasure.restrict (smallArcs Y)) E (primeSeries Y)
    (fun n t => wave (-(n : ℝ) * t)) (majorCoefficient Y) hint hcancel hmajor
  exact hlower.trans hupper

end
end DigitCentralMinor

end

-- Component IntegerLayerMoment
section

namespace CentralWeight
open Finset BernoulliBlock DigitBlocks.WeightedEvenMoment
open scoped Classical

def positionValues (b k j : ℕ) : Finset ℕ :=
  ((range k).powersetCard j).image (fun S => ∑ i ∈ S, b^i)

theorem positionValues_eq (b k j : ℕ) :
    positionValues b k j = (wordsOfWeight k j).image (value b) := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hn
    refine mem_image.mpr ⟨ofSubset k S,mem_filter.mpr ⟨mem_univ _,?_⟩,
      value_ofSubset b k S (mem_powersetCard.mp hS).1⟩
    rw [← positions_card, positions_ofSubset k S (mem_powersetCard.mp hS).1]
    exact (mem_powersetCard.mp hS).2
  · intro hn
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hn
    refine mem_image.mpr ⟨positions w, mem_powersetCard.mpr ⟨?_,?_⟩,
      (value_eq_positions_sum b w).symm⟩
    · intro i hi
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr a.isLt
    · exact (positions_card w).trans (mem_filter.mp hw).2

theorem positionValues_moment (b k j s : ℕ) (hb : 2 ≤ b) :
    DigitCentralMinor.moment (positionValues b k j) s =
      ∫ t in (0:ℝ)..1, ‖∑ w ∈ wordsOfWeight k j, phase (value b w:ℤ) t‖^(2*s) := by
  have he (n : ℕ) (t : ℝ) : phase (n:ℤ) t = GoldbachPolynomialMinor205.wave ((n:ℝ)*t) := by
    rw [phase_eq_exp]
    unfold GoldbachPolynomialMinor205.wave
    congr 1
    push_cast
    ring
  unfold DigitCentralMinor.moment DigitCentralMinor.digitSeries
  rw [positionValues_eq]
  simp_rw [he, sum_image ((value_injective b hb).injOn)]

theorem uniform_integer_layer_moment (b : ℕ) (hb : 2 ≤ b) :
    ∃ s : ℕ, 0 < s ∧ ∃ K : ℝ, 0 < K ∧ ∀ k j : ℕ, 0 < k → k ≤ 4*j → 4*j ≤ 3*k →
      DigitCentralMinor.moment (positionValues b k j) s ≤
        K*((((k+1:ℕ):ℝ)*(k.choose j:ℝ))^(2*s))*((b^k:ℕ):ℝ)^(-1+1/40:ℝ) := by
  obtain ⟨s,hs,K,hK,h⟩ := uniform_layer_moment b hb (by norm_num : (0:ℝ)<1/40) (by norm_num)
  exact ⟨s,hs,K,hK,fun k j hk hj hj' =>
    (positionValues_moment b k j s hb).le.trans (h k j hk hj hj')⟩

end CentralWeight

end

-- Component LeadingZeroTruncation
section

namespace CentralWeight.LeadingZeros
open Finset
open scoped Classical

theorem choose_step_four_three (n j : ℕ) (hj : n+1 ≤ 4*j) :
    n.choose j * 4 ≤ (n+1).choose j * 3 := by
  by_cases hjn : j ≤ n+1
  · have hcoeff : (n+1-j)*4 ≤ 3*(n+1) := by omega
    have hmul := Nat.mul_le_mul_left ((n+1).choose j) hcoeff
    have he := Nat.choose_mul_succ_eq n j
    apply Nat.le_of_mul_le_mul_right (c:=n+1) _ (Nat.succ_pos n)
    nlinarith only [hmul,he]
  · simp only [Nat.choose_eq_zero_of_lt (show n < j by omega),
      Nat.choose_eq_zero_of_lt (show n+1 < j by omega), zero_mul, le_refl]

theorem remove_zeros (k j r : ℕ) (hj : k ≤ 4*j) (hr : r ≤ k) :
    (k-r).choose j * 4^r ≤ k.choose j * 3^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrem : k-(r+1)+1 = k-r := by omega
    have hstep : (k-(r+1)).choose j * 4 ≤ (k-r).choose j * 3 := by
      simpa only [hrem] using choose_step_four_three (k-(r+1)) j (by omega)
    calc
      _ = ((k-(r+1)).choose j*4)*4^r := by rw [pow_succ]; ring
      _ ≤ ((k-r).choose j*3)*4^r := Nat.mul_le_mul_right _ hstep
      _ = 3*((k-r).choose j*4^r) := by ring
      _ ≤ 3*(k.choose j*3^r) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by rw [pow_succ]; ring

theorem remove_zeros_real (k j r : ℕ) (hj : k ≤ 4*j) (hr : r ≤ k) :
    ((k-r).choose j:ℝ) ≤ (k.choose j:ℝ)*(3/4:ℝ)^r := by
  have h : ((k-r).choose j:ℝ)*(4:ℝ)^r ≤ (k.choose j:ℝ)*(3:ℝ)^r := by
    exact_mod_cast remove_zeros k j r hj hr
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact h

theorem low_subsets_eq (k j r : ℕ) (hr : r ≤ k) :
    ((range k).powersetCard j).filter (fun s => s ⊆ range (k-r)) =
      (range (k-r)).powersetCard j := by
  ext s
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨_,hcard⟩,hsub⟩
    exact ⟨hsub,hcard⟩
  · rintro ⟨hsub,hcard⟩
    exact ⟨⟨hsub.trans (range_mono (Nat.sub_le k r)),hcard⟩,hsub⟩

theorem low_subsets_count (k j r : ℕ) (hj : k ≤ 4*j) (hr : r ≤ k) :
    ((((range k).powersetCard j).filter (fun s => s ⊆ range (k-r))).card:ℝ) ≤
      (((range k).powersetCard j).card:ℝ)*(3/4:ℝ)^r := by
  rw [low_subsets_eq k j r hr]
  simp only [card_powersetCard, card_range]
  exact remove_zeros_real k j r hj hr

theorem sum_powers_lt (b n : ℕ) (hb : 2 ≤ b) :
    (∑ i ∈ range n, b^i) < b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have hp := Nat.mul_le_mul_left (b^n) hb
    omega

theorem value_lt_iff (b k r : ℕ) (hb : 2 ≤ b) (s : Finset ℕ) :
    (∑ i ∈ s, b^i) < b^(k-r) ↔ s ⊆ range (k-r) := by
  constructor
  · intro h i hi
    apply mem_range.mpr
    by_contra! hn
    have hp : b^(k-r) ≤ b^i := Nat.pow_le_pow_right (by omega : 0 < b) hn
    have hs : b^i ≤ ∑ i ∈ s, b^i := single_le_sum (fun _ _ => Nat.zero_le _) hi
    omega
  · intro h
    exact (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)).trans_lt
      (sum_powers_lt b (k-r) hb)

theorem low_values_count (b k j r : ℕ) (hb : 2 ≤ b) (hj : k ≤ 4*j) (hr : r ≤ k) :
    ((((range k).powersetCard j).filter (fun s => (∑ i ∈ s, b^i) < b^(k-r))).card:ℝ) ≤
      (((range k).powersetCard j).card:ℝ)*(3/4:ℝ)^r := by
  simp_rw [value_lt_iff b k r hb]
  exact low_subsets_count k j r hj hr

theorem retained_scale (b k r n : ℕ) (hr : r ≤ k) (hn : b^(k-r) ≤ n) :
    b^k ≤ b^r*n := by
  calc
    _ = b^r*b^(k-r) := by rw [← pow_add, Nat.add_sub_of_le hr]
    _ ≤ _ := Nat.mul_le_mul_left _ hn

theorem floor_decay (k M : ℕ) (hM : 0 < M) :
    (3/4:ℝ)^(k/M) ≤ (4/3:ℝ)*(3/4:ℝ)^((k:ℝ)/(M:ℝ)) := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hfloor : (k:ℝ)/(M:ℝ)-1 ≤ ((k/M:ℕ):ℝ) := by
    have h := Nat.lt_mul_div_succ k hM
    have h' : (k:ℝ) < (M:ℝ)*(((k/M:ℕ):ℝ)+1) := by exact_mod_cast h
    have hh : (k:ℝ)/(M:ℝ) ≤ ((k/M:ℕ):ℝ)+1 :=
      (div_le_iff₀ hM').2 (by nlinarith)
    linarith
  rw [← Real.rpow_natCast]
  calc
    _ ≤ (3/4:ℝ)^((k:ℝ)/(M:ℝ)-1) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hfloor
    _ = _ := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
      ring

end CentralWeight.LeadingZeros

end

-- Component IntegerLayerCounts
section

namespace CentralWeight
open Finset BernoulliBlock

theorem filter_positionValues_card (b k j : ℕ) (hb : 2 ≤ b) (P : ℕ → Prop) [DecidablePred P] :
    ((positionValues b k j).filter P).card =
      (((range k).powersetCard j).filter (fun S => P (∑ i ∈ S, b^i))).card := by
  unfold positionValues
  rw [filter_image, card_image_of_injOn]
  intro S hS T hT he
  exact subset_value_injective hb (mem_powersetCard.mp (mem_filter.mp hS).1).1
    (mem_powersetCard.mp (mem_filter.mp hT).1).1 he

theorem positionValues_range (b k j : ℕ) (hb : 2 ≤ b) : positionValues b k j ⊆ range (b^k) := by
  rw [positionValues_eq]
  intro n hn
  obtain ⟨w,_,rfl⟩ := mem_image.mp hn
  exact mem_range.mpr (value_lt_pow b hb w)

theorem positionValues_low (b k j r : ℕ) (hb : 2 ≤ b) (hj : k ≤ 4*j) (hr : r ≤ k) :
    (((positionValues b k j).filter (fun n => n < b^(k-r))).card:ℝ) ≤
      (k.choose j:ℝ)*(3/4:ℝ)^r := by
  rw [filter_positionValues_card b k j hb]
  simpa only [card_powersetCard, card_range] using LeadingZeros.low_values_count b k j r hb hj hr

end CentralWeight

end

-- Component StructuredMajorFloor
section

namespace GoldbachA2a55.StructuredMajorFloor

open Finset Filter Complex
open GoldbachSignedPairs GoldbachWeightedMajorResidual
open GoldbachWeightedException (majorCoefficient)
open scoped Classical

noncomputable section

private theorem three_point_norm (a b c : ℂ) :
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact norm_add_le _ _

private theorem bootstrap_cutoff_bounds (X : ℕ) (hX : 2 ^ 200 ≤ 4 * X) :
    let x := (((4 * X : ℕ) : ℝ))
    let y := x ^ (41 / 200 : ℝ)
    x ^ (203 / 1000 : ℝ) ≤ 2 * (⌊y⌋₊ : ℝ) ∧
      x ^ (1 / 5 : ℝ) ≤ (⌊y⌋₊ : ℝ) ∧ (⌊y⌋₊ : ℝ) ≤ y := by
  intro x y
  have hXr : (2 : ℝ) ^ 200 ≤ x := by
    change (2 : ℝ) ^ 200 ≤ ((4 * X : ℕ) : ℝ)
    exact_mod_cast hX
  have hx1 : 1 ≤ x := (show (1 : ℝ) ≤ (2 : ℝ) ^ 200 by norm_num).trans hXr
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have ha := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 200) hXr
    (by norm_num : (0 : ℝ) ≤ 1 / 200)
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at ha
  norm_num at ha
  have hm : 2 * x ^ (1 / 5 : ℝ) ≤ y := calc
    _ ≤ x ^ (1 / 200 : ℝ) * x ^ (1 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    _ = y := by rw [← Real.rpow_add hx0]; norm_num [y]
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0.le _
  have h1 : 1 ≤ x ^ (1 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hfloor : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have hpow : x ^ (203 / 1000 : ℝ) ≤ y :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  refine ⟨hpow.trans ?_, ?_, Nat.floor_le hy0⟩
  · linarith only [hfloor, hm, h1]
  · linarith only [hfloor, hm, h1]

private def bootstrapCutoff : GoldbachMajorCutoff where
  value X := ⌊((4 * X : ℕ) : ℝ) ^ (41 / 200 : ℝ)⌋₊
  lower X hX := (bootstrap_cutoff_bounds X hX).1
  principalLower X hX := (bootstrap_cutoff_bounds X hX).2.1
  upper X hX := (bootstrap_cutoff_bounds X hX).2.2

section FixedCutoff

variable [C : GoldbachMajorCutoff]

set_option maxHeartbeats 3500000 in
theorem signed_floor_under_class_modulus {θ η L : ℝ}
    (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hSharp : FixedModulusClassBound θ) (hη : 0 < η) (hL : 0 ≤ L)
    (hSep : SeparatedSpectralCutoff η L)
    (hCapped : ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → Even m →
      ‖shortSmoothCoefficient X m - cappedSmoothCoefficient X m L‖ ≤
        ((1 - θ) / 40) * (X : ℝ) * globalOrdinarySingularSeries m) :
    ∃ (H : ℕ) (c : ℝ), 0 < H ∧ 0 < c ∧
      ∀ᶠ X : ℕ in atTop,
        ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
          (classModulus (cappedGlobalModes X L) globalLevel H m : ℝ) ≤
            (X : ℝ) ^ (81 / 400 : ℝ) →
          c * (X : ℝ) ≤ (shortSignedCoefficient X m).re := by
  classical
  let ε := (1 - θ) / 40
  have hε : 0 < ε := div_pos (sub_pos.mpr hθ₁) (by norm_num)
  obtain ⟨K, H, hK, hH, hSupport⟩ := eventually_norm_capped_sub_supported_le hε L
  obtain ⟨A, hA, hFull⟩ := eventually_norm_supportedSmooth_sub_full_le hη hSep (H := H) hK
  obtain ⟨T, hT, hCompact⟩ := eventually_norm_supportedFull_sub_compact_le hε L K H
  obtain ⟨s, hs, hSing⟩ := globalOrdinarySingularSeries_pos_uniform
  have hSharp' := eventually_compact_class_mass_bound (K := K) hθ hSharp hH hL
    (zero_le_one.trans hT)
  refine ⟨H, ((1 - θ) / 8) * s, hH, mul_pos (by linarith only [hθ₁]) hs, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_norm_shortSigned_sub_smooth_le hε,
    hCapped, hSupport, hFull, hCompact, hSharp',
    eventually_const_mul_neg_power_le (div_pos hη (by norm_num : (0 : ℝ) < 16)) hε A,
    eventually_compactFullCoefficient_re_lower hK hH hL (zero_le_one.trans hT) hθ₁.le]
    with X hX hsmooth hcap hsupp hfull hcompact hsharp hSmall hP m hm he hMod
  obtain ⟨hm₁, hm₂⟩ := GoldbachCenterWindows.mem_centralWindow.mp hm
  have hm0 : 0 < m := by omega
  have hmX : m ≤ 4 * X := by omega
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X from hX)
  have hLeft : (5 / 2 : ℝ) * (X : ℝ) ≤ (m : ℝ) := by
    have h' : (5 : ℝ) * (X : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm₁
    linarith only [h']
  have hRight : (m : ℝ) ≤ (7 / 2 : ℝ) * (X : ℝ) := by
    have h' : 2 * (m : ℝ) ≤ (7 : ℝ) * (X : ℝ) := by exact_mod_cast hm₂
    linarith only [h']
  let S := globalOrdinarySingularSeries m
  have hS : 0 ≤ S := (hs.trans (hSing m hm0 he)).le
  have a₁ := hsmooth m hm0 he
  have a₂ := hcap m hm0 he
  have a₃ := hsupp m hm0 he
  have a₄ : ‖supportedSmoothCoefficient X m L K H - supportedFullCoefficient X m L K H‖ ≤
      ε * (X : ℝ) * S := (hfull m hm0 hmX he hLeft hRight).trans (by
    change A * (X : ℝ) * S * (X : ℝ) ^ (-(η / 16)) ≤ ε * (X : ℝ) * S
    calc
      _ = (A * (X : ℝ) ^ (-(η / 16))) * ((X : ℝ) * S) := by ring
      _ ≤ ε * ((X : ℝ) * S) := mul_le_mul_of_nonneg_right hSmall (mul_nonneg hx.le hS)
      _ = _ := by ring)
  have a₅ := hcompact m hm0 hLeft hRight
  have hErr : ‖shortSignedCoefficient X m - compactFullCoefficient X m L T K H‖ ≤
      5 * ε * (X : ℝ) * S := by
    calc
      _ ≤ ‖shortSignedCoefficient X m - shortSmoothCoefficient X m‖ +
        ‖shortSmoothCoefficient X m - cappedSmoothCoefficient X m L‖ +
        ‖cappedSmoothCoefficient X m L - supportedSmoothCoefficient X m L K H‖ +
        ‖supportedSmoothCoefficient X m L K H - supportedFullCoefficient X m L K H‖ +
        ‖supportedFullCoefficient X m L K H - compactFullCoefficient X m L T K H‖ := by
          have h₁ := three_point_norm (shortSignedCoefficient X m)
            (supportedFullCoefficient X m L K H) (compactFullCoefficient X m L T K H)
          have h₂ := three_point_norm (shortSignedCoefficient X m)
            (supportedSmoothCoefficient X m L K H) (supportedFullCoefficient X m L K H)
          have h₃ := three_point_norm (shortSignedCoefficient X m)
            (cappedSmoothCoefficient X m L) (supportedSmoothCoefficient X m L K H)
          have h₄ := three_point_norm (shortSignedCoefficient X m)
            (shortSmoothCoefficient X m) (cappedSmoothCoefficient X m L)
          linarith only [h₁, h₂, h₃, h₄]
      _ ≤ _ := by linarith only [a₁, a₂, a₃, a₄, a₅,
        show (1 - θ) / 40 * (X : ℝ) * S = ε * (X : ℝ) * S by rfl]
  have hRe : (compactFullCoefficient X m L T K H).re - 5 * ε * (X : ℝ) * S ≤
      (shortSignedCoefficient X m).re := by
    have hh := (neg_le_neg (Complex.abs_re_le_norm
      (shortSignedCoefficient X m - compactFullCoefficient X m L T K H))).trans
      (neg_abs_le (shortSignedCoefficient X m - compactFullCoefficient X m L T K H).re)
    rw [Complex.sub_re] at hh
    linarith only [hErr, hh]
  have hFloor := hP m hm0 he hLeft hRight (hsharp m hm0 hMod)
  calc
    _ ≤ ((1 - θ) / 8) * (X : ℝ) * S := by
      have hs' := (hSing m hm0 he).le
      have hfac : 0 ≤ ((1 - θ) / 8) * (X : ℝ) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hθ₁.le) (by norm_num)) hx.le
      calc
        _ = ((1 - θ) / 8) * (X : ℝ) * s := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs' hfac
    _ ≤ _ := by
      have hr : ((1 - θ) / 8) * (X : ℝ) * S =
          (1 - θ) * ((X : ℝ) / 4) * S - 5 * ε * (X : ℝ) * S := by
        dsimp only [ε]
        ring
      linarith only [hFloor, hRe, hr]

theorem actual_floor_under_class_modulus {L : ℝ} {H : ℕ} {c : ℝ}
    (hc : 0 < c)
    (hFloor : ∀ᶠ X : ℕ in atTop,
      ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
        (classModulus (cappedGlobalModes X L) globalLevel H m : ℝ) ≤
          (X : ℝ) ^ (81 / 400 : ℝ) →
        c * (X : ℝ) ≤ (shortSignedCoefficient X m).re) :
    ∀ᶠ X : ℕ in atTop,
      ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
        (classModulus (cappedGlobalModes X L) globalLevel H m : ℝ) ≤
          (X : ℝ) ^ (81 / 400 : ℝ) →
        (c / 2) * (X : ℝ) ≤ (majorCoefficient X m).re := by
  filter_upwards [hFloor,
    signed_coefficient_error_le_eventually shortNearArcCorrection
      continuous_shortNearArcCorrection short_near_model_remainder_log_saving hc]
    with X hf herr
  intro m hm he hMod
  have hs := hf m hm he hMod
  change c * (X : ℝ) ≤ (signedModelCoefficient shortNearArcCorrection X m).re at hs
  have hd := herr m
  have hreal := (abs_le.mp (Complex.abs_re_le_norm
    (majorCoefficient X m - signedModelCoefficient shortNearArcCorrection X m))).1
  simp only [Complex.sub_re] at hreal
  linarith only [hs, hd, hreal]

end FixedCutoff

theorem exists_actual_floor :
    ∃ (C : GoldbachMajorCutoff) (L : ℝ) (H M : ℕ) (c : ℝ),
      0 ≤ L ∧ 0 < H ∧ 0 < c ∧
      (∀ᶠ X : ℕ in atTop, (@cappedGlobalModes C X L).card ≤ M) ∧
      (∀ᶠ X : ℕ in atTop,
        ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
          (classModulus (@cappedGlobalModes C X L) globalLevel H m : ℝ) ≤
            (X : ℝ) ^ (81 / 400 : ℝ) →
          c * (X : ℝ) ≤ (@majorCoefficient C X m).re) := by
  letI : GoldbachMajorCutoff := bootstrapCutoff
  obtain ⟨θ, hθ, hθ₁, hSharp⟩ := fixedModulusClassBound_via_public_square
  have hε : 0 < (1 - θ) / 40 := div_pos (sub_pos.mpr hθ₁) (by norm_num)
  obtain ⟨L, hL, hLBound⟩ := exists_uniform_gap_cap hε
  obtain ⟨C, η, hη, hSep⟩ := exists_majorCutoff_separated L
  letI : GoldbachMajorCutoff := C
  have hCap := hLBound.mono (fun X h => h C)
  obtain ⟨H, c, hH, hc, hFloor⟩ :=
    signed_floor_under_class_modulus hθ hθ₁ hSharp hη hL hSep hCap
  obtain ⟨M, hM⟩ := eventually_capped_mode_card_bounded L
  refine ⟨C, L, H, M, c / 2, hL, hH, by positivity, hM, ?_⟩
  exact actual_floor_under_class_modulus hc hFloor

end
end GoldbachA2a55.StructuredMajorFloor

end

-- Component SparseClassModulus
section

namespace SparseClassModulus

open Finset

private theorem dilution {A : Finset ℕ} {X C q : ℕ} {T η B : ℝ}
    (hsupport : ∀ n ∈ A, 0 < n ∧ n ≤ X) (hC : 0 < C)
    (hT : 0 < T) (hη : 0 ≤ η) (hB : 0 ≤ B) (hq : T < (q : ℝ))
    (hdiv : ∀ m : ℕ, 0 < m → m ≤ X →
      ((A.filter (fun n => m ∣ n)).card : ℝ) ≤ B * (m : ℝ)^(-η)) :
    ((A.filter (fun n => q ∣ C * n)).card : ℝ) ≤ B * (T / C)^(-η) := by
  let F := A.filter (fun n => q ∣ C * n)
  change (F.card : ℝ) ≤ _
  by_cases hf : F.Nonempty
  · let g := q.gcd C
    let d := q / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hC
    have hqpos : 0 < q := by exact_mod_cast hT.trans hq
    have hgq : g ∣ q := Nat.gcd_dvd_left _ _
    have hdg : d * g = q := Nat.div_mul_cancel hgq
    have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hqpos hgq) hg
    have hsub : F ⊆ A.filter (fun n => d ∣ n) := by
      intro n hn
      obtain ⟨hnA, hqn⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hnA, (Nat.div_dvd_iff_dvd_mul hgq hg).2 (Nat.dvd_gcd_mul_iff_dvd_mul.2 hqn)⟩
    obtain ⟨n, hn⟩ := hf
    obtain ⟨hnA, hdn⟩ := mem_filter.mp (hsub hn)
    obtain ⟨hnpos, hnX⟩ := hsupport n hnA
    have hdX := (Nat.le_of_dvd hnpos hdn).trans hnX
    have hqC : q ≤ d * C := hdg ▸ Nat.mul_le_mul_left d (Nat.gcd_le_right q hC)
    have htl : T / C ≤ (d : ℝ) := (div_le_iff₀ (by positivity)).2
      (hq.le.trans (by exact_mod_cast hqC))
    calc
      _ ≤ ((A.filter (fun n => d ∣ n)).card : ℝ) := by exact_mod_cast card_le_card hsub
      _ ≤ _ := hdiv d hd hdX
      _ ≤ B * (T / C)^(-η) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (div_pos hT (by positivity)) htl (by linarith)) hB
  · rw [not_nonempty_iff_eq_empty.mp hf, card_empty, Nat.cast_zero]
    positivity

theorem large_modulus_bound {ι : Type*} [DecidableEq ι] (S : Finset ι) (level : ι → ℕ)
    {A : Finset ℕ} {X C : ℕ} {T η B : ℝ}
    (hsupport : ∀ n ∈ A, 0 < n ∧ n ≤ X) (hC : 0 < C)
    (hT : 0 < T) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hdiv : ∀ m : ℕ, 0 < m → m ≤ X →
      ((A.filter (fun n => m ∣ n)).card : ℝ) ≤ B * (m : ℝ)^(-η)) :
    ((A.filter (fun n => T < (((S.filter (fun i => level i ∣ C * n)).lcm level : ℕ) : ℝ))).card : ℝ)
      ≤ (2 : ℝ)^S.card * (B * (T / C)^(-η)) := by
  classical
  let key (n : ℕ) := S.filter (fun i => level i ∣ C * n)
  let E := A.filter (fun n => T < (((key n).lcm level : ℕ) : ℝ))
  change (E.card : ℝ) ≤ _
  have hmap : (E : Set ℕ).MapsTo key S.powerset :=
    fun _ _ => mem_powerset.mpr (filter_subset _ _)
  have hfiber (U : Finset ι) (_ : U ∈ S.powerset) :
      ((E.filter (fun n => key n = U)).card : ℝ) ≤ B * (T / C)^(-η) := by
    by_cases hq : T < ((U.lcm level : ℕ) : ℝ)
    · have hsub : E.filter (fun n => key n = U) ⊆ A.filter (fun n => U.lcm level ∣ C * n) := by
        intro n hn
        obtain ⟨hnE, heq⟩ := mem_filter.mp hn
        apply mem_filter.mpr
        refine ⟨(mem_filter.mp hnE).1, ?_⟩
        rw [← heq]
        exact lcm_dvd (fun i hi => (mem_filter.mp hi).2)
      exact (show ((E.filter (fun n => key n = U)).card : ℝ) ≤
          ((A.filter (fun n => U.lcm level ∣ C * n)).card : ℝ) by
            exact_mod_cast card_le_card hsub).trans (dilution hsupport hC hT hη hB hq hdiv)
    · have he : E.filter (fun n => key n = U) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro n hn
        obtain ⟨hnE, heq⟩ := mem_filter.mp hn
        have hlarge : T < (((key n).lcm level : ℕ) : ℝ) := (mem_filter.mp hnE).2
        exact hq (heq ▸ hlarge)
      rw [he,card_empty,Nat.cast_zero]
      positivity
  calc
    _ = ∑ n ∈ E, (1 : ℝ) := by simp
    _ = ∑ U ∈ S.powerset, ∑ n ∈ E.filter (fun n => key n = U), (1 : ℝ) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ = ∑ U ∈ S.powerset, ((E.filter (fun n => key n = U)).card : ℝ) := by simp
    _ ≤ ∑ _U ∈ S.powerset, (B * (T / C)^(-η)) := sum_le_sum hfiber
    _ = _ := by simp [nsmul_eq_mul]

end SparseClassModulus

end

-- Component SparseMajorTransfer
section

namespace GoldbachA2a55.SparseMajorTransfer

open Finset Filter
open GoldbachSignedPairs
open GoldbachWeightedException (majorCoefficient)
open scoped Classical

noncomputable section

section FixedCutoff

variable [C : GoldbachMajorCutoff]

theorem transfer_at_scale {Y H M : ℕ} {L c : ℝ}
    (hY : 1 ≤ Y) (hH : 0 < H)
    (hModes : (cappedGlobalModes Y L).card ≤ M)
    (hFloor : ∀ n ∈ GoldbachCenterWindows.centralWindow Y, Even n →
      (classModulus (cappedGlobalModes Y L) globalLevel H n : ℝ) ≤
        (Y : ℝ) ^ (81 / 400 : ℝ) →
      c * (Y : ℝ) ≤ (majorCoefficient Y n).re)
    (A : Finset ℕ) (Xambient : ℕ) (B η : ℝ)
    (hsupport : ∀ n ∈ A, n ≤ Xambient) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hdiv : ∀ m : ℕ, 0 < m → m ≤ Xambient →
      ((A.filter (fun n => m ∣ n)).card : ℝ) ≤ B * (m : ℝ) ^ (-η)) :
    ∃ E : Finset ℕ,
      E ⊆ A ∩ GoldbachCenterWindows.centralWindow Y ∧
      (E.card : ℝ) ≤ (2 : ℝ) ^ M *
        (B * (((Y : ℝ) ^ (81 / 400 : ℝ)) / (H : ℝ)) ^ (-η)) ∧
      ∀ n ∈ A ∩ GoldbachCenterWindows.centralWindow Y, Even n → n ∉ E →
        c * (Y : ℝ) ≤ (majorCoefficient Y n).re := by
  classical
  let W := A ∩ GoldbachCenterWindows.centralWindow Y
  let E := W.filter (fun n =>
    (Y : ℝ) ^ (81 / 400 : ℝ) <
      (classModulus (cappedGlobalModes Y L) globalLevel H n : ℝ))
  have hWsupport : ∀ n ∈ W, 0 < n ∧ n ≤ Xambient := by
    intro n hn
    obtain ⟨hnA, hnWindow⟩ := mem_inter.mp hn
    obtain ⟨hnlo, _⟩ := GoldbachCenterWindows.mem_centralWindow.mp hnWindow
    exact ⟨by omega, hsupport n hnA⟩
  have hWdiv : ∀ m : ℕ, 0 < m → m ≤ Xambient →
      ((W.filter (fun n => m ∣ n)).card : ℝ) ≤ B * (m : ℝ) ^ (-η) := by
    intro m hm hmX
    have hsub : W.filter (fun n => m ∣ n) ⊆ A.filter (fun n => m ∣ n) := by
      intro n hn
      obtain ⟨hnW, hmn⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨(mem_inter.mp hnW).1, hmn⟩
    exact (show ((W.filter (fun n => m ∣ n)).card : ℝ) ≤
        ((A.filter (fun n => m ∣ n)).card : ℝ) by exact_mod_cast card_le_card hsub).trans
      (hdiv m hm hmX)
  have hT : 0 < (Y : ℝ) ^ (81 / 400 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < Y by omega)) _
  have hCount := SparseClassModulus.large_modulus_bound (cappedGlobalModes Y L) globalLevel
    (A := W) (X := Xambient) (C := H) (T := (Y : ℝ) ^ (81 / 400 : ℝ))
    (η := η) (B := B) hWsupport hH hT hη hB hWdiv
  have hE : (E.card : ℝ) ≤ (2 : ℝ) ^ (cappedGlobalModes Y L).card *
      (B * (((Y : ℝ) ^ (81 / 400 : ℝ)) / (H : ℝ)) ^ (-η)) := by
    convert hCount using 1 <;> rfl
  refine ⟨E, filter_subset _ _, hE.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hModes)
      (mul_nonneg hB (Real.rpow_nonneg (by positivity) _))
  · intro n hn he hnot
    have hMod : (classModulus (cappedGlobalModes Y L) globalLevel H n : ℝ) ≤
        (Y : ℝ) ^ (81 / 400 : ℝ) := by
      apply le_of_not_gt
      intro hlarge
      exact hnot (mem_filter.mpr ⟨hn, hlarge⟩)
    exact hFloor n (mem_inter.mp hn).2 he hMod

end FixedCutoff

theorem exists_sparse_actual_floor :
    ∃ (C : GoldbachMajorCutoff) (L : ℝ) (H M : ℕ) (c : ℝ),
      0 ≤ L ∧ 0 < H ∧ 0 < c ∧
      (∀ᶠ Y : ℕ in atTop, (@cappedGlobalModes C Y L).card ≤ M) ∧
      (∀ᶠ Y : ℕ in atTop,
        ∀ (A : Finset ℕ) (Xambient : ℕ) (B η : ℝ),
          (∀ n ∈ A, n ≤ Xambient) → 0 ≤ η → 0 ≤ B →
          (∀ m : ℕ, 0 < m → m ≤ Xambient →
            ((A.filter (fun n => m ∣ n)).card : ℝ) ≤ B * (m : ℝ) ^ (-η)) →
          ∃ E : Finset ℕ,
            E ⊆ A ∩ GoldbachCenterWindows.centralWindow Y ∧
            (E.card : ℝ) ≤ (2 : ℝ) ^ M *
              (B * (((Y : ℝ) ^ (81 / 400 : ℝ)) / (H : ℝ)) ^ (-η)) ∧
            ∀ n ∈ A ∩ GoldbachCenterWindows.centralWindow Y,
              Even n → n ∉ E → c * (Y : ℝ) ≤ (@majorCoefficient C Y n).re) := by
  obtain ⟨C, L, H, M, c, hL, hH, hc, hModes, hFloor⟩ :=
    StructuredMajorFloor.exists_actual_floor
  letI : GoldbachMajorCutoff := C
  refine ⟨C, L, H, M, c, hL, hH, hc, hModes, ?_⟩
  filter_upwards [hModes, hFloor, eventually_ge_atTop (1 : ℕ)] with Y hM hF hY
  intro A Xambient B η hsupport hη hB hdiv
  exact transfer_at_scale hY hH hM hF A Xambient B η hsupport hη hB hdiv

end
end GoldbachA2a55.SparseMajorTransfer

end

-- Component PopulationSaving
section

namespace DigitPopulationSaving

open Filter

theorem convert_scale {N X a δ : ℝ} (hN : 1 ≤ N) (hX : N ≤ X)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (ha : δ ≤ a) :
    N * X ^ (-a) ≤ (1 + N) ^ (1 - δ) := by
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hXp : 1 ≤ X := hN.trans hX
  calc
    _ ≤ N * X ^ (-δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hXp (neg_le_neg ha)) hNp.le
    _ ≤ N * N ^ (-δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hNp hX (neg_nonpos.mpr hδ)) hNp.le
    _ = N ^ (1 - δ) := by rw [sub_eq_add_neg, Real.rpow_add hNp, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow hNp.le (by linarith) (sub_nonneg.mpr hδ1)

theorem all_layers (E N X : ℕ → ℝ) {D a : ℝ} (hD : 0 ≤ D) (ha : 0 < a)
    (hN : ∀ j, 1 ≤ N j) (hX : ∀ j, N j ≤ X j)
    (h : ∀ᶠ j : ℕ in atTop, E j ≤ D * (N j * (X j)^(-a))) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ j,
      E j ≤ C * (1 + N j)^(1 - δ) := by
  let δ := min a (1/2 : ℝ)
  have hδ : 0 < δ := lt_min ha (by norm_num)
  have hδ1 : δ < 1 := (min_le_right a _).trans_lt (by norm_num)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp h
  let M := ∑ k ∈ Finset.range J, |E k|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨δ, D + M + 1, hδ, hδ1, by linarith, fun j => ?_⟩
  have hpow : 1 ≤ (1 + N j)^(1 - δ) :=
    Real.one_le_rpow (by linarith [hN j]) (sub_nonneg.mpr hδ1.le)
  by_cases hj : J ≤ j
  · calc
      _ ≤ _ := hJ j hj
      _ ≤ D * (1 + N j)^(1 - δ) := mul_le_mul_of_nonneg_left
        (convert_scale (hN j) (hX j) hδ.le hδ1.le (min_le_left ..)) hD
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hpow)
  · have hjM : |E j| ≤ M := Finset.single_le_sum
      (fun k (_ : k ∈ Finset.range J) => abs_nonneg (E k)) (Finset.mem_range.mpr (by omega))
    calc
      _ ≤ M := (le_abs_self _).trans hjM
      _ ≤ D + M + 1 := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by linarith) hpow

end DigitPopulationSaving

end

-- Component CentralCover
section

namespace SparseCentralCover

theorem cover (X K : ℕ) (hK : 0 < K) (hX : 24 * K ≤ X) :
    ∃ Y : Finset ℕ, Y.card ≤ 48 * K + 1 ∧
      (∀ y ∈ Y, 0 < y ∧ y ≤ X ∧ X ≤ (48 * K) * y) ∧
      ∀ m : ℕ, X ≤ K * m → m ≤ X →
        ∃ y ∈ Y, 5 * y ≤ 2 * m ∧ 2 * m ≤ 7 * y := by
  let q := X / (24 * K)
  have hbase : 0 < 24 * K := by positivity
  have hq : 0 < q := Nat.div_pos hX hbase
  have hlo : q * (24 * K) ≤ X := Nat.div_mul_le_self _ _
  have htop : X < (q+1) * (24*K) := by
    simpa only [q, Nat.mul_comm (X / (24*K) + 1) (24*K)] using Nat.lt_mul_div_succ X hbase
  have hXq : X ≤ (48 * K) * q := by nlinarith [Nat.mul_le_mul_left (24*K) (show 1 ≤ q from hq)]
  let centers := (Finset.range (48 * K + 1)).image (fun i => i * q)
  let Y := centers.filter (fun y => 0 < y ∧ y ≤ X ∧ X ≤ (48 * K) * y)
  refine ⟨Y, ?_, fun y hy => (Finset.mem_filter.mp hy).2, ?_⟩
  · exact (Finset.card_filter_le ..).trans (Finset.card_image_le.trans (by simp))
  intro m hm hmX
  let i := m / (3*q)
  let y := i*q
  have hperiod : 0 < 3*q := by positivity
  have him : i*(3*q) ≤ m := Nat.div_mul_le_self _ _
  have hnext : m < (i+1)*(3*q) := by
    simpa only [i, Nat.mul_comm (m / (3*q) + 1) (3*q)] using Nat.lt_mul_div_succ m hperiod
  have hmq : 24*q ≤ m := by
    apply Nat.le_of_mul_le_mul_left (c := K) _ hK
    nlinarith [hlo.trans hm]
  have hi : 6 ≤ i := (Nat.le_div_iff_mul_le hperiod).2 (by omega)
  have hy : 0 < y := Nat.mul_pos (by omega) hq
  have hyX : y ≤ X := by dsimp only [y]; nlinarith [him.trans hmX]
  have hiy : i ≤ 48*K := Nat.le_of_mul_le_mul_right (hyX.trans hXq) hq
  have hqy : q ≤ y := by simpa [y] using Nat.mul_le_mul_right q (show 1 ≤ i by omega)
  refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩,
    hy, hyX, hXq.trans (Nat.mul_le_mul_left _ hqy)⟩, ?_, ?_⟩
  · dsimp only [y]
    nlinarith
  · dsimp only [y]
    nlinarith [Nat.mul_le_mul_right q hi]

end SparseCentralCover

end

-- Component WindowAssembly
section

open Finset Filter

namespace WindowAssembly

theorem all_layers_of_central (A : ℕ → Finset ℕ) (b L : ℕ) (hb : 2 ≤ b) (hL : 0 < L)
    (bad : ℕ → Prop) [DecidablePred bad]
    (hsub : ∀ j, A j ⊆ range (b^(j+1)))
    (hpop : ∀ j, 1 ≤ (A j).card)
    (haway : ∀ j : ℕ, 0 < j → ∀ n ∈ A j, b^(j+1) ≤ L*n)
    (hcentral : ∃ K a : ℝ, 0 ≤ K ∧ 0 < a ∧ ∃ J Y₀ : ℕ, ∀ j ≥ J, ∀ y ≥ Y₀,
        y ≤ b^(j+1) → b^(j+1) ≤ (48*L)*y →
        (((A j ∩ GoldbachCenterWindows.centralWindow y).filter bad).card : ℝ) ≤
          K*((A j).card:ℝ)*((b^(j+1):ℕ):ℝ)^(-a)) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ j,
      (((A j).filter bad).card:ℝ) ≤ C*(1+((A j).card:ℝ))^(1-δ) := by
  classical
  obtain ⟨K,a,hK,ha,J,Y₀,hu⟩ := hcentral
  let D := ((48*L+1:ℕ):ℝ)*K
  apply DigitPopulationSaving.all_layers (fun j => (((A j).filter bad).card:ℝ))
    (fun j => ((A j).card:ℝ)) (fun j => ((b^(j+1):ℕ):ℝ)) (D:=D) (a:=a)
    (by dsimp [D]; positivity) ha (fun j => by exact_mod_cast hpop j)
    (fun j => by exact_mod_cast (show (A j).card ≤ b^(j+1) by simpa using card_le_card (hsub j)))
  apply eventually_atTop.mpr
  refine ⟨max J (max 1 (max (24*L) ((48*L)*Y₀))), fun j hj => ?_⟩
  let X := b^(j+1)
  have hjX : j ≤ X := by
    change j ≤ b^(j+1)
    exact (Nat.le_of_lt (Nat.lt_two_pow_self (n:=j))).trans
      ((Nat.pow_le_pow_left hb j).trans (Nat.pow_le_pow_right (by omega : 0 < b) (by omega : j ≤ j+1)))
  have hjpos : 0 < j := by omega
  have hjJ : J ≤ j := by omega
  have hlarge : 24*L ≤ X := by omega
  have hlarge' : (48*L)*Y₀ ≤ X := by omega
  obtain ⟨Y,hcard,hy,hcover⟩ := SparseCentralCover.cover X L hL hlarge
  let E (y : ℕ) := (A j ∩ GoldbachCenterWindows.centralWindow y).filter bad
  have hcover' : (A j).filter bad ⊆ Y.biUnion E := by
    intro n hn
    obtain ⟨hA,hbad⟩ := mem_filter.mp hn
    obtain ⟨y,hy,hlo,hhi⟩ := hcover n (haway j hjpos n hA)
      (Nat.le_of_lt (mem_range.mp (hsub j hA)))
    have hwin : n ∈ GoldbachCenterWindows.centralWindow y :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hlo, hhi⟩
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_inter.mpr ⟨hA,hwin⟩,hbad⟩⟩
  have hsum : (((A j).filter bad).card:ℝ) ≤ ∑ y ∈ Y, ((E y).card:ℝ) := by
    exact_mod_cast (card_le_card hcover').trans card_biUnion_le
  have hterm (y : ℕ) (hyY : y ∈ Y) :
      ((E y).card:ℝ) ≤ K*((A j).card:ℝ)*(X:ℝ)^(-a) := by
    obtain ⟨_,hyX, hXy⟩ := hy y hyY
    have hy₀ := Nat.le_of_mul_le_mul_left (hlarge'.trans hXy) (by positivity : 0 < 48*L)
    exact hu j hjJ y hy₀ hyX hXy
  calc
    _ ≤ _ := hsum.trans (sum_le_sum hterm)
    _ = (Y.card:ℝ)*(K*((A j).card:ℝ)*(X:ℝ)^(-a)) := by simp
    _ ≤ ((48*L+1:ℕ):ℝ)*(K*((A j).card:ℝ)*(X:ℝ)^(-a)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = D * (((A j).card:ℝ) * (X:ℝ)^(-a)) := by dsimp only [D]; ring

end WindowAssembly

end

-- Component PolynomialPairing
section

open scoped ComplexConjugate
open DigitBlocks.WeightedEvenMoment

namespace DigitIntegerPolynomial

theorem pairing (A B : Finset ℕ) :
    (∫ t in (0 : ℝ)..1, (∑ n ∈ A, phase (n : ℤ) t) * conj (∑ m ∈ B, phase (m : ℤ) t)) =
      ((A.filter (fun n => n ∈ B)).card : ℂ) := by
  classical
  simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  have hc (n m : ℕ) : Continuous (fun t => phase (n : ℤ) t * conj (phase (m : ℤ) t)) :=
    (phase_continuous _).mul (continuous_star.comp (phase_continuous _))
  rw [intervalIntegral.integral_finsetSum (fun n _ =>
    (continuous_finsetSum B (fun m _ => hc n m)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_finsetSum (fun m _ => (hc _ m).intervalIntegrable _ _),
    phase_pair_integral, Int.natCast_inj]
  simp only [Finset.sum_ite_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem bad_count (A : Finset ℕ) (X : ℕ) (hA : A ⊆ Finset.range X) (bad : ℕ → Prop)
    [DecidablePred bad] :
    (∫ t in (0 : ℝ)..1,
       (∑ n ∈ A, Complex.exp (((2 * Real.pi * ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I)) *
       (starRingEnd ℂ : ℂ → ℂ) (∑ n ∈ Finset.range X with bad n,
          Complex.exp (((2 * Real.pi * ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I))).re
      = ((A.filter bad).card : ℝ) := by
  classical
  have he (n : ℕ) (t : ℝ) :
      Complex.exp (((2 * Real.pi * ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I) = phase (n : ℤ) t := by
    rw [phase_eq_exp]
    push_cast
    ring_nf
  simp_rw [he]
  rw [pairing]
  have hfilter : A.filter (fun n => n ∈ (Finset.range X).filter bad) = A.filter bad := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hA h.1, h.2⟩⟩
  simp only [hfilter, Complex.natCast_re]

end DigitIntegerPolynomial

end

-- Component HolderSaving
section

namespace DigitHolderSaving

theorem product_bound {X N p : ℝ} (hX : 1 ≤ X) (hN : 0 < N) (hp : 2 ≤ p) :
    (N ^ p * X ^ (-1 + 1/40 : ℝ)) ^ (1/p) *
      (X ^ (1 + (1/p)/80)) ^ (1 - 1/p) *
      (X ^ (19/20:ℝ)) ^ (2/p)
      ≤ N * X ^ (1 - (1/p)/20) := by
  have hp0 : 0 < p := by linarith
  have hr : 0 < 1/p := one_div_pos.mpr hp0
  have hXp : 0 < X := zero_lt_one.trans_le hX
  rw [Real.mul_rpow (Real.rpow_nonneg hN.le _) (Real.rpow_nonneg hXp.le _),
    ← Real.rpow_mul hN.le, show p * (1 / p) = 1 by field_simp, Real.rpow_one,
    ← Real.rpow_mul hXp.le, ← Real.rpow_mul hXp.le, ← Real.rpow_mul hXp.le,
    mul_assoc N, ← Real.rpow_add hXp, mul_assoc N, ← Real.rpow_add hXp]
  apply mul_le_mul_of_nonneg_left _ hN.le
  apply Real.rpow_le_rpow_of_exponent_le hX
  rw [show 2/p = 2*(1/p) by ring]
  nlinarith [sq_nonneg (1/p)]

theorem bounded_moments {X N p W V U KW KV KU : ℝ}
    (hX : 1 ≤ X) (hN : 0 < N) (hp : 2 ≤ p)
    (hW : 0 ≤ W) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hKW : 0 ≤ KW) (hKV : 0 ≤ KV) (hKU : 0 ≤ KU)
    (hw : W ≤ KW * (N ^ p * X ^ (-1 + 1/40 : ℝ)))
    (hv : V ≤ KV * X ^ (1 + (1/p)/80))
    (hu : U ≤ KU * X ^ (19/20:ℝ)) :
    W ^ (1/p) * V ^ (1-1/p) * U ^ (2/p) ≤
      (KW^(1/p) * KV^(1-1/p) * KU^(2/p)) * (N * X^(1-(1/p)/20)) := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hXp : 0 ≤ X := zero_le_one.trans hX
  have hr : 0 < 1/p := one_div_pos.mpr hp0
  have hcomp : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp0).2 hp1)
  calc
    _ ≤ (KW*(N^p*X^(-1+1/40:ℝ)))^(1/p) * (KV*X^(1+(1/p)/80))^(1-1/p) *
        (KU*X^(19/20:ℝ))^(2/p) := by gcongr
    _ = (KW^(1/p) * KV^(1-1/p) * KU^(2/p)) *
        ((N^p*X^(-1+1/40:ℝ))^(1/p)*(X^(1+(1/p)/80))^(1-1/p)*(X^(19/20:ℝ))^(2/p)) := by
        rw [Real.mul_rpow hKW (by positivity), Real.mul_rpow hKV (by positivity),
          Real.mul_rpow hKU (by positivity)]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (product_bound hX hN hp) (by positivity)

end DigitHolderSaving

end

-- Component LocalScale
section

namespace DigitLocalScale

theorem remove_floor {E N X Y L H K a : ℝ} (hE : 0 ≤ E) (hX : 0 < X)
    (hL : 0 ≤ L) (hH : 0 < H) (hscale : X ≤ L*Y)
    (h : E * (H*Y) ≤ K*(N*X^(1-a))) :
    E ≤ (K*L/H) * (N*X^(-a)) := by
  have hX' : X^(1-a) = X * X^(-a) := by rw [sub_eq_add_neg, Real.rpow_add hX, Real.rpow_one]
  have h1 := mul_le_mul_of_nonneg_left hscale (mul_nonneg hE hH.le)
  have h2 := mul_le_mul_of_nonneg_right h hL
  rw [hX'] at h2
  apply (mul_le_mul_iff_left₀ (mul_pos hH hX)).mp
  calc
    _ ≤ K*L*(N*X^(-a))*X := by nlinarith only [h1,h2]
    _ = _ := by field_simp

theorem exceptional_factor {X Y L H θ η : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hL : 0 < L) (hH : 0 < H) (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hscale : X ≤ L*Y) :
    (Y^θ/H)^(-η) ≤ (H^η*L^(θ*η))*X^(-(θ*η)) := by
  have hcmp : X/L ≤ Y := (div_le_iff₀ hL).2 (by simpa only [mul_comm Y L] using hscale)
  have h := Real.rpow_le_rpow_of_nonpos (div_pos hX hL) hcmp (neg_nonpos.mpr (mul_nonneg hθ hη))
  calc
    _ = H^η * Y^(-(θ*η)) := by
      rw [Real.div_rpow (Real.rpow_nonneg hY.le _) hH.le, ← Real.rpow_mul hY.le,
        Real.rpow_neg hH.le, div_inv_eq_mul, mul_neg, mul_comm]
    _ ≤ H^η * (X/L)^(-(θ*η)) := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hH.le _)
    _ = _ := by rw [Real.div_rpow hX.le hL.le, Real.rpow_neg hL.le, div_inv_eq_mul]; ring

theorem raise_upper_scale {X Y K a : ℝ} (hY : 0 ≤ Y) (hX : 0 ≤ X) (hK : 0 ≤ K)
    (h : Y ≤ X) (ha : 0 ≤ a) :
    K*(4*Y)^a ≤ (K*(4:ℝ)^a)*X^a := by
  rw [mul_assoc K, ← Real.mul_rpow (by norm_num) hX]
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow (mul_nonneg (by norm_num) hY) _ ha
  linarith

end DigitLocalScale

end

-- Component TransferAssembly
section

namespace GoldbachA2a55.TransferAssembly

open Finset Filter MeasureTheory
open GoldbachWeightedException
open scoped Topology
open scoped Classical

noncomputable section

def bad (n : ℕ) : Prop :=
  Even n ∧ ¬ ∃ p < n + 1, Nat.Prime p ∧ Nat.Prime (n-p)

theorem representations_zero {n : ℕ} (hn : bad n) :
    GoldbachPolynomialMinor205.representations n = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hp, hprime⟩ := Finset.mem_filter.mp hp
  exact hn.2 ⟨p, Finset.mem_range.mp hp, hprime⟩

theorem count_split (W E : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((W.filter P).card : ℝ) ≤ (E.card : ℝ) + (((W.filter P) \ E).card : ℝ) := by
  have hs : W.filter P ⊆ E ∪ ((W.filter P) \ E) := by
    intro n hn
    by_cases hE : n ∈ E
    · exact mem_union_left _ hE
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hn,hE⟩)
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

theorem sum_savings {X N K₁ K₂ a₁ a₂ : ℝ}
    (hX : 1 ≤ X) (hN : 0 ≤ N) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    K₁*N*X^(-a₁) + K₂*N*X^(-a₂) ≤
      (K₁+K₂)*N*X^(-(min a₁ a₂)) := by
  have h₁ := Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg (min_le_left a₁ a₂))
  have h₂ := Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg (min_le_right a₁ a₂))
  calc
    _ ≤ K₁*N*X^(-(min a₁ a₂)) + K₂*N*X^(-(min a₁ a₂)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hK₁ hN))
        (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hK₂ hN))
    _ = _ := by ring

theorem energy_uniform [GoldbachMajorCutoff] (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ KV : ℝ, 0 < KV ∧ ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, Y ≤ X →
      (∫ t in (0:ℝ)..1, ‖primeSeries Y t‖^2) ≤
        KV*(X:ℝ)^(1+ρ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (DigitSmoothMinor.log_le_power hρ)
  refine ⟨Real.log 4 * (4:ℝ)^(1+ρ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 1)] with Y hY
  intro X hYX
  have hYpos : 0 < Y := by omega
  have hn : 0 < ((4*Y:ℕ):ℝ) := by positivity
  have hlog := hN (4*Y) (by omega)
  have hraw : (∫ t in (0:ℝ)..1, ‖primeSeries Y t‖^2) ≤
      Real.log 4 * (4*(Y:ℝ))^(1+ρ) := by
    calc
      _ ≤ Real.log 4 * ((4*Y:ℕ):ℝ) * Real.log ((4*Y:ℕ):ℝ) := DigitSmoothMinor.energy Y
      _ ≤ Real.log 4 * ((4*Y:ℕ):ℝ) * ((4*Y:ℕ):ℝ)^ρ :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by rw [Real.rpow_add (by positivity), Real.rpow_one]; push_cast; ring
  exact hraw.trans (DigitLocalScale.raise_upper_scale (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast hYX) (by linarith))

theorem major_count_normalize {E N X Y L H K η : ℝ} {M : ℕ}
    (hN : 0 ≤ N) (hX : 0 < X) (hY : 0 < Y)
    (hL : 0 < L) (hH : 0 < H) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hscale : X ≤ L*Y)
    (h : E ≤ (2:ℝ)^M * ((K*N)*(Y^(81/400:ℝ)/H)^(-η))) :
    E ≤ ((2:ℝ)^M*K*H^η*L^((81/400:ℝ)*η))*N*X^(-((81/400:ℝ)*η)) := by
  have hf := DigitLocalScale.exceptional_factor hX hY hL hH
    (by norm_num : (0:ℝ) ≤ 81/400) hη hscale
  calc
    _ ≤ _ := h
    _ ≤ (2:ℝ)^M * ((K*N)*((H^η*L^((81/400:ℝ)*η))*X^(-((81/400:ℝ)*η)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hf (mul_nonneg hK hN)) (by positivity)
    _ = _ := by ring

theorem minor_count_normalize {E N X Y L c p W V U KW KV KU : ℝ}
    (hE : 0 ≤ E) (hN : 0 < N) (hX : 1 ≤ X)
    (hL : 0 ≤ L) (hc : 0 < c) (hp : 2 ≤ p) (hscale : X ≤ L*Y)
    (hW : 0 ≤ W) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hKW : 0 ≤ KW) (hKV : 0 ≤ KV) (hKU : 0 ≤ KU)
    (hw : W ≤ KW * (N^p*X^(-1+1/40:ℝ)))
    (hv : V ≤ KV * X^(1+(1/p)/80))
    (hu : U ≤ KU * X^(19/20:ℝ))
    (h : E*(c*Y) ≤ W^(1/p)*V^(1-1/p)*U^(2/p)) :
    E ≤ ((KW^(1/p)*KV^(1-1/p)*KU^(2/p))*L/c)*
      N*X^(-((1/p)/20)) := by
  have hm := DigitHolderSaving.bounded_moments hX hN hp hW hV hU hKW hKV hKU hw hv hu
  have hn := DigitLocalScale.remove_floor hE (zero_lt_one.trans_le hX) hL hc hscale
    (h.trans hm)
  simpa only [mul_assoc] using hn

theorem sparse_count (A : ℕ → Finset ℕ) (b L : ℕ) (hb : 2 ≤ b) (hL : 0 < L)
    (hsub : ∀ j, A j ⊆ range (b^(j+1)))
    (hpop : ∀ j, 1 ≤ (A j).card)
    (haway : ∀ j : ℕ, 0 < j → ∀ n ∈ A j, b^(j+1) ≤ L*n)
    (hdiv : ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ j m : ℕ, 1 ≤ m → m ≤ b^(j+1) →
      (((A j).filter (fun n => m ∣ n)).card : ℝ) ≤ K*((A j).card:ℝ)*(m:ℝ)^(-η))
    (hmom : ∃ s : ℕ, 0 < s ∧ ∃ KW : ℝ, 0 < KW ∧ ∀ j,
      DigitCentralMinor.moment (A j) s ≤
        KW*((A j).card:ℝ)^(2*s)*((b^(j+1):ℕ):ℝ)^(-1+1/40:ℝ)) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ j,
      (((A j).filter bad).card:ℝ) ≤ C*(1+((A j).card:ℝ))^(1-δ) := by
  classical
  obtain ⟨η,Kd,hη,hKd,hdiv⟩ := hdiv
  obtain ⟨s,hs,KW,hKW,hmom⟩ := hmom
  obtain ⟨C,Lmode,H,M,c,_hLmode,hH,hc,_hModes,hFloor⟩ :=
    SparseMajorTransfer.exists_sparse_actual_floor
  letI : GoldbachMajorCutoff := C
  let p : ℝ := 2*(s:ℝ)
  have hp : 2 ≤ p := by
    dsimp [p]
    have : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    linarith
  have hp0 : 0 < p := by linarith
  let ρ : ℝ := (1/p)/80
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨KV,hKV,henergy⟩ := energy_uniform ρ hρ
  obtain ⟨D,hD,hminor⟩ := DigitSmoothMinor.minor_power
  let ℓ : ℝ := ((48*L:ℕ):ℝ)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  let KU : ℝ := D*(4:ℝ)^(19/20:ℝ)
  have hKU : 0 < KU := by dsimp [KU]; positivity
  let aMajor : ℝ := (81/400:ℝ)*η
  let aMinor : ℝ := (1/p)/20
  have haMajor : 0 < aMajor := by dsimp [aMajor]; positivity
  have haMinor : 0 < aMinor := by dsimp [aMinor]; positivity
  let KMajor : ℝ := (2:ℝ)^M*Kd*(H:ℝ)^η*ℓ^aMajor
  let KMinor : ℝ := (KW^(1/p)*KV^(1-1/p)*KU^(2/p))*ℓ/c
  have hKMajor : 0 ≤ KMajor := by dsimp [KMajor]; positivity
  have hKMinor : 0 ≤ KMinor := by dsimp [KMinor]; positivity
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp
    (hFloor.and (hminor.and (henergy.and (eventually_ge_atTop (1:ℕ)))))
  apply WindowAssembly.all_layers_of_central A b L hb hL bad hsub hpop haway
  refine ⟨KMajor+KMinor, min aMajor aMinor, add_nonneg hKMajor hKMinor,
    lt_min haMajor haMinor, 0, Y₀, ?_⟩
  intro j _hj Y hY₀' hYX hXY
  obtain ⟨hmajor, hminorY, henergyY, hY⟩ := hY₀ Y hY₀'
  let X : ℕ := b^(j+1)
  let N : ℝ := ((A j).card:ℝ)
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast hpop j
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hX : 1 ≤ (X:ℝ) := by
    have : 0 < X := pow_pos (by omega : 0 < b) _
    exact_mod_cast (show 1 ≤ X by omega)
  have hXp : 0 < (X:ℝ) := zero_lt_one.trans_le hX
  have hYp : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hscale : (X:ℝ) ≤ ℓ*(Y:ℝ) := by dsimp [X,ℓ]; exact_mod_cast hXY
  have hsupport : ∀ n ∈ A j, n ≤ X := fun n hn => (mem_range.mp (hsub j hn)).le
  obtain ⟨E,hEsub,hEcount,hEfloor⟩ := hmajor (A j) X (Kd*N) η hsupport hη.le
    (mul_nonneg hKd.le hNp.le) (fun m hm hmX => hdiv j m (by omega) hmX)
  have hMajCount : (E.card:ℝ) ≤ KMajor*N*(X:ℝ)^(-aMajor) :=
    major_count_normalize hNp.le hXp hYp hℓ (by exact_mod_cast hH) hKd.le hη.le hscale hEcount
  let F : Finset ℕ := ((A j ∩ GoldbachCenterWindows.centralWindow Y).filter bad) \ E
  have hFA : F ⊆ A j := by
    intro n hn
    exact (mem_inter.mp (mem_filter.mp (mem_sdiff.mp hn).1).1).1
  have hFbad : ∀ n ∈ F, GoldbachPolynomialMinor205.representations n = 0 := by
    intro n hn
    exact representations_zero (mem_filter.mp (mem_sdiff.mp hn).1).2
  have hFfloor : ∀ n ∈ F, c*(Y:ℝ) ≤ (majorCoefficient Y n).re := by
    intro n hn
    obtain ⟨hn,hnot⟩ := mem_sdiff.mp hn
    obtain ⟨hn,hbad⟩ := mem_filter.mp hn
    exact hEfloor n hn hbad.1 hnot
  let W : ℝ := KW*(N^p*(X:ℝ)^(-1+1/40:ℝ))
  let V : ℝ := KV*(X:ℝ)^(1+ρ)
  let U : ℝ := KU*(X:ℝ)^(19/20:ℝ)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hUbound : ∀ t ∈ Set.Icc (0:ℝ) 1, t ∈ DigitCentralMinor.smallArcs Y →
      ‖primeSeries Y t‖ ≤ U := by
    intro t ht hnot
    apply (hminorY t ht hnot).trans
    have h := DigitLocalScale.raise_upper_scale (by positivity : (0:ℝ) ≤ Y)
      hXp.le hD.le (by exact_mod_cast hYX) (by norm_num : (0:ℝ) ≤ 19/20)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have hmoment : DigitCentralMinor.moment (A j) s ≤ W := by
    have hpow : N^p = N^(2*s) := by
      rw [show p = ((2*s:ℕ):ℝ) by dsimp [p]; push_cast; rfl, Real.rpow_natCast]
    simpa only [W,hpow,mul_assoc] using hmom j
  have hraw := DigitCentralMinor.bad_targets_bound Y (A j) F hFA s (by omega) hU
    hFbad hFfloor hUbound (henergyY X hYX) hmoment
  have hexp : 1/(s:ℝ) = 2/p := by dsimp [p]; field_simp
  rw [hexp] at hraw
  have hMinCount : (F.card:ℝ) ≤ KMinor*N*(X:ℝ)^(-aMinor) :=
    minor_count_normalize (by positivity) hNp hX hℓ.le hc hp hscale hW hV hU
      hKW.le hKV.le hKU.le le_rfl le_rfl le_rfl hraw
  calc
    _ ≤ (E.card:ℝ)+(F.card:ℝ) := count_split _ E bad
    _ ≤ KMajor*N*(X:ℝ)^(-aMajor)+KMinor*N*(X:ℝ)^(-aMinor) := add_le_add hMajCount hMinCount
    _ ≤ _ := sum_savings hX hNp.le hKMajor hKMinor

theorem manifest_child_three :
  have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * (↑x1 * x2)) * Complex.I); let x2 : ℕ → Prop := fun (x2 : ℕ) => Even x2 ∧ ¬∃ x3 < x2 + (1 : ℕ), Nat.Prime x3 ∧ Nat.Prime (x2 - x3); ∀ (x3 x4 : ℕ), (2 : ℕ) ≤ x3 → (3 : ℕ) ≤ x4 → x4 ≤ x3 → ∀ (x8 : ℕ → Finset ℕ), (∀ (x9 : ℕ), x8 x9 ⊆ Finset.range (x3 ^ (x9 + (1 : ℕ)))) → (∀ (x10 : ℕ), (x8 x10).card = x4 * (x4 - (1 : ℕ)) ^ x10) → (∀ (x11 : ℕ), (0 : ℕ) < x11 → ∀ x13 ∈ x8 x11, x3 ^ (x11 + (1 : ℕ)) ≤ x3 ^ (2 : ℕ) * x13) → (∃ (x12 : ℝ) (x13 : ℝ), (0 : ℝ) < x12 ∧ (0 : ℝ) < x13 ∧ ∀ (x14 x15 : ℕ), (1 : ℕ) ≤ x15 → x15 ≤ x3 ^ (x14 + (1 : ℕ)) → ↑{x18 ∈ x8 x14 | x15 ∣ x18}.card ≤ x13 * ↑(x8 x14).card * ↑x15 ^ (-x12)) → (∀ (x13 : ℝ), (0 : ℝ) < x13 → x13 < (1 : ℝ) → ∃ (x16 : ℕ), (0 : ℕ) < x16 ∧ ∃ (x17 : ℝ), (0 : ℝ) < x17 ∧ ∀ (x18 : ℕ), ∫ (x19 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖∑ x20 ∈ x8 x18, x1 x20 x19‖ ^ ((2 : ℕ) * x16) ≤ x17 * ↑(x8 x18).card ^ ((2 : ℕ) * x16) * ↑(x3 ^ (x18 + (1 : ℕ))) ^ ((-1 : ℝ) + x13)) → ∃ (x14 : ℝ) (x15 : ℝ), (0 : ℝ) < x14 ∧ x14 < (1 : ℝ) ∧ (0 : ℝ) < x15 ∧ ∀ (x16 : ℕ), (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), (∑ x18 ∈ x8 x16, x1 x18 x17) * (starRingEnd ℂ) (∑ x18 ∈ Finset.range (x3 ^ (x16 + (1 : ℕ))) with x2 x18, x1 x18 x17)).re ≤ x15 * ((1 : ℝ) + ↑(x4 * (x4 - (1 : ℕ)) ^ x16)) ^ ((1 : ℝ) - x14) := by
  dsimp only
  intro b d hb hd _hdb A hsub hpop haway hdiv hmom
  have hpositive (j : ℕ) : 1 ≤ (A j).card := by
    rw [hpop j]
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (pow_pos (by omega) _))
  have hmom' : ∃ s : ℕ, 0 < s ∧ ∃ KW : ℝ, 0 < KW ∧ ∀ j,
      DigitCentralMinor.moment (A j) s ≤
        KW*((A j).card:ℝ)^(2*s)*((b^(j+1):ℕ):ℝ)^(-1+1/40:ℝ) := by
    obtain ⟨s,hs,KW,hKW,h⟩ := hmom (1/40) (by norm_num) (by norm_num)
    refine ⟨s,hs,KW,hKW,?_⟩
    intro j
    simpa only [DigitCentralMinor.moment, DigitCentralMinor.digitSeries,
      GoldbachPolynomialMinor205.wave] using h j
  obtain ⟨δ,C,hδ,hδ1,hC,h⟩ := sparse_count A b (b^2) hb
    (pow_pos (by omega : 0 < b) _) hsub hpositive haway hdiv hmom'
  refine ⟨δ,C,hδ,hδ1,hC,?_⟩
  intro j
  have hpair := DigitIntegerPolynomial.bad_count (A j) (b^(j+1)) (hsub j) bad
  simp only [bad] at hpair
  have hbound : (((A j).filter bad).card:ℝ) ≤ C*(1+(d*(d-1)^j:ℕ))^(1-δ) := by
    simpa only [hpop j] using h j
  convert hpair.le.trans hbound using 1 <;> congr 8
  funext t
  congr 8

end
end GoldbachA2a55.TransferAssembly

end

-- Component LayerPairing
section

namespace CentralWeight.Pairing
open Finset
open GoldbachA2a55.TransferAssembly (bad)
open scoped Classical

theorem bad_iff (n : ℕ) :
    bad n ↔ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n := by
  unfold bad
  constructor
  · rintro ⟨he,hn⟩
    refine ⟨he,?_⟩
    rintro ⟨p,q,hp,hq,h⟩
    exact hn ⟨p,by omega,hp,by rwa [show n-p=q by omega]⟩
  · rintro ⟨he,hn⟩
    refine ⟨he,?_⟩
    rintro ⟨p,hpn,hp,hq⟩
    exact hn ⟨p,n-p,hp,hq,by omega⟩

theorem hits_le_bad (b k j : ℕ) (hb : 2 ≤ b) (R : Finset ℕ)
    (hR : ∀ n ∈ R, Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n) :
    (((range k).powersetCard j).filter (fun S => ∑ i ∈ S, b^i ∈ R)).card ≤
      ((positionValues b k j).filter bad).card := by
  rw [← filter_positionValues_card b k j hb (fun n => n ∈ R)]
  apply card_le_card
  intro n hn
  obtain ⟨hnA,hnR⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hnA,(bad_iff n).2 (hR _ hnR)⟩

theorem h4_of_layer_count (h : ∀ b : ℕ, 2 ≤ b → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧
    ∀ k j : ℕ, k ≤ 4*j → 4*j ≤ 3*k →
    (((positionValues b k j).filter bad).card:ℝ) ≤ C*(1+(k.choose j:ℝ))^(1-δ)) :
    (by
  classical
  let e := fun (n : ℕ) (t : ℝ) => Complex.exp (2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(t:ℂ))
  exact ∀ b : ℕ, 2 ≤ b → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∀ k j : ℕ, k≤4*j → 4*j≤3*k →
    ∀ R : Finset ℕ, (∀ n ∈ R, Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n) →
    ‖∫ t in (0:ℝ)..1, (∫ u in (0:ℝ)..1, (∏ i ∈ Finset.range k, (1+e (b^i) t * e 1 u)) * star (e j u)) * star (∑ n ∈ R, e n t)‖ ≤ C*(1+(k.choose j:ℝ))^(1-δ)) := by
  dsimp only
  intro b hb
  obtain ⟨δ,C,hδ,hδ1,hC,hcount⟩ := h b hb
  refine ⟨δ,C,hδ,hδ1,hC,?_⟩
  intro k j hlo hhi R hR
  have hpair := Conjectures.Cuts.Task31fe9acc26f773926db0e226 b k j R
  exact hpair.le.trans ((show
      ((((range k).powersetCard j).filter (fun S => ∑ i ∈ S, b^i ∈ R)).card:ℝ) ≤
      (((positionValues b k j).filter bad).card:ℝ) by exact_mod_cast hits_le_bad b k j hb R hR).trans
      (hcount k j hlo hhi))

end CentralWeight.Pairing

end

-- Component LargeDivisors
section

namespace DigitLayerLargeDivisors

open Finset

private theorem dilution {A : Finset ℕ} {X C q : ℕ} {T η B : ℝ}
    (hsupport : ∀ n ∈ A, 0 < n ∧ n ≤ X) (hC : 0 < C)
    (hT : 0 < T) (hη : 0 ≤ η) (hB : 0 ≤ B) (hq : T < (q : ℝ))
    (hdiv : ∀ m : ℕ, 0 < m → m ≤ X → T / C < (m : ℝ) →
      ((A.filter (fun n => m ∣ n)).card : ℝ) ≤ B * (m : ℝ)^(-η)) :
    ((A.filter (fun n => q ∣ C * n)).card : ℝ) ≤ B * (T / C)^(-η) := by
  let F := A.filter (fun n => q ∣ C * n)
  change (F.card : ℝ) ≤ _
  by_cases hf : F.Nonempty
  · let g := q.gcd C
    let d := q / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hC
    have hqpos : 0 < q := by exact_mod_cast hT.trans hq
    have hgq : g ∣ q := Nat.gcd_dvd_left _ _
    have hdg : d * g = q := Nat.div_mul_cancel hgq
    have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hqpos hgq) hg
    have hsub : F ⊆ A.filter (fun n => d ∣ n) := by
      intro n hn
      obtain ⟨hnA, hqn⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hnA, (Nat.div_dvd_iff_dvd_mul hgq hg).2 (Nat.dvd_gcd_mul_iff_dvd_mul.2 hqn)⟩
    obtain ⟨n, hn⟩ := hf
    obtain ⟨hnA, hdn⟩ := mem_filter.mp (hsub hn)
    obtain ⟨hnpos, hnX⟩ := hsupport n hnA
    have hdX := (Nat.le_of_dvd hnpos hdn).trans hnX
    have hqC : q ≤ d * C := hdg ▸ Nat.mul_le_mul_left d (Nat.gcd_le_right q hC)
    have htl : T / C < (d : ℝ) := (div_lt_iff₀ (by positivity)).2
      (hq.trans_le (by exact_mod_cast hqC))
    calc
      _ ≤ ((A.filter (fun n => d ∣ n)).card : ℝ) := by exact_mod_cast card_le_card hsub
      _ ≤ _ := hdiv d hd hdX htl
      _ ≤ B * (T / C)^(-η) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (div_pos hT (by positivity)) htl.le (by linarith)) hB
  · rw [not_nonempty_iff_eq_empty.mp hf, card_empty, Nat.cast_zero]
    positivity

theorem large_modulus_bound {ι : Type*} [DecidableEq ι] (S : Finset ι) (level : ι → ℕ)
    {A : Finset ℕ} {X C : ℕ} {T η B : ℝ}
    (hsupport : ∀ n ∈ A, 0 < n ∧ n ≤ X) (hC : 0 < C)
    (hT : 0 < T) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hdiv : ∀ m : ℕ, 0 < m → m ≤ X → T / C < (m : ℝ) →
      ((A.filter (fun n => m ∣ n)).card : ℝ) ≤ B * (m : ℝ)^(-η)) :
    ((A.filter (fun n => T < (((S.filter (fun i => level i ∣ C * n)).lcm level : ℕ) : ℝ))).card : ℝ)
      ≤ (2 : ℝ)^S.card * (B * (T / C)^(-η)) := by
  classical
  let key (n : ℕ) := S.filter (fun i => level i ∣ C * n)
  let E := A.filter (fun n => T < (((key n).lcm level : ℕ) : ℝ))
  change (E.card : ℝ) ≤ _
  have hmap : (E : Set ℕ).MapsTo key S.powerset :=
    fun _ _ => mem_powerset.mpr (filter_subset _ _)
  have hfiber (U : Finset ι) (_ : U ∈ S.powerset) :
      ((E.filter (fun n => key n = U)).card : ℝ) ≤ B * (T / C)^(-η) := by
    by_cases hq : T < ((U.lcm level : ℕ) : ℝ)
    · have hsub : E.filter (fun n => key n = U) ⊆ A.filter (fun n => U.lcm level ∣ C * n) := by
        intro n hn
        obtain ⟨hnE, heq⟩ := mem_filter.mp hn
        apply mem_filter.mpr
        refine ⟨(mem_filter.mp hnE).1, ?_⟩
        rw [← heq]
        exact lcm_dvd (fun i hi => (mem_filter.mp hi).2)
      exact (show ((E.filter (fun n => key n = U)).card : ℝ) ≤
          ((A.filter (fun n => U.lcm level ∣ C * n)).card : ℝ) by
            exact_mod_cast card_le_card hsub).trans (dilution hsupport hC hT hη hB hq hdiv)
    · have he : E.filter (fun n => key n = U) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro n hn
        obtain ⟨hnE, heq⟩ := mem_filter.mp hn
        have hlarge : T < (((key n).lcm level : ℕ) : ℝ) := (mem_filter.mp hnE).2
        exact hq (heq ▸ hlarge)
      rw [he,card_empty,Nat.cast_zero]
      positivity
  calc
    _ = ∑ n ∈ E, (1 : ℝ) := by simp
    _ = ∑ U ∈ S.powerset, ∑ n ∈ E.filter (fun n => key n = U), (1 : ℝ) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ = ∑ U ∈ S.powerset, ((E.filter (fun n => key n = U)).card : ℝ) := by simp
    _ ≤ ∑ _U ∈ S.powerset, (B * (T / C)^(-η)) := sum_le_sum hfiber
    _ = _ := by simp [nsmul_eq_mul]

theorem absorb_conditioning {m W K η : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hW : W ≤ m^(η/2)) : (K*W)*m^(-η) ≤ K*m^(-(η/2)) := by
  calc
    _ ≤ (K*m^(η/2))*m^(-η) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hW hK) (Real.rpow_nonneg hm.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hm]; congr 2 <;> ring

end DigitLayerLargeDivisors

end

-- Component LargeDivisorFloor
section

namespace GoldbachCentralLayer.MajorTransfer

open Finset Filter
open GoldbachSignedPairs
open GoldbachWeightedException (majorCoefficient)
open scoped Classical

noncomputable section

section FixedCutoff

variable [C : GoldbachMajorCutoff]

theorem transfer_at_scale {Y H M : ℕ} {L c : ℝ}
    (hY : 1 ≤ Y) (hH : 0 < H)
    (hModes : (cappedGlobalModes Y L).card ≤ M)
    (hFloor : ∀ n ∈ GoldbachCenterWindows.centralWindow Y, Even n →
      (classModulus (cappedGlobalModes Y L) globalLevel H n : ℝ) ≤
        (Y : ℝ) ^ (81 / 400 : ℝ) →
      c * (Y : ℝ) ≤ (majorCoefficient Y n).re)
    (A : Finset ℕ) (Xambient : ℕ) (B η : ℝ)
    (hsupport : ∀ n ∈ A, n ≤ Xambient) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hdiv : ∀ m : ℕ, 0 < m → m ≤ Xambient → (Y : ℝ) ^ (81 / 400 : ℝ) / H < (m : ℝ) →
      ((A.filter (fun n => m ∣ n)).card : ℝ) ≤ B * (m : ℝ) ^ (-η)) :
    ∃ E : Finset ℕ,
      E ⊆ A ∩ GoldbachCenterWindows.centralWindow Y ∧
      (E.card : ℝ) ≤ (2 : ℝ) ^ M *
        (B * (((Y : ℝ) ^ (81 / 400 : ℝ)) / (H : ℝ)) ^ (-η)) ∧
      ∀ n ∈ A ∩ GoldbachCenterWindows.centralWindow Y, Even n → n ∉ E →
        c * (Y : ℝ) ≤ (majorCoefficient Y n).re := by
  classical
  let W := A ∩ GoldbachCenterWindows.centralWindow Y
  let E := W.filter (fun n =>
    (Y : ℝ) ^ (81 / 400 : ℝ) <
      (classModulus (cappedGlobalModes Y L) globalLevel H n : ℝ))
  have hWsupport : ∀ n ∈ W, 0 < n ∧ n ≤ Xambient := by
    intro n hn
    obtain ⟨hnA, hnWindow⟩ := mem_inter.mp hn
    obtain ⟨hnlo, _⟩ := GoldbachCenterWindows.mem_centralWindow.mp hnWindow
    exact ⟨by omega, hsupport n hnA⟩
  have hWdiv : ∀ m : ℕ, 0 < m → m ≤ Xambient → (Y : ℝ) ^ (81 / 400 : ℝ) / H < (m : ℝ) →
      ((W.filter (fun n => m ∣ n)).card : ℝ) ≤ B * (m : ℝ) ^ (-η) := by
    intro m hm hmX hlarge
    have hsub : W.filter (fun n => m ∣ n) ⊆ A.filter (fun n => m ∣ n) := by
      intro n hn
      obtain ⟨hnW, hmn⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨(mem_inter.mp hnW).1, hmn⟩
    exact (show ((W.filter (fun n => m ∣ n)).card : ℝ) ≤
        ((A.filter (fun n => m ∣ n)).card : ℝ) by exact_mod_cast card_le_card hsub).trans
      (hdiv m hm hmX hlarge)
  have hT : 0 < (Y : ℝ) ^ (81 / 400 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < Y by omega)) _
  have hCount := DigitLayerLargeDivisors.large_modulus_bound (cappedGlobalModes Y L) globalLevel
    (A := W) (X := Xambient) (C := H) (T := (Y : ℝ) ^ (81 / 400 : ℝ))
    (η := η) (B := B) hWsupport hH hT hη hB hWdiv
  have hE : (E.card : ℝ) ≤ (2 : ℝ) ^ (cappedGlobalModes Y L).card *
      (B * (((Y : ℝ) ^ (81 / 400 : ℝ)) / (H : ℝ)) ^ (-η)) := by
    convert hCount using 1 <;> rfl
  refine ⟨E, filter_subset _ _, hE.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hModes)
      (mul_nonneg hB (Real.rpow_nonneg (by positivity) _))
  · intro n hn he hnot
    have hMod : (classModulus (cappedGlobalModes Y L) globalLevel H n : ℝ) ≤
        (Y : ℝ) ^ (81 / 400 : ℝ) := by
      apply le_of_not_gt
      intro hlarge
      exact hnot (mem_filter.mpr ⟨hn, hlarge⟩)
    exact hFloor n (mem_inter.mp hn).2 he hMod

end FixedCutoff

theorem exists_sparse_actual_floor :
    ∃ (C : GoldbachMajorCutoff) (L : ℝ) (H M : ℕ) (c : ℝ),
      0 ≤ L ∧ 0 < H ∧ 0 < c ∧
      (∀ᶠ Y : ℕ in atTop, (@cappedGlobalModes C Y L).card ≤ M) ∧
      (∀ᶠ Y : ℕ in atTop,
        ∀ (A : Finset ℕ) (Xambient : ℕ) (B η : ℝ),
          (∀ n ∈ A, n ≤ Xambient) → 0 ≤ η → 0 ≤ B →
          (∀ m : ℕ, 0 < m → m ≤ Xambient → (Y : ℝ) ^ (81 / 400 : ℝ) / H < (m : ℝ) →
            ((A.filter (fun n => m ∣ n)).card : ℝ) ≤ B * (m : ℝ) ^ (-η)) →
          ∃ E : Finset ℕ,
            E ⊆ A ∩ GoldbachCenterWindows.centralWindow Y ∧
            (E.card : ℝ) ≤ (2 : ℝ) ^ M *
              (B * (((Y : ℝ) ^ (81 / 400 : ℝ)) / (H : ℝ)) ^ (-η)) ∧
            ∀ n ∈ A ∩ GoldbachCenterWindows.centralWindow Y,
              Even n → n ∉ E → c * (Y : ℝ) ≤ (@majorCoefficient C Y n).re) := by
  obtain ⟨C, L, H, M, c, hL, hH, hc, hModes, hFloor⟩ :=
    GoldbachA2a55.StructuredMajorFloor.exists_actual_floor
  letI : GoldbachMajorCutoff := C
  refine ⟨C, L, H, M, c, hL, hH, hc, hModes, ?_⟩
  filter_upwards [hModes, hFloor, eventually_ge_atTop (1 : ℕ)] with Y hM hF hY
  intro A Xambient B η hsupport hη hB hdiv
  exact transfer_at_scale hY hH hM hF A Xambient B η hsupport hη hB hdiv

end
end GoldbachCentralLayer.MajorTransfer

end

-- Component LocalLayerTransfer
section

namespace GoldbachCentralLayer.LocalTransfer
open Finset Filter MeasureTheory GoldbachWeightedException
open scoped Classical
noncomputable section

theorem power_scale {X Y L θ : ℝ} (hX : 0 < X)
    (hscale : X^(1-θ) ≤ L*Y) : X ≤ (L*X^θ)*Y := by
  calc
    _ = X^θ*X^(1-θ) := by rw [← Real.rpow_add hX]; simp
    _ ≤ X^θ*(L*Y) := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring

theorem major_long_scale {E N X Y L H K η θ : ℝ} {M : ℕ}
    (hN : 0 ≤ N) (hX : 0 < X) (hY : 0 < Y)
    (hL : 0 < L) (hH : 0 < H) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hscale : X^(1-θ) ≤ L*Y)
    (h : E ≤ (2:ℝ)^M*((K*N)*(Y^(81/400:ℝ)/H)^(-η))) :
    E ≤ ((2:ℝ)^M*K*H^η*L^((81/400:ℝ)*η))*N*
      X^(-((1-θ)*((81/400:ℝ)*η))) := by
  have hc := GoldbachA2a55.TransferAssembly.major_count_normalize hN
    (Real.rpow_pos_of_pos hX (1-θ)) hY hL hH hK hη hscale h
  rw [← Real.rpow_mul hX.le] at hc
  have he : (1-θ)*(-((81/400:ℝ)*η)) = -((1-θ)*((81/400:ℝ)*η)) := by ring
  simpa only [he] using hc

theorem minor_long_scale {E N X Y L c p W V U KW KV KU θ : ℝ}
    (hE : 0 ≤ E) (hN : 0 < N) (hX : 1 ≤ X)
    (hL : 0 ≤ L) (hc : 0 < c) (hp : 2 ≤ p) (hscale : X^(1-θ) ≤ L*Y)
    (hW : 0 ≤ W) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hKW : 0 ≤ KW) (hKV : 0 ≤ KV) (hKU : 0 ≤ KU)
    (hw : W ≤ KW*(N^p*X^(-1+1/40:ℝ)))
    (hv : V ≤ KV*X^(1+(1/p)/80))
    (hu : U ≤ KU*X^(19/20:ℝ))
    (h : E*(c*Y) ≤ W^(1/p)*V^(1-1/p)*U^(2/p)) :
    E ≤ ((KW^(1/p)*KV^(1-1/p)*KU^(2/p))*L/c)*N*
      X^(-((1/p)/20-θ)) := by
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have hn := GoldbachA2a55.TransferAssembly.minor_count_normalize hE hN hX
    (mul_nonneg hL (by positivity)) hc hp (power_scale hXp hscale)
    hW hV hU hKW hKV hKU hw hv hu h
  calc
    _ ≤ _ := hn
    _ = ((KW^(1/p)*KV^(1-1/p)*KU^(2/p))*L/c)*N*
        (X^θ*X^(-((1/p)/20))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hXp]
      congr 1
      congr 1
      ring

theorem exponent_pos {s : ℕ} {η θ : ℝ} (hη : 0 < η)
    (hθ1 : θ < 1) (hθs : θ < (1/(2*(s:ℝ)))/20) :
    0 < min ((1-θ)*((81/400:ℝ)*η)) ((1/(2*(s:ℝ)))/20-θ) := by
  exact lt_min (mul_pos (sub_pos.mpr hθ1) (mul_pos (by norm_num) hη)) (sub_pos.mpr hθs)

theorem absorb_cost {E K N X Q a ε : ℝ} (hX : 0 < X) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hQ : Q ≤ X^ε) (h : E ≤ K*(Q*N)*X^(-a)) :
    E ≤ K*N*X^(-(a-ε)) := by
  calc
    _ ≤ _ := h
    _ ≤ K*(X^ε*N)*X^(-a) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ hN) hK) (by positivity)
    _ = K*N*(X^ε*X^(-a)) := by ring
    _ = _ := by rw [← Real.rpow_add hX]; congr 1; congr 1; ring

theorem windows_union_bound (A Low U : Finset ℕ) (R : ℝ)
    (hcover : ∀ n ∈ A, n ∉ Low → ∃ Y ∈ U, n ∈ GoldbachCenterWindows.centralWindow Y)
    (hwindow : ∀ Y ∈ U,
      (((A ∩ GoldbachCenterWindows.centralWindow Y).filter
        GoldbachA2a55.TransferAssembly.bad).card:ℝ) ≤ R) :
    ((A.filter GoldbachA2a55.TransferAssembly.bad).card:ℝ) ≤
      (Low.card:ℝ)+(U.card:ℝ)*R := by
  let E (Y : ℕ) := (A ∩ GoldbachCenterWindows.centralWindow Y).filter
    GoldbachA2a55.TransferAssembly.bad
  have hsub : A.filter GoldbachA2a55.TransferAssembly.bad ⊆ Low ∪ U.biUnion E := by
    intro n hn
    obtain ⟨hnA,hbad⟩ := mem_filter.mp hn
    by_cases hLow : n ∈ Low
    · exact mem_union_left _ hLow
    · obtain ⟨Y,hYU,hnY⟩ := hcover n hnA hLow
      exact mem_union_right _ (mem_biUnion.mpr ⟨Y,hYU,mem_filter.mpr
        ⟨mem_inter.mpr ⟨hnA,hnY⟩,hbad⟩⟩)
  have hcard : ((A.filter GoldbachA2a55.TransferAssembly.bad).card:ℝ) ≤
      (Low.card:ℝ)+ ∑ Y ∈ U, ((E Y).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  calc
    _ ≤ _ := hcard
    _ ≤ (Low.card:ℝ)+ ∑ _Y ∈ U, R := add_le_add le_rfl (sum_le_sum hwindow)
    _ = _ := by simp

theorem exists_single_window_bound (s : ℕ) (hs : 0 < s)
    (η Kd KW L θ : ℝ) (hη : 0 < η) (hKd : 0 < Kd) (hKW : 0 < KW)
    (hL : 0 < L) (hθ1 : θ < 1) (hθs : θ < (1/(2*(s:ℝ)))/20) :
    ∃ H : ℕ, 0 < H ∧ ∃ K : ℝ, 0 < K ∧ ∃ Y₀ : ℕ,
      ∀ X Y : ℕ, Y₀ ≤ Y → Y ≤ X →
      (X:ℝ)^(1-θ) ≤ L*(Y:ℝ) →
      ∀ (A : Finset ℕ) (N Q : ℝ), 0 < N → 0 < Q →
      (∀ n ∈ A, n ≤ X) →
      (∀ m : ℕ, 0 < m → m ≤ X → (Y:ℝ)^(81/400:ℝ)/H < (m:ℝ) →
        ((A.filter (fun n => m ∣ n)).card:ℝ) ≤ Kd*(Q*N)*(m:ℝ)^(-η)) →
      DigitCentralMinor.moment A s ≤ KW*(Q*N)^(2*s)*(X:ℝ)^(-1+1/40:ℝ) →
      (((A ∩ GoldbachCenterWindows.centralWindow Y).filter
        GoldbachA2a55.TransferAssembly.bad).card:ℝ) ≤ K*(Q*N)*
          (X:ℝ)^(-(min ((1-θ)*((81/400:ℝ)*η)) ((1/(2*(s:ℝ)))/20-θ))) := by
  classical
  obtain ⟨C,Lmode,H,M,c,_hLmode,hH,hc,_hModes,hFloor⟩ :=
    GoldbachCentralLayer.MajorTransfer.exists_sparse_actual_floor
  letI : GoldbachMajorCutoff := C
  let p : ℝ := 2*(s:ℝ)
  have hp : 2 ≤ p := by
    dsimp [p]
    have : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    linarith
  have hp0 : 0 < p := by linarith
  let ρ : ℝ := (1/p)/80
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨KV,hKV,henergy⟩ := GoldbachA2a55.TransferAssembly.energy_uniform ρ hρ
  obtain ⟨D,hD,hminor⟩ := DigitSmoothMinor.minor_power
  let KU : ℝ := D*(4:ℝ)^(19/20:ℝ)
  have hKU : 0 < KU := by dsimp [KU]; positivity
  let aMajor : ℝ := (1-θ)*((81/400:ℝ)*η)
  let aMinor : ℝ := (1/p)/20-θ
  let KMajor : ℝ := (2:ℝ)^M*Kd*(H:ℝ)^η*L^((81/400:ℝ)*η)
  let KMinor : ℝ := (KW^(1/p)*KV^(1-1/p)*KU^(2/p))*L/c
  have hKMajor : 0 < KMajor := by dsimp [KMajor]; positivity
  have hKMinor : 0 < KMinor := by dsimp [KMinor]; positivity
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp
    (hFloor.and (hminor.and (henergy.and (eventually_ge_atTop (1:ℕ)))))
  refine ⟨H,hH,KMajor+KMinor,add_pos hKMajor hKMinor,Y₀,?_⟩
  intro X Y hY₀' hYX hscale A N Q hN hQ hsupport hdiv hmom
  obtain ⟨hmajor,hminorY,henergyY,hY⟩ := hY₀ Y hY₀'
  have hYp : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hX : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hXp : 0 < (X:ℝ) := zero_lt_one.trans_le hX
  have hQN : 0 < Q*N := mul_pos hQ hN
  obtain ⟨E,hEsub,hEcount,hEfloor⟩ := hmajor A X (Kd*(Q*N)) η hsupport hη.le
    (by positivity) hdiv
  have hMajCount : (E.card:ℝ) ≤ KMajor*(Q*N)*(X:ℝ)^(-aMajor) :=
    major_long_scale hQN.le hXp hYp hL (by exact_mod_cast hH) hKd.le hη.le hscale hEcount
  let F : Finset ℕ := ((A ∩ GoldbachCenterWindows.centralWindow Y).filter
    GoldbachA2a55.TransferAssembly.bad) \ E
  have hFA : F ⊆ A := by
    intro n hn
    exact (mem_inter.mp (mem_filter.mp (mem_sdiff.mp hn).1).1).1
  have hFbad : ∀ n ∈ F, GoldbachPolynomialMinor205.representations n = 0 := by
    intro n hn
    exact GoldbachA2a55.TransferAssembly.representations_zero (mem_filter.mp (mem_sdiff.mp hn).1).2
  have hFfloor : ∀ n ∈ F, c*(Y:ℝ) ≤ (majorCoefficient Y n).re := by
    intro n hn
    obtain ⟨hn,hnot⟩ := mem_sdiff.mp hn
    obtain ⟨hn,hbad⟩ := mem_filter.mp hn
    exact hEfloor n hn hbad.1 hnot
  let W : ℝ := KW*((Q*N)^p*(X:ℝ)^(-1+1/40:ℝ))
  let V : ℝ := KV*(X:ℝ)^(1+ρ)
  let U : ℝ := KU*(X:ℝ)^(19/20:ℝ)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hUbound : ∀ t ∈ Set.Icc (0:ℝ) 1, t ∈ DigitCentralMinor.smallArcs Y →
      ‖primeSeries Y t‖ ≤ U := by
    intro t ht hnot
    apply (hminorY t ht hnot).trans
    have h := DigitLocalScale.raise_upper_scale (by positivity : (0:ℝ) ≤ Y)
      hXp.le hD.le (by exact_mod_cast hYX) (by norm_num : (0:ℝ) ≤ 19/20)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have hmoment : DigitCentralMinor.moment A s ≤ W := by
    have hpow : (Q*N)^p = (Q*N)^(2*s) := by
      rw [show p = ((2*s:ℕ):ℝ) by dsimp [p]; push_cast; rfl, Real.rpow_natCast]
    simpa only [W,hpow,mul_assoc] using hmom
  have hraw := DigitCentralMinor.bad_targets_bound Y A F hFA s (by omega) hU
    hFbad hFfloor hUbound (henergyY X hYX) hmoment
  have hexp : 1/(s:ℝ) = 2/p := by dsimp [p]; field_simp
  rw [hexp] at hraw
  have hMinCount : (F.card:ℝ) ≤ KMinor*(Q*N)*(X:ℝ)^(-aMinor) :=
    minor_long_scale (by positivity) hQN hX hL.le hc hp hscale hW hV hU
      hKW.le hKV.le hKU.le le_rfl le_rfl le_rfl hraw
  calc
    _ ≤ (E.card:ℝ)+(F.card:ℝ) := GoldbachA2a55.TransferAssembly.count_split _ E _
    _ ≤ KMajor*(Q*N)*(X:ℝ)^(-aMajor)+KMinor*(Q*N)*(X:ℝ)^(-aMinor) := by
      exact add_le_add hMajCount hMinCount
    _ ≤ _ := GoldbachA2a55.TransferAssembly.sum_savings hX hQN.le hKMajor.le hKMinor.le

end
end GoldbachCentralLayer.LocalTransfer

end

-- Component WindowScales
section

namespace GoldbachCentralLayer.WindowScales
open Finset Filter

theorem choose_truncation {s : ℕ} (hs : 0 < s) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, 2 ≤ M ∧
      2/(M:ℝ) < min ((1-1/(M:ℝ))*((81/400:ℝ)*η))
        ((1/(2*(s:ℝ)))/20-1/(M:ℝ)) := by
  let u : ℝ := min (1/4) (min (((81/400:ℝ)*η)/8) (((1/(2*(s:ℝ)))/20)/4))
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hu
  let M := m+1
  have hMpos : 0 < (M:ℝ) := by dsimp [M]; positivity
  have htpos : 0 < 1/(M:ℝ) := by positivity
  have ht : 1/(M:ℝ) < u := by simpa only [M,Nat.cast_add,Nat.cast_one] using hm
  have hquarter : 1/(M:ℝ) < 1/4 := ht.trans_le (min_le_left ..)
  have hsmall₁ : 1/(M:ℝ) < ((81/400:ℝ)*η)/8 :=
    ht.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hsmall₂ : 1/(M:ℝ) < ((1/(2*(s:ℝ)))/20)/4 :=
    ht.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hM : 2 ≤ M := by
    by_contra! h
    have : M=1 := by dsimp [M] at *; omega
    norm_num [this] at hquarter
  refine ⟨M,hM,lt_min ?_ ?_⟩
  · have hcoef : 0 < (81/400:ℝ)*η := by positivity
    rw [show (2:ℝ)/(M:ℝ)=2*(1/(M:ℝ)) by ring]
    have hproduct : (1/2:ℝ)*((81/400:ℝ)*η) <
        (1-1/(M:ℝ))*((81/400:ℝ)*η) :=
      mul_lt_mul_of_pos_right (by linarith) hcoef
    linarith
  · rw [show (2:ℝ)/(M:ℝ)=2*(1/(M:ℝ)) by ring]
    linarith

theorem truncated_power_le (b k M : ℕ) (hb : 2 ≤ b) (hM : 0 < M) :
    ((b^(k/M):ℕ):ℝ) ≤ ((b^k:ℕ):ℝ)^(1/(M:ℝ)) := by
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hbR
  simpa only [div_eq_mul_inv,one_div,one_mul] using (Nat.cast_div_le (m:=k) (n:=M) (α:=ℝ))

theorem linear_cost (b : ℕ) (hb : 2 ≤ b) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (k:ℝ)+1 ≤ C*((b^k:ℕ):ℝ)^θ := by
  let q : ℝ := (b:ℝ)^θ
  have hq : 1 < q := Real.one_lt_rpow (by exact_mod_cast (show 1 < b by omega)) hθ
  let C : ℝ := max 1 (1/(q-1))
  have hC : 1 ≤ C := le_max_left ..
  have hCq : 1 ≤ C*(q-1) := (div_le_iff₀ (sub_pos.mpr hq)).mp (le_max_right ..)
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  intro k
  have hpow : 1+(k:ℝ)*(q-1) ≤ q^k := by
    simpa using one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ q-1) k
  have hbound : (k:ℝ)+1 ≤ C*q^k := by
    have h₁ := mul_le_mul_of_nonneg_left hCq (Nat.cast_nonneg k)
    have h₂ := mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hC)
    nlinarith
  have he : q^k = ((b^k:ℕ):ℝ)^θ := by
    dsimp [q]
    rw [Nat.cast_pow,← Real.rpow_mul_natCast (by positivity),
      ← Real.rpow_natCast_mul (by positivity)]
    congr 1
    ring
  simpa only [he] using hbound

noncomputable def lowExponent (b M : ℕ) : ℝ := Real.log (4/3:ℝ)/((M:ℝ)*Real.log (b:ℝ))

theorem lowExponent_pos (b M : ℕ) (hb : 2 ≤ b) (hM : 0 < M) :
    0 < lowExponent b M := by
  exact div_pos (Real.log_pos (by norm_num))
    (mul_pos (by exact_mod_cast hM) (Real.log_pos (by exact_mod_cast (show 1 < b by omega))))

theorem low_decay (b k M : ℕ) (hb : 2 ≤ b) (hM : 0 < M) :
    (3/4:ℝ)^(k/M) ≤ (4/3:ℝ)*((b^k:ℕ):ℝ)^(-lowExponent b M) := by
  have hbR : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hlog : Real.log (b:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < b by omega))).ne'
  have hM' : (M:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have he : (3/4:ℝ)^((k:ℝ)/(M:ℝ)) = ((b^k:ℕ):ℝ)^(-lowExponent b M) := by
    rw [Nat.cast_pow,Real.rpow_def_of_pos (by norm_num),Real.rpow_def_of_pos (pow_pos hbR _),
      Real.log_pow]
    have hr : Real.log (3/4:ℝ) = -Real.log (4/3:ℝ) := by
      rw [show (3/4:ℝ)=(4/3:ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hr]
    congr 1
    dsimp [lowExponent]
    field_simp
  simpa only [he] using CentralWeight.LeadingZeros.floor_decay k M hM

theorem residual_power_large (b k M T : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hk : 2*T ≤ k) : T ≤ b^(k-k/M) := by
  have hd : k/M ≤ k/2 := Nat.div_le_div_left hM (by norm_num)
  have hlen : T ≤ k-k/M := by omega
  calc
    _ ≤ k-k/M := hlen
    _ ≤ 2^(k-k/M) := Nat.le_of_lt (Nat.lt_two_pow_self (n:=k-k/M))
    _ ≤ _ := Nat.pow_le_pow_left hb _

end GoldbachCentralLayer.WindowScales

end

-- Component BernoulliMultiples
section

open Finset
open scoped BigOperators
namespace CentralWeight.BernoulliBlock

lemma weight_le_three_quarters {k : ℕ} {p : ℝ} (hp : 1 / 4 ≤ p) (hp1 : p ≤ 3 / 4)
    (w : Word k) : weight p w ≤ (3 / 4 : ℝ) ^ k := by
  unfold weight
  calc
    _ ≤ ∏ _i : Fin k, (3 / 4 : ℝ) := by
      apply prod_le_prod₀
      · intro i hi
        split_ifs <;> linarith
      · intro i hi
        split_ifs <;> linarith
    _ = _ := by simp only [prod_const, card_univ, Fintype.card_fin]

lemma eq_of_divisible_add {m a c z : ℕ} (ha : a < m) (hc : c < m)
    (hda : m ∣ a + z) (hdc : m ∣ c + z) : a = c := by
  have hd1 : m ∣ a - c := by simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hda hdc
  have hd2 : m ∣ c - a := by simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hdc hda
  have h1 := Nat.eq_zero_of_dvd_of_lt hd1 ((Nat.sub_le a c).trans_lt ha)
  have h2 := Nat.eq_zero_of_dvd_of_lt hd2 ((Nat.sub_le c a).trans_lt hc)
  omega

lemma low_divisible_subsingleton {r : ℕ} (b m z : ℕ) (hb : 2 ≤ b) (hscale : b ^ r ≤ m) :
    ((univ : Finset (Word r)).filter (fun w => m ∣ value b w + z)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  apply value_injective b hb
  exact eq_of_divisible_add ((value_lt_pow b hb u).trans_le hscale)
    ((value_lt_pow b hb v).trans_le hscale) (mem_filter.mp hu).2 (mem_filter.mp hv).2

lemma low_divisible_weight {r : ℕ} (b m z : ℕ) (hb : 2 ≤ b) (hscale : b ^ r ≤ m)
    {p : ℝ} (hp : 1 / 4 ≤ p) (hp1 : p ≤ 3 / 4) :
    (∑ w : Word r, if m ∣ value b w + z then weight p w else 0) ≤ (3 / 4 : ℝ) ^ r := by
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _w ∈ (univ : Finset (Word r)).filter (fun w => m ∣ value b w + z),
        (3 / 4 : ℝ) ^ r := sum_le_sum (fun w hw => weight_le_three_quarters hp hp1 w)
    _ = ((((univ : Finset (Word r)).filter (fun w => m ∣ value b w + z)).card : ℕ) : ℝ) *
        (3 / 4 : ℝ) ^ r := by simp
    _ ≤ 1 * (3 / 4 : ℝ) ^ r := mul_le_mul_of_nonneg_right
      (by exact_mod_cast low_divisible_subsingleton b m z hb hscale) (by positivity)
    _ = _ := one_mul _

theorem divisible_weight_append (b m r h : ℕ) (hb : 2 ≤ b) (hscale : b ^ r ≤ m)
    {p : ℝ} (hp : 1 / 4 ≤ p) (hp1 : p ≤ 3 / 4) :
    (∑ w : Word (r + h), if m ∣ value b w then weight p w else 0) ≤ (3 / 4 : ℝ) ^ r := by
  classical
  rw [← (joinEquiv r h).sum_comp, Fintype.sum_prod_type, sum_comm]
  change (∑ v : Word h, ∑ u : Word r,
    if m ∣ value b (Fin.append u v) then weight p (Fin.append u v) else 0) ≤ _
  simp_rw [value_append, weight_append]
  have hi (v : Word h) :
      (∑ u : Word r, if m ∣ value b u + b ^ r * value b v then weight p u * weight p v else 0) ≤
        (3 / 4 : ℝ) ^ r * weight p v := by
    simpa only [sum_mul, ite_mul, zero_mul] using mul_le_mul_of_nonneg_right (low_divisible_weight b m (b ^ r * value b v) hb hscale hp hp1)
      (weight_nonneg (by linarith) (by linarith) v)
  calc
    _ ≤ ∑ v : Word h, (3 / 4 : ℝ) ^ r * weight p v := sum_le_sum (fun v hv => hi v)
    _ = _ := by rw [← mul_sum, weight_total, mul_one]

end CentralWeight.BernoulliBlock

end

-- Component MultiplesScale
section

namespace CentralWeight.Multiples

lemma exists_scale (b k m : ℕ) (hb : 1 ≤ b) (hm : 1 ≤ m) (hcap : m ≤ b ^ k) :
    ∃ r ≤ k, b ^ r ≤ m ∧ m ≤ b ^ (r + 1) := by
  induction k with
  | zero => refine ⟨0, le_rfl, hm, ?_⟩; simp only [pow_zero] at hcap; simpa using hcap.trans hb
  | succ k ih =>
    by_cases h : m ≤ b ^ k
    · obtain ⟨r, hr, hlo, hhi⟩ := ih h
      exact ⟨r, by omega, hlo, hhi⟩
    · exact ⟨k, by omega, by omega, hcap⟩

noncomputable def exponent (b : ℕ) : ℝ := Real.log (4 / 3 : ℝ) / Real.log (b : ℝ)

lemma exponent_pos (b : ℕ) (hb : 2 ≤ b) : 0 < exponent b := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos hbR)

lemma decay_le_modulus (b r m : ℕ) (hb : 2 ≤ b) (hm : 0 < m)
    (hscale : m ≤ b ^ (r + 1)) :
    (3 / 4 : ℝ) ^ r ≤ (4 / 3 : ℝ) * (m : ℝ) ^ (-exponent b) := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have he : 0 < exponent b := exponent_pos b hb
  have hbase : (b : ℝ) ^ exponent b = (4 / 3 : ℝ) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hbR)]
    have hl : Real.log (b : ℝ) * exponent b = Real.log (4 / 3 : ℝ) := by
      unfold exponent
      field_simp [(Real.log_pos hbR).ne']
    rw [hl, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
  have hpow : (m : ℝ) ^ exponent b ≤ (4 / 3 : ℝ) ^ (r + 1) := by
    calc
      _ ≤ ((b : ℝ) ^ (r + 1)) ^ exponent b :=
        Real.rpow_le_rpow hmR.le (by exact_mod_cast hscale) he.le
      _ = _ := by
        rw [← Real.rpow_natCast_mul (Nat.cast_nonneg b), mul_comm,
          Real.rpow_mul_natCast (Nat.cast_nonneg b), hbase]
  rw [Real.rpow_neg hmR.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hmR _)).mpr
  calc
    _ ≤ (3 / 4 : ℝ) ^ r * (4 / 3 : ℝ) ^ (r + 1) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (4 / 3 : ℝ) := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num

theorem remove_common_weight {N T : ℕ} {w R K : ℝ}
    (_hw : 0 < w) (hK : 0 ≤ K) (_hR : 0 ≤ R)
    (hlayer : 1 ≤ K * (N : ℝ) * w) (hweighted : (T : ℝ) * w ≤ R) :
    (T : ℝ) ≤ K * (N : ℝ) * R := by
  have hmul := mul_le_mul_of_nonneg_left hlayer (Nat.cast_nonneg T)
  have hupper := mul_le_mul_of_nonneg_left hweighted (mul_nonneg hK (Nat.cast_nonneg N))
  nlinarith

end CentralWeight.Multiples

end

-- Component LayerMultiples
section

open Finset
open scoped BigOperators
namespace CentralWeight.Multiples
open CentralWeight.BernoulliBlock

theorem layer_bound_at_scale (b k j m r : ℕ) (hb : 2 ≤ b)
    (hj : 0 < j) (hjk : j < k) (hlo : k ≤ 4 * j) (hhi : 4 * j ≤ 3 * k)
    (hr : r ≤ k) (hscale : b ^ r ≤ m) :
    ((((range k).powersetCard j).filter (fun s => m ∣ ∑ i ∈ s, b ^ i)).card : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) * (3 / 4 : ℝ) ^ r := by
  let p : ℝ := (j : ℝ) / k
  have hkR : (0 : ℝ) < k := by exact_mod_cast hj.trans hjk
  have hp0 : 0 < p := div_pos (by exact_mod_cast hj) hkR
  have hp1 : p < 1 := (div_lt_one hkR).mpr (by exact_mod_cast hjk)
  have hpQ : 1 / 4 ≤ p := by
    apply (le_div_iff₀ hkR).mpr
    have h : (k : ℝ) ≤ 4 * (j : ℝ) := by exact_mod_cast hlo
    linarith
  have hpT : p ≤ 3 / 4 := by
    apply (div_le_iff₀ hkR).mpr
    have h : 4 * (j : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hhi
    linarith
  have hw : 0 < p ^ j * (1 - p) ^ (k - j) := by positivity
  have hweighted :
      ((((range k).powersetCard j).filter (fun s => m ∣ ∑ i ∈ s, b ^ i)).card : ℝ) *
        (p ^ j * (1 - p) ^ (k - j)) ≤ (3 / 4 : ℝ) ^ r := by
    apply (layer_multiples_weight_le b k j m hp0.le hp1.le).trans
    have h := divisible_weight_append b m r (k - r) hb hscale hpQ hpT
    have he : r + (k - r) = k := by omega
    exact he ▸ h
  have hmass := binomial_mode_mass_lower_bound hj hjk
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlayer : 1 ≤ ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) *
      (p ^ j * (1 - p) ^ (k - j)) := by
    have hmass' : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        (k.choose j : ℝ) * ((j : ℝ) / k) ^ j * (1 - (j : ℝ) / k) ^ (k - j) := by
      simpa only [one_div] using hmass
    have h := (div_le_iff₀ hk1).mp hmass'
    dsimp [p]
    nlinarith only [h]
  exact remove_common_weight hw (by positivity) (by positivity) hlayer hweighted

theorem layer_multiples_bound (b k j m : ℕ) (hb : 2 ≤ b)
    (hlo : k ≤ 4 * j) (hhi : 4 * j ≤ 3 * k) (hm : 1 ≤ m) (hcap : m ≤ b ^ k) :
    ((((range k).powersetCard j).filter (fun s => m ∣ ∑ i ∈ s, b ^ i)).card : ℝ) ≤
      (4 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) * (m : ℝ) ^ (-exponent b) := by
  by_cases hk : k = 0
  · subst k
    have hj : j = 0 := by omega
    have hm1 : m = 1 := by simp only [pow_zero] at hcap; omega
    subst j
    subst m
    norm_num
  · have hj : 0 < j := by omega
    have hjk : j < k := by omega
    obtain ⟨r, hr, hlow, hupp⟩ := exists_scale b k m (by omega) hm hcap
    have hcount := layer_bound_at_scale b k j m r hb hj hjk hlo hhi hr hlow
    have hdecay := decay_le_modulus b r m hb (by omega) hupp
    calc
      _ ≤ ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) * (3 / 4 : ℝ) ^ r := hcount
      _ ≤ ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) *
          ((4 / 3 : ℝ) * (m : ℝ) ^ (-exponent b)) := by gcongr
      _ = _ := by ring

end CentralWeight.Multiples

end

-- Component LayerAnalyticInputs
section

namespace CentralWeight
open Finset

theorem positionValues_multiples (b k j m : ℕ) (hb : 2 ≤ b) (hlo : k ≤ 4*j)
    (hhi : 4*j ≤ 3*k) (hm : 1 ≤ m) (hmX : m ≤ b^k) :
    (((positionValues b k j).filter (fun n => m ∣ n)).card : ℝ) ≤
      (4/3:ℝ) * (((k+1:ℕ):ℝ)*(k.choose j:ℝ)) * (m:ℝ)^(-Multiples.exponent b) := by
  rw [filter_positionValues_card b k j hb]
  simpa only [mul_assoc] using Multiples.layer_multiples_bound b k j m hb hlo hhi hm hmX

theorem layer_inputs (b : ℕ) (hb : 2 ≤ b) :
    ∃ (s : ℕ) (η Kd KW : ℝ), 0 < s ∧ 0 < η ∧ 0 < Kd ∧ 0 < KW ∧
      ∀ k j : ℕ, 0 < k → k ≤ 4*j → 4*j ≤ 3*k →
        (∀ m : ℕ, 1 ≤ m → m ≤ b^k →
          (((positionValues b k j).filter (fun n => m ∣ n)).card:ℝ) ≤
          Kd*((((k+1:ℕ):ℝ))*(k.choose j:ℝ))*(m:ℝ)^(-η)) ∧
        DigitCentralMinor.moment (positionValues b k j) s ≤
          KW*((((k+1:ℕ):ℝ)*(k.choose j:ℝ))^(2*s))*((b^k:ℕ):ℝ)^(-1+1/40:ℝ) := by
  obtain ⟨s,hs,KW,hKW,h⟩ := uniform_integer_layer_moment b hb
  refine ⟨s, Multiples.exponent b, 4/3, KW, hs, Multiples.exponent_pos b hb, by norm_num, hKW, ?_⟩
  intro k j hk hlo hhi
  exact ⟨fun m => positionValues_multiples b k j m hb hlo hhi, h k j hk hlo hhi⟩

end CentralWeight

end

-- Component LayerWindowAssembly
section

namespace GoldbachCentralLayer.LayerAssembly
open Finset Filter MeasureTheory CentralWeight
open scoped Classical
noncomputable section

theorem all_layers_from_windows (b : ℕ) (hb : 2 ≤ b) (M : ℕ) (hM : 2 ≤ M)
    (a K : ℝ) (ha : 2/(M:ℝ) < a) (hK : 0 < K) (Y₀ : ℕ)
    (hlocal : ∀ k j Y : ℕ, 0 < k → k ≤ 4*j → 4*j ≤ 3*k → Y₀ ≤ Y → Y ≤ b^k →
      ((b^k:ℕ):ℝ)^(1-1/(M:ℝ)) ≤ 48*(Y:ℝ) →
      (((positionValues b k j ∩ GoldbachCenterWindows.centralWindow Y).filter
        GoldbachA2a55.TransferAssembly.bad).card:ℝ) ≤
        K*(((k+1:ℕ):ℝ)*(k.choose j:ℝ))*((b^k:ℕ):ℝ)^(-a)) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k j : ℕ, k ≤ 4*j → 4*j ≤ 3*k →
      (((positionValues b k j).filter GoldbachA2a55.TransferAssembly.bad).card:ℝ) ≤
        C*(1+(k.choose j:ℝ))^(1-δ) := by
  let θ : ℝ := 1/(M:ℝ)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨Cq,hCq,hQ⟩ := WindowScales.linear_cost b hb hθ
  let γ := WindowScales.lowExponent b M
  have hγ : 0 < γ := WindowScales.lowExponent_pos b M hb (by omega)
  let α : ℝ := min γ (a-2*θ)
  have hα : 0 < α := lt_min hγ (by dsimp [θ]; rw [show 2*(1/(M:ℝ))=2/(M:ℝ) by ring]; linarith)
  let D : ℝ := 4/3+49*K*Cq
  have hD : 0 < D := by dsimp [D]; positivity
  let J : ℕ := 2*(48*Y₀+24)+1
  have hlarge : ∀ k j : ℕ, J ≤ k → k ≤ 4*j → 4*j ≤ 3*k →
      (((positionValues b k j).filter GoldbachA2a55.TransferAssembly.bad).card:ℝ) ≤
        D*(k.choose j:ℝ)*((b^k:ℕ):ℝ)^(-α) := by
    intro k j hk hj hj'
    let X := b^k
    let r := k/M
    let B := b^r
    let A := positionValues b k j
    let N : ℝ := (k.choose j:ℝ)
    have hjk : j ≤ k := by omega
    have hN : 0 < N := by dsimp [N]; exact_mod_cast Nat.choose_pos hjk
    have hX : 1 ≤ (X:ℝ) := by
      have : 0 < X := pow_pos (by omega : 0 < b) k
      exact_mod_cast (show 1 ≤ X by omega)
    have hXp : 0 < (X:ℝ) := zero_lt_one.trans_le hX
    have hB : 0 < B := pow_pos (by omega : 0 < b) _
    have hr : r ≤ k := Nat.div_le_self ..
    have hfactor : X = B*b^(k-r) := by dsimp [X,B]; rw [← pow_add,Nat.add_sub_of_le hr]
    have hres : 48*Y₀+24 ≤ b^(k-r) :=
      WindowScales.residual_power_large b k M (48*Y₀+24) hb hM (by dsimp [J] at hk; omega)
    have hbase : 24*B ≤ X := by
      rw [hfactor]
      nlinarith [Nat.mul_le_mul_left B hres]
    have hthreshold : (48*B)*Y₀ ≤ X := by
      rw [hfactor]
      nlinarith [Nat.mul_le_mul_left B hres]
    obtain ⟨U,hUcard,hU,hcover⟩ := SparseCentralCover.cover X B hB hbase
    let Low := A.filter (fun n => n < b^(k-r))
    have hcover' : ∀ n ∈ A, n ∉ Low → ∃ Y ∈ U, n ∈ GoldbachCenterWindows.centralWindow Y := by
      intro n hn hnot
      have hnlo : b^(k-r) ≤ n := by
        by_contra! h
        exact hnot (mem_filter.mpr ⟨hn,h⟩)
      have hnX : n ≤ X := (mem_range.mp (positionValues_range b k j hb hn)).le
      obtain ⟨Y,hYU,hlo,hhi⟩ := hcover n (LeadingZeros.retained_scale b k r n hr hnlo) hnX
      exact ⟨Y,hYU,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩,hlo,hhi⟩⟩
    have hBr : (B:ℝ) ≤ (X:ℝ)^θ := WindowScales.truncated_power_le b k M hb (by omega)
    have hwindow : ∀ Y ∈ U,
        (((A ∩ GoldbachCenterWindows.centralWindow Y).filter
          GoldbachA2a55.TransferAssembly.bad).card:ℝ) ≤
        K*(((k+1:ℕ):ℝ)*N)*(X:ℝ)^(-a) := by
      intro Y hYU
      obtain ⟨hYpos,hYX,hXY⟩ := hU Y hYU
      have hY₀ : Y₀ ≤ Y := Nat.le_of_mul_le_mul_left (hthreshold.trans hXY) (by positivity)
      apply hlocal k j Y (by dsimp [J] at hk; omega) hj hj' hY₀ hYX
      apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hXp θ)).mp
      calc
        _ = (X:ℝ) := by rw [← Real.rpow_add hXp]; simp [θ]
        _ ≤ (48:ℝ)*(B:ℝ)*(Y:ℝ) := by exact_mod_cast hXY
        _ ≤ (X:ℝ)^θ*(48*(Y:ℝ)) := by nlinarith [mul_le_mul_of_nonneg_right hBr (Nat.cast_nonneg Y)]
        _ = _ := by ring
    have hcount := LocalTransfer.windows_union_bound A Low U _ hcover' hwindow
    have hLow : (Low.card:ℝ) ≤ (4/3:ℝ)*N*(X:ℝ)^(-γ) := by
      calc
        _ ≤ N*(3/4:ℝ)^r := positionValues_low b k j r hb hj hr
        _ ≤ N*((4/3:ℝ)*(X:ℝ)^(-γ)) :=
          mul_le_mul_of_nonneg_left (WindowScales.low_decay b k M hb (by omega)) hN.le
        _ = _ := by ring
    have hUreal : (U.card:ℝ) ≤ 49*(X:ℝ)^θ := by
      have hcard : U.card ≤ 49*B := by omega
      exact (show (U.card:ℝ) ≤ 49*(B:ℝ) by exact_mod_cast hcard).trans
        (mul_le_mul_of_nonneg_left hBr (by norm_num))
    have hwin : (U.card:ℝ)*(K*(((k+1:ℕ):ℝ)*N)*(X:ℝ)^(-a)) ≤
        (49*K*Cq)*N*(X:ℝ)^(-(a-2*θ)) := by
      have hQr : ((k+1:ℕ):ℝ) ≤ Cq*(X:ℝ)^θ := by simpa only [Nat.cast_add,Nat.cast_one] using hQ k
      calc
        _ ≤ (49*(X:ℝ)^θ)*(K*((Cq*(X:ℝ)^θ)*N)*(X:ℝ)^(-a)) := by gcongr
        _ = (49*K*Cq)*N*((X:ℝ)^θ*(X:ℝ)^θ*(X:ℝ)^(-a)) := by ring
        _ = _ := by rw [← Real.rpow_add hXp,← Real.rpow_add hXp]; congr 1; congr 1; ring
    calc
      _ ≤ _ := hcount
      _ ≤ (4/3:ℝ)*N*(X:ℝ)^(-γ)+(49*K*Cq)*N*(X:ℝ)^(-(a-2*θ)) := add_le_add hLow hwin
      _ ≤ _ := GoldbachA2a55.TransferAssembly.sum_savings hX hN.le (by norm_num) (by positivity)
  let δ : ℝ := min α (1/2)
  have hδ : 0 < δ := lt_min hα (by norm_num)
  have hδ1 : δ < 1 := (min_le_right ..).trans_lt (by norm_num)
  refine ⟨δ,D+(b:ℝ)^J+1,hδ,hδ1,by positivity,?_⟩
  intro k j hj hj'
  have hjk : j ≤ k := by omega
  have hN : 1 ≤ (k.choose j:ℝ) := by exact_mod_cast (Nat.choose_pos hjk)
  have hcard : (positionValues b k j).card = k.choose j := BernoulliBlock.layer_image_card b k j hb
  have hNX : (k.choose j:ℝ) ≤ ((b^k:ℕ):ℝ) := by
    exact_mod_cast (show k.choose j ≤ b^k by rw [← hcard]; exact (card_le_card (positionValues_range b k j hb)).trans_eq (card_range _))
  have hpow : 1 ≤ (1+(k.choose j:ℝ))^(1-δ) := Real.one_le_rpow (by linarith) (by linarith)
  by_cases hk : J ≤ k
  · calc
      _ ≤ _ := hlarge k j hk hj hj'
      _ ≤ D*(1+(k.choose j:ℝ))^(1-δ) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (DigitPopulationSaving.convert_scale hN hNX hδ.le hδ1.le (min_le_left ..)) hD.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith [pow_nonneg (show (0:ℝ) ≤ b by positivity) J]) (by positivity)
  · have hsmall : (((positionValues b k j).filter GoldbachA2a55.TransferAssembly.bad).card:ℝ) ≤ (b:ℝ)^J := by
      calc
        _ ≤ (k.choose j:ℝ) := by exact_mod_cast (card_filter_le _ _).trans_eq hcard
        _ ≤ ((b^k:ℕ):ℝ) := hNX
        _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < b) (show k ≤ J by omega)
    calc
      _ ≤ _ := hsmall
      _ ≤ D+(b:ℝ)^J+1 := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow

theorem central_weight_exceptions (b : ℕ) (hb : 2 ≤ b) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k j : ℕ, k ≤ 4*j → 4*j ≤ 3*k →
      (((positionValues b k j).filter GoldbachA2a55.TransferAssembly.bad).card:ℝ) ≤
        C*(1+(k.choose j:ℝ))^(1-δ) := by
  obtain ⟨s,η,Kd,KW,hs,hη,hKd,hKW,hinputs⟩ := CentralWeight.layer_inputs b hb
  obtain ⟨M,hM,hgain⟩ := WindowScales.choose_truncation hs hη
  let θ : ℝ := 1/(M:ℝ)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by
    dsimp [θ]
    exact (div_lt_one (by positivity : (0:ℝ)<M)).2 (by exact_mod_cast (show 1 < M by omega))
  have hθs : θ < (1/(2*(s:ℝ)))/20 := by
    have h := hgain.trans_le (min_le_right ..)
    have htwo : (0:ℝ) < 2/(M:ℝ) := by positivity
    dsimp [θ]
    linarith
  obtain ⟨H,hH,K,hK,Y₀,hlocal⟩ := LocalTransfer.exists_single_window_bound
    s hs η Kd KW 48 θ hη hKd hKW (by norm_num) hθ1 hθs
  apply all_layers_from_windows b hb M hM
    (min ((1-θ)*((81/400:ℝ)*η)) ((1/(2*(s:ℝ)))/20-θ)) K hgain hK Y₀
  intro k j Y hk hj hj' hY₀ hYX hscale
  have hN : 0 < (k.choose j:ℝ) := by exact_mod_cast Nat.choose_pos (show j ≤ k by omega)
  obtain ⟨hdiv,hmom⟩ := hinputs k j hk hj hj'
  exact hlocal (b^k) Y hY₀ hYX hscale (positionValues b k j) (k.choose j:ℝ) ((k+1:ℕ):ℝ)
    hN (by positivity) (fun n hn => (mem_range.mp (positionValues_range b k j hb hn)).le)
    (fun m hm hmX _hlarge => hdiv m (by omega) hmX) hmom

end
end GoldbachCentralLayer.LayerAssembly

end

-- Component FullCentralLayer
section

namespace CentralWeight
theorem full_central_pairing :
have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x1 * ↑x2); ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∀ (x6 x7 : ℕ), x6 ≤ (4 : ℕ) * x7 → (4 : ℕ) * x7 ≤ (3 : ℕ) * x6 → ∀ (x10 : Finset ℕ), (∀ x11 ∈ x10, Even x11 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ x13 + x14 = x11) → ‖∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x14 ∈ Finset.range x6, ((1 : ℂ) + x1 (x2 ^ x14) x12 * x1 (1 : ℕ) x13)) * Star.star (x1 x7 x13)) * Star.star (∑ x13 ∈ x10, x1 x13 x12)‖ ≤ x5 * ((1 : ℝ) + ↑(x6.choose x7)) ^ ((1 : ℝ) - x4) :=
  Pairing.h4_of_layer_count GoldbachCentralLayer.LayerAssembly.central_weight_exceptions

end CentralWeight

end

theorem Conjectures.Cuts.Taskea2aa443fbc100c13158fab1 :
  have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x1 * ↑x2); ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∀ (x6 x7 : ℕ), x6 ≤ (4 : ℕ) * x7 → (4 : ℕ) * x7 ≤ (3 : ℕ) * x6 → ∀ (x10 : Finset ℕ), (∀ x11 ∈ x10, Even x11 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ x13 + x14 = x11) → ‖∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x14 ∈ Finset.range x6, ((1 : ℂ) + x1 (x2 ^ x14) x12 * x1 (1 : ℕ) x13)) * Star.star (x1 x7 x13)) * Star.star (∑ x13 ∈ x10, x1 x13 x12)‖ ≤ x5 * ((1 : ℝ) + ↑(x6.choose x7)) ^ ((1 : ℝ) - x4) :=
  CentralWeight.full_central_pairing
