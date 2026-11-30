import Mathlib
import Conjectures.Cuts.Refutef73dd19ed730d8e91e120a82
import Conjectures.Goldbach.UnconditionalMinorFiveSixths
import Conjectures.Cuts.Cuta66748c31e7dae88603b97c6
import Conjectures.Cuts.Taskfa6ac3f46e1c59c671c0c60c
import Conjectures.Goldbach.MajorArcAbelApproximation
import Conjectures.Goldbach.MultiplicativeLargeSieve

/-!
# The quadratic sieve for the seven-factor product shift

The fixed-sum quadratic roots, the discriminant mean square, and the Richert
integral follow the setup of Akeno, Theorem 1.3 and Section 4.2. The incomplete
period error in the mean square is retained until after summing over primes.

At exponent 297/1000 the integral is strictly positive. The finite linear
sieve uses progression remainders through exponent 299/1000 to allow for
rounded cutoffs. The major arcs give a finite singular series divided by
Akeno's admissible-class count. On the minor arcs the transform for sieve
modulus r, frequency denominator q and conductor f is bounded by the smaller
of q and f divided by gcd(q,r). The integrated large sieve controls the
resonant frequencies. Two rational approximations in Vaughan's identity
control the complementary frequencies.

The weighted mean bound for the resulting quadratic remainders gives every
logarithmic saving in the exceptional set. The square-divisor estimate
controls surviving values with repeated factors before extracting the prime
pair in the frozen statement.
-/

namespace Conjectures.Goldbach.ProductShiftSieve

def shift {R : Type*} [CommRing R] (n x : R) : R := 2 * x * (n - x) + 1

def roots (d : ℕ) [NeZero d] (n : ZMod d) : Finset (ZMod d) :=
  Finset.univ.filter (fun x => shift n x = 0)

theorem mem_roots {d : ℕ} [NeZero d] (n x : ZMod d) :
    x ∈ roots d n ↔ shift n x = 0 := Finset.mem_filter_univ x

theorem shift_zero_iff_square {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0) (n x : K) :
    shift n x = 0 ↔ (2 * x - n) ^ 2 = n ^ 2 + 2 := by
  have hid : 2 * shift n x = n ^ 2 + 2 - (2 * x - n) ^ 2 := by unfold shift; ring
  calc
    shift n x = 0 ↔ 2 * shift n x = 0 := by simp [h₂]
    _ ↔ (2 * x - n) ^ 2 = n ^ 2 + 2 := by rw [hid, sub_eq_zero, eq_comm]

private theorem two_ne_mod {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) : (2 : ZMod ℓ) ≠ 0 :=
  Ring.two_ne_zero ((ZMod.ringChar_zmod_n ℓ).trans_ne hℓ)

theorem dvd_shift_iff {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) {n p : ℕ} (hp : p ≤ n) :
    ℓ ∣ 2 * p * (n - p) + 1 ↔
      (2 * (p : ZMod ℓ) - n) ^ 2 = (n : ZMod ℓ) ^ 2 + 2 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast [Nat.cast_sub hp]
  exact shift_zero_iff_square (two_ne_mod hℓ) _ _

theorem roots_two (n : ZMod 2) : roots 2 n = ∅ := by
  ext x
  simp [mem_roots, shift, show (2 : ZMod 2) = 0 by decide]

theorem roots_three_of_six_dvd {n : ℕ} (hn : 6 ∣ n) : roots 3 (n : ZMod 3) = ∅ := by
  have h : (n : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
    (dvd_trans (by decide : 3 ∣ 6) hn)
  rw [h]
  decide

theorem minus_two_unit_of_odd {d : ℕ} (hd : Odd d) : IsUnit (-2 : ZMod d) :=
  ((ZMod.isUnit_iff_coprime 2 d).mpr hd.coprime_two_left).neg

/-- Every root is admissible on both prime coordinates, including at a composite modulus. -/
theorem units_of_root {d : ℕ} [NeZero d] {n x : ZMod d} (hx : x ∈ roots d n) :
    IsUnit x ∧ IsUnit (n - x) := by
  have h : 2 * x * (n - x) = -1 := eq_neg_of_add_eq_zero_left ((mem_roots n x).mp hx)
  have hu : IsUnit (2 * x * (n - x)) := h ▸ isUnit_one.neg
  obtain ⟨⟨_, hx'⟩, hy⟩ := (IsUnit.mul_iff.trans (and_congr_left' IsUnit.mul_iff)).mp hu
  exact ⟨hx', hy⟩

/-- For c equal to minus two this permutation pairs the two unit residues. -/
def matchingPartner {G : Type*} [CommGroup G] (c : G) : Equiv.Perm G where
  toFun a := (c * a)⁻¹
  invFun a := (c * a)⁻¹
  left_inv a := by simp [mul_comm]
  right_inv a := by simp [mul_comm]

theorem root_iff_matched_sum {R : Type*} [CommRing R] (c : Rˣ) (hc : (c : R) = -2)
    (a : Rˣ) (n : R) : shift n (a : R) = 0 ↔ n = (a : R) + ↑(matchingPartner c a) := by
  have he : shift n (a : R) = 0 ↔ ((c * a : Rˣ) : R) * (n - a) = 1 := by
    rw [Units.val_mul, hc, shift]
    constructor <;> intro h <;> linear_combination -h
  rw [he, ← sub_eq_iff_eq_add']
  change ((c * a : Rˣ) : R) * (n - a) = 1 ↔ n - a = ↑((c * a)⁻¹)
  constructor
  · intro h
    calc
      _ = (↑((c * a)⁻¹) : R) * (↑(c * a) * (n - a)) := ((c * a).inv_mul_cancel_left _).symm
      _ = _ := by rw [h, mul_one]
  · intro h
    rw [h]
    exact (c * a).mul_inv

/-- The relevant class average for the circle method keeps the inverse partner
    fixed once the first residue is chosen. -/
theorem sum_root_errors_le_matched {d : ℕ} [NeZero d] (c : (ZMod d)ˣ) (hc : (c : ZMod d) = -2)
    (I : Finset ℕ) (E : ℕ → ZMod d → ℝ) :
    ∑ n ∈ I, |∑ x ∈ roots d n, E n x| ≤
      ∑ a : (ZMod d)ˣ, ∑ n ∈ I.filter (fun n : ℕ => (n : ZMod d) = ↑a + ↑(matchingPartner c a)),
        |E n a| := by
  classical
  let M := fun n : ℕ => Finset.univ.filter (fun a : (ZMod d)ˣ => (n : ZMod d) = ↑a + ↑(matchingPartner c a))
  have hrows (n : ℕ) : (∑ x ∈ roots d n, |E n x|) = ∑ a ∈ M n, |E n a| := by
    symm
    apply Finset.sum_bij (fun (a : (ZMod d)ˣ) _ => (a : ZMod d))
    · intro a ha
      exact (mem_roots _ _).mpr ((root_iff_matched_sum c hc a n).mpr (Finset.mem_filter.mp ha).2)
    · exact fun a _ b _ h => Units.ext h
    · intro x hx
      obtain ⟨a, rfl⟩ := (units_of_root hx).1
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (root_iff_matched_sum c hc a n).mp ((mem_roots _ _).mp hx)⟩, rfl⟩
    · exact fun _ _ => rfl
  calc
    _ ≤ ∑ n ∈ I, ∑ x ∈ roots d n, |E n x| := Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ = _ := by
      simp_rw [hrows, M, Finset.sum_filter]
      rw [Finset.sum_comm]

theorem card_roots_prime {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (n : ZMod ℓ) :
    ((roots ℓ n).card : ℤ) = quadraticChar (ZMod ℓ) (n ^ 2 + 2) + 1 := by
  have h₂ := two_ne_mod hℓ
  have hinv (y : ZMod ℓ) : 2 * ((y + n) / 2) - n = y := by field_simp [h₂]; ring
  have hc : (roots ℓ n).card = {y : ZMod ℓ | y ^ 2 = n ^ 2 + 2}.toFinset.card := by
    apply Finset.card_bij (fun x _ => 2 * x - n)
    · intro x hx
      exact Set.mem_toFinset.mpr ((shift_zero_iff_square h₂ n x).mp ((mem_roots n x).mp hx))
    · intro x _ y _ h
      exact mul_left_cancel₀ h₂ (sub_left_inj.mp h)
    · intro y hy
      refine ⟨(y + n) / 2, (mem_roots _ _).mpr ((shift_zero_iff_square h₂ _ _).mpr ?_), hinv y⟩
      rw [hinv]
      exact Set.mem_toFinset.mp hy
  rw [hc]
  exact quadraticChar_card_sqrts ((ZMod.ringChar_zmod_n ℓ).trans_ne hℓ) _

theorem card_roots_legendre {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (n : ℕ) :
    ((roots ℓ n).card : ℤ) = 1 + legendreSym ℓ ((n : ℤ) ^ 2 + 2) := by
  simpa [legendreSym, add_comm] using card_roots_prime hℓ (n : ZMod ℓ)

theorem roots_repeated {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) {n : ZMod ℓ}
    (hΔ : n ^ 2 + 2 = 0) : roots ℓ n = {n / 2} := by
  ext x
  rw [mem_roots, shift_zero_iff_square (two_ne_mod hℓ), hΔ, sq_eq_zero_iff,
    sub_eq_zero, Finset.mem_singleton, eq_div_iff (two_ne_mod hℓ), mul_comm x]

theorem card_roots_split {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) {n : ZMod ℓ}
    (hΔ : n ^ 2 + 2 ≠ 0) (hs : IsSquare (n ^ 2 + 2)) : (roots ℓ n).card = 2 := by
  have hc := card_roots_prime hℓ n
  rw [(quadraticChar_one_iff_isSquare hΔ).mpr hs] at hc
  omega

theorem roots_nonsquare {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) {n : ZMod ℓ}
    (hs : ¬ IsSquare (n ^ 2 + 2)) : roots ℓ n = ∅ := by
  have hc := card_roots_prime hℓ n
  rw [quadraticChar_neg_one_iff_not_isSquare.mpr hs] at hc
  exact Finset.card_eq_zero.mp (by omega)

theorem card_roots_coprime_mul {a b : ℕ} [NeZero a] [NeZero b] (hab : a.Coprime b) (n : ℕ) :
    (roots (a * b) n).card = (roots a n).card * (roots b n).card := by
  let e := ZMod.chineseRemainder hab
  rw [← Finset.card_product]
  apply Finset.card_equiv e.toEquiv
  intro x
  simp only [mem_roots, Finset.mem_product]
  rw [← e.injective.eq_iff, map_zero]
  simp [shift, Prod.ext_iff, ← one_add_one_eq_two]

/-- The squarefree remainder sum in Section 4.2 loses at most the divisor weight. -/
theorem card_roots_le_divisors (d n : ℕ) (hd : Squarefree d) :
    (@roots d ⟨hd.ne_zero⟩ n).card ≤ d.divisors.card := by
  induction d using induction_on_primes with
  | zero => exact (hd.ne_zero rfl).elim
  | one =>
    exact (Finset.card_le_univ _).trans (by simp)
  | prime_mul p a hp ih =>
    obtain ⟨hcop, _, ha⟩ := Nat.squarefree_mul_iff.mp hd
    let : NeZero a := ⟨ha.ne_zero⟩
    let : Fact p.Prime := ⟨hp⟩
    rw [card_roots_coprime_mul hcop, hcop.card_divisors_mul]
    apply Nat.mul_le_mul _ (ih ha)
    rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
    by_cases hp₂ : p = 2
    · subst p
      simp [roots_two]
    · by_cases hz : (n : ZMod p) ^ 2 + 2 = 0
      · simp [roots_repeated hp₂ hz]
      · by_cases hs : IsSquare ((n : ZMod p) ^ 2 + 2)
        · exact (card_roots_split hp₂ hz hs).le
        · simp [roots_nonsquare hp₂ hs]

/-- Over a full period each nonzero first coordinate has exactly one partner. -/
theorem sum_card_roots {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    ∑ n : ZMod ℓ, (roots ℓ n).card = ℓ - 1 := by
  classical
  simp_rw [roots, Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : ZMod ℓ, if x ≠ 0 then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x = 0
      · simp [hx, shift]
      · have h₂x : 2 * x ≠ 0 := mul_ne_zero (two_ne_mod hℓ) hx
        have hf (n : ZMod ℓ) : shift n x = 0 ↔ n = x + (-1) / (2 * x) := by
          rw [shift, add_eq_zero_iff_eq_neg, ← sub_eq_iff_eq_add']
          rw [eq_div_iff h₂x, mul_comm (n - x)]
        simp [hf, hx]
    _ = ℓ - 1 := by
      rw [← Finset.card_filter, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card]

theorem sum_discriminant_char {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    ∑ n : ZMod ℓ, quadraticChar (ZMod ℓ) (n ^ 2 + 2) = -1 := by
  have hp : 1 ≤ ℓ := (Fact.out : ℓ.Prime).one_lt.le
  have h : (∑ n : ZMod ℓ, ((roots ℓ n).card : ℤ)) = (ℓ : ℤ) - 1 := by
    simpa only [Nat.cast_sum, Nat.cast_sub hp, Nat.cast_one]
      using congrArg (Nat.cast : ℕ → ℤ) (sum_card_roots hℓ)
  simp_rw [card_roots_prime hℓ] at h
  rw [Finset.sum_add_distrib] at h
  have hconst : (∑ _ : ZMod ℓ, (1 : ℤ)) = ℓ := by simp
  rw [hconst] at h
  linarith only [h]

noncomputable def discriminantSymbol (d n : ℕ) : ℝ := jacobiSym ((n : ℤ) ^ 2 + 2) d

private theorem abs_discriminantSymbol_le_one (d n : ℕ) : |discriminantSymbol d n| ≤ 1 := by
  rcases jacobiSym.trichotomy ((n : ℤ) ^ 2 + 2) d with h | h | h <;>
    simp [discriminantSymbol, h]

private theorem sum_range_residues {d : ℕ} [NeZero d] {A : Type*} [AddCommMonoid A] (f : ZMod d → A) :
    ∑ n ∈ Finset.range d, f n = ∑ x : ZMod d, f x := by
  refine Finset.sum_bij (fun n _ => (n : ZMod d)) (fun _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · intro a ha b hb h
    simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] using congrArg ZMod.val h
  · exact fun x _ => ⟨x.val, Finset.mem_range.mpr x.val_lt, x.natCast_zmod_val⟩

private theorem sum_range_le_of_period_sum_one {d : ℕ} [NeZero d] (f : ZMod d → ℝ)
    (hperiod : ∑ x : ZMod d, f x = 1) (hle : ∀ x, f x ≤ 1) (X : ℕ) :
    ∑ n ∈ Finset.range X, f n ≤ (X : ℝ) / d + d := by
  have blocks (k : ℕ) : ∑ n ∈ Finset.range (d * k), f n = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
        sum_range_residues, hperiod, Nat.cast_succ]
  let r := Nat.mod X d
  let b := d * (X / d)
  have hX : b + r = X := Nat.div_add_mod _ _
  calc
    _ = (∑ n ∈ Finset.range b, f n) + ∑ n ∈ Finset.range r, f (↑(b + n)) := by
      rw [← Finset.sum_range_add (fun n : ℕ => f n), hX]
    _ ≤ (↑(X / d : ℕ) : ℝ) + r := by
      rw [blocks]
      apply add_le_add le_rfl
      simpa using Finset.sum_le_sum (s := Finset.range r) (fun n _ => hle (↑(b + n)))
    _ ≤ (X : ℝ) / d + d := add_le_add Nat.cast_div_le
      (by exact_mod_cast (Nat.mod_lt X (NeZero.pos d)).le)

/-- Off-diagonal term in the mean square from Akeno's Lemma 4.5. On a
    complete period the product has sum one since each character sum is minus one. -/
theorem discriminant_correlation_le {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) (X : ℕ) :
    ∑ n ∈ Finset.range X, discriminantSymbol p n * discriminantSymbol q n ≤
      X / ((p : ℝ) * q) + (p : ℝ) * q := by
  let e := ZMod.chineseRemainder ((Nat.coprime_primes Fact.out Fact.out).mpr hpq)
  let u := fun x : ZMod p => ((quadraticChar (ZMod p) (x ^ 2 + 2) : ℤ) : ℝ)
  let v := fun x : ZMod q => ((quadraticChar (ZMod q) (x ^ 2 + 2) : ℤ) : ℝ)
  let f := fun x : ZMod (p * q) => u (e x).1 * v (e x).2
  have hf (n : ℕ) : f n = discriminantSymbol p n * discriminantSymbol q n := by
    simp [f, u, v, discriminantSymbol, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
  have hu : ∑ x : ZMod p, u x = -1 := by
    dsimp only [u]
    exact_mod_cast sum_discriminant_char hp
  have hv : ∑ x : ZMod q, v x = -1 := by
    dsimp only [v]
    exact_mod_cast sum_discriminant_char hq
  have hperiod : ∑ x : ZMod (p * q), f x = 1 := calc
    _ = ∑ z : ZMod p × ZMod q, u z.1 * v z.2 :=
      e.toEquiv.sum_comp (fun z => u z.1 * v z.2)
    _ = (∑ x, u x) * ∑ y, v y := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    _ = 1 := by rw [hu, hv]; norm_num
  have hle (x : ZMod (p * q)) : f x ≤ 1 := by
    rw [← x.natCast_zmod_val, hf]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (abs_discriminantSymbol_le_one p _)
        (abs_discriminantSymbol_le_one q _) (abs_nonneg _) zero_le_one)
  have hperiodBound := sum_range_le_of_period_sum_one f hperiod hle X
  simp_rw [hf] at hperiodBound
  simpa only [Nat.cast_mul] using hperiodBound

/-- Each incomplete period costs at most one after division by the two primes.
    The mean square therefore applies to any finite set of odd primes. -/
theorem discriminant_mean_square (X : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∑ n ∈ Finset.range X, (∑ p ∈ P, discriminantSymbol p n / p) ^ 2 ≤
      X * (∑ p ∈ P, 1 / (p : ℝ) ^ 2) + X * (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ^ 2 +
        (P.card : ℝ) ^ 2 := by
  let a := fun p n : ℕ => discriminantSymbol p n / p
  let b := fun p : ℕ => 1 / (p : ℝ) ^ 2
  have pairs (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) :
      ∑ n ∈ Finset.range X, a p n * a q n ≤
        (if p = q then X * b p else 0) + X * (b p * b q) + 1 := by
    obtain ⟨hpp, hp₂⟩ := hP p hp
    obtain ⟨hqp, hq₂⟩ := hP q hq
    let : Fact p.Prime := ⟨hpp⟩
    let : Fact q.Prime := ⟨hqp⟩
    have heq : (∑ n ∈ Finset.range X, a p n * a q n) =
        (∑ n ∈ Finset.range X, discriminantSymbol p n * discriminantSymbol q n) /
          ((p : ℝ) * q) := by simp only [a, div_mul_div_comm, Finset.sum_div]
    rw [heq]
    by_cases he : p = q
    · subst q
      have hd : (∑ n ∈ Finset.range X, discriminantSymbol p n * discriminantSymbol p n) ≤ X := by
        calc
          _ ≤ ∑ _n ∈ Finset.range X, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro n _
            rw [← sq, ← sq_abs]
            simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_discriminantSymbol_le_one p n) 2
          _ = X := by simp
      rw [ite_eq_left rfl, ← sq]
      apply (div_le_div_of_nonneg_right hd (sq_nonneg _)).trans
      simp only [b, mul_one_div]
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right zero_le_one)
    · rw [ite_eq_right he, zero_add]
      apply (div_le_div_of_nonneg_right (discriminant_correlation_le hp₂ hq₂ he X)
        (by positivity : 0 ≤ (p : ℝ) * q)).trans_eq
      have hnz : (p : ℝ) * q ≠ 0 := by exact_mod_cast Nat.mul_ne_zero hpp.ne_zero hqp.ne_zero
      rw [add_div, div_self hnz]
      congr 1
      simp [b, div_eq_mul_inv, sq, mul_assoc, mul_left_comm, mul_comm]
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Finset.range X, a p n * a q n := by
      simp_rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((if p = q then X * b p else 0) + X * (b p * b q) + 1) :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum (pairs p hp)
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      have hdiag : (∑ p ∈ P, ∑ q ∈ P, if p = q then X * b p else 0) = X * ∑ p ∈ P, b p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p hp => by simp [hp, b])
      have hmain : (∑ p ∈ P, ∑ q ∈ P, X * (b p * b q)) = X * (∑ p ∈ P, b p) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
      rw [hdiag, hmain]
      simp [b, sq]

/-- On a dyadic prime interval the second moment gives a bound of order
    X divided by T plus T squared, including for primes above the fourth root of X. -/
theorem dyadic_discriminant_exceptions (X T : ℕ) (hT : 0 < T) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hBand : P ⊆ Finset.Ioc T (2 * T))
    (η : ℝ) (hη : 0 ≤ η) :
    (((Finset.range X).filter (fun n => η ≤ |∑ p ∈ P, discriminantSymbol p n / p|)).card : ℝ) *
      η ^ 2 ≤ 2 * X / T + (T : ℝ) ^ 2 := by
  let s : ℝ := ∑ p ∈ P, 1 / (p : ℝ) ^ 2
  have hpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hc : P.card ≤ T := (Finset.card_le_card hBand).trans (by rw [Nat.card_Ioc]; omega)
  have hs : s ≤ 1 / T := calc
    _ ≤ ∑ _p ∈ P, 1 / (T : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro p hp
      apply one_div_le_one_div_of_le (sq_pos_of_pos hpos)
      exact pow_le_pow_left₀ hpos.le (by exact_mod_cast (Finset.mem_Ioc.mp (hBand hp)).1.le) 2
    _ ≤ (T : ℝ) * (1 / (T : ℝ) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by field_simp
  have hsnn : 0 ≤ s := Finset.sum_nonneg (by intros; positivity)
  have hsone : s ≤ 1 := hs.trans ((div_le_one hpos).mpr (by exact_mod_cast hT))
  let S := fun n => ∑ p ∈ P, discriminantSymbol p n / p
  let bad := (Finset.range X).filter (fun n => η ≤ |S n|)
  have hMarkov : (bad.card : ℝ) * η ^ 2 ≤ ∑ n ∈ Finset.range X, (S n) ^ 2 := calc
    _ = ∑ _n ∈ bad, η ^ 2 := by simp
    _ ≤ ∑ n ∈ bad, (S n) ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      simpa only [sq_abs] using pow_le_pow_left₀ hη (Finset.mem_filter.mp hn).2 2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => sq_nonneg (S n))
  calc
    _ ≤ _ := hMarkov.trans (discriminant_mean_square X P hP)
    _ ≤ ((X : ℝ) * s + X * s) + (T : ℝ) ^ 2 := by
      apply add_le_add (add_le_add le_rfl ?_) (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast hc) 2)
      exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left hsone hsnn])
        (Nat.cast_nonneg X)
    _ = 2 * X * s + (T : ℝ) ^ 2 := by ring
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hs
        (show 0 ≤ 2 * (X : ℝ) by positivity)

/-- In particular, throughout a band below the cube root one may prescribe
    any log power as soon as the lower endpoint absorbs that power. -/
theorem dyadic_discriminant_log_saving (X T A : ℕ) (hT : 0 < T) (hcube : T ^ 3 ≤ X)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hBand : P ⊆ Finset.Ioc T (2 * T))
    (η : ℝ) (hη : 0 ≤ η) (hcut : 3 * (Real.log X) ^ A ≤ T * η ^ 2) :
    (((Finset.range X).filter (fun n => η ≤ |∑ p ∈ P, discriminantSymbol p n / p|)).card : ℝ) *
      (Real.log X) ^ A ≤ X := by
  let S := (Finset.range X).filter (fun n => η ≤ |∑ p ∈ P, discriminantSymbol p n / p|)
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  have h := mul_le_mul_of_nonneg_right (dyadic_discriminant_exceptions X T hT P hP hBand η hη) ht.le
  rw [add_mul, div_mul_cancel₀ _ ht.ne'] at h
  change (S.card : ℝ) * η ^ 2 * T ≤ 2 * X + T ^ 2 * (T : ℝ) at h
  have hsize : (T : ℝ) ^ 3 ≤ X := by exact_mod_cast hcube
  change (S.card : ℝ) * (Real.log X) ^ A ≤ X
  linarith only [h, hsize, mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg S.card)]

/-- Summing admissible progression errors over the quadratic roots costs at
    most one divisor factor at a squarefree modulus. The weights may include
    both prime indicators and the smooth factors from the distribution theorem. -/
theorem quadratic_remainder_le {d : ℕ} [NeZero d] (hd : Squarefree d) (n : ℕ)
    (w : ℕ → ℝ) (main E : ℝ) (hE : 0 ≤ E)
    (hrow : ∀ x : ZMod d, IsUnit x → IsUnit ((n : ZMod d) - x) →
      |(∑ p ∈ (Finset.range (n + 1)).filter (fun p : ℕ => (p : ZMod d) = x), w p) - main| ≤ E) :
    |(∑ p ∈ (Finset.range (n + 1)).filter (fun p => d ∣ 2 * p * (n - p) + 1), w p) -
      (roots d n).card * main| ≤ d.divisors.card * E := by
  classical
  let I := Finset.range (n + 1)
  let row := fun x : ZMod d => ∑ p ∈ I.filter (fun p : ℕ => (p : ZMod d) = x), w p
  have hf : I.filter (fun p : ℕ => (p : ZMod d) ∈ roots d n) =
      I.filter (fun p => d ∣ 2 * p * (n - p) + 1) := by
    apply Finset.filter_congr
    intro p hp
    have hp' : p ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
    rw [mem_roots, ← ZMod.natCast_eq_zero_iff]
    simp [shift, Nat.cast_sub hp']
  have hsum := Finset.sum_fiberwise_eq_sum_filter I (roots d n) (fun p : ℕ => (p : ZMod d)) w
  rw [hf] at hsum
  change |(∑ p ∈ I.filter (fun p => d ∣ 2 * p * (n - p) + 1), w p) - _| ≤ _
  rw [← hsum]
  calc
    _ = |∑ x ∈ roots d n, (row x - main)| := by simp [row, Finset.sum_sub_distrib]
    _ ≤ ∑ x ∈ roots d n, |row x - main| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ roots d n, E := by
      apply Finset.sum_le_sum
      intro x hx
      exact hrow x (units_of_root hx).1 (units_of_root hx).2
    _ ≤ (d.divisors.card : ℝ) * E := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_roots_le_divisors d n hd) hE

/-- An aggregate absolute remainder of order X squared with arbitrary log
    savings supplies all log powers for the exceptional set of individual n. -/
theorem exceptional_of_mean_remainder (D : ℕ → ℕ → ℝ)
    (h : ∀ B : ℕ, ∃ C : ℝ, ∃ N : ℕ, ∀ X ≥ N,
      (∑ n ∈ Finset.Ioc (X / 2) X, |D X n|) * (Real.log X) ^ B ≤ C * (X : ℝ) ^ 2)
    (A K : ℕ) : ∃ N : ℕ, ∀ X ≥ N,
      (((Finset.Ioc (X / 2) X).filter (fun n => (X : ℝ) ≤ |D X n| * (Real.log X) ^ K)).card : ℝ) *
        (Real.log X) ^ A ≤ X := by
  obtain ⟨C, N, hN⟩ := h (K + (A + 1))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (max 1 C))
  refine ⟨max 1 (max N M), fun X hX => ?_⟩
  let L := Real.log (X : ℝ)
  let I := Finset.Ioc (X / 2) X
  let bad := I.filter (fun n => (X : ℝ) ≤ |D X n| * L ^ K)
  have hX₁ := (le_max_left 1 _).trans hX
  have hXM := (le_max_right 1 _).trans hX
  have hXL : max 1 C ≤ L := hM X ((le_max_right _ _).trans hXM)
  have hL : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hXL)
  have hC : C ≤ L := (le_max_right _ _).trans hXL
  have hp : (0 : ℝ) < X := by exact_mod_cast hX₁
  have hsum : (bad.card : ℝ) * X ≤ (∑ n ∈ I, |D X n|) * L ^ K := calc
    _ = ∑ _n ∈ bad, (X : ℝ) := by simp
    _ ≤ ∑ n ∈ bad, |D X n| * L ^ K :=
      Finset.sum_le_sum (fun _ hn => (Finset.mem_filter.mp hn).2)
    _ ≤ ∑ n ∈ I, |D X n| * L ^ K :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hL.le _))
    _ = _ := (Finset.sum_mul ..).symm
  apply le_of_mul_le_mul_right (a := (X : ℝ) * L)
  · change (bad.card : ℝ) * L ^ A * (X * L) ≤ (X : ℝ) * (X * L)
    calc
      _ = ((bad.card : ℝ) * X) * L ^ (A + 1) := by ring
      _ ≤ ((∑ n ∈ I, |D X n|) * L ^ K) * L ^ (A + 1) :=
        mul_le_mul_of_nonneg_right hsum (pow_nonneg hL.le _)
      _ = _ := (mul_assoc ..).trans (congrArg _ (pow_add L K (A + 1)).symm)
      _ ≤ C * (X : ℝ) ^ 2 := hN X ((le_max_left _ _).trans hXM)
      _ ≤ L * X ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
      _ = _ := by ring
  · exact mul_pos hp hL

/-- Before fixing the sum, a multiplicative character expresses the product
    congruence as two separate sums. Additive phases can be included in u and v. -/
theorem product_congruence_character_sum {d : ℕ} [NeZero d] (P Q : Finset ℕ)
    (u v : ℕ → ℂ) :
    (d.totient : ℂ) * (∑ p ∈ P, ∑ q ∈ Q.filter (fun q => d ∣ 2 * p * q + 1), u p * v q) =
      ∑ χ : DirichletCharacter ℂ d, χ (-2) * (∑ p ∈ P, u p * χ p) * (∑ q ∈ Q, v q * χ q) := by
  classical
  have hpoint (p q : ℕ) : (∑ χ : DirichletCharacter ℂ d, χ (-2 * (p : ZMod d) * q)) =
      if d ∣ 2 * p * q + 1 then (d.totient : ℂ) else 0 := by
    rw [DirichletCharacter.sum_characters_eq]
    have he : -2 * (p : ZMod d) * q = 1 ↔ d ∣ 2 * p * q + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      constructor <;> intro h <;> linear_combination -h
    simp only [he]
  symm
  calc
    _ = ∑ χ : DirichletCharacter ℂ d, ∑ p ∈ P, ∑ q ∈ Q,
        u p * v q * χ (-2 * (p : ZMod d) * q) := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [map_mul, map_mul]
      ring
    _ = ∑ p ∈ P, ∑ q ∈ Q, u p * v q * (∑ χ : DirichletCharacter ℂ d,
          χ (-2 * (p : ZMod d) * q)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [hpoint]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q _
      split <;> simp [mul_comm]

section

open scoped Classical

def lastUnitReduction (p j : ℕ) :
    (ZMod (p ^ (j + 2)))ˣ →* (ZMod (p ^ (j + 1)))ˣ :=
  ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (j + 1)))

private theorem card_lastUnitReduction_ker {p : ℕ} [Fact p.Prime] (j : ℕ) :
    Nat.card (lastUnitReduction p j).ker = p := by
  have hp : p.Prime := Fact.out
  have surj : Function.Surjective (lastUnitReduction p j) := ZMod.unitsMap_surjective _
  have h := Subgroup.card_ker_mul_card_of_surjective surj
  have cardUnits (i : ℕ) : Nat.card (ZMod (p ^ (i + 1)))ˣ = p ^ i * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp]
  rw [cardUnits j, cardUnits (j + 1)] at h
  have hpos : 0 < p ^ j * (p - 1) := Nat.mul_pos (Nat.pow_pos hp.pos) (by have := hp.two_le; omega)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    _ = p ^ (j + 1) * (p - 1) := h
    _ = _ := by ring

/-- The unit subgroup above one at the preceding prime-power level has
    character sum p for a descended character and zero for every other character. -/
theorem sharedPrime_fiber_character_sum {p : ℕ} [Fact p.Prime] (j : ℕ)
    (χ : DirichletCharacter ℂ (p ^ (j + 2))) :
    (∑ z : (lastUnitReduction p j).ker, χ (z.1 : ZMod (p ^ (j + 2)))) =
      if χ.FactorsThrough (p ^ (j + 1)) then (p : ℂ) else 0 := by
  let H := (lastUnitReduction p j).ker
  let v := fun z : H => χ (z.1 : ZMod (p ^ (j + 2)))
  have hcrit : χ.FactorsThrough (p ^ (j + 1)) ↔ H ≤ χ.toUnitHom.ker :=
    DirichletCharacter.factorsThrough_iff_ker_unitsMap _
  by_cases h : χ.FactorsThrough (p ^ (j + 1))
  · rw [ite_eq_left h]
    have hone (z : H) : v z = 1 := by
      have hz : χ.toUnitHom z.1 = 1 := hcrit.mp h z.property
      simpa only [v, MulChar.coe_toUnitHom, Units.val_one] using
        congrArg (fun u : ℂˣ => (u : ℂ)) hz
    change (∑ z : H, v z) = _
    simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast (Nat.card_eq_fintype_card.symm.trans (card_lastUnitReduction_ker j))
  · rw [ite_eq_right h]
    have hnon : ¬ H ≤ χ.toUnitHom.ker := fun hle => h (hcrit.mpr hle)
    obtain ⟨u, hu, hχu⟩ := Set.not_subset.mp hnon
    let z : H := ⟨u, hu⟩
    have hne : v z ≠ 1 := by
      intro he
      apply hχu
      apply Units.ext
      simpa only [v, z, MulChar.coe_toUnitHom, Units.val_one] using he
    have hsum : v z * ∑ w : H, v w = ∑ w : H, v w := by
      calc
        _ = ∑ w : H, v (z * w) := by simp [v, Finset.mul_sum]
        _ = _ := (Group.mulLeft_bijective z).sum_comp v
    have hzero : (v z - 1) * ∑ w : H, v w = 0 := by
      rw [sub_mul, one_mul, hsum, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

/-- Ramanujan difference for a common prime dividing a squarefree sieve
    modulus and a frequency denominator with valuation j+1. -/
noncomputable def sharedPrimeKernel (p j : ℕ) (x : (ZMod (p ^ (j + 2)))ˣ) : ℂ :=
  (if x = 1 then (p : ℂ) ^ (j + 1) else 0) -
    (if x ∈ (lastUnitReduction p j).ker then (p : ℂ) ^ j else 0)

theorem sharedPrime_kernel_character_sum {p : ℕ} [Fact p.Prime] (j : ℕ)
    (χ : DirichletCharacter ℂ (p ^ (j + 2))) :
    (∑ x : (ZMod (p ^ (j + 2)))ˣ, sharedPrimeKernel p j x * χ x) =
      if χ.FactorsThrough (p ^ (j + 1)) then 0 else (p : ℂ) ^ (j + 1) := by
  let H := (lastUnitReduction p j).ker
  have hsum : (∑ x : (ZMod (p ^ (j + 2)))ˣ,
      if x ∈ H then χ x else 0) = ∑ z : H, χ (z.1 : ZMod (p ^ (j + 2))) := by
    simpa [Finset.sum_filter] using
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun x => x ∈ H)
        (f := fun x : (ZMod (p ^ (j + 2)))ˣ => χ x)).symm
  change (∑ x : (ZMod (p ^ (j + 2)))ˣ,
    ((if x = 1 then (p : ℂ) ^ (j + 1) else 0) -
      (if x ∈ H then (p : ℂ) ^ j else 0)) * χ x) = _
  simp_rw [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Units.val_one, map_one, mul_one]
  have hconst : (∑ x : (ZMod (p ^ (j + 2)))ˣ, if x ∈ H then (p : ℂ) ^ j * χ x else 0) =
      (p : ℂ) ^ j * ∑ z : H, χ (z.1 : ZMod (p ^ (j + 2))) := by
    rw [← hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp_all
  rw [hconst, sharedPrime_fiber_character_sum]
  split_ifs <;> simp [pow_succ]

/-- Convolution by the local difference kills descended characters at every
    unit. Characters new at this prime-power level have eigenvalue p to j+1. -/
theorem sharedPrime_kernel_eigen {p : ℕ} [Fact p.Prime] (j : ℕ)
    (χ : DirichletCharacter ℂ (p ^ (j + 2))) (y : (ZMod (p ^ (j + 2)))ˣ) :
    (∑ x : (ZMod (p ^ (j + 2)))ˣ, sharedPrimeKernel p j (y⁻¹ * x) * χ x) =
      χ y * (if χ.FactorsThrough (p ^ (j + 1)) then 0 else (p : ℂ) ^ (j + 1)) := by
  rw [← sharedPrime_kernel_character_sum j χ, Finset.mul_sum]
  calc
    _ = ∑ z : (ZMod (p ^ (j + 2)))ˣ,
        sharedPrimeKernel p j (y⁻¹ * (y * z)) * χ ↑(y * z) :=
      ((Group.mulLeft_bijective y).sum_comp (fun x => sharedPrimeKernel p j (y⁻¹ * x) * χ x)).symm
    _ = _ := by simp [mul_left_comm]

private theorem full_standard_character_sum (m : ℕ) [NeZero m] (t : ℤ) :
    (∑ a ∈ Finset.range m, ZMod.stdAddChar ((t : ZMod m) * (a : ZMod m))) =
      if (m : ℤ) ∣ t then (m : ℂ) else 0 := by
  calc
    _ = ∑ a : ZMod m, ZMod.stdAddChar ((t : ZMod m) * a) :=
      sum_range_residues (fun a : ZMod m => ZMod.stdAddChar ((t : ZMod m) * a))
    _ = _ := by
      by_cases h : (m : ℤ) ∣ t
      · have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd t m).mpr h
        simp [h, hz, AddChar.map_zero_eq_one]
      · rw [ite_eq_right h]
        exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m
          (fun hz => h ((ZMod.intCast_zmod_eq_zero_iff_dvd t m).mp hz)))

private theorem sum_multiples_in_range {p : ℕ} (hp : 0 < p) (m : ℕ) (f : ℕ → ℂ) :
    (∑ a ∈ (Finset.range (p * m)).filter (fun a => p ∣ a), f a) =
      ∑ b ∈ Finset.range m, f (p * b) := by
  symm
  refine Finset.sum_bij (fun b _ => p * b) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b hb
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hb) hp),
        dvd_mul_right _ _⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp h
  · intro a ha
    obtain ⟨ham, b, rfl⟩ := Finset.mem_filter.mp ha
    exact ⟨b, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left (Finset.mem_range.mp ham)), rfl⟩

private theorem primePower_stdChar_scale {p : ℕ} [Fact p.Prime] (j a : ℕ) (t : ℤ) :
    ZMod.stdAddChar ((t : ZMod (p ^ (j + 1))) * ((p * a : ℕ) : ZMod (p ^ (j + 1)))) =
      ZMod.stdAddChar ((t : ZMod (p ^ j)) * (a : ZMod (p ^ j))) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [show (t : ZMod (p ^ (j + 1))) * ↑(p * a) = ((t * (p * a : ℕ) : ℤ) : ZMod _) by
      push_cast; rfl,
    show (t : ZMod (p ^ j)) * ↑a = ((t * a : ℤ) : ZMod _) by push_cast; rfl,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [pow_succ]
  field_simp [hp]

/-- Sum of the standard additive character over all primitive numerators at a
    prime-power denominator. -/
noncomputable def primePowerRamanujan (p j : ℕ) [Fact p.Prime] (t : ℤ) : ℂ :=
  ∑ a ∈ (Finset.range (p ^ (j + 1))).filter (fun a => ¬ p ∣ a),
    ZMod.stdAddChar ((t : ZMod (p ^ (j + 1))) * (a : ZMod (p ^ (j + 1))))

theorem primePowerRamanujan_eq {p : ℕ} [Fact p.Prime] (j : ℕ) (t : ℤ) :
    primePowerRamanujan p j t =
      (if (p : ℤ) ^ (j + 1) ∣ t then (p : ℂ) ^ (j + 1) else 0) -
      (if (p : ℤ) ^ j ∣ t then (p : ℂ) ^ j else 0) := by
  let f := fun a : ℕ => ZMod.stdAddChar ((t : ZMod (p ^ (j + 1))) * (a : ZMod (p ^ (j + 1))))
  have hsub : (∑ a ∈ (Finset.range (p ^ (j + 1))).filter (fun a => p ∣ a), f a) =
      if (p : ℤ) ^ j ∣ t then (p : ℂ) ^ j else 0 := by
    rw [pow_succ' p j, sum_multiples_in_range (Fact.out : p.Prime).pos]
    simp only [f, primePower_stdChar_scale]
    simpa using full_standard_character_sum (p ^ j) t
  have hall := full_standard_character_sum (p ^ (j + 1)) t
  change (∑ a ∈ (Finset.range (p ^ (j + 1))).filter (fun a => ¬ p ∣ a), f a) = _
  apply eq_sub_of_add_eq
  rw [← hsub, add_comm, Finset.sum_filter_add_sum_filter_not]
  simpa only [f, Nat.cast_pow] using hall

theorem sharedPrimeKernel_eq_ramanujan {p : ℕ} [Fact p.Prime] (j : ℕ) (v : ℤ)
    (x : (ZMod (p ^ (j + 2)))ˣ) (hx : (x : ZMod (p ^ (j + 2))) = v) :
    sharedPrimeKernel p j x =
      if (p : ℤ) ∣ v - 1 then primePowerRamanujan p j ((v - 1) / p) else 0 := by
  have hcong (m : ℕ) : (v : ZMod m) = 1 ↔ (m : ℤ) ∣ v - 1 := by
    exact eq_comm.trans (by simpa only [Int.cast_one] using
      (ZMod.intCast_eq_intCast_iff_dvd_sub 1 v m))
  have hxone : x = 1 ↔ (p : ℤ) ^ (j + 2) ∣ v - 1 := by
    simpa only [Units.ext_iff, Units.val_one, hx, Nat.cast_pow] using
      (show (x : ZMod (p ^ (j + 2))) = 1 ↔ _ by rw [hx]; exact hcong _)
  have hxker : x ∈ (lastUnitReduction p j).ker ↔ (p : ℤ) ^ (j + 1) ∣ v - 1 := by
    rw [MonoidHom.mem_ker, Units.ext_iff]
    change ZMod.castHom (pow_dvd_pow p (Nat.le_succ (j + 1))) (ZMod (p ^ (j + 1)))
      (x : ZMod (p ^ (j + 2))) = 1 ↔ _
    rw [hx, map_intCast, hcong, Nat.cast_pow]
  simp only [sharedPrimeKernel, hxone, hxker]
  by_cases h : (p : ℤ) ∣ v - 1
  · rw [ite_eq_left h, primePowerRamanujan_eq]
    have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hstep (k : ℕ) : (p : ℤ) ^ (k + 1) ∣ v - 1 ↔
        (p : ℤ) ^ k ∣ (v - 1) / p := by
      calc
        _ ↔ (p : ℤ) ^ k * p ∣ ((v - 1) / p) * p := by rw [pow_succ, Int.ediv_mul_cancel h]
        _ ↔ _ := mul_dvd_mul_iff_right hp
    simp only [hstep (j + 1), hstep j]
  · have hlo : ¬ (p : ℤ) ^ (j + 1) ∣ v - 1 := fun hd =>
      h ((dvd_pow_self (p : ℤ) (Nat.succ_ne_zero j)).trans hd)
    have hhi : ¬ (p : ℤ) ^ (j + 2) ∣ v - 1 := fun hd =>
      h ((dvd_pow_self (p : ℤ) (Nat.succ_ne_zero (j + 1))).trans hd)
    simp [h, hlo, hhi]

private theorem primePowerRamanujan_raise {p : ℕ} [Fact p.Prime] (j : ℕ) (t : ℤ) :
    primePowerRamanujan p (j + 1) t =
      p * (if (p : ℤ) ∣ t then primePowerRamanujan p j (t / p) else 0) := by
  by_cases h : (p : ℤ) ∣ t
  · have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have step (k : ℕ) : (p : ℤ) ^ (k + 1) ∣ t ↔ (p : ℤ) ^ k ∣ t / p := by
      calc
        _ ↔ (p : ℤ) ^ k * p ∣ (t / p) * p := by rw [pow_succ, Int.ediv_mul_cancel h]
        _ ↔ _ := mul_dvd_mul_iff_right hp
    rw [ite_eq_left h, primePowerRamanujan_eq, primePowerRamanujan_eq]
    simp only [step (j + 1), step j]
    split_ifs <;> ring
  · have h₁ : ¬ (p : ℤ) ^ (j + 1) ∣ t := fun hd =>
      h ((dvd_pow_self (p : ℤ) (Nat.succ_ne_zero j)).trans hd)
    have h₂ : ¬ (p : ℤ) ^ ((j + 1) + 1) ∣ t := fun hd =>
      h ((dvd_pow_self (p : ℤ) (Nat.succ_ne_zero (j + 1))).trans hd)
    simp [primePowerRamanujan_eq, h, h₁, h₂]

/-- For a prime dividing only the frequency modulus with exponent at least
    two, the primitive-frequency eigenvalue is either zero or the full modulus. -/
theorem coprimePrimePower_kernel_eigen {p : ℕ} [Fact p.Prime] (j : ℕ)
    (χ : DirichletCharacter ℂ (p ^ (j + 2))) :
    (∑ x : (ZMod (p ^ (j + 2)))ˣ, primePowerRamanujan p (j + 1) ((x.val.val : ℤ) - 1) * χ x) =
      if χ.FactorsThrough (p ^ (j + 1)) then 0 else (p : ℂ) ^ (j + 2) := by
  have hK (x : (ZMod (p ^ (j + 2)))ˣ) : primePowerRamanujan p (j + 1) ((x.val.val : ℤ) - 1) =
      p * sharedPrimeKernel p j x := by
    rw [primePowerRamanujan_raise, sharedPrimeKernel_eq_ramanujan j (x.val.val : ℤ) x (by simp)]
  simp_rw [hK, mul_assoc, ← Finset.mul_sum, sharedPrime_kernel_character_sum]
  split_ifs <;> simp [pow_succ']

/-- At a prime occurring just once in the frequency modulus and absent from
    the sieve modulus, the principal character retains eigenvalue one. -/
theorem coprimePrime_kernel_eigen {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) :
    (∑ x : (ZMod p)ˣ, primePowerRamanujan p 0 ((x.val.val : ℤ) - 1) * χ x) =
      if χ = 1 then 1 else (p : ℂ) := by
  have hdiv (x : (ZMod p)ˣ) : (p : ℤ) ∣ (x.val.val : ℤ) - 1 ↔ x = 1 := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_one, Int.cast_natCast,
      ZMod.natCast_zmod_val, Units.ext_iff, Units.val_one, eq_comm]
  simp only [primePowerRamanujan_eq, zero_add, pow_one, pow_zero, one_dvd, ite_true,
    hdiv, sub_mul, one_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, Units.val_one, map_one, mul_one]
  by_cases hχ : χ = 1
  · have hp := (Fact.out : p.Prime).one_le
    simp [hχ, MulChar.one_apply_coe, ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : p.Prime), Nat.cast_sub hp]
  · obtain ⟨y, hy⟩ := MulChar.ne_one_iff.mp hχ
    have hz : (∑ x : (ZMod p)ˣ, χ x) = 0 := by
      refine eq_zero_of_mul_eq_self_left hy ?_
      simpa only [Finset.mul_sum, Units.val_mul, map_mul] using
        (Group.mulLeft_bijective y).sum_comp (fun x : (ZMod p)ˣ => χ x)
    simp [hχ, hz]

/-- Chinese remainder transport of the eigenvalue reduces to the product of
    the two local character sums. -/
theorem kernel_character_sum_product {Y G H : Type*} [Group Y] [Group G] [Group H]
    [Fintype Y] [Fintype G] [Fintype H] (e : Y ≃* G × H)
    (kG : G → ℂ) (kH : H → ℂ) (χ : Y →* ℂ) :
    (∑ y : Y, kG (e y).1 * kH (e y).2 * χ y) =
      (∑ x : G, kG x * χ (e.symm (x, 1))) * ∑ z : H, kH z * χ (e.symm (1, z)) := by
  calc
    _ = ∑ t : G × H, kG t.1 * kH t.2 * χ (e.symm t) := by
      simpa only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulEquiv.symm_apply_apply] using
        e.toEquiv.sum_comp (fun t => kG t.1 * kH t.2 * χ (e.symm t))
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro z _
      have hχ : χ (e.symm (x, z)) = χ (e.symm (x, 1)) * χ (e.symm (1, z)) := by
        rw [← map_mul, ← map_mul]
        simp
      rw [hχ]
      ring

end

section

open scoped Classical

private theorem unit_reduction_fiber_iff {m d : ℕ} [NeZero m] (hd : d ∣ m)
    (x : (ZMod m)ˣ) : (d : ℤ) ∣ (x.val.val : ℤ) - 1 ↔ x ∈ (ZMod.unitsMap hd).ker := by
  have hcast : ZMod.castHom hd (ZMod d) x.val = (x.val.val : ZMod d) := by
    conv_lhs => rw [← x.val.natCast_zmod_val]
    rw [map_natCast]
  rw [MonoidHom.mem_ker, Units.ext_iff]
  change (d : ℤ) ∣ (x.val.val : ℤ) - 1 ↔ ZMod.castHom hd (ZMod d) x.val = 1
  rw [hcast]
  have hv := ZMod.intCast_eq_intCast_iff_dvd_sub 1 (x.val.val : ℤ) d
  simpa only [Int.cast_one, Int.cast_natCast] using hv.symm.trans eq_comm

/-- Character sum over the units reducing to one modulo d, with its exact
    size when the conductor divides d. -/
theorem conductor_fiber_sum {m d : ℕ} [NeZero m] (hd : d ∣ m) (χ : DirichletCharacter ℂ m) :
    (∑ x : (ZMod m)ˣ, if (d : ℤ) ∣ (x.val.val : ℤ) - 1 then χ x else 0) =
      if χ.conductor ∣ d then (m.totient : ℂ) / d.totient else 0 := by
  let H := (ZMod.unitsMap hd).ker
  let v := fun x : H => χ (x.1 : ZMod m)
  have hsum : (∑ x : (ZMod m)ˣ, if (d : ℤ) ∣ (x.val.val : ℤ) - 1 then χ x else 0) =
      ∑ x : H, v x := by
    simp only [unit_reduction_fiber_iff hd]
    simpa [H, v, Finset.sum_filter] using
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun x => x ∈ H)
        (f := fun x : (ZMod m)ˣ => χ x)).symm
  rw [hsum]
  have hcrit : χ.conductor ∣ d ↔ H ≤ χ.toUnitHom.ker :=
    (χ.mem_conductorSet_iff_conductor_dvd hd).symm.trans
      (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd)
  by_cases h : χ.conductor ∣ d
  · rw [ite_eq_left h]
    have hone (z : H) : v z = 1 := by
      have hz : χ.toUnitHom z.1 = 1 := hcrit.mp h z.2
      simpa only [v, MulChar.coe_toUnitHom, Units.val_one] using
        congrArg (fun u : ℂˣ => (u : ℂ)) hz
    simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    let : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne m) hd⟩
    have hdφ : (d.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
    apply (eq_div_iff hdφ).mpr
    have hcard := Subgroup.card_ker_mul_card_of_surjective (ZMod.unitsMap_surjective hd)
    simp only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hcard
    exact_mod_cast hcard
  · rw [ite_eq_right h]
    have hnon : ¬ H ≤ χ.toUnitHom.ker := fun hle => h (hcrit.mpr hle)
    obtain ⟨u, hu, hχu⟩ := Set.not_subset.mp hnon
    let z : H := ⟨u, hu⟩
    have hne : v z ≠ 1 := by
      intro he
      apply hχu
      apply Units.ext
      simpa only [v, z, MulChar.coe_toUnitHom, Units.val_one] using he
    apply eq_zero_of_mul_eq_self_left hne
    simpa only [v, Finset.mul_sum, Subgroup.coe_mul, Units.val_mul, map_mul] using
      (Group.mulLeft_bijective z).sum_comp v

/-- Ramanujan kernel on units modulo r times q, expanded over divisors of
    the frequency denominator before taking its multiplicative transform. -/
noncomputable def divisorFrequencyKernel (r q : ℕ) [NeZero (r * q)] (x : (ZMod (r * q))ˣ) : ℂ :=
  ∑ z ∈ q.divisors, if ((r * z : ℕ) : ℤ) ∣ (x.val.val : ℤ) - 1 then
    (z : ℂ) * (ArithmeticFunction.moebius (q / z) : ℂ) else 0

/-- Exact multiplicative transform for every pair of positive moduli. -/
theorem divisorFrequencyKernel_character_sum (r q : ℕ) [NeZero (r * q)]
    (χ : DirichletCharacter ℂ (r * q)) :
    (∑ x : (ZMod (r * q))ˣ, divisorFrequencyKernel r q x * χ x) =
      ∑ z ∈ q.divisors, (z : ℂ) * (ArithmeticFunction.moebius (q / z) : ℂ) *
        (if χ.conductor ∣ r * z then ((r * q).totient : ℂ) / (r * z).totient else 0) := by
  simp only [divisorFrequencyKernel, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  have hd : r * z ∣ r * q := Nat.mul_dvd_mul_left r (Nat.dvd_of_mem_divisors hz)
  rw [← conductor_fiber_sum hd χ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp_all

/-- The same transform is the eigenvalue at any translated unit. -/
theorem divisorFrequencyKernel_convolution (r q : ℕ) [NeZero (r * q)]
    (χ : DirichletCharacter ℂ (r * q)) (y : (ZMod (r * q))ˣ) :
    (∑ x : (ZMod (r * q))ˣ, divisorFrequencyKernel r q (y⁻¹ * x) * χ x) =
      χ y * ∑ z ∈ q.divisors, (z : ℂ) * (ArithmeticFunction.moebius (q / z) : ℂ) *
        (if χ.conductor ∣ r * z then ((r * q).totient : ℂ) / (r * z).totient else 0) := by
  rw [← divisorFrequencyKernel_character_sum r q χ, Finset.mul_sum]
  calc
    _ = ∑ z : (ZMod (r * q))ˣ,
          divisorFrequencyKernel r q (y⁻¹ * (y * z)) * χ ↑(y * z) :=
      ((Group.mulLeft_bijective y).sum_comp (fun x => divisorFrequencyKernel r q (y⁻¹ * x) * χ x)).symm
    _ = _ := by simp [mul_left_comm]

/-- The additive Ramanujan sum uses the standard character on the residue ring. -/
noncomputable def generalRamanujanSum (q : ℕ) [NeZero q] (t : ℤ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    ZMod.stdAddChar ((t : ZMod q) * (a : ZMod q))

theorem generalRamanujanSum_eq (q : ℕ) [NeZero q] (t : ℤ) :
    generalRamanujanSum q t =
      ∑ z ∈ q.divisors, if (z : ℤ) ∣ t then (z : ℂ) * (ArithmeticFunction.moebius (q / z) : ℂ)
        else 0 := by
  let k := (t : ZMod q).val
  have hk : (k : ZMod q) = (t : ZMod q) := ZMod.natCast_zmod_val _
  have hm : (k : ℤ) ≡ t [ZMOD (q : ℤ)] := (ZMod.intCast_eq_intCast_iff _ _ _).mp
    (by simpa only [Int.cast_natCast] using hk)
  calc
    _ = ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        abelE ((k : ℝ) * (a : ℝ) / q) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← hk, show (k : ZMod q) * ↑a = (((k * a : ℕ) : ℤ) : ZMod q) by push_cast; rfl,
        ZMod.stdAddChar_coe]
      unfold abelE
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [class_split_aux_ramanujan_divisor_formula q k (NeZero.pos q)]
      apply Finset.sum_congr rfl
      intro z hz
      have hzk : z ∣ k ↔ (z : ℤ) ∣ t := by
        rw [← Int.natCast_dvd_natCast]
        exact (Int.ModEq.of_dvd (by exact_mod_cast Nat.dvd_of_mem_divisors hz) hm).dvd_iff
      simp only [hzk]

/-- This identity also covers negative integer representatives. -/
theorem mobius_kernel_eq_ramanujan (q r : ℕ) [NeZero q] (hr : 0 < r) (v : ℤ) :
    (∑ z ∈ q.divisors, if (r : ℤ) * z ∣ v - 1 then
      (z : ℂ) * (ArithmeticFunction.moebius (q / z) : ℂ) else 0) =
      if (r : ℤ) ∣ v - 1 then generalRamanujanSum q ((v - 1) / r) else 0 := by
  have hr₀ : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  by_cases hv : (r : ℤ) ∣ v - 1
  · rw [ite_eq_left hv, generalRamanujanSum_eq]
    apply Finset.sum_congr rfl
    intro z _
    have hz : (r : ℤ) * z ∣ v - 1 ↔ (z : ℤ) ∣ (v - 1) / r := by
      obtain ⟨w, hw⟩ := hv
      rw [hw, Int.mul_ediv_cancel_left _ hr₀]
      exact mul_dvd_mul_iff_left hr₀
    simp only [hz]
  · rw [ite_eq_right hv]
    apply Finset.sum_eq_zero
    intro z _
    exact ite_eq_right (fun h => hv (dvd_trans (dvd_mul_right _ _) h))

/-- A weighted Mobius sum over divisors, expanded over subsets of the prime factors. -/
theorem moebius_prime_weight_sum {R : Type*} [CommRing R] (w : ℕ → R) (t : ℕ) (ht : t ≠ 0) :
    (∑ u ∈ t.divisors, (ArithmeticFunction.moebius u : R) * ∏ p ∈ u.primeFactors, w p) =
      ∏ p ∈ t.primeFactors, (1 - w p) := by
  classical
  let term := fun u : ℕ => (ArithmeticFunction.moebius u : R) * ∏ p ∈ u.primeFactors, w p
  have hsf : (∑ u ∈ t.divisors, term u) = ∑ u ∈ t.divisors.filter Squarefree, term u := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hs : Squarefree u <;> simp [term, hs]
  change (∑ u ∈ t.divisors, term u) = _
  rw [hsf, Nat.sum_divisors_filter_squarefree ht, Nat.factors_eq, Finset.prod_sub]
  simp only [List.toFinset_coe, Nat.toFinset_factors, Finset.prod_const_one, mul_one]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub := Finset.mem_powerset.mp hs
  have hpr := Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hsub hp))
  let u := ∏ p ∈ s, p
  have hpu : u.primeFactors = s := hpr
  have hus : Squarefree u := Squarefree.squarefree_of_dvd
    (Finset.prod_dvd_prod_of_subset s t.primeFactors id hsub) (Nat.squarefree_prod_primeFactors t)
  have hcard : ArithmeticFunction.cardFactors u = s.card := by
    rw [ArithmeticFunction.cardFactors_apply, ← List.toFinset_card_of_nodup hus.nodup_primeFactorsList,
      Nat.toFinset_factors, hpu]
  rw [Finset.prod_val]
  change term u = _
  simp only [term, ArithmeticFunction.moebius_apply_of_squarefree hus, hcard, hpu,
    Int.cast_pow, Int.cast_neg, Int.cast_one]

noncomputable def spectralPrimeWeight (m p : ℕ) : ℂ :=
  if p ^ 2 ∣ m then 1 else 1 - (p : ℂ)⁻¹

private theorem totient_squarefree_factor (u b : ℕ) (hu : Squarefree u) :
    (u * b).totient = b.totient * ∏ p ∈ u.primeFactors, (if p ∣ b then p else p - 1) := by
  induction u using induction_on_primes with
  | zero => exact (hu.ne_zero rfl).elim
  | one => simp
  | prime_mul p k hp ih =>
    obtain ⟨hcop, _, hk⟩ := Nat.squarefree_mul_iff.mp hu
    have hnk := hp.coprime_iff_not_dvd.mp hcop
    have hnPF : p ∉ k.primeFactors := fun h => hnk (Nat.dvd_of_mem_primeFactors h)
    have hf : (p * k).primeFactors = insert p k.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hk.ne_zero, hp.primeFactors]
      simp
    rw [mul_assoc, hf, Finset.prod_insert hnPF]
    by_cases hpb : p ∣ b
    · rw [ite_eq_left hpb, Nat.totient_mul_of_dvd (dvd_mul_of_dvd_right hpb k), ih hk]
      ac_rfl
    · have hnot : ¬ p ∣ k * b := fun h => hpb ((hp.dvd_mul.mp h).resolve_left hnk)
      rw [ite_eq_right hpb, Nat.totient_mul_of_prime_of_not_dvd hp hnot, ih hk]
      ac_rfl

private theorem prime_sq_dvd_squarefree_mul {u p : ℕ} (hu : Squarefree u)
    (hp : p.Prime) (hpu : p ∣ u) (b : ℕ) : p ^ 2 ∣ u * b ↔ p ∣ b := by
  obtain ⟨k, rfl⟩ := hpu
  have hn := hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hu)
  rw [pow_two, mul_assoc, Nat.mul_dvd_mul_iff_left hp.pos]
  exact ⟨fun h => (hp.dvd_mul.mp h).resolve_left hn, fun h => dvd_mul_of_dvd_right h k⟩

private theorem totient_squarefree_weight (u b : ℕ) (hu : Squarefree u) :
    ((u * b).totient : ℂ) =
      (b.totient : ℂ) * ((u : ℂ) * ∏ p ∈ u.primeFactors, spectralPrimeWeight (u * b) p) := by
  rw [totient_squarefree_factor u b hu, Nat.cast_mul, Nat.cast_prod]
  congr 1
  have hf : (∏ p ∈ u.primeFactors, (p : ℂ)) = u := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hu]
  rw [← hf, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  simp only [spectralPrimeWeight, prime_sq_dvd_squarefree_mul hu hprime (Nat.dvd_of_mem_primeFactors hp) b]
  by_cases hd : p ∣ b
  · simp [hd]
  · simp only [ite_eq_right hd, Nat.cast_sub hprime.one_le, Nat.cast_one]
    have hne : (p : ℂ) ≠ 0 := by exact_mod_cast hprime.ne_zero
    rw [mul_sub, mul_one, mul_inv_cancel₀ hne]

theorem squarefree_conductor_coefficient {r q u : ℕ} (hr : 0 < r) (hq : 0 < q)
    (huq : u ∣ q) (hus : Squarefree u) :
    ((q / u : ℕ) : ℂ) * (((r * q).totient : ℂ) / (r * (q / u)).totient) =
      (q : ℂ) * ∏ p ∈ u.primeFactors, spectralPrimeWeight (r * q) p := by
  let b := r * (q / u)
  have hbu : u * b = r * q := by
    dsimp only [b]
    rw [mul_left_comm, Nat.mul_div_cancel' huq]
  have htot := totient_squarefree_weight u b hus
  rw [hbu] at htot
  have hpos : 0 < b := Nat.mul_pos hr (Nat.div_pos (Nat.le_of_dvd hq huq) (Nat.pos_of_ne_zero hus.ne_zero))
  have hφ : (b.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hpos).ne'
  change ((q / u : ℕ) : ℂ) * (((r * q).totient : ℂ) / b.totient) = _
  rw [htot, mul_div_cancel_left₀ _ hφ, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel huq]

/-- On writing u = q/z the conductor condition becomes divisibility by
    the greatest common divisor of q and the complementary conductor. -/
private theorem conductor_complement_dvd_iff {r q f u : ℕ} (hf : f ∣ r * q) (hu : u ∣ q) :
    f ∣ r * (q / u) ↔ u ∣ q.gcd (r * q / f) := by
  have hum : u ∣ r * q := hu.trans (dvd_mul_left q r)
  rw [← Nat.mul_div_assoc r hu, Nat.dvd_div_iff_mul_dvd hum, Nat.dvd_gcd_iff,
    and_iff_right hu, Nat.dvd_div_iff_mul_dvd hf, mul_comm u f]

/-- Complementary-divisor reindexing of the global kernel eigenvalue.
    The local coefficient formula is needed only on squarefree divisors. -/
theorem divisorFrequencyKernel_reindex {r q f : ℕ} (hq : 0 < q) (hf : f ∣ r * q)
    (w : ℕ → ℂ)
    (hlocal : ∀ u : ℕ, u ∣ q → Squarefree u →
      (↑(q / u : ℕ) : ℂ) * (r * q).totient / (r * (q / u)).totient =
        (q : ℂ) * ∏ p ∈ u.primeFactors, w p) :
    (∑ z ∈ q.divisors, (z : ℂ) * (ArithmeticFunction.moebius (q / z) : ℂ) *
        (if f ∣ r * z then ((r * q).totient : ℂ) / (r * z).totient else 0)) =
      (q : ℂ) * ∑ u ∈ (q.gcd (r * q / f)).divisors,
        (ArithmeticFunction.moebius u : ℂ) * ∏ p ∈ u.primeFactors, w p := by
  let F := fun z : ℕ => (z : ℂ) * (ArithmeticFunction.moebius (q / z) : ℂ) *
    (if f ∣ r * z then ((r * q).totient : ℂ) / (r * z).totient else 0)
  calc
    _ = ∑ u ∈ q.divisors, F (q / u) := (Nat.sum_div_divisors q F).symm
    _ = ∑ u ∈ q.divisors, if u ∣ q.gcd (r * q / f) then
          (q : ℂ) * ((ArithmeticFunction.moebius u : ℂ) * ∏ p ∈ u.primeFactors, w p) else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      have huq := Nat.dvd_of_mem_divisors hu
      dsimp only [F]
      rw [Nat.div_div_self huq hq.ne']
      by_cases ht : u ∣ q.gcd (r * q / f)
      · rw [ite_eq_left ((conductor_complement_dvd_iff hf huq).mpr ht), ite_eq_left ht]
        by_cases hs : Squarefree u
        · calc
            _ = (ArithmeticFunction.moebius u : ℂ) *
                  ((↑(q / u : ℕ) : ℂ) * (r * q).totient / (r * (q / u)).totient) := by ring
            _ = _ := by rw [hlocal u huq hs]; ring
        · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
      · simp [ht, mt (conductor_complement_dvd_iff hf huq).mp ht]
    _ = _ := by
      rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hq.ne' (Nat.gcd_dvd_left _ _),
        Finset.mul_sum]

theorem conductor_mul_gcd {r q f : ℕ} (hf : f ∣ r * q) :
    f * q.gcd (r * q / f) = q * f.gcd r := by
  rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hf, Nat.gcd_mul_right, Nat.mul_comm]

/-- At a nonzero Euler product every prime of the complementary gcd occurs
    only once in the modulus. Its repeated primes must therefore be absorbed
    by the conductor at every prime shared by r and q. -/
theorem conductor_nonvanishing_dvd {r q f : ℕ} (hf : f ∣ r * q)
    (h : ∀ p : ℕ, p.Prime → p ∣ q.gcd (r * q / f) → ¬ p * p ∣ r * q) :
    Squarefree (q.gcd (r * q / f)) ∧ q.gcd r ∣ f.gcd r := by
  let t := q.gcd (r * q / f)
  let g := q.gcd r
  have htm : t ∣ r * q := (Nat.gcd_dvd_left q _).trans (dvd_mul_left q r)
  have hsq : Squarefree t := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro p hp hh
    exact h p hp ((dvd_mul_right p p).trans hh) (hh.trans htm))
  have hcop : g.Coprime (r * q / f) := by
    apply Nat.coprime_of_dvd
    intro p hp hg hpco
    obtain ⟨hpq, hpr⟩ := Nat.dvd_gcd_iff.mp hg
    exact h p hp (Nat.dvd_gcd hpq hpco) (Nat.mul_dvd_mul hpr hpq)
  have hdiv : g ∣ f * (r * q / f) := by
    rw [Nat.mul_div_cancel' hf]
    exact (Nat.gcd_dvd_right q r).trans (dvd_mul_right r q)
  exact ⟨hsq, Nat.dvd_gcd (hcop.dvd_of_dvd_mul_right hdiv) (Nat.gcd_dvd_right _ _)⟩

/-- The Euler product for the character mode either vanishes or equals q/t.
    In both cases it is nonnegative and at most the conductor divided by the
    common part of the two moduli. -/
theorem conductor_euler_product_bounds {r q f : ℕ} (hr : 0 < r) (hq : 0 < q) (hf : f ∣ r * q) :
    let t := q.gcd (r * q / f)
    let g := q.gcd r
    let eigen := (q : ℝ) * ∏ p ∈ t.primeFactors, if p * p ∣ r * q then (0 : ℝ) else (p : ℝ)⁻¹
    (eigen = 0 ∨ (eigen = (q : ℝ) / t ∧ Squarefree t ∧ g ∣ f.gcd r)) ∧
      0 ≤ eigen ∧ eigen ≤ min (q : ℝ) ((f : ℝ) / g) := by
  intro t g eigen
  have ht : 0 < t := Nat.gcd_pos_of_pos_left _ hq
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  by_cases h : ∀ p ∈ t.primeFactors, ¬ p * p ∣ r * q
  · obtain ⟨hsq, hdiv⟩ := conductor_nonvanishing_dvd hf
      (fun p hp hpt => h p (Nat.mem_primeFactors.mpr ⟨hp, hpt, ht.ne'⟩))
    have hv : eigen = (q : ℝ) / t := calc
      eigen = (q : ℝ) * ∏ p ∈ t.primeFactors, (p : ℝ)⁻¹ := by
        dsimp only [eigen]
        congr 1
        apply Finset.prod_congr rfl
        intro p hp
        simp [h p hp]
      _ = (q : ℝ) / t := by
        rw [Finset.prod_inv_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq,
          div_eq_mul_inv]
    refine ⟨Or.inr ⟨hv, hsq, hdiv⟩, hv.symm ▸ (by positivity), le_min ?_ ?_⟩
    · rw [hv]
      exact div_le_self (Nat.cast_nonneg q) (by exact_mod_cast ht)
    · rw [hv]
      apply (div_le_div_iff₀ (by exact_mod_cast ht) (by exact_mod_cast hg)).mpr
      have hm : (f : ℝ) * t = (q : ℝ) * f.gcd r := by exact_mod_cast conductor_mul_gcd hf
      rw [hm]
      have hle : g ≤ f.gcd r := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right f hr) hdiv
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (Nat.cast_nonneg q)
  · push Not at h
    obtain ⟨p, hp, hd⟩ := h
    have hv : eigen = 0 := by
      dsimp only [eigen]
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero hp
      simp [hd]
    exact ⟨Or.inl hv, hv.symm ▸ le_rfl, hv.symm ▸ le_min (by positivity) (by positivity)⟩

/-- The unit kernel is the primitive additive character sum for the linked classes. -/
theorem divisorFrequencyKernel_eq_standard (r q : ℕ) [NeZero r] [NeZero q]
    (x : (ZMod (r * q))ˣ) : divisorFrequencyKernel r q x =
      if (r : ℤ) ∣ (x.val.val : ℤ) - 1 then generalRamanujanSum q (((x.val.val : ℤ) - 1) / r) else 0 := by
  simpa only [divisorFrequencyKernel, Nat.cast_mul] using
    mobius_kernel_eq_ramanujan q r (NeZero.pos r) (x.val.val : ℤ)

noncomputable def conductorMultiplier (r q f : ℕ) : ℝ :=
  (q : ℝ) * ∏ p ∈ (q.gcd (r * q / f)).primeFactors, if p * p ∣ r * q then 0 else (p : ℝ)⁻¹

theorem divisorFrequencyKernel_transform (r q : ℕ) [NeZero r] [NeZero q]
    (χ : DirichletCharacter ℂ (r * q)) :
    (∑ x : (ZMod (r * q))ˣ, divisorFrequencyKernel r q x * χ x) =
      (conductorMultiplier r q χ.conductor : ℂ) := by
  rw [divisorFrequencyKernel_character_sum, divisorFrequencyKernel_reindex (NeZero.pos q)
    χ.conductor_dvd_level (spectralPrimeWeight (r * q)) (by
      intro u hu hs
      rw [mul_div_assoc]
      exact squarefree_conductor_coefficient (NeZero.pos r) (NeZero.pos q) hu hs)]
  rw [moebius_prime_weight_sum _ _ (Nat.gcd_pos_of_pos_left _ (NeZero.pos q)).ne']
  unfold conductorMultiplier
  push_cast
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  by_cases h : p * p ∣ r * q <;> simp [spectralPrimeWeight, sq, h]

/-- The common part of the two moduli yields a gain when the conductor is small. -/
theorem divisorFrequencyKernel_norm_le (r q : ℕ) [NeZero r] [NeZero q]
    (χ : DirichletCharacter ℂ (r * q)) :
    ‖∑ x : (ZMod (r * q))ˣ, divisorFrequencyKernel r q x * χ x‖ ≤
      min (q : ℝ) ((χ.conductor : ℝ) / q.gcd r) := by
  have h := (conductor_euler_product_bounds (NeZero.pos r) (NeZero.pos q) χ.conductor_dvd_level).2
  change 0 ≤ conductorMultiplier r q χ.conductor ∧ _ at h
  rw [divisorFrequencyKernel_transform, Complex.norm_real, Real.norm_of_nonneg h.1]
  exact h.2

/-- The quadratic form of a unit-group convolution, with every character
    weighted by its eigenvalue. The additive coefficients and the kernel
    are arbitrary complex functions. -/
theorem unit_convolution_spectral_energy {m : ℕ} [NeZero m]
    (A K : (ZMod m)ˣ → ℂ) :
    (∑ x : (ZMod m)ˣ, ∑ y : (ZMod m)ˣ, A x * star (A y) * K (y⁻¹ * x)) =
      (1 / (m.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ m,
        (∑ z : (ZMod m)ˣ, K z * χ (z : ZMod m)) *
        ((‖∑ x : (ZMod m)ˣ, A x * star (χ (x : ZMod m))‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let eig := fun χ : DirichletCharacter ℂ m => ∑ z : (ZMod m)ˣ, K z * χ (z : ZMod m)
  have orth (x z : (ZMod m)ˣ) :
      (∑ χ : DirichletCharacter ℂ m, star (χ (x : ZMod m)) * χ (z : ZMod m)) =
        if x = z then (m.totient : ℂ) else 0 := by
    have hstar (χ : DirichletCharacter ℂ m) : star (χ (x : ZMod m)) = χ ((x : ZMod m)⁻¹) := by
      rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
      simp
    simp_rw [hstar]
    simpa only [Units.val_inj] using
      DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) x.isUnit (z : ZMod m)
  have hk (x y : (ZMod m)ˣ) :
      (∑ χ : DirichletCharacter ℂ m, eig χ * (star (χ (x : ZMod m)) * χ (y : ZMod m))) =
        (m.totient : ℂ) * K (y⁻¹ * x) := by
    have shifted (z : (ZMod m)ˣ) : x = y * z ↔ z = y⁻¹ * x := by
      constructor
      · intro h
        simp [h]
      · rintro rfl
        simp
    calc
      _ = ∑ χ : DirichletCharacter ℂ m, ∑ z : (ZMod m)ˣ,
          K z * (star (χ (x : ZMod m)) * χ ((y * z : (ZMod m)ˣ) : ZMod m)) := by
        apply Finset.sum_congr rfl
        intro χ _
        simp only [eig, Finset.sum_mul, Units.val_mul, map_mul]
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = ∑ z : (ZMod m)ˣ, K z * ∑ χ : DirichletCharacter ℂ m,
          star (χ (x : ZMod m)) * χ ((y * z : (ZMod m)ˣ) : ZMod m) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = _ := by
        simp_rw [orth, shifted]
        simp [mul_ite, mul_comm]
  have hs (χ : DirichletCharacter ℂ m) :
      ((‖∑ x : (ZMod m)ˣ, A x * star (χ (x : ZMod m))‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : (ZMod m)ˣ, ∑ y : (ZMod m)ˣ,
          (A x * star (A y)) * (star (χ (x : ZMod m)) * χ (y : ZMod m)) := by
    have hnorm (b : ℂ) : ((‖b‖ ^ 2 : ℝ) : ℂ) = b * star b := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      exact mul_comm _ _
    rw [hnorm, star_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    simp only [star_mul, star_star]
    ring
  have hsum :
      (∑ χ : DirichletCharacter ℂ m, eig χ *
        ((‖∑ x : (ZMod m)ˣ, A x * star (χ (x : ZMod m))‖ ^ 2 : ℝ) : ℂ)) =
        (m.totient : ℂ) * ∑ x : (ZMod m)ˣ, ∑ y : (ZMod m)ˣ,
          A x * star (A y) * K (y⁻¹ * x) := by
    simp_rw [hs, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    calc
      _ = (A x * star (A y)) * ∑ χ : DirichletCharacter ℂ m,
          eig χ * (star (χ (x : ZMod m)) * χ (y : ZMod m)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        ring
      _ = _ := by rw [hk]; ring
  have hm : (m.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  change _ = (1 / (m.totient : ℂ)) * (∑ χ : DirichletCharacter ℂ m, eig χ * _)
  rw [hsum, ← mul_assoc, one_div, inv_mul_cancel₀ hm, one_mul]

/-- The exact transform bounds the quadratic form by a conductor-weighted
    second moment of multiplicatively twisted coefficients. -/
theorem kernel_energy_le_conductor (r q : ℕ) [NeZero r] [NeZero q]
    (A : (ZMod (r * q))ˣ → ℂ) :
    (∑ x : (ZMod (r * q))ˣ, ∑ y : (ZMod (r * q))ˣ,
      A x * star (A y) * divisorFrequencyKernel r q (y⁻¹ * x)).re ≤
      (1 / ((r * q).totient : ℝ)) * ∑ χ : DirichletCharacter ℂ (r * q),
        min (q : ℝ) ((χ.conductor : ℝ) / q.gcd r) *
          ‖∑ x : (ZMod (r * q))ˣ, A x * star (χ (x : ZMod (r * q)))‖ ^ 2 := by
  let coeff := fun χ : DirichletCharacter ℂ (r * q) =>
    ‖∑ x : (ZMod (r * q))ˣ, A x * star (χ (x : ZMod (r * q)))‖ ^ 2
  have hreal : (∑ x : (ZMod (r * q))ˣ, ∑ y : (ZMod (r * q))ˣ,
      A x * star (A y) * divisorFrequencyKernel r q (y⁻¹ * x)) =
      (((1 / ((r * q).totient : ℝ)) * ∑ χ : DirichletCharacter ℂ (r * q),
        conductorMultiplier r q χ.conductor * coeff χ : ℝ) : ℂ) := by
    rw [unit_convolution_spectral_energy]
    simp_rw [divisorFrequencyKernel_transform]
    simp [coeff]
  rw [hreal, Complex.ofReal_re]
  apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity)
  intro χ _
  exact mul_le_mul_of_nonneg_right
    (conductor_euler_product_bounds (NeZero.pos r) (NeZero.pos q) χ.conductor_dvd_level).2.2
    (sq_nonneg _)

private theorem unit_reduction_difference_iff {m d : ℕ} [NeZero m] (hd : d ∣ m)
    (x y : (ZMod m)ˣ) :
    (d : ℤ) ∣ ((y⁻¹ * x).val.val : ℤ) - 1 ↔ (d : ℤ) ∣ (x.val.val : ℤ) - y.val.val := by
  have hcast (u : (ZMod m)ˣ) : ZMod.castHom hd (ZMod d) u.val = (u.val.val : ZMod d) := by
    conv_lhs => rw [← u.val.natCast_zmod_val]
    rw [map_natCast]
  calc
    _ ↔ (ZMod.unitsMap hd) y = (ZMod.unitsMap hd) x := by
      rw [unit_reduction_fiber_iff hd, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    _ ↔ (y.val.val : ZMod d) = (x.val.val : ZMod d) := by
      rw [Units.ext_iff]
      change ZMod.castHom hd (ZMod d) y.val = ZMod.castHom hd (ZMod d) x.val ↔ _
      rw [hcast, hcast]
    _ ↔ _ := by simpa only [Int.cast_natCast] using
      ZMod.intCast_eq_intCast_iff_dvd_sub (y.val.val : ℤ) (x.val.val : ℤ) d

/-- The multiplicative quotient of two units produces the actual difference
    kernel in the compressed additive coordinates. -/
theorem divisorFrequencyKernel_difference (r q : ℕ) [NeZero r] [NeZero q]
    (x y : (ZMod (r * q))ˣ) :
    divisorFrequencyKernel r q (y⁻¹ * x) =
      if (r : ℤ) ∣ (x.val.val : ℤ) - y.val.val then
        generalRamanujanSum q (((x.val.val : ℤ) - y.val.val) / r) else 0 := by
  let delta : ℤ := (x.val.val : ℤ) - y.val.val
  calc
    _ = ∑ z ∈ q.divisors, if (r : ℤ) * z ∣ delta then
          (z : ℂ) * (ArithmeticFunction.moebius (q / z) : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      have hd := Nat.mul_dvd_mul_left r (Nat.dvd_of_mem_divisors hz)
      have h := unit_reduction_difference_iff hd x y
      simp only [Nat.cast_mul] at h
      simp only [Nat.cast_mul, h, delta]
    _ = _ := by
      simpa only [add_sub_cancel_right, delta] using
        mobius_kernel_eq_ramanujan q r (NeZero.pos r) (delta + 1)

private theorem same_fiber_energy {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]
    (c : I → B) (h : I → ℂ) :
    (∑ b : B, ((‖∑ x ∈ Finset.univ.filter (fun x => c x = b), h x‖ ^ 2 : ℝ) : ℂ)) =
      ∑ x : I, ∑ y : I, if c x = c y then h x * (starRingEnd ℂ) (h y) else 0 := by
  have oneFiber (b : B) :
      ((‖∑ x ∈ Finset.univ.filter (fun x => c x = b), h x‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : I, ∑ y : I, if c x = b ∧ c y = b then h x * (starRingEnd ℂ) (h y) else 0 := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp_rw [Finset.sum_filter, map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases hx : c x = b <;> by_cases hy : c y = b <;> simp [hx, hy]
  simp_rw [oneFiber]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hc : c x = c y
  · simp [hc]
  · have hn (b : B) : ¬ (c x = b ∧ c y = b) := fun h => hc (h.1.trans h.2.symm)
    simp [hc, hn]

private theorem stdAddChar_mul_conjugate {q : ℕ} [NeZero q] (u v : ZMod q) :
    ZMod.stdAddChar u * (starRingEnd ℂ) (ZMod.stdAddChar v) = ZMod.stdAddChar (u - v) := by
  have hconj : (starRingEnd ℂ) (ZMod.stdAddChar v) = ZMod.stdAddChar (-v) := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
    exact (Circle.coe_inv_eq_conj _).symm
  rw [hconj, sub_eq_add_neg, AddChar.map_add_eq_mul]

private theorem compressed_coordinate_sub {r : ℕ} [NeZero r] {n m : ℕ}
    (h : (n : ZMod r) = (m : ZMod r)) :
    ((n / r : ℕ) : ℤ) - (m / r : ℕ) = ((n : ℤ) - m) / r := by
  have hmod : Nat.mod n r = Nat.mod m r := (ZMod.natCast_eq_natCast_iff n m r).mp h
  have hn : (r : ℤ) * (n / r : ℕ) + (Nat.mod n r : ℕ) = n := by
    exact_mod_cast Nat.div_add_mod n r
  have hm : (r : ℤ) * (m / r : ℕ) + (Nat.mod m r : ℕ) = m := by
    exact_mod_cast Nat.div_add_mod m r
  rw [hmod] at hn
  have he : (n : ℤ) - m = (r : ℤ) * (((n / r : ℕ) : ℤ) - (m / r : ℕ)) := by
    linear_combination hm - hn
  rw [he, Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne r)]

/-- Exact second moment over the primitive additive numerators and residue
    classes. The frequencies use the integer quotient inside each class. -/
theorem compressed_numerator_energy (r q : ℕ) [NeZero r] [NeZero q] (F : (ZMod (r * q))ˣ → ℂ) :
    let c := fun x : (ZMod (r * q))ˣ => (x.val.val : ZMod r)
    let k := fun x : (ZMod (r * q))ˣ => ((x.val.val / r : ℕ) : ZMod q)
    let S := fun (a : ℕ) (b : ZMod r) =>
      ∑ x ∈ Finset.univ.filter (fun x => c x = b), F x * ZMod.stdAddChar (k x * (a : ZMod q))
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ∑ b : ZMod r, ((‖S a b‖ ^ 2 : ℝ) : ℂ)) =
      ∑ x : (ZMod (r * q))ˣ, ∑ y : (ZMod (r * q))ˣ,
        (F x * (starRingEnd ℂ) (F y)) * divisorFrequencyKernel r q (y⁻¹ * x) := by
  intro c k S
  let A := (Finset.range q).filter (fun a => a.Coprime q)
  let h := fun (a : ℕ) (x : (ZMod (r * q))ˣ) => F x * ZMod.stdAddChar (k x * (a : ZMod q))
  calc
    _ = ∑ a ∈ A, ∑ x : (ZMod (r * q))ˣ, ∑ y : (ZMod (r * q))ˣ,
        if c x = c y then h a x * (starRingEnd ℂ) (h a y) else 0 :=
      Finset.sum_congr rfl (fun a _ => same_fiber_energy c (h a))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      have hcrit : c x = c y ↔ (r : ℤ) ∣ (x.val.val : ℤ) - y.val.val := by
        simpa only [c, Int.cast_natCast] using eq_comm.trans
          (ZMod.intCast_eq_intCast_iff_dvd_sub (y.val.val : ℤ) (x.val.val : ℤ) r)
      rw [divisorFrequencyKernel_difference]
      by_cases hc : c x = c y
      · rw [ite_eq_left (hcrit.mp hc), generalRamanujanSum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [ite_eq_left hc]
        dsimp only [h]
        rw [map_mul (starRingEnd ℂ) (F y) (ZMod.stdAddChar (k y * (a : ZMod q)))]
        have hphase : k x * (a : ZMod q) - k y * (a : ZMod q) =
            ((((x.val.val : ℤ) - y.val.val) / r : ℤ) : ZMod q) * (a : ZMod q) := by
          rw [← sub_mul, ← compressed_coordinate_sub hc]
          simp only [Int.cast_sub, Int.cast_natCast, k]
        calc
          _ = (F x * (starRingEnd ℂ) (F y)) *
              (ZMod.stdAddChar (k x * (a : ZMod q)) *
                (starRingEnd ℂ) (ZMod.stdAddChar (k y * (a : ZMod q)))) := by ring
          _ = _ := by rw [stdAddChar_mul_conjugate, hphase]
      · rw [ite_eq_right (mt hcrit.mpr hc), mul_zero]
        simp only [ite_eq_right hc, Finset.sum_const_zero]

/-- The compressed numerator second moment is bounded by primitive-conductor
    weights on the unit-group Fourier coefficients. -/
theorem compressed_numerator_bound (r q : ℕ) [NeZero r] [NeZero q] (F : (ZMod (r * q))ˣ → ℂ) :
    let c := fun x : (ZMod (r * q))ˣ => (x.val.val : ZMod r)
    let k := fun x : (ZMod (r * q))ˣ => ((x.val.val / r : ℕ) : ZMod q)
    let S := fun (a : ℕ) (b : ZMod r) =>
      ∑ x ∈ Finset.univ.filter (fun x => c x = b), F x * ZMod.stdAddChar (k x * (a : ZMod q))
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ∑ b : ZMod r, ‖S a b‖ ^ 2) ≤
      (1 / ((r * q).totient : ℝ)) * ∑ χ : DirichletCharacter ℂ (r * q),
        min (q : ℝ) ((χ.conductor : ℝ) / q.gcd r) *
          ‖∑ x : (ZMod (r * q))ˣ, F x * star (χ (x : ZMod (r * q)))‖ ^ 2 := by
  intro c k S
  have h := congrArg Complex.re (compressed_numerator_energy r q F)
  change (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    ∑ b : ZMod r, ((‖S a b‖ ^ 2 : ℝ) : ℂ)).re = _ at h
  conv_lhs at h => simp only [Complex.re_sum, Complex.ofReal_re]
  exact h.le.trans (kernel_energy_le_conductor r q F)

end

section

open MeasureTheory
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open Conjectures.Goldbach.MultiplicativeLargeSieve_aux

/-- The additive twist of each primitive character is integrated in the
    ordinary real frequency, with exponential of period one. -/
noncomputable def primitiveAdditiveEnergy (M N Q : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
    ∑ χ ∈ primChars q, ‖charSum (fun k => c k * Ex ((k : ℝ) * t)) M N q χ‖ ^ 2

private theorem primitiveAdditiveEnergy_continuous (M N Q : ℕ) (c : ℕ → ℂ) :
    Continuous (primitiveAdditiveEnergy M N Q c) := by
  unfold primitiveAdditiveEnergy
  refine continuous_finsetSum _ fun q _ => continuous_const.mul ?_
  refine continuous_finsetSum _ fun χ _ => Continuous.pow (Continuous.norm ?_) 2
  unfold charSum
  exact continuous_finsetSum _ fun k _ =>
    (continuous_const.mul (continuous_Ex.comp (continuous_const.mul continuous_id))).mul continuous_const

private theorem integral_reduced_shifts {Q : ℕ} (hQ : 1 ≤ Q) (x : ℝ)
    (f : ℝ → ℝ) (hc : Continuous f) (hn : ∀ y, 0 ≤ f y) :
    (∫ t in x..(x + 1 / (Q : ℝ) ^ 2),
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        f (t + (a : ℝ) / q)) ≤ ∫ t in x..(x+1), f t := by
  classical
  let δ : ℝ := 1 / (Q : ℝ) ^ 2
  have hδ : 0 < δ := by
    have h : (0 : ℝ) < Q := by exact_mod_cast hQ
    dsimp [δ]
    positivity
  let P : Finset (Σ _q : ℕ, ℕ) := (Finset.Icc 1 Q).sigma fun q =>
    (Finset.range q).filter (fun a => a.Coprime q)
  let center := fun i : (Σ _q : ℕ, ℕ) => x + (i.2 : ℝ) / i.1 + δ / 2
  have mem {i : (Σ _q : ℕ, ℕ)} (hi : i ∈ P) :
      (1 ≤ i.1 ∧ i.1 ≤ Q) ∧ i.2 < i.1 ∧ i.2.Coprime i.1 := by
    simpa [P] using hi
  have hinj : Set.InjOn center ↑P := by
    intro i hi j hj he
    obtain ⟨h₁, ha, hcop⟩ := mem hi
    obtain ⟨h₂, hb, hcop'⟩ := mem hj
    have hfrac : (i.2 : ℝ) / i.1 = (j.2 : ℝ) / j.1 := by dsimp [center] at he; linarith
    obtain ⟨hij,hij'⟩ := frac_inj _ _ _ _ h₁.1 h₂.1 ha hb hcop hcop' hfrac
    exact Sigma.ext hij (heq_of_eq hij')
  have hsep : ∀ u ∈ P.image center, ∀ v ∈ P.image center, u ≠ v → δ ≤ |u-v| := by
    intro u hu v hv hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨h₁, _, hcop⟩ := mem hi
    obtain ⟨h₂, _, hcop'⟩ := mem hj
    have hij : i.1 ≠ j.1 ∨ i.2 ≠ j.2 := by
      by_contra! h
      exact hne (congrArg center (Sigma.ext h.1 (heq_of_eq h.2)))
    have hs := frac_sep Q _ _ _ _ h₁.1 h₂.1 h₁.2 h₂.2 hcop hcop' hij
    simpa [center, δ] using hs
  have hb : ∀ u ∈ P.image center, x + δ/2 ≤ u ∧ u ≤ (x+1) - δ/2 := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hm, ha, _⟩ := mem hi
    obtain ⟨hl, hr⟩ := frac_bounds Q _ _ hQ hm.1 hm.2 ha
    dsimp only [center]
    change (i.2 : ℝ) / i.1 ≤ 1 - δ at hr
    constructor <;> linarith
  have heq (t : ℝ) :
      (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        f (t + (a : ℝ) / q)) = ∑ i ∈ P, f (t + (i.2 : ℝ) / i.1) := by
    simp only [P, Finset.sum_sigma']
  simp_rw [heq]
  change (∫ t in x..x+δ, ∑ i ∈ P, f (t + (i.2 : ℝ) / i.1)) ≤ _
  rw [intervalIntegral.integral_finsetSum (s := P)
    (f := fun (i : (Σ _q : ℕ, ℕ)) (t : ℝ) => f (t + (i.2 : ℝ) / i.1)) (fun i _ =>
    (hc.comp (continuous_id.add continuous_const)).intervalIntegrable x (x+δ))]
  calc
    _ = ∑ i ∈ P, ∫ t in center i - δ/2..center i + δ/2, f t := by
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_comp_add_right]
      congr 1 <;> dsimp [center] <;> ring
    _ = ∑ u ∈ P.image center, ∫ t in u - δ/2..u + δ/2, f t :=
      sum_image_of_inj center (fun u : ℝ => ∫ t in u - δ/2..u + δ/2, f t) P hinj
    _ ≤ _ := sum_windows_le f hc hn δ hδ (P.image center) x (x+1) hsep hb (by linarith)

private theorem primitiveAdditiveEnergy_window {Q : ℕ} (hQ : 1 ≤ Q)
    (M N : ℕ) (c : ℕ → ℂ) (x : ℝ) :
    (∫ t in x..(x + 1 / (Q : ℝ)^2), primitiveAdditiveEnergy M N Q c t) ≤
      ∑ k ∈ Finset.Ico M (M+N), ‖c k‖ ^ 2 := by
  let f : ℝ → ℝ := fun t => ‖∑ k ∈ Finset.Ico M (M+N), c k * Ex ((k : ℝ) * t)‖ ^ 2
  have hc : Continuous f := by unfold f Ex; fun_prop
  have hsum (t : ℝ) :
      primitiveAdditiveEnergy M N Q c t ≤ ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), f (t + (a : ℝ) / q) := by
    apply Finset.sum_le_sum
    intro q hq
    apply (per_modulus (fun k => c k * Ex ((k : ℝ) * t)) M N q (Finset.mem_Icc.mp hq).1).trans_eq
    apply Finset.sum_congr rfl
    intro a _
    simp [f, mul_add, Ex_add, mul_assoc]
  have hQ₀ : (0 : ℝ) < Q := by exact_mod_cast hQ
  calc
    _ ≤ ∫ t in x..(x + 1 / (Q : ℝ)^2), ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), f (t + (a : ℝ) / q) := by
      apply intervalIntegral.integral_mono (le_add_of_nonneg_right (by positivity))
        ((primitiveAdditiveEnergy_continuous M N Q c).intervalIntegrable _ _) _ hsum
      exact (show Continuous (fun t : ℝ => ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), f (t + (a : ℝ) / q)) by
          fun_prop).intervalIntegrable _ _
    _ ≤ ∫ t in x..(x + 1), f t := integral_reduced_shifts hQ x f hc (fun _ => sq_nonneg _)
    _ = _ := parseval _ c x

theorem primitive_additive_hybrid_large_sieve {Q : ℕ} (hQ : 1 ≤ Q)
    (M N : ℕ) (c : ℕ → ℂ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in -T..T, primitiveAdditiveEnergy M N Q c t) ≤
      (1 + 2 * T * (Q : ℝ)^2) * ∑ k ∈ Finset.Ico M (M+N), ‖c k‖ ^ 2 := by
  let δ := 1 / (Q : ℝ)^2
  let f := primitiveAdditiveEnergy M N Q c
  let E := ∑ k ∈ Finset.Ico M (M+N), ‖c k‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : Continuous f := primitiveAdditiveEnergy_continuous M N Q c
  have hn (t : ℝ) : 0 ≤ f t := by
    dsimp only [f, primitiveAdditiveEnergy]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hQ₀ : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let J := ⌈2*T / δ⌉₊
  have hJ : 2*T ≤ (J : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hJ' : (J : ℝ) ≤ 2*T / δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  let endpoints := fun j : ℕ => -T + j * δ
  calc
    _ ≤ ∫ t in endpoints 0..endpoints J, f t := by
      apply intervalIntegral.integral_mono_interval (by simp [endpoints]) (by linarith)
        (by dsimp [endpoints]; linarith) (ae_of_all _ hn) (hc.intervalIntegrable _ _)
    _ = ∑ j ∈ Finset.range J, ∫ t in endpoints j..endpoints (j+1), f t :=
      (intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hc.intervalIntegrable _ _)).symm
    _ ≤ ∑ _j ∈ Finset.range J, E := by
      apply Finset.sum_le_sum
      intro j _
      rw [show endpoints (j+1) = endpoints j + δ by dsimp [endpoints]; push_cast; ring]
      exact primitiveAdditiveEnergy_window hQ M N c _
    _ = (J : ℝ) * E := by simp
    _ ≤ (2*T / δ + 1) * E := mul_le_mul_of_nonneg_right hJ' hE
    _ = _ := by simp [δ, E, div_eq_mul_inv, add_comm]

end

/-- In a pair of dyadic modulus intervals, the multiplicity of an induced
    conductor costs one divisor weight. The coefficient bound K need only hold
    on products present in V. -/
theorem dyadic_conductor_multiplicity {R Q f : ℕ} (hR : 0 < R) (hQ : 0 < Q) (hf : 0 < f)
    (V : Finset (ℕ × ℕ)) (K : ℝ) (hK : 0 ≤ K)
    (hV : ∀ v ∈ V, v.1 ∈ Finset.Icc R (2 * R) ∧ v.2 ∈ Finset.Icc Q (2 * Q) ∧ f ∣ v.1 * v.2)
    (hweight : ∀ v ∈ V, let m := v.1 * v.2
      (m.divisors.card : ℝ) * m ≤ K * m.totient) :
    (∑ v ∈ V, 1 / ((v.1 * v.2).totient : ℝ)) ≤ 4 * K / f := by
  let N := R * Q
  let T := (Finset.range (4 * N + 1)).filter (fun m => m ≠ 0 ∧ f ∣ m)
  let m := fun v : ℕ × ℕ => v.1 * v.2
  have hN : 0 < N := Nat.mul_pos hR hQ
  have hmap (v : ℕ × ℕ) (hv : v ∈ V) : m v ∈ T := by
    obtain ⟨hr, hq, hd⟩ := hV v hv
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_Icc.mp hr
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_Icc.mp hq
    have hupper : m v ≤ 4 * N := (Nat.mul_le_mul hr₂ hq₂).trans_eq (by dsimp [N]; ring)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hupper),
      (hN.trans_le (Nat.mul_le_mul hr₁ hq₁)).ne', hd⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hbound (k : ℕ) (hk : k ∈ T) :
      (∑ _v ∈ V.filter (fun v => m v = k), 1 / (k.totient : ℝ)) ≤ K / N := by
    let F := V.filter (fun v => m v = k)
    by_cases hs : F.Nonempty
    · obtain ⟨v, hv⟩ := hs
      obtain ⟨hvV, hvk⟩ := Finset.mem_filter.mp hv
      have hcard : F.card ≤ k.divisors.card := by
        apply Finset.card_le_card_of_injOn Prod.fst
        · intro x hx
          obtain ⟨_, he⟩ := Finset.mem_filter.mp hx
          exact Nat.mem_divisors.mpr ⟨he ▸ dvd_mul_right x.1 x.2, (Finset.mem_filter.mp hk).2.1⟩
        · intro x hx y hy hxy
          obtain ⟨hxV, hxk⟩ := Finset.mem_filter.mp hx
          obtain ⟨_, hyk⟩ := Finset.mem_filter.mp hy
          have hxpos := hR.trans_le (Finset.mem_Icc.mp (hV x hxV).1).1
          apply Prod.ext hxy
          apply Nat.eq_of_mul_eq_mul_left hxpos
          have he := hxk.trans hyk.symm
          change x.1 * x.2 = y.1 * y.2 at he
          simpa only [hxy] using he
      have hNk : N ≤ k := hvk ▸ Nat.mul_le_mul (Finset.mem_Icc.mp (hV v hvV).1).1
        (Finset.mem_Icc.mp (hV v hvV).2.1).1
      have hw : (k.divisors.card : ℝ) * k ≤ K * k.totient := hvk ▸ hweight v hvV
      have hφ : 0 < (k.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (hN.trans_le hNk)
      change (∑ _v ∈ F, 1 / (k.totient : ℝ)) ≤ _
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      exact (div_le_div_iff₀ hφ hNr).mpr ((mul_le_mul (by exact_mod_cast hcard)
        (by exact_mod_cast hNk) hNr.le (Nat.cast_nonneg _)).trans hw)
    · change (∑ _v ∈ F, 1 / (k.totient : ℝ)) ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
      exact div_nonneg hK hNr.le
  calc
    _ = ∑ k ∈ T, ∑ _v ∈ V.filter (fun v => m v = k), 1 / (k.totient : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to' hmap (fun k => 1 / (k.totient : ℝ))).symm
    _ ≤ ∑ _k ∈ T, K / N := Finset.sum_le_sum hbound
    _ ≤ (((4 * N : ℕ) : ℝ) / f) * (K / N) := by
      rw [Finset.sum_const, nsmul_eq_mul, show T.card = 4 * N / f from Nat.card_multiples' _ _]
      exact mul_le_mul_of_nonneg_right Nat.cast_div_le (div_nonneg hK hNr.le)
    _ = _ := by push_cast; field_simp

open MeasureTheory in
/-- Bessel's inequality on the unit interval and the fourth moment of a
    family paired by a permutation. The set of frequencies is arbitrary. -/
theorem paired_fourier_square_bound {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (S : ι → ℝ → ℂ) (hS : ∀ a, Continuous (S a)) (W : Set ℝ) (hW : MeasurableSet W)
    (J : Finset ℤ) :
    (∑ a, ∑ k ∈ J, ‖fourierCoeffOn zero_lt_one
      (W.indicator (fun t => S a t * S (σ a) t)) k‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..1, W.indicator (fun x => ∑ a, ‖S a x‖ ^ 4) t := by
  classical
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F (a : ι) := W.indicator (fun t => S a t * S (σ a) t)
  have hL (a : ι) : MemLp (F a) 2 μ := by
    have hc := (hS a).mul (hS (σ a))
    apply MemLp.indicator hW.nullMeasurableSet
    exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
      ((hc.norm.pow 2).intervalIntegrable (μ := volume) 0 1).1
  have hint (a : ι) : Integrable (fun t => ‖F a t‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hL a).aestronglyMeasurable).1 (hL a)
  have hb (a : ι) : (∑ k ∈ J, ‖fourierCoeffOn zero_lt_one (F a) k‖ ^ 2) ≤
      ∫ t, ‖F a t‖ ^ 2 ∂μ := by
    have hs := hasSum_sq_fourierCoeffOn zero_lt_one (hL a)
    simpa [μ, intervalIntegral.integral_of_le zero_le_one] using
      sum_le_hasSum J (fun k _ => sq_nonneg ‖fourierCoeffOn zero_lt_one (F a) k‖) hs
  have hfour : Continuous (fun t => ∑ a, ‖S a t‖ ^ 4) :=
    continuous_finsetSum _ (fun a _ => (hS a).norm.pow 4)
  have hright : Integrable (W.indicator (fun t => ∑ a, ‖S a t‖ ^ 4)) μ :=
    (hfour.intervalIntegrable (μ := volume) 0 1).1.indicator hW
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc
    _ ≤ ∑ a, ∫ t, ‖F a t‖ ^ 2 ∂μ := Finset.sum_le_sum fun a _ => hb a
    _ = ∫ t, ∑ a, ‖F a t‖ ^ 2 ∂μ := (integral_finsetSum _ (fun a _ => hint a)).symm
    _ ≤ ∫ t, W.indicator (fun x => ∑ a, ‖S a x‖ ^ 4) t ∂μ := by
      apply integral_mono (integrable_finsetSum _ (fun a _ => hint a)) hright
      intro t
      by_cases ht : t ∈ W
      · simp only [F, Set.indicator_of_mem ht, norm_mul]
        calc
          _ ≤ ∑ a, (‖S a t‖ ^ 4 + ‖S (σ a) t‖ ^ 4) / 2 := by
            apply Finset.sum_le_sum
            intro a _
            nlinarith only [sq_nonneg (‖S a t‖ ^ 2 - ‖S (σ a) t‖ ^ 2)]
          _ = _ := by
            rw [← Finset.sum_div, Finset.sum_add_distrib,
              Equiv.sum_comp σ (fun a => ‖S a t‖ ^ 4)]
            ring
      · simp [F, ht]

private theorem pair_sum_cauchy {ι : Type*} [Fintype ι] (J : Finset ℤ)
    (z : ι → ℤ → ℝ) :
    (∑ a, ∑ k ∈ J, z a k) ^ 2 ≤ ((Fintype.card ι : ℝ) * J.card) * ∑ a, ∑ k ∈ J, z a k ^ 2 := by
  classical
  have h := Finset.sum_mul_sq_le_sq_mul_sq ((Finset.univ : Finset ι) ×ˢ J)
    (fun _ => (1 : ℝ)) (fun v => z v.1 v.2)
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_one, Finset.card_product,
    Finset.card_univ, Nat.cast_mul, Finset.sum_product] using h

/-- The squared sum of coefficient norms carries exactly one factor for the
    number of residue classes and one for the number of frequencies. -/
theorem paired_fourier_abs_bound {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (S : ι → ℝ → ℂ) (hS : ∀ a, Continuous (S a)) (W : Set ℝ) (hW : MeasurableSet W)
    (J : Finset ℤ) :
    (∑ a, ∑ k ∈ J, ‖fourierCoeffOn zero_lt_one
      (W.indicator (fun t => S a t * S (σ a) t)) k‖) ^ 2 ≤
      ((Fintype.card ι : ℝ) * J.card) *
        ∫ t in (0 : ℝ)..1, W.indicator (fun x => ∑ a, ‖S a x‖ ^ 4) t := by
  let z (a : ι) (k : ℤ) := ‖fourierCoeffOn zero_lt_one
    (W.indicator (fun t => S a t * S (σ a) t)) k‖
  exact (pair_sum_cauchy J z).trans (mul_le_mul_of_nonneg_left
    (paired_fourier_square_bound σ S hS W hW J) (by positivity))

/-- The support condition of Lemma 4.6 fails already on eight equal factors. -/
theorem eight_equal_factors_obstruct {θ s : ℝ} (hθ : θ < 1 / 4) (hs : 8 ≤ s)
    (F : ℝ → ℝ) (hF : ∀ u, θ / 2 < u → F u = 0) :
    ¬ (∀ r : ℕ, 7 < r → ∀ u : Fin r → ℝ, (∀ i, 1 / s ≤ u i) →
        (∑ i, u i) ≤ 1 → 1 ≤ ∑ i, F (u i)) := by
  intro h
  have hu : 1 / s ≤ (1 / 8 : ℝ) := one_div_le_one_div_of_le (by norm_num) hs
  have hsum := h 8 (by decide) (fun _ => 1 / 8) (fun _ => hu) (by norm_num)
  simp only [hF (1 / 8) (by linarith), Finset.sum_const_zero] at hsum
  linarith

/-- Twice the threshold on the scale of the sifted values, from the final
    inequality in Akeno, Section 4.2. The modulus is measured on the X scale. -/
noncomputable def richertLevel (k : ℕ) : ℝ :=
  2 / ((k + 1 : ℝ) - Real.log (4 / (1 + (1 / 3 : ℝ) ^ k)) / Real.log 3)

theorem richertLevel_thirteen_lt : richertLevel 13 < 1 / 6 := by
  let t : ℝ := 4 / (1 + (1 / 3 : ℝ) ^ 13)
  have h := Real.log_lt_log (show 0 < t by norm_num [t]) (show t < (3 : ℝ) ^ 2 by norm_num [t])
  rw [Real.log_pow] at h
  have hr : Real.log t / Real.log 3 < 2 :=
    (div_lt_iff₀ (Real.log_pos (by norm_num))).mpr (by exact_mod_cast h)
  have heq : richertLevel 13 = 2 / (14 - Real.log t / Real.log 3) := by
    unfold richertLevel t
    norm_num
  rw [heq, div_lt_iff₀ (by linarith : 0 < 14 - Real.log t / Real.log 3)]
  linarith only [hr]

set_option maxRecDepth 2048 in
theorem richertLevel_seven_bounds : 176 / 593 < richertLevel 7 ∧ richertLevel 7 < 65 / 219 := by
  let t : ℝ := 4 / (1 + (1 / 3 : ℝ) ^ 7)
  have ht : 0 < t := by norm_num [t]
  have htq : t = 2187 / 547 := by norm_num [t]
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlo := Real.log_lt_log (by positivity : 0 < (3 : ℝ) ^ 111)
    (show (3 : ℝ) ^ 111 < t ^ 88 by
      rw [htq, div_pow, lt_div_iff₀ (by positivity)]
      exact_mod_cast (show 3 ^ 111 * 547 ^ 88 < (2187 : ℕ) ^ 88 by decide))
  have hhi := Real.log_lt_log (pow_pos ht 65)
    (show t ^ 65 < (3 : ℝ) ^ 82 by
      rw [htq, div_pow, div_lt_iff₀ (by positivity)]
      exact_mod_cast (show 2187 ^ 65 < 3 ^ 82 * (547 : ℕ) ^ 65 by decide))
  rw [Real.log_pow, Real.log_pow] at hlo hhi
  norm_num1 at hlo hhi
  have hlo' : 111 / 88 < Real.log t / Real.log 3 := (lt_div_iff₀ hlog).mpr (by linarith only [hlo])
  have hhi' : Real.log t / Real.log 3 < 82 / 65 := (div_lt_iff₀ hlog).mpr (by linarith only [hhi])
  have hden : 0 < 8 - Real.log t / Real.log 3 := by linarith
  have heq : richertLevel 7 = 2 / (8 - Real.log t / Real.log 3) := by
    unfold richertLevel t
    norm_num
  rw [heq]
  exact ⟨(lt_div_iff₀ hden).mpr (by linarith), (div_lt_iff₀ hden).mpr (by linarith)⟩

/-- For eight or more factors the linear Richert charges cover one. Each
    entry of u represents one factor, with its multiplicity. -/
theorem richert_seven_cover {cutoff : ℝ} (hcut : 1 < 8 * cutoff) {r : ℕ} (hr : 8 ≤ r)
    (u : Fin r → ℝ) (hsum : (∑ i, u i) ≤ 1) :
    1 ≤ ∑ i, max 0 (cutoff - u i) / (8 * cutoff - 1) := by
  rw [← Finset.sum_div, le_div_iff₀ (sub_pos.mpr hcut), one_mul]
  have hcount : 8 * cutoff ≤ (r : ℝ) * cutoff :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by linarith)
  calc
    _ ≤ (r : ℝ) * cutoff - ∑ i, u i := by linarith
    _ = ∑ i, (cutoff - u i) := by simp [Finset.sum_sub_distrib]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => le_max_right _ _)

private theorem richert_integral_seven_eq {γ h : ℝ} (hg : 0 < γ)
    (hl : 1 / 4 ≤ h) (hr : h < 1) (hd : 0 < 8 * (γ * h) - 1) :
    (∫ u in γ / 4..γ * h,
        (γ * h - u) / (8 * (γ * h) - 1) * (γ / 2) / (γ - u) / u) =
      (γ / 2) / (8 * (γ * h) - 1) *
        (h * Real.log (4 * h) + (h - 1) * Real.log (3 / (4 * (1 - h)))) := by
  let c := (γ / 2) / (8 * (γ * h) - 1)
  let P := fun u : ℝ => c * (h * Real.log u - (h - 1) * Real.log (γ - u))
  have hab : γ / 4 ≤ γ * h := by linarith only [mul_le_mul_of_nonneg_left hl hg.le]
  have hb : γ * h < γ := by simpa using mul_lt_mul_of_pos_left hr hg
  have bounds (u : ℝ) (hu : u ∈ Set.uIcc (γ / 4) (γ * h)) : 0 < u ∧ 0 < γ - u := by
    rw [Set.uIcc_of_le hab] at hu
    exact ⟨(by positivity : 0 < γ / 4).trans_le hu.1, sub_pos.mpr (hu.2.trans_lt hb)⟩
  have hder (u : ℝ) (hu : u ∈ Set.uIcc (γ / 4) (γ * h)) :
      HasDerivAt P ((γ * h - u) / (8 * (γ * h) - 1) * (γ / 2) / (γ - u) / u) u := by
    obtain ⟨hu', hv'⟩ := bounds u hu
    have hlog := ((hasDerivAt_const u γ).sub (hasDerivAt_id u)).log hv'.ne'
    convert (((Real.hasDerivAt_log hu'.ne').const_mul h).sub
      (hlog.const_mul (h - 1))).const_mul c using 1
    · rfl
    · change _ = c * (h * u⁻¹ - (h - 1) * ((0 - 1) / (γ - u)))
      field_simp [c, hu'.ne', hv'.ne', hd.ne']
      ring
  have hint : IntervalIntegrable
      (fun u : ℝ => (γ * h - u) / (8 * (γ * h) - 1) * (γ / 2) / (γ - u) / u)
      MeasureTheory.volume (γ / 4) (γ * h) := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    obtain ⟨hu', hv'⟩ := bounds u hu
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have ha : 0 < γ / 4 := by positivity
  have hh : 0 < h := lt_of_lt_of_le (by norm_num) hl
  have h4 : 0 < γ - γ / 4 := by linarith
  have h1 : Real.log (γ * h) - Real.log (γ / 4) = Real.log (4 * h) := by
    rw [← Real.log_div (mul_pos hg hh).ne' ha.ne']
    congr 1
    field_simp [hg.ne']
  have h2 : Real.log (γ - γ / 4) - Real.log (γ - γ * h) = Real.log (3 / (4 * (1 - h))) := by
    rw [← Real.log_div h4.ne' (sub_pos.mpr hb).ne']
    congr 1
    field_simp [(sub_pos.mpr hb).ne', (sub_pos.mpr hr).ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  calc
    P (γ * h) - P (γ / 4) =
        c * (h * (Real.log (γ * h) - Real.log (γ / 4)) +
        (h - 1) * (Real.log (γ - γ / 4) - Real.log (γ - γ * h))) := by dsimp only [P]; ring
    _ = _ := by rw [h1, h2]

/-- The Richert positivity test in the normalization of the quadratic sequence,
    at modulus exponent 297/1000 on the X scale. -/
theorem richert_seven_integral_pos :
    let θ : ℝ := 297 / 1000
    let γ := θ / 2
    let h : ℝ := 2187 / 2188
    let lam := γ * h
    0 < Real.log 3 / 2 - ∫ u in γ / 4..lam,
      (lam - u) / (8 * lam - 1) * (γ / 2) / (γ - u) / u := by
  intro θ γ h lam
  have hg : 0 < γ := by norm_num [γ, θ]
  have hh : 0 < h := by norm_num [h]
  have hd : 0 < 8 * (γ * h) - 1 := by norm_num [γ, θ, h]
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hratio : Real.log (3 / (4 * (1 - h))) = 8 * Real.log 3 - Real.log (4 * h) := by
    have heq : 3 / (4 * (1 - h)) = (3 : ℝ) ^ 8 / (4 * h) := by norm_num [h]
    rw [heq, Real.log_div (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hlo := Real.log_lt_log (by positivity : 0 < (4 * h) ^ 19)
    (show (4 * h) ^ 19 < (3 : ℝ) ^ 24 by
      calc
        _ ≤ (4 : ℝ) ^ 19 := by gcongr; norm_num [h]
        _ < _ := by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlo
  norm_num1 at hlo
  have hnum : γ * Real.log (4 * h) < (8 * γ - 1) * Real.log 3 := by
    dsimp only [γ, θ]
    linarith only [hlo, hlog]
  dsimp only [lam]
  rw [richert_integral_seven_eq hg (by norm_num [h]) (by norm_num [h]) hd, hratio]
  calc
    0 < ((8 * γ - 1) * Real.log 3 - γ * Real.log (4 * h)) /
      (2 * (8 * (γ * h) - 1)) := div_pos (sub_pos.mpr hnum) (by positivity)
    _ = _ := by field_simp [hd.ne']; ring

/-- Twice the cost of the Richert penalty up to the ninth root of X. For
    1/8 < θ < 1/6 the upper linear sieve function here is 2 divided by
    24(θ-u) throughout the interval of integration. -/
noncomputable def truncatedPenaltyIntegral (θ : ℝ) : ℝ :=
  ∫ u in (1 / 24 : ℝ)..(1 / 9 : ℝ), (1 - 3 * u) / (12 * u * (θ - u))

theorem truncatedPenaltyIntegral_eq {θ : ℝ} (hθ : 1 / 9 < θ) :
    truncatedPenaltyIntegral θ =
      (Real.log (8 / 3) + (1 - 3 * θ) * Real.log ((θ - 1 / 24) / (θ - 1 / 9))) / (12 * θ) := by
  let a : ℝ := 1 / 24
  let b : ℝ := 1 / 9
  have ha : 0 < a := by norm_num [a]
  have hab : a ≤ b := by norm_num [a, b]
  have hb : 0 < b := ha.trans_le hab
  have hθb : b < θ := hθ
  have hpos : 0 < θ := hb.trans hθ
  have h0 (u : ℝ) (hu : u ∈ Set.uIcc a b) : 0 < u ∧ 0 < θ - u := by
    rw [Set.uIcc_of_le hab] at hu
    exact ⟨ha.trans_le hu.1, sub_pos.mpr (hu.2.trans_lt hθb)⟩
  have hi : ContinuousOn (fun u : ℝ => u⁻¹) (Set.uIcc a b) :=
    continuousOn_id.inv₀ (fun u hu => (h0 u hu).1.ne')
  have hj : ContinuousOn (fun u : ℝ => (θ-u)⁻¹) (Set.uIcc a b) :=
    (continuousOn_const.sub continuousOn_id).inv₀ (fun u hu => (h0 u hu).2.ne')
  have hj' : ContinuousOn (fun u : ℝ => (1 - 3 * θ) * (θ-u)⁻¹) (Set.uIcc a b) :=
    continuousOn_const.mul hj
  calc
    _ = ∫ u in a..b, (1 / (12 * θ)) * (u⁻¹ + (1 - 3 * θ) * (θ-u)⁻¹) := by
      apply intervalIntegral.integral_congr
      intro u hu
      obtain ⟨hu₀, huθ⟩ := h0 u hu
      field_simp [hpos.ne', hu₀.ne', huθ.ne']
      ring
    _ = (Real.log (b / a) + (1 - 3 * θ) * Real.log ((θ - a) / (θ - b))) / (12 * θ) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi.intervalIntegrable
        hj'.intervalIntegrable, intervalIntegral.integral_const_mul,
        integral_inv_of_pos ha hb, intervalIntegral.integral_comp_sub_left (fun u : ℝ => u⁻¹) θ,
        integral_inv_of_pos (sub_pos.mpr hθb) (sub_pos.mpr (hab.trans_lt hθb))]
      ring
    _ = _ := by norm_num [a, b]

theorem truncatedPenaltyIntegral_sixth : truncatedPenaltyIntegral (1 / 6) = Real.log 2 := by
  rw [truncatedPenaltyIntegral_eq (by norm_num)]
  have hscaled : ((1 / 6 - 1 / 24) / (1 / 6 - 1 / 9) : ℝ) = 9 / 4 := by norm_num
  rw [hscaled, Real.log_div (by norm_num : (8 : ℝ) ≠ 0) (by norm_num),
    Real.log_div (by norm_num : (9 : ℝ) ≠ 0) (by norm_num)]
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, show (9 : ℝ) = 3 ^ 2 by norm_num,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Real.log_pow, Real.log_pow]
  norm_num
  ring

theorem truncatedPenaltyIntegral_continuousAt_sixth :
    ContinuousAt truncatedPenaltyIntegral (1 / 6) := by
  have hc : ContinuousAt (fun θ : ℝ => (Real.log (8 / 3) + (1 - 3 * θ) *
      Real.log ((θ - 1 / 24) / (θ - 1 / 9))) / (12 * θ)) (1 / 6) := by
    fun_prop (disch := norm_num)
  apply hc.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (1 / 9 : ℝ) < 1 / 6 by norm_num)] with θ hθ
  exact truncatedPenaltyIntegral_eq hθ

/-- The factor of two measures the available charge for eight prime factors. -/
theorem tendsto_truncated_penalty_margin :
    Filter.Tendsto (fun θ : ℝ => 4 * Real.log (24 * θ - 1) / (24 * θ) - truncatedPenaltyIntegral θ)
      (nhdsWithin (1 / 6) (Set.Iio (1 / 6))) (nhds (Real.log (3 / 2))) := by
  have hcont : ContinuousAt (fun θ : ℝ => 4 * Real.log (24 * θ - 1) / (24 * θ)) (1 / 6) := by
    fun_prop (disch := norm_num)
  have hlim := (hcont.sub truncatedPenaltyIntegral_continuousAt_sixth).continuousWithinAt
    (s := Set.Iio (1 / 6))
  have hvalue : 4 * Real.log (24 * (1 / 6) - 1) / (24 * (1 / 6)) -
      truncatedPenaltyIntegral (1 / 6) = Real.log (3 / 2) := by
    rw [truncatedPenaltyIntegral_sixth, Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num)]
    norm_num
  rw [← hvalue]
  exact hlim.tendsto

def roughPairs (X n : ℕ) : Finset ℕ :=
  ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime)).filter
    (fun p => (2 * p * (n - p) + 1).primeFactorsList.all (fun r => decide (X ≤ r ^ 24)) = true)

/-- At level 297/1000 the lower Richert cutoff has exponent 297/4000. -/
def richertRoughPairs (X n : ℕ) : Finset ℕ :=
  ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime)).filter
    (fun p => (2 * p * (n - p) + 1).primeFactorsList.all (fun r => decide (X ^ 297 ≤ r ^ 4000)) = true)

private theorem compare_rough_cutoffs {x p a b k : ℕ} (hp : 1 ≤ p) (hk : k ≠ 0)
    (he : b ≤ a * k) (h : x ^ k ≤ p ^ b) : x ≤ p ^ a := by
  apply (Nat.pow_le_pow_iff_left hk).mp
  rw [← pow_mul]
  exact h.trans (pow_le_pow_right' hp he)

theorem richertRoughPairs_subset (X n : ℕ) : richertRoughPairs X n ⊆ roughPairs X n := by
  intro p hp
  obtain ⟨hpP, hpR⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hpP, ?_⟩
  rw [List.all_eq_true]
  intro r hr
  have hprime := Nat.prime_of_mem_primeFactorsList hr
  have h₁ : X ^ 297 ≤ r ^ 4000 := of_decide_eq_true (List.all_eq_true.mp hpR r hr)
  exact decide_eq_true (compare_rough_cutoffs (a := 24) (b := 4000) (k := 297)
    hprime.one_le (by decide) (by decide) h₁)

theorem richert_square_exceptions :
    ∀ A : ℕ, ∃ N : ℕ, ∀ X ≥ N,
      let repeated := fun n => (richertRoughPairs X n).filter
        (fun p => ¬ (2 * p * (n - p) + 1).primeFactorsList.Nodup)
      (((Finset.Ioc (X / 2) X).filter (fun n => 6 ∣ n ∧
        X / (Real.log X) ^ 6 / 8 < ((repeated n).card : ℝ))).card : ℝ) *
        (Real.log X) ^ A ≤ X / 3 := by
  intro A
  obtain ⟨N, hN⟩ := Conjectures.Cuts.Taskfa6ac3f46e1c59c671c0c60c A
  refine ⟨max 1 N, fun X hX => ?_⟩
  intro repeated
  let old := fun n => (roughPairs X n).filter (fun p => ¬ (2 * p * (n - p) + 1).primeFactorsList.Nodup)
  let bad := fun (f : ℕ → Finset ℕ) => (Finset.Ioc (X / 2) X).filter (fun n => 6 ∣ n ∧
    X / (Real.log X) ^ 6 / 8 < ((f n).card : ℝ))
  have hsub : bad repeated ⊆ bad old := by
    intro n hn
    obtain ⟨hnI, hn6, hc⟩ := Finset.mem_filter.mp hn
    have hs : repeated n ⊆ old n := Finset.filter_subset_filter _ (richertRoughPairs_subset X n)
    exact Finset.mem_filter.mpr ⟨hnI, hn6, hc.trans_le (by exact_mod_cast Finset.card_le_card hs)⟩
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (le_max_left 1 N).trans hX)
  exact (mul_le_mul_of_nonneg_right
    (show ((bad repeated).card : ℝ) ≤ (bad old).card by exact_mod_cast Finset.card_le_card hsub)
    (pow_nonneg hlog A)).trans (hN X ((le_max_right 1 N).trans hX))

noncomputable def weightedRoughMass (X n : ℕ) : ℝ :=
  ∑ p ∈ roughPairs X n, Real.log p * Real.log ((n - p : ℕ) : ℝ)

def RoughMassEstimate : Prop :=
  ∀ A : ℕ, ∃ N : ℕ, ∀ X ≥ N,
    (((Finset.Ioc (X / 2) X).filter (fun n => 6 ∣ n ∧
      ((roughPairs X n).card : ℝ) < X / (Real.log X) ^ 6)).card : ℝ) *
      (Real.log X) ^ A ≤ X / 3

/-- With the paper's scale X squared, take s and k both equal to 48 to
    count rough pairs with zero penalty. The covering condition is vacuous. -/
theorem mass_zero_weight_cover (r : ℕ) (hr : 48 < r) (u : Fin r → ℝ)
    (hmin : ∀ i, 1 / 48 ≤ u i) (hsum : (∑ i, u i) ≤ 1) : False := by
  have hcount : (r : ℝ) * (1 / 48) ≤ ∑ i, u i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmin i)
  have hlarge : (48 : ℝ) < r := by exact_mod_cast hr
  linarith only [hcount, hsum, hlarge]

theorem weightedRoughMass_le {n X : ℕ} (hn : n ≤ X) :
    weightedRoughMass X n ≤ (roughPairs X n).card * (Real.log X) ^ 2 := by
  calc
    _ ≤ ∑ _p ∈ roughPairs X n, (Real.log X) ^ 2 := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpI, hpp, hqp⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      have hpx : p ≤ X := (Nat.le_of_lt_succ (Finset.mem_range.mp hpI)).trans hn
      have hqx : n - p ≤ X := (Nat.sub_le n p).trans hn
      rw [sq]
      exact mul_le_mul
        (Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast hpx))
        (Real.log_le_log (by exact_mod_cast hqp.pos) (by exact_mod_cast hqx))
        (Real.log_nonneg (by exact_mod_cast hqp.one_le))
        (Real.log_nonneg (by exact_mod_cast hpp.one_le.trans hpx))
    _ = _ := by simp

/-- Converts an almost-all weighted lower bound of order X divided by log squared
    to the required counting bound. One extra log power absorbs the exceptional
    set constant, which may depend on the requested exponent. -/
theorem roughMassEstimate_of_weighted_lower
    (h : ∀ B : ℕ, ∃ c C : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X ≥ N, ∃ exc : Finset ℕ,
      (exc.card : ℝ) * (Real.log X) ^ B ≤ C * X ∧
      ∀ n ∈ Finset.Ioc (X / 2) X, 6 ∣ n → n ∉ exc →
        c * X ≤ (Real.log X) ^ 2 * weightedRoughMass X n) : RoughMassEstimate := by
  intro A
  obtain ⟨c, C, hc, N, hN⟩ := h (A + 1)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      (max 1 (max (1 / c) (3 * C))))
  refine ⟨max N M, fun X hX => ?_⟩
  let L := Real.log (X : ℝ)
  have hlarge : max 1 (max (1 / c) (3 * C)) ≤ L := hM X ((le_max_right N M).trans hX)
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hlarge
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hLC : 3 * C ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hlarge)
  have hLc : 1 / c ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hlarge)
  have hone : 1 ≤ c * L ^ 2 := calc
    1 ≤ L * c := (div_le_iff₀ hc).mp hLc
    _ = c * L := mul_comm _ _
    _ ≤ c * L ^ 2 := mul_le_mul_of_nonneg_left
      (by nlinarith only [mul_le_mul_of_nonneg_left hL₁ hL.le]) hc.le
  obtain ⟨exc, hexc, hlower⟩ := hN X ((le_max_left N M).trans hX)
  let badMass := (Finset.Ioc (X / 2) X).filter (fun n => 6 ∣ n ∧
    ((roughPairs X n).card : ℝ) < X / L ^ 6)
  have hsub : badMass ⊆ exc := by
    intro n hn
    obtain ⟨hnI, h₆, hsmall⟩ := Finset.mem_filter.mp hn
    by_contra hne
    have hw := (hlower n hnI h₆ hne).trans
      (mul_le_mul_of_nonneg_left (weightedRoughMass_le (Finset.mem_Ioc.mp hnI).2) (sq_nonneg L))
    apply (not_lt_of_ge ((div_le_iff₀ (pow_pos hL 6)).mpr ?_)) hsmall
    calc
      (X : ℝ) ≤ (c * L ^ 2) * X := le_mul_of_one_le_left (Nat.cast_nonneg X) hone
      _ = (c * X) * L ^ 2 := by ring
      _ ≤ (L ^ 2 * ((roughPairs X n).card * L ^ 2)) * L ^ 2 :=
        mul_le_mul_of_nonneg_right hw (sq_nonneg L)
      _ = _ := by ring
  change (badMass.card : ℝ) * L ^ A ≤ (X : ℝ) / 3
  calc
    _ ≤ (exc.card : ℝ) * L ^ A :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (pow_nonneg hL.le A)
    _ ≤ (C * X) / L := (le_div_iff₀ hL).mpr (by simpa [L, pow_succ, mul_assoc] using hexc)
    _ ≤ (X : ℝ) / 3 := (div_le_iff₀ hL).mpr (by
      linarith only [mul_le_mul_of_nonneg_right hLC (Nat.cast_nonneg X)])

noncomputable def primeCharge (X r : ℕ) : ℝ := max 0 (Real.log X - 3 * Real.log r)

noncomputable def penalty (X m : ℕ) : ℝ :=
  (m.primeFactorsList.dedup.map (primeCharge X)).sum

theorem primeCharge_eq_zero {X r : ℕ} (hX : 0 < X) (hr : X ≤ r ^ 3) :
    primeCharge X r = 0 := by
  have hl := Real.log_le_log (by exact_mod_cast hX : 0 < (X : ℝ))
    (by exact_mod_cast hr : (X : ℝ) ≤ (r : ℝ) ^ 3)
  rw [Real.log_pow] at hl
  unfold primeCharge
  exact max_eq_left (by norm_num1 at hl; linarith)

noncomputable def smallCharge (X m : ℕ) : ℝ :=
  ∑ r ∈ m.primeFactors, if r ^ 9 ≤ X then primeCharge X r else 0

noncomputable def bandCharge (X m : ℕ) : ℝ :=
  ∑ r ∈ m.primeFactors, if X < r ^ 9 then primeCharge X r else 0

private theorem eight_factors_charge {m X : ℕ} (hm : Squarefree m) (hX : 1 ≤ X)
    (hsize : m ≤ X ^ 2) (hΩ : 8 ≤ m.primeFactorsList.length) :
    2 * Real.log X ≤ smallCharge X m + bandCharge X m := by
  let L := Real.log (X : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hX)
  have hc : 8 ≤ m.primeFactors.card := by
    rwa [← Nat.toFinset_factors, List.toFinset_card_of_nodup hm.nodup_primeFactorsList]
  have hlog : (∑ r ∈ m.primeFactors, Real.log r) = Real.log (m : ℝ) := by
    rw [← Real.log_prod, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hm]
    exact fun r hr => by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).ne_zero
  have hupper : Real.log m ≤ 2 * L := by
    simpa [L, Real.log_pow] using Real.log_le_log
      (by exact_mod_cast Nat.pos_of_ne_zero hm.ne_zero)
      (show (m : ℝ) ≤ (X : ℝ) ^ 2 by exact_mod_cast hsize)
  have hcount : (8 : ℝ) * L ≤ m.primeFactors.card * L :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hL
  calc
    _ ≤ m.primeFactors.card * L - 3 * Real.log m := by linarith only [hcount, hupper]
    _ = ∑ r ∈ m.primeFactors, (L - 3 * Real.log r) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hlog, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ m.primeFactors, primeCharge X r := Finset.sum_le_sum (fun _ _ => le_max_right _ _)
    _ = _ := by
      unfold smallCharge bandCharge
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rcases le_or_gt (r ^ 9) X with h | h
      · simp [h, not_lt.mpr h]
      · simp [h, not_le.mpr h]

/-- Positive small-prime weight after the large-prime penalty yields a witness.
    The latter penalty is supported between the ninth and third roots of X.
    The weight may include log weights and a smooth cutoff. -/
theorem seven_of_band_margin {X n : ℕ} (hX : 1 ≤ X) (hn : n ≤ X) (w : ℕ → ℝ)
    (hwn : ∀ p, 0 ≤ w p)
    (hmargin :
      let Q := fun p : ℕ => 2 * p * (n - p) + 1
      let S := (roughPairs X n).filter (fun p => Squarefree (Q p))
      (∑ p ∈ S, w p * bandCharge X (Q p)) <
        ∑ p ∈ S, w p * (2 * Real.log X - smallCharge X (Q p))) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ (2 * p * q + 1).primeFactorsList.length ≤ 7 := by
  let Q := fun p : ℕ => 2 * p * (n - p) + 1
  let S := (roughPairs X n).filter (fun p => Squarefree (Q p))
  by_contra hbad
  apply (not_lt_of_ge (Finset.sum_le_sum (s := S) (f := fun p => w p *
    (2 * Real.log X - smallCharge X (Q p))) (g := fun p => w p * bandCharge X (Q p)) ?_)) hmargin
  intro p hp
  obtain ⟨hpR, hsf⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpI, hpp, hqp⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpR).1
  have hpn := Nat.le_of_lt_succ (Finset.mem_range.mp hpI)
  have hsum := Nat.add_sub_of_le hpn
  have hΩ : 8 ≤ (Q p).primeFactorsList.length := by
    by_contra! h
    exact hbad ⟨p, n - p, hpp, hqp, hsum, (Nat.le_of_lt_succ h)⟩
  have hsize : Q p ≤ X ^ 2 := calc
    _ ≤ (p + (n - p)) ^ 2 := by
      dsimp [Q]
      nlinarith only [hpp.two_le, Nat.mul_self_le_mul_self hpp.two_le]
    _ ≤ X ^ 2 := by rw [hsum]; exact Nat.pow_le_pow_left hn _
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (eight_factors_charge hsf hX hsize hΩ))
    (hwn p)

/-! ## The quadratic sequence and finite Rosser weights -/

section

def shiftedProductValue (n p : ℕ) := 2 * p * (n - p) + 1

/-- A prime can divide the shifted product only on a root of the quadratic.
    The denominator counts admissible residues for the two prime summands. -/
noncomputable def quadraticPrimeDensity (n ℓ : ℕ) : ℝ :=
  if hp : ℓ.Prime then
    let : NeZero ℓ := ⟨hp.ne_zero⟩
    (roots ℓ n).card / ((if ℓ ∣ n then ℓ - 1 else ℓ - 2 : ℕ) : ℝ)
  else 0

noncomputable def quadraticDensity (n : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (quadraticPrimeDensity n)

theorem quadraticDensity_mult (n : ℕ) : (quadraticDensity n).IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

theorem quadraticDensity_at_prime (n : ℕ) {p : ℕ} (hp : p.Prime) :
    quadraticDensity n p = quadraticPrimeDensity n p := by
  simp [quadraticDensity, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors]

noncomputable def quadraticRootCount (n d : ℕ) : ℕ :=
  if hd : d = 0 then 0 else
    let : NeZero d := ⟨hd⟩
    (roots d n).card

theorem quadraticRootCount_of_ne_zero (n d : ℕ) [NeZero d] :
    quadraticRootCount n d = (roots d n).card := by
  simp only [quadraticRootCount, dite_eq_right (NeZero.ne d)]

theorem quadraticRootCount_squarefree (n d : ℕ) (hd : Squarefree d) :
    (∏ p ∈ d.primeFactors, quadraticRootCount n p) = quadraticRootCount n d := by
  induction d using induction_on_primes with
  | zero => exact (hd.ne_zero rfl).elim
  | one =>
    have hu : roots 1 n = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun x => (mem_roots _ _).mpr (Subsingleton.elim _ _)
    simp [quadraticRootCount_of_ne_zero, hu]
  | prime_mul p k hp ih =>
    obtain ⟨hpk, _, hk⟩ := Nat.squarefree_mul_iff.mp hd
    let : NeZero p := ⟨hp.ne_zero⟩
    let : NeZero k := ⟨hk.ne_zero⟩
    rw [Nat.primeFactors_mul hp.ne_zero hk.ne_zero, Finset.prod_union hpk.disjoint_primeFactors,
      hp.primeFactors, Finset.prod_singleton, ih hk]
    simp only [quadraticRootCount_of_ne_zero, card_roots_coprime_mul hpk]

/-- On squarefree moduli this is the admissible-class denominator in Akeno's formula. -/
def quadraticPsi (n d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, if p ∣ n then p - 1 else p - 2

theorem quadraticDensity_squarefree (n d : ℕ) (hd : Squarefree d) :
    quadraticDensity n d = (quadraticRootCount n d : ℝ) / quadraticPsi n d := by
  rw [quadraticDensity, ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero, quadraticPsi,
    ← quadraticRootCount_squarefree n d hd, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro ℓ hℓ
  have hp := Nat.prime_of_mem_primeFactors hℓ
  let : NeZero ℓ := ⟨hp.ne_zero⟩
  simp only [quadraticPrimeDensity, dite_eq_left hp, quadraticRootCount_of_ne_zero]

theorem quadraticPrimeDensity_lt_one {n p : ℕ} (hn : 6 ∣ n) (hp : p.Prime) :
    quadraticPrimeDensity n p < 1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  by_cases h2 : p = 2
  · subst p
    simp [quadraticPrimeDensity, roots_two]
  by_cases h3 : p = 3
  · subst p
    simp [quadraticPrimeDensity, roots_three_of_six_dvd hn]
  have hp5 : 5 ≤ p := by
    have hh := hp.two_le
    by_contra! h
    have := show p = 4 by omega
    subst p
    norm_num at hp
  have hnum := card_roots_le_divisors p n hp.squarefree
  rw [hp.divisors, Finset.card_pair hp.ne_one.symm] at hnum
  have hden : 2 < (if p ∣ n then p - 1 else p - 2 : ℕ) := by split <;> omega
  simp only [quadraticPrimeDensity, dite_eq_left hp]
  apply (div_lt_one (by exact_mod_cast (show 0 < (if p ∣ n then p - 1 else p - 2 : ℕ) by omega))).mpr
  exact_mod_cast lt_of_le_of_lt hnum hden

noncomputable def activeSievePrimes (n z : ℕ) : Finset ℕ :=
  (Finset.range z).filter fun p => p.Prime ∧ 0 < quadraticPrimeDensity n p

noncomputable def quadraticSieveProduct (n z : ℕ) : ℕ := ∏ p ∈ activeSievePrimes n z, p

theorem primeFactors_quadraticSieveProduct (n z : ℕ) :
    (quadraticSieveProduct n z).primeFactors = activeSievePrimes n z :=
  Nat.primeFactors_prod (fun _ hp => (Finset.mem_filter.mp hp).2.1)

theorem quadraticSieveProduct_squarefree (n z : ℕ) : Squarefree (quadraticSieveProduct n z) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hq).2.1).mpr hne)
  · exact fun p hp => (Finset.mem_filter.mp hp).2.1.squarefree

/-- A selected family of first summands, with an optional outer prime divisor
    already imposed on the shifted product. The same model handles the total mass
    and every row in the Richert penalty. -/
def quadraticSieveRow (A : Finset ℕ) (n j : ℕ) : Finset ℕ :=
  A.filter fun p => j ∣ shiftedProductValue n p

noncomputable def quadraticSieve (A : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    (n z j : ℕ) (hn : 6 ∣ n) (M : ℝ) : BoundingSieve where
  support := (quadraticSieveRow A n j).image (shiftedProductValue n)
  prodPrimes := quadraticSieveProduct n z
  prodPrimes_squarefree := quadraticSieveProduct_squarefree n z
  weights m := ∑ p ∈ (quadraticSieveRow A n j).filter (fun p => shiftedProductValue n p = m), w p
  weights_nonneg m := Finset.sum_nonneg fun p _ => hw p
  totalMass := M * quadraticDensity n j
  nu := quadraticDensity n
  nu_mult := quadraticDensity_mult n
  nu_pos_of_prime p hp hpd := by
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpd, (quadraticSieveProduct_squarefree n z).ne_zero⟩
    rw [primeFactors_quadraticSieveProduct] at hmem
    exact (quadraticDensity_at_prime n hp).symm ▸ (Finset.mem_filter.mp hmem).2.2
  nu_lt_one_of_prime p hp _ := (quadraticDensity_at_prime n hp).trans_lt (quadraticPrimeDensity_lt_one hn hp)

private theorem quadratic_group_fibers (A : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ)
    (T : ℕ → Prop) [DecidablePred T] :
    (∑ m ∈ A.image f, if T m then ∑ p ∈ A.filter (fun p => f p = m), w p else 0) =
      ∑ p ∈ A.filter (fun p => T (f p)), w p := by
  classical
  rw [← Finset.sum_filter]
  rw [Finset.sum_fiberwise_eq_sum_filter A ((A.image f).filter T) f w]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro p hp
  simp [Finset.mem_image_of_mem f hp]

theorem quadraticSieve_multSum (A : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    {n z j k : ℕ} (hn : 6 ∣ n) (M : ℝ) (hjk : j.Coprime k) :
    (quadraticSieve A w hw n z j hn M).multSum k =
      ∑ p ∈ quadraticSieveRow A n (j * k), w p := by
  unfold BoundingSieve.multSum
  change (∑ m ∈ (quadraticSieveRow A n j).image (shiftedProductValue n),
    if k ∣ m then ∑ p ∈ (quadraticSieveRow A n j).filter (fun p => shiftedProductValue n p = m), w p
    else 0) = _
  rw [quadratic_group_fibers (T := fun x => k ∣ x)]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  rw [quadraticSieveRow, quadraticSieveRow, Finset.filter_filter]
  apply Finset.filter_congr
  intro p _
  exact ⟨fun h => hjk.mul_dvd_of_dvd_of_dvd h.1 h.2,
    fun h => ⟨(dvd_mul_right j k).trans h, (dvd_mul_left k j).trans h⟩⟩

theorem quadraticSieve_rem (A : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    {n z j k : ℕ} (hn : 6 ∣ n) (M : ℝ) (hjk : j.Coprime k) :
    (quadraticSieve A w hw n z j hn M).rem k =
      (∑ p ∈ quadraticSieveRow A n (j * k), w p) - quadraticDensity n (j * k) * M := by
  rw [BoundingSieve.rem, quadraticSieve_multSum A w hw hn M hjk]
  change _ - quadraticDensity n k * (M * quadraticDensity n j) = _
  rw [(quadraticDensity_mult n).map_mul_of_coprime hjk]
  ring

theorem quadraticSieve_siftedSum (A : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    {n z j : ℕ} (hn : 6 ∣ n) (M : ℝ) :
    (quadraticSieve A w hw n z j hn M).siftedSum =
      ∑ p ∈ (quadraticSieveRow A n j).filter
        (fun p => (quadraticSieveProduct n z).Coprime (shiftedProductValue n p)), w p :=
  quadratic_group_fibers _ _ _ _

theorem quadraticPrimeDensity_pos_of_dvd {n a ℓ : ℕ} (ha : a ≤ n) (hℓ : ℓ.Prime)
    (hd : ℓ ∣ shiftedProductValue n a) : 0 < quadraticPrimeDensity n ℓ := by
  let : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hm : (a : ZMod ℓ) ∈ roots ℓ n := by
    rw [mem_roots]
    simpa [shiftedProductValue, shift, Nat.cast_sub ha] using
      (ZMod.natCast_eq_zero_iff (shiftedProductValue n a) ℓ).mpr hd
  have hc : 0 < (roots ℓ n).card := Finset.card_pos.mpr ⟨a, hm⟩
  have hne : ℓ ≠ 2 := by
    rintro rfl
    simp [roots_two] at hm
  have hge : 2 < ℓ := lt_of_le_of_ne hℓ.two_le hne.symm
  have hden : 0 < (if ℓ ∣ n then ℓ - 1 else ℓ - 2 : ℕ) := by split <;> omega
  simp only [quadraticPrimeDensity, dite_eq_left hℓ]
  exact div_pos (by exact_mod_cast hc) (by exact_mod_cast hden)

theorem quadraticSieveProduct_coprime_iff {n a z : ℕ} (ha : a ≤ n) :
    (quadraticSieveProduct n z).Coprime (shiftedProductValue n a) ↔
      ∀ p ∈ (shiftedProductValue n a).primeFactorsList, z ≤ p := by
  rw [quadraticSieveProduct, Nat.coprime_prod_left_iff]
  constructor
  · intro h p hp
    have hprime := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    by_contra! hlt
    have hm : p ∈ activeSievePrimes n z := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hlt, hprime, quadraticPrimeDensity_pos_of_dvd ha hprime hd⟩
    exact (hprime.coprime_iff_not_dvd.mp (h p hm)) hd
  · intro h p hp
    obtain ⟨hi, hprime, _⟩ := Finset.mem_filter.mp hp
    apply hprime.coprime_iff_not_dvd.mpr
    intro hd
    have hn : shiftedProductValue n a ≠ 0 := by simp [shiftedProductValue]
    exact (Finset.mem_range.mp hi).not_ge (h p ((Nat.mem_primeFactorsList hn).mpr ⟨hprime, hd⟩))

noncomputable def shiftedRemainder (A : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) (M : ℝ) (d : ℕ) : ℝ :=
  (∑ p ∈ quadraticSieveRow A n d, w p) - quadraticDensity n d * M

noncomputable def shiftedLevelError (P D j : ℕ) (R : ℕ → ℝ) : ℝ :=
  ∑ k ∈ P.divisors.filter (fun k => k < D), |R (j * k)|

noncomputable def shiftedSiftedMass (A : Finset ℕ) (w : ℕ → ℝ) (n z j : ℕ) : ℝ :=
  ∑ p ∈ (quadraticSieveRow A n j).filter
    (fun p => (quadraticSieveProduct n z).Coprime (shiftedProductValue n p)), w p

private theorem shifted_model_error (A : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    {n z j : ℕ} (hn : 6 ∣ n) (M : ℝ) (D : ℕ) (hj : j.Coprime (quadraticSieveProduct n z))
    (b : ℕ → ℝ) (hb : ∀ k, |b k| ≤ 1) :
    (∑ k ∈ (quadraticSieveProduct n z).divisors.filter (fun k => k < D),
      |b k| * |(quadraticSieve A w hw n z j hn M).rem k|) ≤
      shiftedLevelError (quadraticSieveProduct n z) D j (shiftedRemainder A w n M) := by
  apply Finset.sum_le_sum
  intro k hk
  have hk' := (Nat.mem_divisors.mp (Finset.mem_filter.mp hk).1).1
  rw [quadraticSieve_rem A w hw hn M (hj.coprime_dvd_right hk')]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb k)

private theorem shifted_model_prime_lt {n z p : ℕ} (hp : p ∈ (quadraticSieveProduct n z).primeFactors) :
    p < z := by
  rw [primeFactors_quadraticSieveProduct] at hp
  exact Finset.mem_range.mp (Finset.mem_filter.mp hp).1

theorem outerPrime_coprime_sieveProduct {n z j : ℕ} (hj : j.Prime) (hzj : z ≤ j) :
    j.Coprime (quadraticSieveProduct n z) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨hi, hprime, _⟩ := Finset.mem_filter.mp hp
  exact (Nat.coprime_primes hj hprime).mpr ((Finset.mem_range.mp hi).trans_le hzj).ne.symm

open MathlibNt.SieveTheory.LinearSieve in
/-- A lower Rosser estimate for the actual weighted quadratic sequence. -/
theorem shifted_rosser_lower (A : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    {n z D : ℕ} (hn : 6 ∣ n) (hzD : z ≤ D) (M : ℝ) :
    M * (quadraticSieve A w hw n z 1 hn M).mainSum (lowerRosserWeight (quadraticSieveProduct n z) D) -
      shiftedLevelError (quadraticSieveProduct n z) D 1 (shiftedRemainder A w n M) ≤
      shiftedSiftedMass A w n z 1 := by
  let P := quadraticSieveProduct n z
  let S := quadraticSieve A w hw n z 1 hn M
  let b := lowerRosserWeight P D
  have hs := quadraticSieveProduct_squarefree n z
  have hcert := lowerRosserWeight_certificate hs hs.ne_zero
    (fun p hp => (shifted_model_prime_lt hp).trans_le hzD)
  have hl := mainSum_sub_lowerErrSum_le_siftedSum (S := S) D b hcert
    (lowerRosserWeight_hasLowerLevelSupport P D)
  have he := shifted_model_error A w hw hn M D (Nat.coprime_one_left P) b
    (fun k => abs_lowerRosserWeight_le_one P D k)
  have hm : S.totalMass = M := by
    change M * quadraticDensity n 1 = M
    rw [(quadraticDensity_mult n).map_one, mul_one]
  rw [hm] at hl
  have ht : S.siftedSum = shiftedSiftedMass A w n z 1 := quadraticSieve_siftedSum A w hw hn M
  rw [← ht]
  exact (sub_le_sub_left he _).trans hl

open MathlibNt.SieveTheory.LinearSieve in
/-- Upper Rosser estimate for the row j dividing the shifted product. -/
theorem shifted_rosser_upper (A : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    {n z j D : ℕ} (hn : 6 ∣ n) (hzD : z ≤ D) (hD : 1 < D)
    (hj : j.Prime) (hzj : z ≤ j) (M : ℝ) :
    shiftedSiftedMass A w n z j ≤
      (M * quadraticDensity n j) * (quadraticSieve A w hw n z j hn M).mainSum
        (upperRosserWeight (quadraticSieveProduct n z) D) +
      shiftedLevelError (quadraticSieveProduct n z) D j (shiftedRemainder A w n M) := by
  let P := quadraticSieveProduct n z
  let S := quadraticSieve A w hw n z j hn M
  let b := upperRosserWeight P D
  have hs := quadraticSieveProduct_squarefree n z
  have hcert := upperRosserWeight_certificate hs hs.ne_zero hD
    (fun p hp => (shifted_model_prime_lt hp).trans_le hzD)
  have hu := siftedSum_le_mainSum_add_upperErrSum_upperRosser (S := S) D hcert
  have he := shifted_model_error A w hw hn M D (outerPrime_coprime_sieveProduct hj hzj) b
    (fun k => abs_upperRosserWeight_le_one P D k)
  have ht : S.siftedSum = shiftedSiftedMass A w n z j := quadraticSieve_siftedSum A w hw hn M
  rw [← ht]
  exact hu.trans (add_le_add le_rfl he)

end

/-! ## Uniform linear sieve estimates -/

section

open Filter MathlibNt.SieveTheory
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology

private theorem loglog_sieve_error {C B s ε : ℝ} (hC : 0 ≤ C) (hs : 1 < s) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ K : ℝ, K ≤ B * Real.log (Real.log D) → ∀ n : ℕ,
      C * Real.exp (Real.sqrt K) * errorEnvelope jr1965Section13HatLayers n D 16 s *
          (Real.log D) ^ (-(1 / 2 : ℝ)) < ε := by
  let H := jr1965Section13HatLayers
  have hlog := Real.tendsto_log_atTop
  have hloglog := hlog.comp hlog
  have hratio := hlog.const_div_atTop (s ^ (16 : ℝ))
  have hbase : Tendsto (fun D : ℝ => 1 + s ^ (16 : ℝ) / Real.log D) atTop (𝓝 1) := by
    simpa using hratio.const_add 1
  have hpow := hbase.rpow_const (p := s) (Or.inl one_ne_zero)
  have hdec := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 4 : ℝ))).comp hlog
  have hsign (sgn : ErrorSign) : Tendsto
      (fun D : ℝ => C * ((1 + s ^ (16 : ℝ) / Real.log D) ^ s * s * H.T sgn s) *
        (Real.log D) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa using (((hpow.mul_const s).mul_const (H.T sgn s)).const_mul C).mul hdec
  filter_upwards [eventually_gt_atTop (1 : ℝ), hloglog.eventually_ge_atTop (max 0 (16 * B)),
    (tendsto_order.mp (hsign .plus)).2 ε hε, (tendsto_order.mp (hsign .minus)).2 ε hε]
    with D hD hLK hplus hminus
  intro K hK n
  have hL : 0 < Real.log D := Real.log_pos hD
  have hLL : 0 ≤ Real.log (Real.log D) := (le_max_left _ _).trans hLK
  have h16 : 16 * B ≤ Real.log (Real.log D) := (le_max_right _ _).trans hLK
  have hsqrt : Real.sqrt K ≤ Real.log (Real.log D) / 4 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [hK, mul_le_mul_of_nonneg_right h16 hLL]
  have hexp : Real.exp (Real.sqrt K) ≤ (Real.log D) ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos hL]
    exact Real.exp_le_exp.mpr (by linarith)
  have he : 0 ≤ errorEnvelope H n D 16 s :=
    errorEnvelope_nonneg H n hD (zero_lt_one.trans hs).le
      (jr1965Section13HatSourceContract.toSection13HatContract.positive (ErrorSign.ofDepth n) s
        (zero_lt_one.trans hs)).le
  have hnorm : C * (errorEnvelope H n D 16 s) * (Real.log D) ^ (-(1 / 4 : ℝ)) < ε := by
    rcases Nat.even_or_odd n with h | h
    · rw [errorEnvelope_even h]; exact hminus
    · rw [errorEnvelope_odd h]; exact hplus
  apply lt_of_le_of_lt _ hnorm
  calc
    _ = (C * errorEnvelope H n D 16 s) *
        (Real.exp (Real.sqrt K) * (Real.log D) ^ (-(1 / 2 : ℝ))) := by dsimp [H]; ring
    _ ≤ (C * errorEnvelope H n D 16 s) *
        ((Real.log D) ^ (1 / 4 : ℝ) * (Real.log D) ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hL.le _)) (mul_nonneg hC he)
    _ = _ := by rw [← Real.rpow_add hL]; norm_num

/-- The common positive scale of the upper and lower linear sieve functions. -/
noncomputable def sieveNormalization : ℝ := suzukiLowerSieveAmplitude / 2

theorem sieveNormalization_pos : 0 < sieveNormalization := by
  have h : 0 ≤ ∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) 3 :=
    tsum_nonneg suzuki_oddLayer_at_three_nonneg
  unfold sieveNormalization suzukiLowerSieveAmplitude
  linarith

private theorem lower_factor_four :
    suzukiContinuousLowerFactor 4 = sieveNormalization / 2 * Real.log 3 := by
  unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
    jr1965Section13HatSourceContract (by norm_num) (by norm_num),
    suzukiLowerSieveFactorFirstInterval_eq_log (by norm_num) (by norm_num)]
  unfold sieveNormalization
  norm_num
  ring

/-- Suzuki's lower density at parameter four with a local product constant
    allowed to grow like log log D. The threshold is uniform in the sequence. -/
theorem lower_at_four_loglog (B ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ (S : BoundingSieve) (K : ℝ),
      2 ≤ K → K ≤ B * Real.log (Real.log (D : ℝ)) → HasDimensionOneLocalProductBound S K →
      let z := ⌈(D : ℝ) ^ (1 / 4 : ℝ)⌉₊
      2 ≤ z → (∀ p ∈ S.prodPrimes.primeFactors, p < z) →
      (sieveNormalization / 2 * Real.log 3 - ε) * suzukiVProduct S z ≤
        S.mainSum (lowerRosserWeight S.prodPrimes D) := by
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by
    constructor <;> norm_num
  obtain ⟨C₁, _, hall⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, C, _, _, hC, hall⟩ := hall C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) 4 (by norm_num)
  obtain ⟨DE, hE⟩ := eventually_atTop.mp
    (loglog_sieve_error (B := B) (C := C) (s := 4) (by linarith) (by norm_num) hε)
  refine ⟨max 2 (max ⌈Dσ⌉₊ ⌈DE⌉₊), ?_⟩
  intro D hD S K hK hKB hlocal z hz hp
  have hD₂ : 2 ≤ D := (le_max_left _ _).trans hD
  have hDσ : Dσ ≤ (D : ℝ) := Nat.ceil_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
  have hDE : DE ≤ (D : ℝ) := Nat.ceil_le.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
  have hmain := hall S K hK hlocal D hD₂ 4 (by norm_num) (hσ _ hDσ) hz
  rw [mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S D hp]
  change suzukiVProduct S (z : ℝ) * (suzukiContinuousLowerFactor 4 - _) ≤ _ at hmain
  rw [lower_factor_four] at hmain
  rw [mul_comm (_ - ε)]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (hE _ hDE K hKB _).le _) (suzukiVProduct_pos _ _).le).trans hmain

private theorem upper_factor_three :
    suzukiContinuousUpperFactor 3 = 2 * sieveNormalization / 3 := by
  have h := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub jr1965Section13HatSourceContract
    (by norm_num : (1 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 3)
  unfold suzukiContinuousUpperFactor sieveNormalization
  linarith

/-- A single upper-sieve parameter suffices for all Richert rows when the
    auxiliary cutoff is the cube root of the residual level. -/
theorem upper_at_three_loglog (B ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ (S : BoundingSieve) (K : ℝ),
      2 ≤ K → K ≤ B * Real.log (Real.log (D : ℝ)) → HasDimensionOneLocalProductBound S K →
      let z := ⌈(D : ℝ) ^ (1 / 3 : ℝ)⌉₊
      2 ≤ z → (∀ p ∈ S.prodPrimes.primeFactors, p < z) →
      S.mainSum (upperRosserWeight S.prodPrimes D) ≤
        (2 * sieveNormalization / 3 + ε) * suzukiVProduct S z := by
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by
    constructor <;> norm_num
  obtain ⟨C₁, _, hall⟩ := exists_upperRosserDensity_at_natCeil_of_suzuki_allDepth
    jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, C, _, _, hC, hall⟩ := hall C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) 3 (by norm_num)
  obtain ⟨DE, hE⟩ := eventually_atTop.mp
    (loglog_sieve_error (B := B) (C := C) (s := 3) (by linarith) (by norm_num) hε)
  refine ⟨max 2 (max ⌈Dσ⌉₊ ⌈DE⌉₊), ?_⟩
  intro D hD S K hK hKB hlocal z hz hp
  have hD₂ : 2 ≤ D := (le_max_left _ _).trans hD
  have hDσ : Dσ ≤ (D : ℝ) := Nat.ceil_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
  have hDE : DE ≤ (D : ℝ) := Nat.ceil_le.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
  have hmain := hall S K hK hlocal D hD₂ 3 (by norm_num) (by norm_num) (hσ _ hDσ) hz hp
  have hprod := suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S
    (z := (z : ℝ)) (fun p h => by exact_mod_cast hp p h)
  rw [← hprod, upper_factor_three] at hmain
  rw [mul_comm (_ + ε)]
  exact hmain.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hE _ hDE K hKB _).le) (suzukiVProduct_pos _ _).le)

end

/-! ## The weighted quadratic sieve -/

section

open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def quadraticEulerProduct (n z : ℕ) : ℝ :=
  ∏ ℓ ∈ activeSievePrimes n z, (1 - quadraticPrimeDensity n ℓ)

def quadraticDimension (n z : ℕ) (K : ℝ) : Prop :=
  ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    (∏ p ∈ (activeSievePrimes n z).filter (fun p : ℕ => u ≤ (p : ℝ) ∧ (p : ℝ) < v),
      (1 - quadraticPrimeDensity n p)⁻¹) ≤ Real.log v / Real.log u * (1 + K / Real.log u)

theorem quadraticDensity_nonneg (n d : ℕ) : 0 ≤ quadraticDensity n d := by
  by_cases hd : d = 0
  · simp [hd]
  rw [quadraticDensity, ArithmeticFunction.prodPrimeFactors_apply hd]
  apply Finset.prod_nonneg
  intro p hp
  rw [quadraticPrimeDensity, dite_eq_left (Nat.prime_of_mem_primeFactors hp)]
  positivity

private theorem shifted_dimension_model (A : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    {n z j : ℕ} (hn : 6 ∣ n) (M : ℝ) {K : ℝ} (h : quadraticDimension n z K) :
    HasDimensionOneLocalProductBound (quadraticSieve A w hw n z j hn M) K := by
  intro a b ha hb
  change (∏ p ∈ (quadraticSieveProduct n z).primeFactors.filter
    (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), (1 - quadraticDensity n p)⁻¹) ≤ _
  rw [primeFactors_quadraticSieveProduct]
  refine le_trans (le_of_eq (Finset.prod_congr rfl ?_)) (h a b ha hb)
  intro p hp
  rw [quadraticDensity_at_prime _ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1]

private theorem shifted_model_euler (A : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    {n z j : ℕ} (hn : 6 ∣ n) (M : ℝ) :
    suzukiVProduct (quadraticSieve A w hw n z j hn M) (z : ℝ) = quadraticEulerProduct n z := by
  change (∏ p ∈ (quadraticSieveProduct n z).primeFactors.filter (fun p : ℕ => (p : ℝ) < z),
    (1 - quadraticDensity n p)) = _
  rw [primeFactors_quadraticSieveProduct, Finset.filter_eq_self.mpr (fun p hp => by
    exact_mod_cast Finset.mem_range.mp (Finset.mem_filter.mp hp).1)]
  apply Finset.prod_congr rfl
  intro p hp
  rw [quadraticDensity_at_prime _ (Finset.mem_filter.mp hp).2.1]

private theorem quadratic_sifted_antitone (A : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    {n z a j : ℕ} (ha : a ≤ z) :
    shiftedSiftedMass A w n z j ≤ shiftedSiftedMass A w n a j := by
  have hsub : activeSievePrimes n a ⊆ activeSievePrimes n z := by
    apply Finset.filter_subset_filter
    exact Finset.range_mono ha
  have hd : quadraticSieveProduct n a ∣ quadraticSieveProduct n z :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hrow, hcop⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hrow, hcop.coprime_dvd_left hd⟩
  · exact fun p _ _ => hw p

private theorem ceil_sieve_root (z v : ℕ) (hv : 0 < v) :
    ⌈((z ^ v : ℕ) : ℝ) ^ (1 / (v : ℝ))⌉₊ = z := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg z),
    mul_one_div_cancel (by exact_mod_cast hv.ne' : (v : ℝ) ≠ 0), Real.rpow_one, Nat.ceil_natCast]

private theorem all_model_primes_lt {n z : ℕ} (p : ℕ) (hp : p ∈ (quadraticSieveProduct n z).primeFactors) :
    p < z := by
  rw [primeFactors_quadraticSieveProduct] at hp
  exact Finset.mem_range.mp (Finset.mem_filter.mp hp).1

/-- The weight charges each distinct outer prime once. The error from repeated
    prime factors is handled separately when extracting a seven-factor pair. -/
noncomputable def shiftedRichertSum (A : Finset ℕ) (w : ℕ → ℝ) (n z : ℕ)
    (J : Finset ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ a ∈ A.filter (fun a => (quadraticSieveProduct n z).Coprime (shiftedProductValue n a)),
    w a * (1 - ∑ j ∈ J.filter (fun j => j ∣ shiftedProductValue n a), F j)

theorem shiftedRichertSum_eq (A : Finset ℕ) (w : ℕ → ℝ) (n z : ℕ)
    (J : Finset ℕ) (F : ℕ → ℝ) :
    shiftedRichertSum A w n z J F =
      shiftedSiftedMass A w n z 1 - ∑ j ∈ J, F j * shiftedSiftedMass A w n z j := by
  let G := A.filter (fun a => (quadraticSieveProduct n z).Coprime (shiftedProductValue n a))
  have rows (j : ℕ) : shiftedSiftedMass A w n z j =
      ∑ a ∈ G.filter (fun a => j ∣ shiftedProductValue n a), w a := by
    unfold shiftedSiftedMass quadraticSieveRow G
    rw [Finset.filter_filter, Finset.filter_filter]
    apply Finset.sum_congr (Finset.filter_congr (fun _ _ => and_comm)) (fun _ _ => rfl)
  have hbase : shiftedSiftedMass A w n z 1 = ∑ a ∈ G, w a := by
    rw [rows, Finset.filter_eq_self.mpr (fun _ _ => one_dvd _)]
  rw [hbase]
  simp_rw [rows]
  unfold shiftedRichertSum
  change (∑ a ∈ G, w a * (1 - _)) = _
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm]

/-- A lower bound for the actual Richert sum on the quadratic sequence. The
    lower row is taken at level z to the fourth and each upper row at the cube
    of its auxiliary cutoff. M can be any nonnegative main term for the sequence. -/
theorem shifted_Richert_linear_sieve (B ε : ℝ) (hε : 0 < ε) :
    ∃ Z : ℕ, ∀ (n z : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (M K : ℝ) (J : Finset ℕ)
      (F : ℕ → ℝ) (cut : ℕ → ℕ),
      6 ∣ n → (∀ p, 0 ≤ w p) → 0 ≤ M → Z ≤ z → 2 ≤ K →
      K ≤ B * Real.log (Real.log ((z ^ 4 : ℕ) : ℝ)) → quadraticDimension n z K →
      (∀ j ∈ J, j.Prime ∧ z ≤ j ∧ 0 ≤ F j ∧ Z ≤ cut j ∧ cut j ≤ z ∧
        K ≤ B * Real.log (Real.log (((cut j) ^ 3 : ℕ) : ℝ)) ∧ quadraticDimension n (cut j) K) →
      M * ((sieveNormalization / 2 * Real.log 3 - ε) * quadraticEulerProduct n z) -
        shiftedLevelError (quadraticSieveProduct n z) (z ^ 4) 1 (shiftedRemainder A w n M) -
        (∑ j ∈ J, F j * ((M * quadraticDensity n j) *
          ((2 * sieveNormalization / 3 + ε) * quadraticEulerProduct n (cut j)) +
          shiftedLevelError (quadraticSieveProduct n (cut j)) ((cut j) ^ 3) j (shiftedRemainder A w n M))) ≤
        shiftedRichertSum A w n z J F := by
  obtain ⟨D₁, h₁⟩ := lower_at_four_loglog B ε hε
  obtain ⟨D₂, h₂⟩ := upper_at_three_loglog B ε hε
  refine ⟨max 2 (max D₁ D₂), ?_⟩
  intro n z A w M K J F cut hn hw hM hZ hK hKB hdim hrows
  have hz : 2 ≤ z := (le_max_left _ _).trans hZ
  have hZ₁ : D₁ ≤ z := (le_max_left _ _).trans ((le_max_right _ _).trans hZ)
  have hz4 : z ≤ z ^ 4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < z) (show 1 ≤ 4 by decide)
  let S := quadraticSieve A w hw n z 1 hn M
  have hlow := h₁ (z ^ 4) (hZ₁.trans hz4) S K hK hKB (shifted_dimension_model A w hw hn M hdim)
  have hexact := ceil_sieve_root z 4 (by decide)
  norm_num only [Nat.cast_ofNat] at hexact
  dsimp only at hlow
  rw [hexact] at hlow
  have hl := hlow hz (all_model_primes_lt (n := n))
  rw [shifted_model_euler A w hw hn M] at hl
  have hbase := (sub_le_sub_right (mul_le_mul_of_nonneg_left hl hM) _).trans
    (shifted_rosser_lower A w hw hn hz4 M)
  rw [shiftedRichertSum_eq]
  apply sub_le_sub hbase
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨hjp, hzj, hF, hZc, hc, hKc, hdimc⟩ := hrows j hj
  have hcut : 2 ≤ cut j := (le_max_left _ _).trans hZc
  have hD₂ : D₂ ≤ cut j := (le_max_right _ _).trans ((le_max_right _ _).trans hZc)
  have hc3 : cut j ≤ (cut j) ^ 3 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < cut j) (show 1 ≤ 3 by decide)
  let U := quadraticSieve A w hw n (cut j) j hn M
  have hu := h₂ ((cut j) ^ 3) (hD₂.trans hc3) U K hK hKc (shifted_dimension_model A w hw hn M hdimc)
  have hexact' := ceil_sieve_root (cut j) 3 (by decide)
  norm_num only [Nat.cast_ofNat] at hexact'
  dsimp only at hu
  rw [hexact'] at hu
  have hup := hu hcut (all_model_primes_lt (n := n))
  rw [shifted_model_euler A w hw hn M] at hup
  apply mul_le_mul_of_nonneg_left _ hF
  apply (quadratic_sifted_antitone A w hw hc).trans
  refine (shifted_rosser_upper A w hw hn hc3 (by omega) hjp (hc.trans hzj) M).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left hup (mul_nonneg hM (quadraticDensity_nonneg n j))) le_rfl

end

/-! ## Local dimension for the quadratic sequence -/

section

private theorem log_cost_quadratic_density {p c b : ℝ} (hp : 5 ≤ p)
    (hc : 0 ≤ c) (hc₂ : c ≤ 2) (hb : 0 ≤ b) (hb₂ : b ≤ 2) :
    Real.log ((1 - c / (p - b))⁻¹) ≤ c / p + 56 / p ^ 2 := by
  have hp₀ : 0 < p := by linarith
  have hd : 0 < p - b := by linarith
  let g := c / (p - b)
  have hg : 0 ≤ g := div_nonneg hc hd.le
  have hg₃ : g ≤ 2 / 3 := (div_le_iff₀ hd).mpr (by linarith)
  have h1 : 0 < 1 - g := by linarith
  have hgp : g ≤ 4 / p := (div_le_div_iff₀ hd hp₀).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hc₂ hp₀.le, hp, hb₂])
  have hquad : g ≤ c / p + 8 / p ^ 2 := calc
    g = c / p + c * b / (p * (p - b)) := by dsimp only [g]; field_simp; ring
    _ ≤ c / p + 4 / (p * (p / 2)) := by
      apply add_le_add le_rfl
      apply div_le_div₀ (by norm_num) _ (by positivity) _
      · nlinarith only [mul_le_mul hc₂ hb₂ hb (by norm_num : (0 : ℝ) ≤ 2)]
      · exact mul_le_mul_of_nonneg_left (by linarith) hp₀.le
    _ = _ := by ring
  calc
    _ ≤ (1 - g)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
    _ = g + g ^ 2 / (1 - g) := by field_simp; ring
    _ ≤ g + g ^ 2 * 3 := by
      apply add_le_add le_rfl
      apply (div_le_iff₀ h1).mpr
      have h1' : 1 ≤ 3 * (1 - g) := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left h1' (sq_nonneg g)]
    _ ≤ (c / p + 8 / p ^ 2) + (4 / p) ^ 2 * 3 := by
      exact add_le_add hquad (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg hgp 2) (by norm_num))
    _ = _ := by ring

/-- The arithmetic correction to the quadratic Euler factor is summable in
    the prime. The oscillating term is exactly the discriminant character. -/
theorem quadratic_prime_log_cost {n p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Real.log ((1 - quadraticPrimeDensity n p)⁻¹) ≤
      (1 + discriminantSymbol p n) / p + 56 / (p : ℝ) ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp₂ : p ≠ 2 := by omega
  have hc : ((roots p n).card : ℝ) = 1 + discriminantSymbol p n := by
    unfold discriminantSymbol
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact_mod_cast card_roots_legendre hp₂ n
  have hc₂ := card_roots_le_divisors p n hp.squarefree
  rw [hp.divisors, Finset.card_pair hp.ne_one.symm] at hc₂
  rw [← hc]
  simp only [quadraticPrimeDensity, dite_eq_left hp]
  split
  · rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    exact log_cost_quadratic_density (by exact_mod_cast hp5) (Nat.cast_nonneg _)
      (by exact_mod_cast hc₂) (by norm_num) (by norm_num)
  · rw [Nat.cast_sub hp.two_le, Nat.cast_ofNat]
    exact log_cost_quadratic_density (by exact_mod_cast hp5) (Nat.cast_nonneg _)
      (by exact_mod_cast hc₂) (by norm_num) (by norm_num)

private theorem active_prime_at_least_five {n z p : ℕ} (hn : 6 ∣ n) (hp : p ∈ activeSievePrimes n z) :
    5 ≤ p := by
  obtain ⟨_, hpr, hd⟩ := Finset.mem_filter.mp hp
  have h₂ : p ≠ 2 := by
    rintro rfl
    simp [quadraticPrimeDensity, roots_two] at hd
  have h₃ : p ≠ 3 := by
    rintro rfl
    simp [quadraticPrimeDensity, roots_three_of_six_dvd hn] at hd
  by_contra! h
  have := hpr.two_le
  have := show p = 4 by omega
  subst p
  norm_num at hpr

/-- On every interval it suffices to control the ordinary reciprocal-prime sum,
    the signed quadratic character sum, and a convergent reciprocal-square error. -/
theorem quadratic_log_product_bound {n z : ℕ} (hn : 6 ∣ n) (u v : ℝ) :
    let P := (Finset.range z).filter (fun p : ℕ => p.Prime ∧ 5 ≤ p ∧ u ≤ p ∧ (p : ℝ) < v)
    Real.log (∏ p ∈ (activeSievePrimes n z).filter (fun p : ℕ => u ≤ p ∧ (p : ℝ) < v),
        (1 - quadraticPrimeDensity n p)⁻¹) ≤
      (∑ p ∈ P, 1 / (p : ℝ)) + (∑ p ∈ P, discriminantSymbol p n / p) +
      56 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
  intro P
  let T := (activeSievePrimes n z).filter (fun p : ℕ => u ≤ p ∧ (p : ℝ) < v)
  have hT : T ⊆ P := by
    intro p hp
    obtain ⟨hact, hlo, hhi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr, hpr, _⟩ := Finset.mem_filter.mp hact
    exact Finset.mem_filter.mpr ⟨hr, hpr, active_prime_at_least_five hn hact, hlo, hhi⟩
  have hsign (p : ℕ) (hp : p ∈ P) : 0 ≤ 1 + discriminantSymbol p n := by
    obtain ⟨_, hpr, hp5, _⟩ := Finset.mem_filter.mp hp
    let : Fact p.Prime := ⟨hpr⟩
    have he : ((roots p n).card : ℝ) = 1 + discriminantSymbol p n := by
      unfold discriminantSymbol
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      exact_mod_cast card_roots_legendre (by omega : p ≠ 2) n
    rw [← he]
    positivity
  have hne (p : ℕ) (hp : p ∈ T) : (1 - quadraticPrimeDensity n p)⁻¹ ≠ 0 := by
    have hprime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    exact inv_ne_zero (sub_pos.mpr (quadraticPrimeDensity_lt_one hn hprime)).ne'
  change Real.log (∏ p ∈ T, _) ≤ _
  rw [Real.log_prod hne]
  calc
    _ ≤ ∑ p ∈ T, ((1 + discriminantSymbol p n) / p + 56 / (p : ℝ) ^ 2) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨ha, _⟩ := Finset.mem_filter.mp hp
      exact quadratic_prime_log_cost (Finset.mem_filter.mp ha).2.1 (active_prime_at_least_five hn ha)
    _ ≤ ∑ p ∈ P, ((1 + discriminantSymbol p n) / p + 56 / (p : ℝ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hT fun p hp _ => by
        exact add_nonneg (div_nonneg (hsign p hp) (Nat.cast_nonneg p)) (by positivity)
    _ = _ := by simp only [add_div, Finset.sum_add_distrib, Finset.mul_sum, mul_one_div]

theorem quadratic_prime_interval_reciprocal :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (u v : ℝ), 2 ≤ u → u ≤ v →
      (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ p ∈ P, u ≤ (p : ℝ) ∧ (p : ℝ) < v) →
      (∑ p ∈ P, 1 / (p : ℝ)) ≤ Real.log (Real.log v / Real.log u) + C / Real.log u := by
  obtain ⟨C, hC, hbound⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨C, by linarith, ?_⟩
  intro P u v hu huv hp hwin
  have hL : 0 < Real.log u := Real.log_pos (by linarith)
  have hV : 0 < Real.log v := Real.log_pos (by linarith)
  have hpos (p : ℕ) (ha : p ∈ P) : 0 < 1 - 1 / ((p : ℝ) - 1) := by
    have h3 : (2 : ℝ) < p := by exact_mod_cast (hp p ha).2
    apply sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  let T := ∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1))⁻¹
  have hT : 0 < T := Finset.prod_pos (fun p hp => inv_pos.mpr (hpos p hp))
  have hs : (∑ p ∈ P, 1 / (p : ℝ)) ≤ Real.log T := by
    rw [show T = _ from rfl, Real.log_prod (fun p hp => (inv_pos.mpr (hpos p hp)).ne')]
    apply Finset.sum_le_sum
    intro p ha
    have h3 : (2 : ℝ) < p := by exact_mod_cast (hp p ha).2
    have hr : 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    rw [Real.log_inv]
    linarith only [hr, Real.log_le_sub_one_of_pos (hpos p ha)]
  apply hs.trans
  have hb := Real.log_le_log hT (hbound P hp u v hu huv hwin)
  have hcor : 0 < 1 + C / Real.log u := by positivity
  rw [Real.log_mul (div_pos hV hL).ne' hcor.ne'] at hb
  linarith only [hb, Real.log_le_sub_one_of_pos hcor]

private theorem prime_window_square_tail (P : Finset ℕ) (z : ℕ) {u : ℝ} (hu : 2 ≤ u)
    (hP : ∀ p ∈ P, u ≤ (p : ℝ) ∧ p < z) :
    (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 2 / Real.log u := by
  let k := ⌈u⌉₊ - 1
  have hk : k + 1 = ⌈u⌉₊ := by
    have hpos : 0 < ⌈u⌉₊ := Nat.ceil_pos.mpr (by linarith)
    dsimp [k]; omega
  have hsub : P ⊆ Finset.Ioo k z := by
    intro p hp
    have hh := Nat.ceil_le.mpr (hP p hp).1
    exact Finset.mem_Ioo.mpr ⟨by omega, (hP p hp).2⟩
  have hL : 0 < Real.log u := Real.log_pos (by linarith)
  have htail := sum_Ioo_inv_sq_le (α := ℝ) k z
  have hden : Real.log u ≤ (k : ℝ) + 1 := by
    calc
      Real.log u ≤ u := Real.log_le_self (by linarith)
      _ ≤ (⌈u⌉₊ : ℝ) := Nat.le_ceil _
      _ = _ := by exact_mod_cast hk.symm
  calc
    _ ≤ ∑ p ∈ Finset.Ioo k z, 1 / (p : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 / ((k : ℝ) + 1) := by simpa only [one_div] using htail
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hL hden

/-- A one-sided interval estimate for the discriminant character gives the
    local product hypothesis of the verified linear sieve. The loss is an
    absolute constant times one plus the character parameter. -/
theorem quadratic_dimension_of_character_control :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ (n z : ℕ) (L : ℝ), 6 ∣ n → 0 ≤ L →
      (∀ u v : ℝ, 2 ≤ u → u ≤ v →
        let P := (Finset.range z).filter (fun p : ℕ => p.Prime ∧ 5 ≤ p ∧ u ≤ p ∧ (p : ℝ) < v)
        (∑ p ∈ P, discriminantSymbol p n / p) ≤ Real.log (1 + L / Real.log u)) →
      quadraticDimension n z (C * (1 + L)) := by
  obtain ⟨A, hA, hsum⟩ := quadratic_prime_interval_reciprocal
  let B := A + 112
  let C := (1 + B) * Real.exp (B / Real.log 2) + 2
  have hB : 0 < B := by dsimp [B]; linarith
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hC : 2 ≤ C := by
    dsimp only [C]
    linarith only [mul_nonneg (by linarith : 0 ≤ 1 + B) (Real.exp_pos (B / Real.log 2)).le]
  refine ⟨C, hC, ?_⟩
  intro n z L hn hL hχ u v hu huv
  let P := (Finset.range z).filter (fun p : ℕ => p.Prime ∧ 5 ≤ p ∧ u ≤ p ∧ (p : ℝ) < v)
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ 2 < p := by
    obtain ⟨_, hpr, h5, _⟩ := Finset.mem_filter.mp h
    exact ⟨hpr, by omega⟩
  have hwin (p : ℕ) (h : p ∈ P) : u ≤ (p : ℝ) ∧ (p : ℝ) < v :=
    (Finset.mem_filter.mp h).2.2.2
  have h1 := hsum P u v hu huv hp hwin
  have h2sum := prime_window_square_tail P z hu (fun p h =>
    ⟨(hwin p h).1, Finset.mem_range.mp (Finset.mem_filter.mp h).1⟩)
  have ha : 0 < Real.log u := Real.log_pos (by linarith)
  have hb : 0 < Real.log v := Real.log_pos (by linarith)
  let Z := ∏ p ∈ (activeSievePrimes n z).filter (fun p : ℕ => u ≤ p ∧ (p : ℝ) < v),
    (1 - quadraticPrimeDensity n p)⁻¹
  have hZ : 0 < Z := by
    apply Finset.prod_pos
    intro p h
    have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1
    exact inv_pos.mpr (sub_pos.mpr (quadraticPrimeDensity_lt_one hn hpr))
  have hbound := quadratic_log_product_bound hn (z := z) u v
  have hχ' := hχ u v hu huv
  change Real.log Z ≤ (∑ p ∈ P, 1 / (p : ℝ)) + (∑ p ∈ P, discriminantSymbol p n / p) +
      56 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 at hbound
  change (∑ p ∈ P, discriminantSymbol p n / p) ≤ _ at hχ'
  have hlogbound : Real.log Z ≤ Real.log (Real.log v / Real.log u) +
      Real.log (1 + L / Real.log u) + B / Real.log u := by
    calc
      _ ≤ (Real.log (Real.log v / Real.log u) + A / Real.log u) + Real.log (1 + L / Real.log u) +
          56 * (2 / Real.log u) :=
        hbound.trans (add_le_add (add_le_add h1 hχ') (mul_le_mul_of_nonneg_left h2sum (by norm_num)))
      _ = _ := by dsimp only [B]; ring
  have hfactor : 0 < 1 + L / Real.log u := by positivity
  have hz' := Real.exp_le_exp.mpr hlogbound
  rw [Real.exp_log hZ, Real.exp_add, Real.exp_add, Real.exp_log (div_pos hb ha),
    Real.exp_log hfactor, mul_assoc] at hz'
  apply hz'.trans
  apply mul_le_mul_of_nonneg_left _ (div_pos hb ha).le
  have ha2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hu
  let E := Real.exp (B / Real.log 2)
  have he : Real.exp (B / Real.log u) ≤ E :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hB.le h2 ha2)
  have hh : Real.exp (B / Real.log u) ≤ 1 + B / Real.log u * E := by
    have hlow := Real.add_one_le_exp (-(B / Real.log u))
    rw [Real.exp_neg] at hlow
    have hmul := (le_inv_mul_iff₀' (Real.exp_pos (B / Real.log u))).mp
      (show -(B / Real.log u) + 1 ≤ (Real.exp (B / Real.log u))⁻¹ * 1 by simpa using hlow)
    nlinarith only [hmul, mul_le_mul_of_nonneg_left he (div_pos hB ha).le]
  have htail : L / Real.log u * Real.exp (B / Real.log u) ≤ L / Real.log u * E :=
    mul_le_mul_of_nonneg_left he (div_nonneg hL ha.le)
  have hconstant : (B + L) * E ≤ C * (1 + L) := by
    dsimp only [C, E]
    nlinarith only [hL, Real.exp_pos (B / Real.log 2),
      mul_nonneg (mul_nonneg hB.le hL) (Real.exp_pos (B / Real.log 2)).le]
  calc
    (1 + L / Real.log u) * Real.exp (B / Real.log u) ≤ 1 + (B / Real.log u * E + L / Real.log u * E) := by
      linarith only [hh, htail]
    _ = 1 + ((B + L) * E) / Real.log u := by ring
    _ ≤ 1 + C * (1 + L) / Real.log u := by
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hconstant ha.le)

end

/-! ## An exceptional set for simultaneous local dimensions -/

section

noncomputable def discriminantTailPrimes (Y : ℕ) (u : ℝ) : Finset ℕ :=
  (Finset.range Y).filter fun p : ℕ => p.Prime ∧ 5 ≤ p ∧ u ≤ p

noncomputable def discriminantTail (n Y : ℕ) (u : ℝ) : ℝ :=
  ∑ p ∈ discriminantTailPrimes Y u, discriminantSymbol p n / p

noncomputable def discriminantBand (n Y : ℕ) (u v : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range Y).filter (fun p : ℕ => p.Prime ∧ 5 ≤ p ∧ u ≤ p ∧ (p : ℝ) < v),
    discriminantSymbol p n / p

private theorem discriminant_tail_difference (n Y : ℕ) {u v : ℝ} (huv : u ≤ v) :
    discriminantBand n Y u v = discriminantTail n Y u - discriminantTail n Y v := by
  let P := discriminantTailPrimes Y u
  have hcut : P.filter (fun p : ℕ => (p : ℝ) < v) =
      (Finset.range Y).filter (fun p : ℕ => p.Prime ∧ 5 ≤ p ∧ u ≤ p ∧ (p : ℝ) < v) := by
    ext p
    simp only [P, discriminantTailPrimes, Finset.mem_filter]; tauto
  have hrest : P.filter (fun p : ℕ => ¬ (p : ℝ) < v) = discriminantTailPrimes Y v := by
    ext p
    simp only [P, discriminantTailPrimes, Finset.mem_filter, not_lt]
    exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩,
      fun h => ⟨⟨h.1, h.2.1, h.2.2.1, huv.trans h.2.2.2⟩, h.2.2.2⟩⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not P (fun p : ℕ => (p : ℝ) < v)
    (fun p : ℕ => discriminantSymbol p n / p)
  rw [hcut, hrest] at hsplit
  exact eq_sub_of_add_eq hsplit

private theorem discriminant_tail_zero {Y : ℕ} {u : ℝ} (hu : (Y : ℝ) ≤ u) (n : ℕ) :
    discriminantTail n Y u = 0 := by
  have h : discriminantTailPrimes Y u = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpr, _, _, hup⟩ := Finset.mem_filter.mp hp
    have hlt : (p : ℝ) < Y := by exact_mod_cast Finset.mem_range.mp hpr
    exact hlt.not_ge (hu.trans hup)
  simp [discriminantTail, h]

private theorem discriminant_band_harmonic :
    ∃ C : ℝ, 0 < C ∧ ∀ (n Y : ℕ) (u v : ℝ), 2 ≤ u → u ≤ v →
      |discriminantBand n Y u v| ≤ Real.log (Real.log v / Real.log u) + C / Real.log u := by
  obtain ⟨C, hC, hsum⟩ := quadratic_prime_interval_reciprocal
  refine ⟨C, hC, ?_⟩
  intro n Y u v hu huv
  let P := (Finset.range Y).filter (fun p : ℕ => p.Prime ∧ 5 ≤ p ∧ u ≤ p ∧ (p : ℝ) < v)
  have hpr (p : ℕ) (h : p ∈ P) : p.Prime ∧ 2 < p := by
    obtain ⟨_, hp, h5, _⟩ := Finset.mem_filter.mp h
    exact ⟨hp, by omega⟩
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans _ (hsum P u v hu huv hpr (fun _ h => (Finset.mem_filter.mp h).2.2.2))
  apply Finset.sum_le_sum
  intro p _
  have hb : |discriminantSymbol p n| ≤ 1 := by
    rcases jacobiSym.trichotomy ((n : ℤ) ^ 2 + 2) p with h | h | h <;> simp [discriminantSymbol, h]
  rw [abs_div, show |(p : ℝ)| = p from abs_of_nonneg (Nat.cast_nonneg p)]
  exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg p)

/-- A common exceptional set for all chosen tail endpoints. The set of primes
    ends at Y independently of the tail. Thus a single event controls every
    auxiliary sieve cutoff by taking a difference of two tails. -/
theorem discriminant_grid_exceptions (X Y H : ℕ) (G : Finset ℕ) (η : ℝ)
    (hH : 2 ≤ H) (hHY : H ≤ Y) (hY : Y ^ 3 ≤ X) (hη : 0 ≤ η)
    (hG : ∀ t ∈ G, H ≤ t) :
    ∃ E : Finset ℕ, (E.card : ℝ) * η ^ 2 ≤ (G.card : ℝ) * (5 * X / H) ∧
      ∀ n ∈ Finset.range X, n ∉ E → ∀ t ∈ G, |discriminantTail n Y t| < η := by
  classical
  let bad := fun (t : ℕ) => (Finset.range X).filter (fun n => η ≤ |discriminantTail n Y t|)
  let E := G.biUnion bad
  have hpH : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have single (t : ℕ) (ht : t ∈ G) : ((bad t).card : ℝ) * η ^ 2 ≤ 5 * X / H := by
    let P := discriminantTailPrimes Y t
    let s := ∑ p ∈ P, 1 / (p : ℝ) ^ 2
    have hsub : P ⊆ Finset.Ioo (H - 1) Y := by
      intro p hp
      obtain ⟨hpy, _, _, htp⟩ := Finset.mem_filter.mp hp
      have ht' : t ≤ p := by exact_mod_cast htp
      exact Finset.mem_Ioo.mpr ⟨by have := hG t ht; omega, Finset.mem_range.mp hpy⟩
    have hs : s ≤ 2 / H := calc
      _ ≤ ∑ p ∈ Finset.Ioo (H - 1) Y, 1 / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (2 : ℝ) / H := by
        simpa only [one_div, Nat.cast_sub (show 1 ≤ H by omega), Nat.cast_one, sub_add_cancel]
          using sum_Ioo_inv_sq_le (α := ℝ) (H - 1) Y
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => by positivity
    have hs1 : s ≤ 1 := hs.trans ((div_le_one hpH).mpr (by exact_mod_cast hH))
    have hsum := discriminant_mean_square X P (by
      intro p hp
      obtain ⟨_, hpr, h5, _⟩ := Finset.mem_filter.mp hp
      exact ⟨hpr, by omega⟩)
    have hc : (P.card : ℝ) ≤ Y := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range Y)
    have hmark : ((bad t).card : ℝ) * η ^ 2 ≤ ∑ n ∈ Finset.range X, (discriminantTail n Y t) ^ 2 := by
      calc
        _ = ∑ _n ∈ bad t, η ^ 2 := by simp
        _ ≤ ∑ n ∈ bad t, (discriminantTail n Y t) ^ 2 := Finset.sum_le_sum fun n hn => by
          simpa only [sq_abs] using pow_le_pow_left₀ hη (Finset.mem_filter.mp hn).2 2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hYH : (Y : ℝ) ^ 2 * H ≤ X := calc
      _ ≤ (Y : ℝ) ^ 2 * Y := mul_le_mul_of_nonneg_left (by exact_mod_cast hHY) (sq_nonneg _)
      _ = (Y : ℝ) ^ 3 := by ring
      _ ≤ X := by exact_mod_cast hY
    have hss : s ^ 2 ≤ 2 / H := (by nlinarith only [mul_le_mul_of_nonneg_right hs1 hs0] : s ^ 2 ≤ s).trans hs
    apply hmark.trans (hsum.trans ?_)
    change (X : ℝ) * s + X * s ^ 2 + (P.card : ℝ) ^ 2 ≤ _
    calc
      _ ≤ X * (2 / (H : ℝ)) + X * (2 / (H : ℝ)) + Y ^ (2 : ℕ) := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg X))
          (mul_le_mul_of_nonneg_left hss (Nat.cast_nonneg X))) (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2)
      _ ≤ X * (2 / (H : ℝ)) + X * (2 / (H : ℝ)) + X / H := by
        exact add_le_add le_rfl ((le_div_iff₀ hpH).mpr hYH)
      _ = _ := by ring
  refine ⟨E, ?_, ?_⟩
  · have hcard : (E.card : ℝ) ≤ ∑ t ∈ G, ((bad t).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := G) (t := bad))
    calc
      _ ≤ (∑ t ∈ G, ((bad t).card : ℝ)) * η ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = ∑ t ∈ G, ((bad t).card : ℝ) * η ^ 2 := Finset.sum_mul ..
      _ ≤ ∑ _t ∈ G, 5 * (X : ℝ) / H := Finset.sum_le_sum single
      _ = _ := by simp
  · intro n hn hne t ht
    by_contra! h
    exact hne (Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hn, h⟩⟩)

def discriminantGrid (H Y : ℕ) : Finset ℕ :=
  ((Finset.range (Nat.log 2 (2 * Y) + 1)).image (fun k : ℕ => 2 ^ k)).filter (fun t => H ≤ t)

theorem discriminantGrid_card (H Y : ℕ) :
    (discriminantGrid H Y).card ≤ Nat.log 2 (2 * Y) + 1 :=
  (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans_eq (Finset.card_range _))

private theorem discriminantGrid_near {H Y : ℕ} {u : ℝ} (hH : 2 ≤ H) (hu : (H : ℝ) ≤ u)
    (huY : u ≤ Y) : ∃ t ∈ discriminantGrid H Y, u ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 * u := by
  have hr : (2 : ℝ) ≤ H := by exact_mod_cast hH
  obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near (by linarith : 1 ≤ u) (by norm_num : (1 : ℝ) < 2)
  let t := (2 : ℕ) ^ (k + 1)
  have htu : u ≤ (t : ℝ) := by exact_mod_cast hhi.le
  have hut : (t : ℝ) ≤ 2 * u := by
    change (((2 : ℕ) ^ (k + 1) : ℕ) : ℝ) ≤ _
    push_cast
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left hlo (by norm_num)
  have hty : t ≤ 2 * Y := by exact_mod_cast (hut.trans (mul_le_mul_of_nonneg_left huY (by norm_num : (0:ℝ) ≤ 2)))
  have hk := Nat.le_log_of_pow_le (b := 2) (by decide) hty
  refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩, by exact_mod_cast hu.trans htu⟩, htu, hut⟩

private theorem logarithmic_absorption (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x L : ℝ, Real.log 2 ≤ x → 0 ≤ L →
      Real.log (1 + L / x) + A / x ≤ Real.log (1 + C * (1 + L) / x) := by
  let E := Real.exp (A / Real.log 2)
  let C := (1 + A) * E
  have hE : 0 < E := Real.exp_pos _
  have hC : 0 < C := mul_pos (by linarith) hE
  refine ⟨C, hC, ?_⟩
  intro x L hx hL
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hxpos := hlog2.trans_le hx
  have he : Real.exp (A / x) ≤ E := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hA hlog2 hx)
  have hh : Real.exp (A / x) ≤ 1 + A / x * E := by
    have hlow := Real.add_one_le_exp (-(A / x))
    rw [Real.exp_neg] at hlow
    have hmul := (le_inv_mul_iff₀' (Real.exp_pos (A / x))).mp
      (show -(A / x) + 1 ≤ (Real.exp (A / x))⁻¹ * 1 by simpa using hlow)
    nlinarith only [hmul, mul_le_mul_of_nonneg_left he (div_nonneg hA hxpos.le)]
  have hcoef : (A + L) * E ≤ C * (1 + L) := by
    dsimp only [C]
    nlinarith only [hE, mul_nonneg (mul_nonneg hA hL) hE.le]
  apply Real.exp_le_exp.mp
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  calc
    _ ≤ 1 + (A / x * E + L / x * E) := by
      linarith only [hh, mul_le_mul_of_nonneg_left he (div_nonneg hL hxpos.le)]
    _ = 1 + ((A + L) * E) / x := by ring
    _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right hcoef hxpos.le)

private theorem dimension_of_good_grid :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ (n X H Y : ℕ), 6 ∣ n → 2 ≤ H → H ≤ Y → Y ≤ X →
      (∀ t ∈ discriminantGrid H Y, |discriminantTail n Y t| ≤ 1 / Real.log X) →
      ∀ z ≤ Y, quadraticDimension n z (C * (1 + Real.log H)) := by
  obtain ⟨A, hA, hband⟩ := discriminant_band_harmonic
  let B := 2 * (1 + A + Real.log 2)
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hB : 0 < B := by dsimp [B]; linarith
  obtain ⟨C₁, hC₁, habs⟩ := logarithmic_absorption (A + B) (by positivity)
  obtain ⟨C₂, hC₂, hdim⟩ := quadratic_dimension_of_character_control
  let C := C₂ * (1 + C₁)
  have hC₂p : 0 < C₂ := by linarith
  have hC : 2 ≤ C := hC₂.trans (by
    dsimp only [C]
    nlinarith only [mul_nonneg hC₂p.le hC₁.le])
  refine ⟨C, hC, ?_⟩
  intro n X H Y hn hH hHY hYX hgood z hz
  have hH' : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hY' : (H : ℝ) ≤ Y := by exact_mod_cast hHY
  have hX' : (Y : ℝ) ≤ X := by exact_mod_cast hYX
  have hlogH : 0 < Real.log H := Real.log_pos (by linarith)
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have htail (u : ℝ) (hu : (H : ℝ) ≤ u) :
      |discriminantTail n Y u| ≤ (1 + A + Real.log 2) / Real.log u := by
    have hlogu : 0 < Real.log u := Real.log_pos (by linarith)
    by_cases hY : (Y : ℝ) ≤ u
    · rw [discriminant_tail_zero hY, abs_zero]
      positivity
    obtain ⟨t, ht, hut, htu⟩ := discriminantGrid_near hH hu (le_of_not_ge hY)
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
    have hlt : Real.log t ≤ Real.log 2 + Real.log u := by
      rw [← Real.log_mul (by norm_num) (by linarith : u ≠ 0)]
      exact Real.log_le_log (by linarith) htu
    have hlogratio := Real.log_le_sub_one_of_pos (div_pos hlogt hlogu)
    have hcmp : Real.log t / Real.log u - 1 ≤ Real.log 2 / Real.log u := by
      apply (sub_le_iff_le_add).mpr
      calc
        _ ≤ (Real.log 2 + Real.log u) / Real.log u := div_le_div_of_nonneg_right hlt hlogu.le
        _ = _ := by rw [add_div, div_self hlogu.ne']
    have hedge := hband n Y u t (by linarith) hut
    have he : discriminantTail n Y u = discriminantBand n Y u t + discriminantTail n Y t :=
      by rw [discriminant_tail_difference _ _ hut]; ring
    have hscale : 1 / Real.log X ≤ 1 / Real.log u := one_div_le_one_div_of_le hlogu
      (Real.log_le_log (by linarith) ((le_of_not_ge hY).trans hX'))
    calc
      _ ≤ |discriminantBand n Y u t| + |discriminantTail n Y t| := he ▸ abs_add_le _ _
      _ ≤ (Real.log 2 / Real.log u + A / Real.log u) + 1 / Real.log u := by
        exact add_le_add (hedge.trans (add_le_add (hlogratio.trans hcmp) le_rfl)) ((hgood t ht).trans hscale)
      _ = _ := by ring
  have hlarge (u v : ℝ) (hu : (H : ℝ) ≤ u) (huv : u ≤ v) :
      discriminantBand n Y u v ≤ B / Real.log u := by
    have hlu : 0 < Real.log u := Real.log_pos (by linarith)
    have hmono := Real.log_le_log (by linarith) huv
    have hupper := htail u hu
    have hlower := (abs_le.mp (htail v (hu.trans huv))).1
    have hvu := div_le_div_of_nonneg_left (by positivity : 0 ≤ 1 + A + Real.log 2) hlu hmono
    rw [discriminant_tail_difference _ _ huv]
    have h1 := (abs_le.mp hupper).2
    dsimp only [B]
    linarith only [h1, hlower, hvu,
      show 2 * (1 + A + Real.log 2) / Real.log u = 2 * ((1 + A + Real.log 2) / Real.log u) by ring]
  have hwindow (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
      discriminantBand n Y u v ≤ Real.log (1 + Real.log H / Real.log u) + (A + B) / Real.log u := by
    have hlu : 0 < Real.log u := Real.log_pos (by linarith)
    have hlogp : 0 ≤ Real.log (1 + Real.log H / Real.log u) :=
      Real.log_nonneg (by linarith only [(div_pos hlogH hlu)])
    by_cases huH : (H : ℝ) ≤ u
    · refine (hlarge u v huH huv).trans ?_
      rw [add_div]
      linarith only [hlogp, div_pos hA hlu]
    have huH' := le_of_not_ge huH
    let m := min v (H : ℝ)
    have hum : u ≤ m := le_min huv huH'
    have hml : 0 < Real.log m := Real.log_pos (by linarith)
    have hlo := (le_abs_self _).trans (hband n Y u m hu hum)
    have hmono : Real.log (Real.log m / Real.log u) ≤ Real.log (1 + Real.log H / Real.log u) := by
      apply Real.log_le_log (div_pos hml hlu)
      have hh := div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith : 0 < m) (min_le_right v (H : ℝ))) hlu.le
      linarith
    have hrest : discriminantBand n Y m v ≤ B / Real.log u := by
      rcases le_total v (H : ℝ) with h | h
      · rw [show m = v from min_eq_left h, discriminant_tail_difference _ _ le_rfl, sub_self]
        positivity
      · rw [show m = (H : ℝ) from min_eq_right h]
        exact (hlarge H v le_rfl h).trans
          (div_le_div_of_nonneg_left hB.le hlu (Real.log_le_log (by linarith) huH'))
    have he : discriminantBand n Y u v = discriminantBand n Y u m + discriminantBand n Y m v := by
      rw [discriminant_tail_difference _ _ huv, discriminant_tail_difference _ _ hum,
        discriminant_tail_difference _ _ (min_le_left v (H : ℝ))]
      ring
    rw [he, add_div]
    linarith only [hlo, hmono, hrest]
  have hlocal := hdim n z (C₁ * (1 + Real.log H)) hn (by positivity) (by
    intro u v hu huv P
    by_cases hcut : u ≤ min v (z : ℝ)
    · have hsame : (∑ p ∈ P, discriminantSymbol p n / p) = discriminantBand n Y u (min v z) := by
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext p
        simp only [P, Finset.mem_filter, Finset.mem_range, lt_min_iff]
        constructor
        · rintro ⟨hlt, hpr, h5, h1, h2⟩
          exact ⟨hlt.trans_le hz, hpr, h5, h1, h2, by exact_mod_cast hlt⟩
        · rintro ⟨_, hpr, h5, h1, h2, h3⟩
          exact ⟨by exact_mod_cast h3, hpr, h5, h1, h2⟩
      rw [hsame]
      exact (hwindow _ _ hu hcut).trans
        (habs (Real.log u) (Real.log H) (Real.log_le_log (by norm_num) hu) hlogH.le)
    · have hzlow : (z : ℝ) < u := by simp only [le_min_iff, huv, true_and, not_le] at hcut; exact hcut
      have hemp : P = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hr, _, _, hlo, _⟩ := Finset.mem_filter.mp hp
        have hlt : (p : ℝ) < z := by exact_mod_cast Finset.mem_range.mp hr
        linarith
      rw [hemp, Finset.sum_empty]
      exact Real.log_nonneg (by
        have : 0 < C₁ * (1 + Real.log H) / Real.log u := div_pos (by positivity) (Real.log_pos (by linarith))
        linarith))
  intro u v hu huv
  apply (hlocal u v hu huv).trans
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlv : 0 < Real.log v := Real.log_pos (by linarith)
  apply mul_le_mul_of_nonneg_left _ (div_pos hlv hlu).le
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ hlu.le
  dsimp only [C]
  nlinarith only [mul_nonneg hC₂p.le hlogH.le]

theorem quadratic_dimension_finite_exception :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ X Y H A : ℕ, 2 ≤ H → H ≤ Y → Y ^ 3 ≤ X →
      5 * (((Nat.log 2 (2 * Y) + 1 : ℕ) : ℝ)) * (Real.log X) ^ (A + 2) ≤ H →
      ∃ E : Finset ℕ, (E.card : ℝ) * (Real.log X) ^ A ≤ X ∧
        ∀ n ∈ Finset.range X, n ∉ E → 6 ∣ n →
          ∀ z ≤ Y, quadraticDimension n z (C * (1 + Real.log H)) := by
  obtain ⟨C, hC, hg⟩ := dimension_of_good_grid
  refine ⟨C, hC, ?_⟩
  intro X Y H A hH hHY hY hcap
  have hYX : Y ≤ X := (by simpa using
    (Nat.pow_le_pow_right (by omega : 0 < Y) (show 1 ≤ 3 by decide)) : Y ≤ Y ^ 3).trans hY
  let L := Real.log (X : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  let G := discriminantGrid H Y
  obtain ⟨E, hE, hgood⟩ := discriminant_grid_exceptions X Y H G (1 / L) hH hHY hY
    (by positivity) (fun _ h => (Finset.mem_filter.mp h).2)
  refine ⟨E, ?_, fun n hn hne hd => hg n X H Y hd hH hHY hYX
    (fun t ht => (hgood n hn hne t ht).le)⟩
  have hHpos : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hgcard : (G.card : ℝ) ≤ ((Nat.log 2 (2 * Y) + 1 : ℕ) : ℝ) :=
    by exact_mod_cast discriminantGrid_card H Y
  have hcap' : 5 * (G.card : ℝ) * L ^ (A + 2) ≤ H := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hgcard (by norm_num : (0 : ℝ) ≤ 5)) (pow_nonneg hL.le _)).trans hcap
  have hi : ((E.card : ℝ) * (1 / L) ^ 2) * H ≤ (G.card : ℝ) * (5 * X) := by
    apply (le_div_iff₀ hHpos).mp
    simpa only [mul_div_assoc] using hE
  have hf : ((E.card : ℝ) * L ^ A) * H ≤ (X : ℝ) * H := calc
    _ = (((E.card : ℝ) * (1 / L) ^ 2) * H) * L ^ (A + 2) := by
      rw [pow_add]; field_simp
    _ ≤ ((G.card : ℝ) * (5 * X)) * L ^ (A + 2) :=
      mul_le_mul_of_nonneg_right hi (pow_nonneg hL.le _)
    _ = (X : ℝ) * (5 * G.card * L ^ (A + 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcap' (Nat.cast_nonneg _)
  by_contra! h
  nlinarith only [hf, mul_pos (sub_pos.mpr h) hHpos]

theorem quadraticDimension_mono {n z : ℕ} {K K' : ℝ} (h : quadraticDimension n z K)
    (hKK' : K ≤ K') : quadraticDimension n z K' := by
  intro u v hu huv
  refine (h u v hu huv).trans ?_
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlv : 0 < Real.log v := Real.log_pos (by linarith)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right hKK' hlu.le))
    (div_pos hlv hlu).le

/-- Simultaneous dimension-one control on every sieve cutoff up to the cube
    root, apart from an exceptional set with arbitrary logarithmic savings. -/
theorem almost_all_quadratic_dimension (A : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∃ E : Finset ℕ,
      (E.card : ℝ) * (Real.log X) ^ A ≤ X ∧
      ∀ n ∈ Finset.range X, n ∉ E → 6 ∣ n → ∀ z : ℕ, z ^ 3 ≤ X →
        quadraticDimension n z (B * Real.log (Real.log X)) := by
  obtain ⟨C, hC, hdim⟩ := quadratic_dimension_finite_exception
  have hCp : 0 < C := by linarith
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let B := C * (1 + Real.log 2 + (A + 4 : ℕ))
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  have hpower := (isLittleO_log_rpow_rpow_atTop ((3 * (A + 4) : ℕ) : ℝ)
    (by norm_num : (0 : ℝ) < 1)).def (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp hpower
  have hltop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp (hltop.eventually_ge_atTop
    (max 2 (15 / Real.log 2)))
  obtain ⟨x₃, hx₃⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp hltop).eventually_ge_atTop 1)
  refine ⟨max 2 (max ⌈x₁⌉₊ (max x₂ x₃)), ?_⟩
  intro X hX
  have hX₂ : 2 ≤ X := (le_max_left _ _).trans hX
  have hlarge := (le_max_right _ _).trans hX
  have hsmall := (le_max_right _ _).trans hlarge
  have hXR : x₁ ≤ (X : ℝ) := Nat.ceil_le.mp ((le_max_left _ _).trans hlarge)
  let L := Real.log (X : ℝ)
  have hLmax : max 2 (15 / Real.log 2) ≤ L := hx₂ X ((le_max_left _ _).trans hsmall)
  have hL₂ : 2 ≤ L := (le_max_left _ _).trans hLmax
  have hLpos : 0 < L := by linarith
  have hLL : 1 ≤ Real.log L := hx₃ X ((le_max_right _ _).trans hsmall)
  have hL := (le_max_right _ _).trans hLmax
  have hXpos : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hpow : L ^ (3 * (A + 4)) ≤ (1 / 8 : ℝ) * X := by
    have hraw := hx₁ (X : ℝ) hXR
    rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg hXpos] at hraw
    change ‖L ^ (3 * (A + 4))‖ ≤ _ at hraw
    simpa only [Real.norm_of_nonneg (pow_nonneg hLpos.le _)] using hraw
  let H := ⌈L ^ (A + 4)⌉₊
  let Y := Nat.nthRoot 3 X
  have hcube : Y ^ 3 ≤ X := Nat.pow_nthRoot_le (Or.inl (by decide))
  have hHlo : L ^ (A + 4) ≤ (H : ℝ) := Nat.le_ceil _
  have hLpow : 2 ≤ L ^ (A + 4) := hL₂.trans (by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ L) (show 1 ≤ A + 4 by omega))
  have hH : 2 ≤ H := by exact_mod_cast hLpow.trans hHlo
  have hHup : (H : ℝ) ≤ 2 * L ^ (A + 4) := by
    have := Nat.ceil_lt_add_one (pow_nonneg hLpos.le (A + 4))
    change (⌈L ^ (A + 4)⌉₊ : ℝ) ≤ _
    linarith
  have hHY : H ≤ Y := by
    apply (Nat.le_nthRoot_iff (by decide : (3 : ℕ) ≠ 0)).mpr
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg H) hHup 3
    rw [mul_pow, ← pow_mul, Nat.mul_comm (A + 4) 3] at h3
    exact_mod_cast (show (H : ℝ) ^ 3 ≤ X by linarith only [h3, hpow])
  have hYX : Y ≤ X := (by simpa using
    (Nat.pow_le_pow_right (by omega : 0 < Y) (show 1 ≤ 3 by decide)) : Y ≤ Y ^ 3).trans hcube
  have hloggrid : ((Nat.log 2 (2 * Y) + 1 : ℕ) : ℝ) ≤ (3 / Real.log 2) * L := by
    have hye : (2 : ℝ) ^ (Nat.log 2 (2 * Y)) ≤ 2 * X := by
      exact_mod_cast (Nat.pow_log_le_self 2 (by omega : 2 * Y ≠ 0)).trans (Nat.mul_le_mul_left 2 hYX)
    have hlogs := Real.log_le_log (by positivity) hye
    have hxp : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
    rw [Real.log_pow, Real.log_mul (by norm_num) hxp] at hlogs
    have hl2 : Real.log (2 : ℝ) ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast hX₂)
    rw [Nat.cast_add, Nat.cast_one, div_mul_eq_mul_div, le_div_iff₀ h2]
    linarith only [hlogs, hl2]
  have hcap : 5 * (((Nat.log 2 (2 * Y) + 1 : ℕ) : ℝ)) * L ^ (A + 2) ≤ H := by
    have haux : 5 * ((Nat.log 2 (2 * Y) + 1 : ℕ) : ℝ) ≤ L ^ 2 := calc
      _ ≤ 5 * ((3 / Real.log 2) * L) := mul_le_mul_of_nonneg_left hloggrid (by norm_num)
      _ = (15 / Real.log 2) * L := by ring
      _ ≤ L * L := mul_le_mul_of_nonneg_right hL hLpos.le
      _ = _ := (sq _).symm
    refine (mul_le_mul_of_nonneg_right haux (pow_nonneg hLpos.le _)).trans ?_
    rw [← pow_add, show 2 + (A + 2) = A + 4 by omega]
    exact hHlo
  obtain ⟨E, hE, hwin⟩ := hdim X Y H A hH hHY hcube hcap
  refine ⟨E, hE, ?_⟩
  intro n hn he hd z hz
  apply quadraticDimension_mono (hwin n hn he hd z ((Nat.le_nthRoot_iff (by decide)).mpr hz))
  have hHpos : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hlog := Real.log_le_log hHpos hHup
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hLpos.ne'), Real.log_pow] at hlog
  change C * (1 + Real.log H) ≤ (C * (1 + Real.log 2 + (A + 4 : ℕ))) * Real.log L
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hCp.le
  nlinarith only [hlog, hLL, mul_le_mul_of_nonneg_left hLL h2.le]

end

/-! ## Mean square on resonant rational arcs -/

section

open scoped Classical
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open Conjectures.Goldbach.MultiplicativeLargeSieve_aux
open MeasureTheory

/-- Decomposition by the primitive character that induces each row. -/
theorem sum_character_conductors_eq {m : ℕ} [NeZero m] (J : Finset ℕ)
    (h : DirichletCharacter ℂ m → ℝ) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ m => χ.conductor ∈ J), h χ) =
      ∑ f ∈ J, if hd : f ∣ m then
        ∑ ψ ∈ primChars f, h (DirichletCharacter.changeLevel hd ψ) else 0 := by
  rw [← Finset.sum_fiberwise_eq_sum_filter Finset.univ J (fun χ : DirichletCharacter ℂ m => χ.conductor) h]
  apply Finset.sum_congr rfl
  intro f hf
  by_cases hd : f ∣ m
  · rw [dite_eq_left hd]
    have hs : Finset.univ.filter (fun χ : DirichletCharacter ℂ m => χ.conductor = f) =
        (primChars f).image (DirichletCharacter.changeLevel hd) := by
      ext χ
      simp only [Finset.mem_filter_univ, Finset.mem_image]
      constructor
      · intro hc
        subst f
        exact ⟨χ.primitiveCharacter, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, χ.primitiveCharacter_isPrimitive⟩, χ.changeLevel_primitiveCharacter⟩
      · rintro ⟨ψ, hψ, rfl⟩
        rw [DirichletCharacter.conductor_changeLevel]
        exact (Finset.mem_filter.mp hψ).2
    rw [hs, Finset.sum_image]
    exact (DirichletCharacter.changeLevel_injective hd).injOn
  · rw [dite_eq_right hd]
    apply Finset.sum_eq_zero
    intro χ hχ
    exact (hd ((Finset.mem_filter.mp hχ).2 ▸ χ.conductor_dvd_level)).elim

/-- Sum a nonnegative contribution attached to each primitive conductor in
    a dyadic band over all selected pairs of moduli. -/
theorem dyadic_conductor_band_reorder {R Q F G : ℕ} (hR : 0 < R) (hQ : 0 < Q)
    (hF : 0 < F) (hG : 0 < G) (V : Finset (ℕ × ℕ)) {K : ℝ} (hK : 0 ≤ K)
    (hV : ∀ v ∈ V, v.1 ∈ Finset.Icc R (2 * R) ∧ v.2 ∈ Finset.Icc Q (2 * Q) ∧ G ≤ v.2.gcd v.1)
    (hweight : ∀ v ∈ V, let m := v.1 * v.2
      (m.divisors.card : ℝ) * m ≤ K * m.totient)
    (P : ℕ → ℝ) (hP : ∀ f, 0 ≤ P f) :
    (∑ v ∈ V, (1 / ((v.1 * v.2).totient : ℝ)) *
      ∑ f ∈ (Finset.Icc F (2 * F)).filter (fun d => d ∣ v.1 * v.2),
        min (v.2 : ℝ) ((f : ℝ) / v.2.gcd v.1) * P f) ≤
      8 * K * min ((Q : ℝ) / F) (1 / (G : ℝ)) * ∑ f ∈ Finset.Icc F (2 * F), P f := by
  let I := Finset.Icc F (2 * F)
  let V' := fun f : ℕ => V.filter (fun v => f ∣ v.1 * v.2)
  let a := fun v : ℕ × ℕ => 1 / ((v.1 * v.2).totient : ℝ)
  let w := fun (v : ℕ × ℕ) (f : ℕ) => min (v.2 : ℝ) ((f : ℝ) / v.2.gcd v.1)
  have swap :
      (∑ v ∈ V, a v * ∑ f ∈ I.filter (fun d => d ∣ v.1 * v.2), w v f * P f) =
        ∑ f ∈ I, (∑ v ∈ V' f, a v * w v f) * P f := by
    simp_rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_mul, V']
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hd : f ∣ v.1 * v.2 <;> simp [hd, mul_assoc]
  rw [swap, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f hf
  apply mul_le_mul_of_nonneg_right _ (hP f)
  obtain ⟨hf₁, hf₂⟩ := Finset.mem_Icc.mp hf
  have hfpos : 0 < f := hF.trans_le hf₁
  have hfR : 0 < (f : ℝ) := by exact_mod_cast hfpos
  have hFR : 0 < (F : ℝ) := by exact_mod_cast hF
  have hGR : 0 < (G : ℝ) := by exact_mod_cast hG
  have hfr : (F : ℝ) ≤ f := by exact_mod_cast hf₁
  have hm : (∑ v ∈ V' f, a v) ≤ 4 * K / f :=
    dyadic_conductor_multiplicity hR hQ hfpos (V' f) K hK (by
      intro v hv
      obtain ⟨hv, hd⟩ := Finset.mem_filter.mp hv
      obtain ⟨hr, hq, _⟩ := hV v hv
      exact ⟨hr, hq, hd⟩) (by intro v hv; exact hweight v (Finset.mem_filter.mp hv).1)
  have hw (v) (hv : v ∈ V' f) :
      w v f ≤ min (2 * (Q : ℝ)) ((f : ℝ) / G) := by
    obtain ⟨_, hq, hg⟩ := hV v (Finset.mem_filter.mp hv).1
    exact min_le_min (by exact_mod_cast (Finset.mem_Icc.mp hq).2)
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hGR (by exact_mod_cast hg))
  have hmin : 0 ≤ min (2 * (Q : ℝ)) ((f : ℝ) / G) := by positivity
  calc
    _ ≤ ∑ v ∈ V' f, a v * min (2 * (Q : ℝ)) ((f : ℝ) / G) :=
      Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hw v hv) (by dsimp [a]; positivity)
    _ = (∑ v ∈ V' f, a v) * min (2 * (Q : ℝ)) ((f : ℝ) / G) := (Finset.sum_mul ..).symm
    _ ≤ (4 * K / f) * min (2 * (Q : ℝ)) ((f : ℝ) / G) := mul_le_mul_of_nonneg_right hm hmin
    _ ≤ _ := by
      rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 8 * K)]
      apply le_min
      · calc
          _ ≤ (4 * K / F) * (2 * Q) := mul_le_mul
            (div_le_div_of_nonneg_left (by positivity) hFR hfr) (min_le_left ..) hmin (by positivity)
          _ = _ := by ring
      · calc
          _ ≤ (4 * K / f) * ((f : ℝ) / G) := mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)
          _ = 4 * K * (1 / (G : ℝ)) := by field_simp
          _ ≤ _ := by nlinarith only [mul_nonneg hK (by positivity : 0 ≤ 1 / (G : ℝ))]

/-- The finite conductor decomposition followed by the hybrid large sieve. -/
theorem dyadic_band_hybrid_integral {R Q F G : ℕ} (hR : 0 < R) (hQ : 0 < Q)
    (hF : 0 < F) (hG : 0 < G) (V : Finset (ℕ × ℕ)) {K : ℝ} (hK : 0 ≤ K)
    (hV : ∀ v ∈ V, v.1 ∈ Finset.Icc R (2 * R) ∧ v.2 ∈ Finset.Icc Q (2 * Q) ∧ G ≤ v.2.gcd v.1)
    (hweight : ∀ v ∈ V, let m := v.1 * v.2
      (m.divisors.card : ℝ) * m ≤ K * m.totient)
    (M N : ℕ) (c : ℕ → ℂ) {T : ℝ} (hT : 0 ≤ T) :
    let P := fun f t => ∑ ψ ∈ primChars f, ‖charSum (fun k => c k * Ex ((k : ℝ) * t)) M N f ψ‖ ^ 2
    (∫ t in -T..T, ∑ v ∈ V, (1 / ((v.1 * v.2).totient : ℝ)) *
      ∑ f ∈ (Finset.Icc F (2 * F)).filter (fun d => d ∣ v.1 * v.2),
        min (v.2 : ℝ) ((f : ℝ) / v.2.gcd v.1) * P f t) ≤
      8 * K * (1 / (G : ℝ) + 8 * T * Q * F) *
        ∑ k ∈ Finset.Ico M (M + N), ‖c k‖ ^ 2 := by
  intro P
  let C := 8 * K * min ((Q : ℝ) / F) (1 / (G : ℝ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hPc (f : ℕ) : Continuous (P f) := by
    dsimp only [P, charSum]
    refine continuous_finsetSum _ fun ψ _ => Continuous.pow (Continuous.norm ?_) 2
    exact continuous_finsetSum _ fun k _ =>
      (continuous_const.mul (continuous_Ex.comp (continuous_const.mul continuous_id))).mul continuous_const
  have hPn (f : ℕ) (t : ℝ) : 0 ≤ P f t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbig (t : ℝ) : (∑ f ∈ Finset.Icc F (2*F), P f t) ≤ primitiveAdditiveEnergy M N (2*F) c t := by
    calc
      _ ≤ ∑ f ∈ Finset.Icc 1 (2*F), P f t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hF)
        exact fun f _ _ => hPn f t
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro f hf
        apply le_mul_of_one_le_left (hPn f t)
        have hf' : 0 < f := (Finset.mem_Icc.mp hf).1
        exact (one_le_div (by exact_mod_cast Nat.totient_pos.mpr hf')).mpr (by exact_mod_cast Nat.totient_le f)
  have hcont : Continuous (primitiveAdditiveEnergy M N (2*F) c) :=
    continuous_finsetSum _ fun f _ => continuous_const.mul (hPc f)
  have hrow (v : ℕ × ℕ) : Continuous (fun t : ℝ =>
      ∑ f ∈ (Finset.Icc F (2 * F)).filter (fun d => d ∣ v.1 * v.2),
        min (v.2 : ℝ) ((f : ℝ) / v.2.gcd v.1) * P f t) :=
    continuous_finsetSum _ fun f _ => continuous_const.mul (hPc f)
  calc
    _ ≤ ∫ t in -T..T, C * primitiveAdditiveEnergy M N (2 * F) c t := by
      apply intervalIntegral.integral_mono_on (by linarith)
      · apply Continuous.intervalIntegrable
        exact continuous_finsetSum _ fun v _ => continuous_const.mul (hrow v)
      · exact (continuous_const.mul hcont).intervalIntegrable _ _
      · intro t _
        exact (dyadic_conductor_band_reorder hR hQ hF hG V hK hV hweight (fun f => P f t)
          (fun f => hPn f t)).trans (mul_le_mul_of_nonneg_left (hbig t) hC)
    _ = C * ∫ t in -T..T, primitiveAdditiveEnergy M N (2 * F) c t :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ C * ((1 + 2 * T * ((2*F : ℕ) : ℝ)^2) * ∑ k ∈ Finset.Ico M (M+N), ‖c k‖^2) :=
      mul_le_mul_of_nonneg_left (primitive_additive_hybrid_large_sieve (by omega : 1 ≤ 2*F) M N c hT) hC
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      dsimp only [C]
      push_cast
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      let b := min ((Q : ℝ) / F) (1 / (G : ℝ))
      have h₁ : b ≤ 1 / (G : ℝ) := min_le_right ..
      have h₂ : b * F ≤ (Q : ℝ) := (le_div_iff₀ (by exact_mod_cast hF)).mp (min_le_left ..)
      have h := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 8 * T * (F : ℝ))
      change b * (1 + 2 * T * (2 * (F : ℝ)) ^ 2) ≤ _
      linarith only [h₁, h]

theorem mangoldt_coeff_energy_le {X : ℕ} (hX : 0 < X) :
    (∑ n ∈ Finset.Ico 0 X, ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ ^ 2) ≤
      X * (Real.log X) ^ 2 := by
  calc
    _ ≤ ∑ _n ∈ Finset.Ico 0 X, (Real.log X) ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      apply pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
      by_cases hn0 : n = 0
      · simp [hn0, Real.log_nonneg (by exact_mod_cast hX : (1 : ℝ) ≤ X)]
      · exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
          (by exact_mod_cast Nat.pos_of_ne_zero hn0)
          (by exact_mod_cast (Finset.mem_Ico.mp hn).2.le))
    _ = _ := by simp

/-- On one dyadic conductor band the common real frequency variable has
    interval length at most twice R times L divided by QX. Including the
    Jacobian bound 2R gives the two terms in the bad-arc estimate. -/
theorem dyadic_mangoldt_bad_arc_budget {R Q F G X : ℕ} (hR : 0 < R) (hQ : 0 < Q)
    (hF : 0 < F) (hG : 0 < G) (hX : 0 < X) (hFcap : F ≤ 4 * R * Q)
    (V : Finset (ℕ × ℕ)) {K L T : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (ht : T ≤ (R : ℝ) * L / ((Q : ℝ) * X))
    (hV : ∀ v ∈ V, v.1 ∈ Finset.Icc R (2 * R) ∧ v.2 ∈ Finset.Icc Q (2 * Q) ∧ G ≤ v.2.gcd v.1)
    (hweight : ∀ v ∈ V, let m := v.1 * v.2
      (m.divisors.card : ℝ) * m ≤ K * m.totient) :
    let P := fun f t => ∑ ψ ∈ primChars f,
      ‖charSum (fun k => (ArithmeticFunction.vonMangoldt k : ℂ) * Ex ((k : ℝ) * t)) 0 X f ψ‖ ^ 2
    (2 * (R : ℝ)) * (∫ t in -T..T, ∑ v ∈ V, (1 / ((v.1 * v.2).totient : ℝ)) *
      ∑ f ∈ (Finset.Icc F (2 * F)).filter (fun d => d ∣ v.1 * v.2),
        min (v.2 : ℝ) ((f : ℝ) / v.2.gcd v.1) * P f t) ≤
      16 * K * ((R : ℝ) * X / G + 32 * L * (R : ℝ)^3 * Q) * (Real.log X)^2 := by
  intro P
  have hQR : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hXR : 0 < (X : ℝ) := by exact_mod_cast hX
  have htX := (le_div_iff₀ (mul_pos hQR hXR)).mp ht
  have hcap : (F : ℝ) ≤ 4 * R * Q := by exact_mod_cast hFcap
  have hcoeff : (1 / (G : ℝ) + 8 * T * Q * F) * X ≤
      X / (G : ℝ) + 32 * L * (R : ℝ) ^ 2 * Q := by
    calc
      _ = X / (G : ℝ) + 8 * (T * (Q * (X : ℝ))) * F := by ring
      _ ≤ X / (G : ℝ) + 8 * (R * L) * (4 * R * Q) := by gcongr
      _ = _ := by ring
  have h₁ := dyadic_band_hybrid_integral hR hQ hF hG V hK hV hweight 0 X
    (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) hT
  rw [zero_add] at h₁
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 * (R : ℝ))).trans
  calc
    _ ≤ (2 * (R : ℝ)) * (8 * K * (1 / (G : ℝ) + 8 * T * Q * F) *
          (X * (Real.log X) ^ 2)) := by gcongr; exact mangoldt_coeff_energy_le hX
    _ = (16 * K * R) * ((1 / (G : ℝ) + 8 * T * Q * F) * X) * (Real.log X) ^ 2 := by ring
    _ ≤ (16 * K * R) * (X / (G : ℝ) + 32 * L * (R : ℝ)^2 * Q) * (Real.log X) ^ 2 := by gcongr
    _ = _ := by ring

/-- Every prime power contributing to the nonunit tail divides a single
    integer power of the modulus. Its divisor Mangoldt sum is an exact log. -/
theorem mangoldt_noncoprime_interval (M N m : ℕ) (hm : 0 < m) :
    (∑ n ∈ (Finset.Ico M (M + N)).filter (fun n => ¬ n.Coprime m), ArithmeticFunction.vonMangoldt n) ≤
      (Nat.log 2 (M + N) : ℝ) * Real.log m := by
  let S := (Finset.Ico M (M + N)).filter (fun n => ¬ n.Coprime m)
  let J := Nat.log 2 (M + N)
  have hsub : S.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0) ⊆ (m ^ J).divisors := by
    intro n hn
    obtain ⟨hnS, hΛ⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnI, hnBad⟩ := Finset.mem_filter.mp hnS
    obtain ⟨p, k, hp, _, hpk⟩ := (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    have hpm : p ∣ m := by
      by_contra h
      exact hnBad (hpk ▸ ((hp.coprime_iff_not_dvd).mpr h).pow_left k)
    have hk : k ≤ J := Nat.le_log_of_pow_le (by decide : 1 < 2)
      ((Nat.pow_le_pow_left hp.two_le k).trans (hpk ▸ (Finset.mem_Ico.mp hnI).2.le))
    rw [← hpk]
    exact Nat.mem_divisors.mpr ⟨(pow_dvd_pow_of_dvd hpm k).trans (pow_dvd_pow m hk), pow_ne_zero _ hm.ne'⟩
  calc
    _ = ∑ n ∈ S.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0), ArithmeticFunction.vonMangoldt n :=
      (Finset.sum_filter_ne_zero S).symm
    _ ≤ ∑ n ∈ (m ^ J).divisors, ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = _ := by rw [ArithmeticFunction.vonMangoldt_sum, Nat.cast_pow, Real.log_pow]

theorem induced_mangoldt_twist_error {m f : ℕ} [NeZero m] (hd : f ∣ m)
    (ψ : DirichletCharacter ℂ f) (M N : ℕ) (t : ℝ) :
    let c := fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ) * Ex ((k : ℝ) * t)
    ‖charSum c M N m (DirichletCharacter.changeLevel hd ψ) - charSum c M N f ψ‖ ≤
      (Nat.log 2 (M + N) : ℝ) * Real.log m := by
  intro c
  unfold charSum
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mangoldt_noncoprime_interval M N m (NeZero.pos m))
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro n _
  by_cases h : n.Coprime m
  · have he : DirichletCharacter.changeLevel hd ψ (n : ZMod m) = ψ (n : ZMod f) := by
      simpa only [Int.cast_natCast] using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd h.isCoprime
    simp [he, h]
  · have hzero := MulChar.map_nonunit (DirichletCharacter.changeLevel hd ψ) (mt (ZMod.isUnit_iff_coprime n m).mp h)
    simp only [hzero, mul_zero, zero_sub, norm_neg, ite_eq_left h]
    dsimp only [c]
    simp only [norm_mul, norm_Ex, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (ψ.norm_le_one _)

/-- Compression into unit residue classes recovers the inverse-character
    transform, since all missing residues already have character value zero. -/
theorem grouped_unit_character_sum {m : ℕ} [NeZero m] (M N : ℕ) (c : ℕ → ℂ)
    (χ : DirichletCharacter ℂ m) :
    (∑ x : (ZMod m)ˣ,
      (∑ n ∈ (Finset.Ico M (M + N)).filter (fun n : ℕ => (n : ZMod m) = x), c n) *
        star (χ (x : ZMod m))) = charSum c M N m χ⁻¹ := by
  let I := Finset.Ico M (M + N)
  let B := fun z : ZMod m => ∑ n ∈ I.filter (fun n : ℕ => (n : ZMod m) = z), c n
  calc
    _ = ∑ z : ZMod m, χ⁻¹ z * B z := by
      have hs := sum_units_eq_sum_residues χ⁻¹ B
      rw [show unitFintype m = (inferInstance : Fintype (ZMod m)ˣ) from Subsingleton.elim _ _] at hs
      simpa only [MulChar.star_apply', mul_comm, B, I] using hs
    _ = ∑ z : ZMod m, ∑ n ∈ I.filter (fun n : ℕ => (n : ZMod m) = z),
        c n * χ⁻¹ (n : ZMod m) := by
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [B]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [(Finset.mem_filter.mp hn).2, mul_comm]
    _ = _ := by
      simpa [I, charSum] using Finset.sum_fiberwise_eq_sum_filter I Finset.univ
        (fun n : ℕ => (n : ZMod m)) (fun n => c n * χ⁻¹ (n : ZMod m))

/-- The real numerator energy at a pair of positive moduli is controlled by
    the primitive additive character energies, plus the explicit nonunit tail. -/
theorem compressed_mangoldt_primitive_bound (r q M N : ℕ) [NeZero r] [NeZero q] (t : ℝ) :
    let m := r * q
    let c := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * Ex ((n : ℝ) * t)
    let F := fun x : (ZMod m)ˣ =>
      ∑ n ∈ (Finset.Ico M (M + N)).filter (fun n : ℕ => (n : ZMod m) = x), c n
    let b := fun x : (ZMod m)ˣ => (x.val.val : ZMod r)
    let k := fun x : (ZMod m)ˣ => ((x.val.val / r : ℕ) : ZMod q)
    let S := fun (a : ℕ) (j : ZMod r) => ∑ x ∈ Finset.univ.filter (fun x => b x = j),
      F x * ZMod.stdAddChar (k x * (a : ZMod q))
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ∑ j : ZMod r, ‖S a j‖ ^ 2) ≤
      (2 / (m.totient : ℝ)) * (∑ f ∈ m.divisors, min (q : ℝ) ((f : ℝ) / q.gcd r) *
        ∑ ψ ∈ primChars f, ‖charSum c M N f ψ‖ ^ 2) +
        2 * q * ((Nat.log 2 (M + N) : ℝ) * Real.log m) ^ 2 := by
  intro m c F b k S
  let : NeZero m := inferInstanceAs (NeZero (r * q))
  let w := fun f : ℕ => min (q : ℝ) ((f : ℝ) / q.gcd r)
  let W := fun χ : DirichletCharacter ℂ m => w χ.conductor * ‖charSum c M N m χ‖ ^ 2
  let E := (Nat.log 2 (M + N) : ℝ) * Real.log m
  have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast NeZero.pos m))
  have hcompr := compressed_numerator_bound r q F
  change _ ≤ (1 / (m.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ m,
    w χ.conductor * ‖∑ x : (ZMod m)ˣ, F x * star (χ (x : ZMod m))‖ ^ 2 at hcompr
  have hgroup (χ : DirichletCharacter ℂ m) :
      (∑ x : (ZMod m)ˣ, F x * star (χ (x : ZMod m))) = charSum c M N m χ⁻¹ :=
    grouped_unit_character_sum M N c χ
  simp_rw [hgroup] at hcompr
  have hinv : (∑ χ : DirichletCharacter ℂ m, w χ.conductor * ‖charSum c M N m χ⁻¹‖ ^ 2) =
      ∑ χ : DirichletCharacter ℂ m, W χ := by
    simpa only [W, Equiv.inv_apply, DirichletCharacter.conductor_inv] using
      Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ m)) W
  rw [hinv] at hcompr
  apply hcompr.trans
  let B := ∑ f ∈ m.divisors, w f * ∑ ψ ∈ primChars f, ‖charSum c M N f ψ‖ ^ 2
  have hsum : (∑ χ : DirichletCharacter ℂ m, (W χ - 2 * q * E ^ 2)) ≤ 2 * B := by
    have huniv : Finset.univ.filter (fun χ : DirichletCharacter ℂ m => χ.conductor ∈ m.divisors) =
        Finset.univ := Finset.filter_true_of_mem (fun χ _ =>
          Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne m⟩)
    rw [← huniv, sum_character_conductors_eq]
    dsimp only [B]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f hf
    have hd := Nat.dvd_of_mem_divisors hf
    rw [dite_eq_left hd, ← mul_assoc, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ψ hψ
    have hprim : ψ.conductor = f := (Finset.mem_filter.mp hψ).2
    simp only [W, DirichletCharacter.conductor_changeLevel, hprim]
    have herr := induced_mangoldt_twist_error hd ψ M N t
    change ‖charSum c M N m _ - charSum c M N f ψ‖ ≤ E at herr
    have hnorm := (norm_le_norm_sub_add (charSum c M N m (DirichletCharacter.changeLevel hd ψ))
      (charSum c M N f ψ)).trans (add_le_add_left herr _)
    have hsquare :
        ‖charSum c M N m (DirichletCharacter.changeLevel hd ψ)‖ ^ 2 ≤
          2 * ‖charSum c M N f ψ‖ ^ 2 + 2 * E ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      nlinarith only [hsq, sq_nonneg (E - ‖charSum c M N f ψ‖)]
    have hw₀ : 0 ≤ w f := by dsimp [w]; positivity
    have hmul := mul_le_mul_of_nonneg_left hsquare hw₀
    have hw := mul_le_mul_of_nonneg_right (show w f ≤ q from min_le_left ..) (sq_nonneg E)
    linarith only [hmul, hw]
  have hcard : Fintype.card (DirichletCharacter ℂ m) = m.totient :=
    Nat.card_eq_fintype_card.symm.trans (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at hsum
  have hphi : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  change 1 / (m.totient : ℝ) * _ ≤ 2 / (m.totient : ℝ) * B + 2 * q * E ^ 2
  field_simp
  linarith only [hsum]

noncomputable def primitiveMangoldtEnergy (X f : ℕ) (t : ℝ) : ℝ :=
  ∑ ψ ∈ primChars f,
    ‖charSum (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * Ex ((n : ℝ) * t)) 0 X f ψ‖ ^ 2

private theorem primitiveMangoldtEnergy_continuous (X f : ℕ) : Continuous (primitiveMangoldtEnergy X f) := by
  unfold primitiveMangoldtEnergy charSum
  refine continuous_finsetSum _ fun ψ _ => Continuous.pow (Continuous.norm ?_) 2
  exact continuous_finsetSum _ fun n _ =>
    (continuous_const.mul (continuous_Ex.comp (continuous_const.mul continuous_id))).mul continuous_const

noncomputable def dyadicMangoldtEnergy (X F : ℕ) (V : Finset (ℕ × ℕ)) (t : ℝ) : ℝ :=
  ∑ v ∈ V, (1 / ((v.1 * v.2).totient : ℝ)) *
    ∑ f ∈ (Finset.Icc F (2*F)).filter (fun d => d ∣ v.1 * v.2),
      min (v.2 : ℝ) ((f : ℝ) / v.2.gcd v.1) * primitiveMangoldtEnergy X f t

private theorem dyadicMangoldtEnergy_continuous (X F : ℕ) (V : Finset (ℕ × ℕ)) :
    Continuous (dyadicMangoldtEnergy X F V) := by
  have hrow (v : ℕ × ℕ) : Continuous (fun t : ℝ =>
      ∑ f ∈ (Finset.Icc F (2*F)).filter (fun d => d ∣ v.1 * v.2),
        min (v.2 : ℝ) ((f : ℝ) / v.2.gcd v.1) * primitiveMangoldtEnergy X f t) :=
    continuous_finsetSum _ fun f _ => continuous_const.mul (primitiveMangoldtEnergy_continuous X f)
  unfold dyadicMangoldtEnergy
  exact continuous_finsetSum _ fun v _ => continuous_const.mul (hrow v)

/-- Compressed numerator energy of the von Mangoldt coefficients supported
    on unit classes modulo the product. -/
noncomputable def unitMangoldtNumeratorEnergy (r q X : ℕ) (t : ℝ) : ℝ :=
  if h : r ≠ 0 ∧ q ≠ 0 then
    letI : NeZero r := ⟨h.1⟩
    letI : NeZero q := ⟨h.2⟩
    let m := r * q
    let c := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * Ex ((n : ℝ) * t)
    let F := fun x : (ZMod m)ˣ =>
      ∑ n ∈ (Finset.Ico 0 X).filter (fun n : ℕ => (n : ZMod m) = x), c n
    let b := fun x : (ZMod m)ˣ => (x.val.val : ZMod r)
    let k := fun x : (ZMod m)ˣ => ((x.val.val / r : ℕ) : ZMod q)
    ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ∑ j : ZMod r,
      ‖∑ x ∈ Finset.univ.filter (fun x => b x = j), F x * ZMod.stdAddChar (k x * (a : ZMod q))‖ ^ 2
  else 0

theorem unitMangoldtNumeratorEnergy_continuous (r q X : ℕ) : Continuous (unitMangoldtNumeratorEnergy r q X) := by
  unfold unitMangoldtNumeratorEnergy
  split
  · refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun j _ => Continuous.pow (Continuous.norm ?_) 2
    refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ continuous_const
    exact continuous_finsetSum _ fun n _ => continuous_const.mul
      (continuous_Ex.comp (continuous_const.mul continuous_id))
  · exact continuous_const

private theorem sum_divisors_le_dyadic {m D : ℕ} (hm : 0 < m) (hD : m ≤ D)
    (a : ℕ → ℝ) (ha : ∀ f, 0 ≤ a f) :
    (∑ f ∈ m.divisors, a f) ≤
      ∑ j ∈ Finset.range (Nat.log 2 D + 1),
        ∑ f ∈ (Finset.Icc (2^j) (2 * 2^j)).filter (fun f => f ∣ m), a f := by
  let J := Finset.range (Nat.log 2 D + 1)
  have hfilt : m.divisors.filter (fun f => Nat.log 2 f ∈ J) = m.divisors :=
    Finset.filter_true_of_mem (fun f hf => Finset.mem_range.mpr <| Nat.lt_succ_of_le <|
      Nat.log_mono_right ((Nat.divisor_le hf).trans hD))
  calc
    _ = ∑ j ∈ J, ∑ f ∈ m.divisors.filter (fun f => Nat.log 2 f = j), a f := by
      rw [Finset.sum_fiberwise_eq_sum_filter, hfilt]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun f _ _ => ha f)
      intro f hf
      obtain ⟨hf', hj⟩ := Finset.mem_filter.mp hf
      subst j
      have hfpos := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hf') hm
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨Nat.pow_log_le_self 2 hfpos.ne', ?_⟩, Nat.dvd_of_mem_divisors hf'⟩
      simpa [pow_succ'] using (Nat.lt_pow_of_log_lt (by decide : 1 < 2)
        (Nat.lt_succ_self (Nat.log 2 f))).le

/-- Sum over all the dyadic conductor bands of the selected pairs. -/
theorem total_unit_mangoldt_bad_arc_budget {R Q G X : ℕ} (hR : 0 < R) (hQ : 0 < Q)
    (hG : 0 < G) (hX : 0 < X)
    (V : Finset (ℕ × ℕ)) {K L T : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (ht : T ≤ (R : ℝ) * L / ((Q : ℝ) * X))
    (hV : ∀ v ∈ V, v.1 ∈ Finset.Icc R (2 * R) ∧ v.2 ∈ Finset.Icc Q (2 * Q) ∧ G ≤ v.2.gcd v.1)
    (hweight : ∀ v ∈ V, let m := v.1 * v.2
      (m.divisors.card : ℝ) * m ≤ K * m.totient) :
    let D := 4 * R * Q
    (2 * (R : ℝ)) * (∫ t in -T..T, ∑ v ∈ V, unitMangoldtNumeratorEnergy v.1 v.2 X t) ≤
      32 * K * (Nat.log 2 D + 1 : ℝ) *
          (R * (X : ℝ) / G + 32 * L * (R : ℝ)^3 * Q) * (Real.log X)^2 +
        16 * R * Q * V.card * T * ((Nat.log 2 X : ℝ) * Real.log D) ^ 2 := by
  intro D
  let J := Finset.range (Nat.log 2 D + 1)
  let E := (Nat.log 2 X : ℝ) * Real.log D
  let C := (V.card : ℝ) * (4 * Q * E^2)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hnon (f : ℕ) (t : ℝ) : 0 ≤ primitiveMangoldtEnergy X f t :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  let B := fun j : ℕ => dyadicMangoldtEnergy X (2^j) V
  have hBc (j : ℕ) : Continuous (B j) := dyadicMangoldtEnergy_continuous _ _ _
  have hpoint (t : ℝ) :
      (∑ v ∈ V, unitMangoldtNumeratorEnergy v.1 v.2 X t) ≤ 2 * ∑ j ∈ J, B j t + C := by
    let row := fun (v : ℕ × ℕ) (j : ℕ) =>
      (1 / ((v.1 * v.2).totient : ℝ)) * ∑ f ∈ (Finset.Icc (2^j) (2*2^j)).filter (fun f => f ∣ v.1 * v.2),
        min (v.2 : ℝ) ((f : ℝ) / v.2.gcd v.1) * primitiveMangoldtEnergy X f t
    have hvb (v : ℕ × ℕ) (hv : v ∈ V) :
        unitMangoldtNumeratorEnergy v.1 v.2 X t ≤ 2 * ∑ j ∈ J, row v j + 4 * Q * E ^ 2 := by
      obtain ⟨hrI, hqI, _⟩ := hV v hv
      obtain ⟨hrlo, hrhi⟩ := Finset.mem_Icc.mp hrI
      obtain ⟨hqlo, hqhi⟩ := Finset.mem_Icc.mp hqI
      have hr := hR.trans_le hrlo
      have hq := hQ.trans_le hqlo
      let : NeZero v.1 := ⟨hr.ne'⟩
      let : NeZero v.2 := ⟨hq.ne'⟩
      let m := v.1 * v.2
      have hm : 0 < m := Nat.mul_pos hr hq
      have hmD : m ≤ D := (Nat.mul_le_mul hrhi hqhi).trans_eq (by dsimp [D]; ring)
      have he : (Nat.log 2 X : ℝ) * Real.log m ≤ E := mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmD)) (Nat.cast_nonneg _)
      have he₀ : 0 ≤ (Nat.log 2 X : ℝ) * Real.log m :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hm))
      let a := fun f : ℕ => min (v.2 : ℝ) ((f : ℝ) / v.2.gcd v.1) * primitiveMangoldtEnergy X f t
      have hall := sum_divisors_le_dyadic hm hmD a (fun f => mul_nonneg (by positivity) (hnon f t))
      have hh := compressed_mangoldt_primitive_bound v.1 v.2 0 X t
      simp only [zero_add] at hh
      rw [unitMangoldtNumeratorEnergy, dite_eq_left ⟨hr.ne', hq.ne'⟩]
      apply hh.trans
      change (2 / (m.totient : ℝ)) * (∑ f ∈ m.divisors, a f) + _ ≤ _
      apply add_le_add
      · apply (mul_le_mul_of_nonneg_left hall (by positivity : 0 ≤ 2 / (m.totient : ℝ))).trans_eq
        dsimp only [row]
        rw [← Finset.mul_sum]
        ring
      · apply mul_le_mul _ (pow_le_pow_left₀ he₀ he 2) (sq_nonneg _) (by positivity)
        have hu : (v.2 : ℝ) ≤ 2 * Q := by exact_mod_cast hqhi
        linarith
    calc
      _ ≤ ∑ v ∈ V, (2 * ∑ j ∈ J, row v j + 4 * Q * E^2) := Finset.sum_le_sum hvb
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_const, nsmul_eq_mul]
        rfl
  have hs : Continuous (fun t : ℝ => ∑ v ∈ V, unitMangoldtNumeratorEnergy v.1 v.2 X t) :=
    continuous_finsetSum _ fun v _ => unitMangoldtNumeratorEnergy_continuous _ _ _
  have hBsum : Continuous (fun t : ℝ => ∑ j ∈ J, B j t) := continuous_finsetSum _ fun j _ => hBc j
  have hmaj : Continuous (fun t : ℝ => 2 * ∑ j ∈ J, B j t + C) :=
    (continuous_const.mul hBsum).add continuous_const
  have hi : (∫ t in -T..T, ∑ v ∈ V, unitMangoldtNumeratorEnergy v.1 v.2 X t) ≤
      ∫ t in -T..T, (2 * ∑ j ∈ J, B j t + C) :=
    intervalIntegral.integral_mono_on (by linarith : -T ≤ T) (hs.intervalIntegrable _ _)
      (hmaj.intervalIntegrable _ _) (fun t _ => hpoint t)
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * (R : ℝ))).trans
  have hleft : IntervalIntegrable (fun t : ℝ => 2 * ∑ j ∈ J, B j t) volume (-T) T :=
    (continuous_const.mul hBsum).intervalIntegrable _ _
  have hright : IntervalIntegrable (fun _ : ℝ => C) volume (-T) T := continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hleft hright, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun j _ => (hBc j).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul]
  let H := 16 * K * (R * (X : ℝ) / G + 32 * L * (R : ℝ)^3 * Q) * (Real.log X)^2
  have hsum : (∑ j ∈ J, (2 * (R : ℝ)) * ∫ t in -T..T, B j t) ≤ (J.card : ℝ) * H := by
    calc
      _ ≤ ∑ _j ∈ J, H := by
        apply Finset.sum_le_sum
        intro j hj
        exact dyadic_mangoldt_bad_arc_budget hR hQ (pow_pos (by decide) _) hG hX
          (Nat.pow_le_of_le_log hDpos.ne' (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
          V hK hL hT ht hV hweight
      _ = _ := by simp
  rw [← Finset.mul_sum] at hsum
  have hcard : (J.card : ℝ) = Nat.log 2 D + 1 := by simp [J]
  rw [hcard] at hsum
  dsimp only [H] at hsum
  dsimp only [C, E]
  linarith only [hsum]

private theorem nat_residue_coordinates (r q n : ℕ) [NeZero r] [NeZero q] :
    (((n : ZMod (r * q)).val : ℕ) : ZMod r) = n ∧
      (((n : ZMod (r * q)).val / r : ℕ) : ZMod q) = ((n / r : ℕ) : ZMod q) := by
  let v := (n : ZMod (r * q)).val
  let z := n / (r * q) * q
  have he : v + r * z = n := calc
    _ = n % (r*q) + (r*q) * (n / (r*q)) := by
      dsimp only [v, z]
      rw [ZMod.val_natCast]
      ring
    _ = n := Nat.mod_add_div n (r*q)
  constructor
  · calc
      (v : ZMod r) = ((v + r * z : ℕ) : ZMod r) := by simp
      _ = _ := congrArg (fun u : ℕ => (u : ZMod r)) he
  · calc
      ((v / r : ℕ) : ZMod q) = ((v / r + z : ℕ) : ZMod q) := by simp [z]
      _ = _ := by rw [← Nat.add_mul_div_left v z (NeZero.pos r), he]

/-- Regroup the masked coefficients before taking the numerator square. -/
private theorem grouped_reduced_numerator (r q : ℕ) [NeZero r] [NeZero q]
    (I : Finset ℕ) (w : ℕ → ℂ) (a : ℕ) (b : ZMod r) :
    (∑ x ∈ (Finset.univ : Finset (ZMod (r*q))ˣ).filter (fun x => (x.val.val : ZMod r) = b),
      (∑ n ∈ I.filter (fun n : ℕ => (n : ZMod (r*q)) = x), w n) *
        ZMod.stdAddChar (((x.val.val / r : ℕ) : ZMod q) * (a : ZMod q))) =
      ∑ n ∈ (I.filter (fun n => n.Coprime (r*q))).filter (fun n : ℕ => (n : ZMod r) = b),
        w n * ZMod.stdAddChar (((n / r : ℕ) : ZMod q) * (a : ZMod q)) := by
  let m := r*q
  let Z := (Finset.univ : Finset (ZMod m)).filter (fun z => IsUnit z ∧ (z.val : ZMod r) = b)
  let phase := fun n : ℕ => ZMod.stdAddChar (((n / r : ℕ) : ZMod q) * (a : ZMod q))
  calc
    _ = ∑ z ∈ Z, (∑ n ∈ I.filter (fun n : ℕ => (n : ZMod m) = z), w n) * phase z.val := by
      refine Finset.sum_bij (fun x _ => (x : ZMod m)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isUnit, (Finset.mem_filter.mp hx).2⟩
      · exact fun _ _ _ _ h => Units.ext h
      · intro z hz
        obtain ⟨_, ⟨u, hu⟩, hb⟩ := Finset.mem_filter.mp hz
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ hb⟩, hu⟩
    _ = ∑ z ∈ Z, ∑ n ∈ I.filter (fun n : ℕ => (n : ZMod m) = z), w n * phase n := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n hn
      have hz := (Finset.mem_filter.mp hn).2
      have hk := (nat_residue_coordinates r q n).2
      rw [← hz]
      simp only [phase, hk]
    _ = ∑ n ∈ I.filter (fun n : ℕ => (n : ZMod m) ∈ Z), w n * phase n :=
      Finset.sum_fiberwise_eq_sum_filter I Z (fun n : ℕ => (n : ZMod m)) _
    _ = _ := by
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext n
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z, ZMod.isUnit_iff_coprime, m,
        (nat_residue_coordinates r q n).1, and_assoc]

private theorem numerator_energy_split {ι A B : Type*} [Fintype B] [DecidableEq B]
    (I : Finset ι) (aS : Finset A) (row : ι → B) (P : ι → Prop) [DecidablePred P]
    (w : A → ι → ℂ) (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i) (hw : ∀ a i, ‖w a i‖ ≤ l i) :
    (∑ a ∈ aS, ∑ b : B, ‖∑ i ∈ I.filter (fun i => row i = b), w a i‖^2) ≤
      2 * (∑ a ∈ aS, ∑ b : B, ‖∑ i ∈ (I.filter P).filter (fun i => row i = b), w a i‖^2) +
        2 * aS.card * (∑ i ∈ I.filter (fun i => ¬ P i), l i)^2 := by
  let G := fun b => (I.filter P).filter (fun i => row i = b)
  let D := fun b => (I.filter (fun i => ¬ P i)).filter (fun i => row i = b)
  let d := fun b => ∑ i ∈ D b, l i
  have hd (b : B) : 0 ≤ d b := Finset.sum_nonneg fun i _ => hl i
  have hrow (b : B) (a : A) :
      (∑ i ∈ I.filter (fun i => row i = b), w a i) = (∑ i ∈ G b, w a i) + ∑ i ∈ D b, w a i := by
    have h₁ : (I.filter (fun i => row i = b)).filter P = G b := by ext; simp [G, and_comm, and_left_comm]
    have h₂ : (I.filter (fun i => row i = b)).filter (fun i => ¬ P i) = D b := by ext; simp [D, and_comm, and_left_comm]
    rw [← h₁, ← h₂, Finset.sum_filter_add_sum_filter_not]
  have htotal : (∑ b : B, d b ^ 2) ≤ (∑ i ∈ I.filter (fun i => ¬ P i), l i)^2 := by
    have hsum : ∑ b : B, d b = ∑ i ∈ I.filter (fun i => ¬ P i), l i := by
      simpa [d, D] using Finset.sum_fiberwise_eq_sum_filter (I.filter (fun i => ¬ P i)) Finset.univ row l
    rw [← hsum]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun b _ => hd b)
  have hterm (a : A) (b : B) :
      ‖∑ i ∈ I.filter (fun i => row i = b), w a i‖ ^ 2 ≤
        2 * ‖∑ i ∈ G b, w a i‖ ^ 2 + 2 * d b ^ 2 := by
    rw [hrow]
    have hbad : ‖∑ i ∈ D b, w a i‖ ≤ d b := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hw a i)
    have hn := (norm_add_le (∑ i ∈ G b, w a i) (∑ i ∈ D b, w a i)).trans
      (add_le_add le_rfl hbad)
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith only [hs, sq_nonneg (‖∑ i ∈ G b, w a i‖ - d b)]
  calc
    _ ≤ ∑ a ∈ aS, ∑ b : B, (2 * ‖∑ i ∈ G b, w a i‖^2 + 2 * d b^2) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum (fun b _ => hterm a b)
    _ = 2 * (∑ a ∈ aS, ∑ b : B, ‖∑ i ∈ G b, w a i‖^2) + 2 * aS.card * ∑ b : B, d b^2 := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left htotal (by positivity))

noncomputable def mangoldtNumeratorRow (r q X a : ℕ) [NeZero q] (b : ZMod r) (t : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Ico 0 X).filter (fun n : ℕ => (n : ZMod r) = b),
    ((ArithmeticFunction.vonMangoldt n : ℂ) * Ex ((n : ℝ) * t)) *
      ZMod.stdAddChar (((n / r : ℕ) : ZMod q) * (a : ZMod q))

private theorem mangoldtNumeratorRow_continuous (r q X a : ℕ) [NeZero q] (b : ZMod r) :
    Continuous (mangoldtNumeratorRow r q X a b) := by
  unfold mangoldtNumeratorRow
  exact continuous_finsetSum _ fun n _ =>
    (continuous_const.mul (continuous_Ex.comp (continuous_const.mul continuous_id))).mul continuous_const

noncomputable def mangoldtNumeratorEnergy (r q X : ℕ) (t : ℝ) : ℝ :=
  if h : r ≠ 0 ∧ q ≠ 0 then
    letI : NeZero r := ⟨h.1⟩
    letI : NeZero q := ⟨h.2⟩
    ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ∑ b : ZMod r, ‖mangoldtNumeratorRow r q X a b t‖^2
  else 0

theorem mangoldtNumeratorEnergy_continuous (r q X : ℕ) : Continuous (mangoldtNumeratorEnergy r q X) := by
  unfold mangoldtNumeratorEnergy
  split
  next h =>
    let : NeZero q := ⟨h.2⟩
    let : NeZero r := ⟨h.1⟩
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((mangoldtNumeratorRow_continuous r q X a b).norm).pow 2
  next => exact continuous_const

/-- Removing all nonunit coefficients costs a single square of their total
    mass per numerator, including when that mass is uneven across classes. -/
theorem mangoldtNumeratorEnergy_le_unit (r q X : ℕ) (hr : 0 < r) (hq : 0 < q) (t : ℝ) :
    mangoldtNumeratorEnergy r q X t ≤ 2 * unitMangoldtNumeratorEnergy r q X t +
      2 * q * ((Nat.log 2 X : ℝ) * Real.log (r*q : ℕ)) ^ 2 := by
  let : NeZero r := ⟨hr.ne'⟩
  let : NeZero q := ⟨hq.ne'⟩
  let I := Finset.Ico 0 X
  let A := (Finset.range q).filter (fun a => a.Coprime q)
  let c := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * Ex ((n : ℝ) * t)
  let w := fun (a n : ℕ) => c n * ZMod.stdAddChar (((n / r : ℕ) : ZMod q) * (a : ZMod q))
  have hw (a n : ℕ) : ‖w a n‖ ≤ ArithmeticFunction.vonMangoldt n := by
    simp only [w, c, norm_mul, norm_Ex, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, le_rfl]
  have hs := numerator_energy_split I A (fun n : ℕ => (n : ZMod r)) (fun n => n.Coprime (r*q))
    w ArithmeticFunction.vonMangoldt (fun _ => ArithmeticFunction.vonMangoldt_nonneg) hw
  rw [mangoldtNumeratorEnergy, dite_eq_left ⟨hr.ne', hq.ne'⟩]
  apply hs.trans
  apply add_le_add
  · apply le_of_eq
    congr 1
    unfold unitMangoldtNumeratorEnergy
    rw [dite_eq_left ⟨hr.ne', hq.ne'⟩]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact congrArg (fun z : ℂ => ‖z‖^2) (grouped_reduced_numerator r q I c a b).symm
  · have ha : (A.card : ℝ) ≤ q := by exact_mod_cast (Finset.card_filter_le ..).trans_eq (Finset.card_range q)
    have he := mangoldt_noncoprime_interval 0 X (r*q) (Nat.mul_pos hr hq)
    rw [zero_add] at he
    exact mul_le_mul (by linarith only [ha]) (pow_le_pow_left₀
      (Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)) he 2) (sq_nonneg _) (by positivity)

theorem total_mangoldt_numerator_budget {R Q G X : ℕ} (hR : 0 < R) (hQ : 0 < Q)
    (hG : 0 < G) (hX : 0 < X)
    (V : Finset (ℕ × ℕ)) {K L T : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (ht : T ≤ (R : ℝ) * L / ((Q : ℝ) * X))
    (hV : ∀ v ∈ V, v.1 ∈ Finset.Icc R (2 * R) ∧ v.2 ∈ Finset.Icc Q (2 * Q) ∧ G ≤ v.2.gcd v.1)
    (hweight : ∀ v ∈ V, let m := v.1 * v.2
      (m.divisors.card : ℝ) * m ≤ K * m.totient) :
    let D := 4 * R * Q
    (2 * (R : ℝ)) * (∫ t in -T..T, ∑ v ∈ V, mangoldtNumeratorEnergy v.1 v.2 X t) ≤
      64 * K * (Nat.log 2 D + 1 : ℝ) *
          (R * (X : ℝ) / G + 32 * L * (R : ℝ)^3 * Q) * (Real.log X)^2 +
        48 * R * Q * V.card * T * ((Nat.log 2 X : ℝ) * Real.log D)^2 := by
  intro D
  let E := (Nat.log 2 X : ℝ) * Real.log D
  let C := (V.card : ℝ) * (4 * Q * E ^ 2)
  let g := fun t : ℝ => ∑ v ∈ V, unitMangoldtNumeratorEnergy v.1 v.2 X t
  let f := fun t : ℝ => ∑ v ∈ V, mangoldtNumeratorEnergy v.1 v.2 X t
  have hg : Continuous g := continuous_finsetSum _ fun v _ => unitMangoldtNumeratorEnergy_continuous _ _ _
  have hf : Continuous f := continuous_finsetSum _ fun v _ => mangoldtNumeratorEnergy_continuous _ _ _
  have hmaj : Continuous (fun t : ℝ => 2 * g t + C) := (continuous_const.mul hg).add continuous_const
  have hpt (t : ℝ) : f t ≤ 2 * g t + C := by
    calc
      _ ≤ ∑ v ∈ V, (2 * unitMangoldtNumeratorEnergy v.1 v.2 X t + 4 * Q * E^2) := by
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨hrI, hqI, _⟩ := hV v hv
        obtain ⟨hrlo, hrhi⟩ := Finset.mem_Icc.mp hrI
        obtain ⟨hqlo, hqhi⟩ := Finset.mem_Icc.mp hqI
        have hm := Nat.mul_pos (hR.trans_le hrlo) (hQ.trans_le hqlo)
        have hmD : v.1 * v.2 ≤ D := (Nat.mul_le_mul hrhi hqhi).trans_eq (by dsimp [D]; ring)
        have he : (Nat.log 2 X : ℝ) * Real.log (v.1 * v.2 : ℕ) ≤ E := mul_le_mul_of_nonneg_left
          (Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmD)) (Nat.cast_nonneg _)
        have he₀ : 0 ≤ (Nat.log 2 X : ℝ) * Real.log (v.1 * v.2 : ℕ) :=
          mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hm))
        apply (mangoldtNumeratorEnergy_le_unit _ _ _ (hR.trans_le hrlo) (hQ.trans_le hqlo) t).trans
        apply add_le_add le_rfl
        apply mul_le_mul _ (pow_le_pow_left₀ he₀ he 2) (sq_nonneg _) (by positivity)
        have hu : (v.2 : ℝ) ≤ 2 * Q := by exact_mod_cast hqhi
        linarith
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp only [Finset.sum_const, nsmul_eq_mul]; rfl
  have hi : (∫ t in -T..T, f t) ≤ ∫ t in -T..T, (2 * g t + C) :=
    intervalIntegral.integral_mono_on (by linarith : -T ≤ T) (hf.intervalIntegrable _ _)
      (hmaj.intervalIntegrable _ _) (fun t _ => hpt t)
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * (R : ℝ))).trans
  have hleft : IntervalIntegrable (fun t : ℝ => 2 * g t) volume (-T) T :=
    (continuous_const.mul hg).intervalIntegrable _ _
  have hright : IntervalIntegrable (fun _ : ℝ => C) volume (-T) T := continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hleft hright, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul]
  have hu := total_unit_mangoldt_bad_arc_budget hR hQ hG hX V hK hL hT ht hV hweight
  change 2 * (R : ℝ) * (∫ t in -T..T, g t) ≤ 32 * K * (Nat.log 2 D + 1 : ℝ) *
    (R * (X : ℝ) / G + 32 * L * (R : ℝ)^3 * Q) * (Real.log X)^2 +
    16 * R * Q * V.card * T * E^2 at hu
  dsimp only [C]
  change _ ≤ 64 * K * (Nat.log 2 D + 1 : ℝ) * _ * _ + 48 * R * Q * V.card * T * E^2
  linarith only [hu]

/-- Exponential sum in the integer coordinate of a residue class. -/
noncomputable def progressionMangoldtSum (r X : ℕ) (b : ZMod r) (α : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Ico 0 X).filter (fun n : ℕ => (n : ZMod r) = b),
    (ArithmeticFunction.vonMangoldt n : ℂ) * Ex (((n / r : ℕ) : ℝ) * α)

private theorem rational_phase_eq_Ex {q : ℕ} [NeZero q] (k a : ℕ) :
    ZMod.stdAddChar ((k : ZMod q) * (a : ZMod q)) = Ex ((k : ℝ) * a / q) := by
  rw [show (k : ZMod q) * (a : ZMod q) = (((k * a : ℕ) : ℤ) : ZMod q) by push_cast; rfl,
    ZMod.stdAddChar_coe]
  unfold Ex
  congr 1
  push_cast
  ring

theorem progressionMangoldtSum_at_rational (r q X a : ℕ) [NeZero r] [NeZero q] (b : ZMod r) (t : ℝ) :
    ‖progressionMangoldtSum r X b ((r : ℝ) * t + a / q)‖ =
      ‖mangoldtNumeratorRow r q X a b t‖ := by
  have he : progressionMangoldtSum r X b ((r : ℝ) * t + a / q) =
      Ex (-(b.val : ℝ) * t) * mangoldtNumeratorRow r q X a b t := by
    unfold progressionMangoldtSum mangoldtNumeratorRow
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hb := (Finset.mem_filter.mp hn).2
    have hv : n % r = b.val := by simpa only [ZMod.val_natCast] using congrArg ZMod.val hb
    have hnat : n = r * (n / r) + b.val := by rw [← hv, Nat.div_add_mod]
    have hreal : (n : ℝ) = (r : ℝ) * (n / r : ℕ) + b.val := by exact_mod_cast hnat
    have hphase : ((n / r : ℕ) : ℝ) * ((r : ℝ) * t + a / q) =
        -(b.val : ℝ) * t + ((n : ℝ) * t + ((n / r : ℕ) : ℝ) * a / q) := by
      linear_combination -t * hreal
    rw [hphase, Ex_add, Ex_add, rational_phase_eq_Ex]
    ring
  rw [he, norm_mul, norm_Ex, one_mul]

/-- Sum of the real-frequency integrals around the reduced fractions at one
    denominator, including every residue class of the sieve modulus. -/
noncomputable def progressionRationalWindows (r q X : ℕ) (T : ℝ) : ℝ :=
  if h : r ≠ 0 ∧ q ≠ 0 then
    letI : NeZero r := ⟨h.1⟩
    ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ∑ b : ZMod r,
      ∫ α in ((a : ℝ) / q - r * T)..((a : ℝ) / q + r * T), ‖progressionMangoldtSum r X b α‖^2
  else 0

set_option maxHeartbeats 500000 in
/-- Exact Jacobian on changing from the progression frequency to the common
    additive twist. No remainder from nonunits is hidden in this identity. -/
theorem progressionRationalWindows_eq (r q X : ℕ) (hr : 0 < r) (hq : 0 < q) (T : ℝ) :
    progressionRationalWindows r q X T = r * ∫ t in -T..T, mangoldtNumeratorEnergy r q X t := by
  let : NeZero r := ⟨hr.ne'⟩
  let : NeZero q := ⟨hq.ne'⟩
  let A := (Finset.range q).filter (fun a => a.Coprime q)
  have hc (a : ℕ) : Continuous (fun t : ℝ => ∑ b : ZMod r, ‖mangoldtNumeratorRow r q X a b t‖^2) :=
    continuous_finsetSum _ fun b _ => (mangoldtNumeratorRow_continuous r q X a b).norm.pow 2
  unfold progressionRationalWindows mangoldtNumeratorEnergy
  simp only [dite_eq_left (show r ≠ 0 ∧ q ≠ 0 from ⟨hr.ne', hq.ne'⟩)]
  rw [intervalIntegral.integral_finsetSum (s := A) (fun a _ => (hc a).intervalIntegrable _ _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hrow (b : ZMod r) : IntervalIntegrable (fun t : ℝ => ‖mangoldtNumeratorRow r q X a b t‖^2) volume (-T) T :=
    ((mangoldtNumeratorRow_continuous r q X a b).norm.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ) (fun b _ => hrow b),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have h := intervalIntegral.smul_integral_comp_mul_add (fun α : ℝ => ‖progressionMangoldtSum r X b α‖^2)
    (a := -T) (b := T) (r : ℝ) ((a : ℝ) / q)
  rw [smul_eq_mul, show (r : ℝ) * -T + a / q = a / q - r * T by ring,
    show (r : ℝ) * T + a / q = a / q + r * T by ring] at h
  rw [← h]
  apply congrArg (fun u : ℝ => (r : ℝ) * u)
  exact intervalIntegral.integral_congr fun t _ => congrArg (fun z : ℝ => z^2)
    (progressionMangoldtSum_at_rational r q X a b t)

/-- Bad arc bound in the progression frequency itself. Each selected pair
    can have its own half-width after rescaling by the sieve modulus. -/
theorem total_progression_rational_windows {R Q G X : ℕ} (hR : 0 < R) (hQ : 0 < Q)
    (hG : 0 < G) (hX : 0 < X) (V : Finset (ℕ × ℕ))
    {K L T : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (ht : T ≤ (R : ℝ) * L / ((Q : ℝ) * X))
    (hV : ∀ v ∈ V, v.1 ∈ Finset.Icc R (2 * R) ∧ v.2 ∈ Finset.Icc Q (2 * Q) ∧ G ≤ v.2.gcd v.1)
    (hweight : ∀ v ∈ V, let m := v.1 * v.2
      (m.divisors.card : ℝ) * m ≤ K * m.totient)
    (W : ℕ × ℕ → ℝ) (hW : ∀ v ∈ V, 0 ≤ W v ∧ W v ≤ T) :
    let D := 4 * R * Q
    (∑ v ∈ V, progressionRationalWindows v.1 v.2 X (W v)) ≤
      64 * K * (Nat.log 2 D + 1 : ℝ) *
          (R * (X : ℝ) / G + 32 * L * (R : ℝ)^3 * Q) * (Real.log X)^2 +
        48 * R * Q * V.card * T * ((Nat.log 2 X : ℝ) * Real.log D)^2 := by
  intro D
  apply le_trans _ (total_mangoldt_numerator_budget hR hQ hG hX V hK hL hT ht hV hweight)
  rw [intervalIntegral.integral_finsetSum (fun v _ => (mangoldtNumeratorEnergy_continuous v.1 v.2 X).intervalIntegrable _ _),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨hrI, hqI, _⟩ := hV v hv
  obtain ⟨h₀, hT'⟩ := hW v hv
  have hr := hR.trans_le (Finset.mem_Icc.mp hrI).1
  have hq := hQ.trans_le (Finset.mem_Icc.mp hqI).1
  have hpos (t : ℝ) : 0 ≤ mangoldtNumeratorEnergy v.1 v.2 X t := by
    unfold mangoldtNumeratorEnergy
    rw [dite_eq_left ⟨hr.ne', hq.ne'⟩]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [progressionRationalWindows_eq _ _ _ hr hq]
  apply mul_le_mul (by exact_mod_cast (Finset.mem_Icc.mp hrI).2) _
    (intervalIntegral.integral_nonneg_of_forall (by linarith) hpos) (by positivity)
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) hT'
    (ae_of_all _ hpos) ((mangoldtNumeratorEnergy_continuous v.1 v.2 X).intervalIntegrable _ _)

end

/-! ## Divisor weights on the resonant moduli -/

section

theorem modulus_le_divisor_count_mul_totient {m : ℕ} (hm : 0 < m) :
    m ≤ m.divisors.card * m.totient := by
  calc
    m = ∑ d ∈ m.divisors, d.totient := (Nat.sum_totient m).symm
    _ ≤ ∑ _d ∈ m.divisors, m.totient := by
      exact Finset.sum_le_sum fun d hd => Nat.le_of_dvd (Nat.totient_pos.mpr hm)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by simp

private theorem divisor_count_mul_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  let Z := a.divisors ×ˢ b.divisors
  have hsub : (a*b).divisors ⊆ Z.image (fun z => z.1 * z.2) := by
    intro x hx
    obtain ⟨u, v, hu, hv, he⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hx)
    exact Finset.mem_image.mpr ⟨(u,v), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hu, ha.ne'⟩, Nat.mem_divisors.mpr ⟨hv, hb.ne'⟩⟩, he⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_product ..))

private theorem divisor_count_le_value (n : ℕ) : n.divisors.card ≤ n := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  simpa using Finset.card_le_card hsub

/-- The divisor weight needed on the resonance band depends only on the
    divisor count of the sieve modulus and the complementary denominator. -/
theorem resonance_divisor_cost {r q : ℕ} (hr : 0 < r) (hq : 0 < q) :
    let m := r*q
    (m.divisors.card : ℝ) * m ≤
      (r.divisors.card : ℝ)^4 * ((q / q.gcd r : ℕ) : ℝ)^2 * m.totient := by
  intro m
  have hg : 0 < q.gcd r := Nat.gcd_pos_of_pos_left _ hq
  let g := q.gcd r
  have hgd : g ∣ q := Nat.gcd_dvd_left _ _
  have hv : 0 < q / g := Nat.div_pos (Nat.le_of_dvd hq hgd) hg
  have hqeq : g * (q / g) = q := Nat.mul_div_cancel' hgd
  have hτg : g.divisors.card ≤ r.divisors.card :=
    Finset.card_le_card (Nat.divisors_subset_of_dvd hr.ne' (Nat.gcd_dvd_right _ _))
  have hτq : q.divisors.card ≤ r.divisors.card * (q / g) := calc
    _ = (g * (q/g)).divisors.card := congrArg (fun n : ℕ => n.divisors.card) hqeq.symm
    _ ≤ g.divisors.card * (q/g).divisors.card := divisor_count_mul_le hg hv
    _ ≤ _ := Nat.mul_le_mul hτg (divisor_count_le_value _)
  have hτm : m.divisors.card ≤ r.divisors.card^2 * (q/g) := calc
    _ ≤ r.divisors.card * q.divisors.card := divisor_count_mul_le hr hq
    _ ≤ r.divisors.card * (r.divisors.card * (q / g)) := Nat.mul_le_mul_left _ hτq
    _ = _ := by ring
  have hbase := modulus_le_divisor_count_mul_totient (Nat.mul_pos hr hq)
  have hnat : m.divisors.card * m ≤ r.divisors.card^4 * (q / g)^2 * m.totient := calc
    _ ≤ m.divisors.card * (m.divisors.card * m.totient) := Nat.mul_le_mul_left _ hbase
    _ = m.divisors.card ^ 2 * m.totient := by ring
    _ ≤ (r.divisors.card^2 * (q/g))^2 * m.totient := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hτm 2)
    _ = _ := by ring
  exact_mod_cast hnat

end

/-! ## Vaughan sums in the compressed progressions -/

section

open OAI.Problem337
open OAI.Problem337.VaughanBilinear

private theorem progression_phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simpa only [HyperbolaCorrelation.phase_eq_vaughan] using HyperbolaCorrelation.phase_add x y

private theorem range_prefix_of_downward (H : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ i j, i ≤ j → P j → P i) :
    ∃ d ≤ H, (Finset.range H).filter P = Finset.range d := by
  induction H with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ H ih =>
    by_cases h : P H
    · refine ⟨H+1, le_rfl, ?_⟩
      exact Finset.filter_true_of_mem fun i hi => hP i H (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) h
    · obtain ⟨d, hd, he⟩ := ih
      exact ⟨d, hd.trans (Nat.le_succ _), by simp [Finset.range_add_one, Finset.filter_insert, h, he]⟩

/-- A Type I sum along one chosen class of the second variable in each row.
    The extra point in each row accounts for rounding a progression endpoint. -/
theorem progression_typeI {r : ℕ} (hr : 0 < r) (α : ℝ) (a : ℤ) (q : ℕ)
    (hq : 0 < q) (ha : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2)
    (A : ℕ) (Y : ℝ) (hY : 0 ≤ Y) (c : ℕ → ℂ) (offset len : ℕ → ℕ)
    (hc : ∀ m ∈ Finset.Ioc 0 A, ‖c m‖ ≤ 1)
    (hlen : ∀ m ∈ Finset.Ioc 0 A, (len m : ℝ) ≤ Y / m + 1) :
    ‖∑ m ∈ Finset.Ioc 0 A, c m * ∑ k ∈ Finset.range (len m),
      phase (α * m * ((offset m + r * k : ℕ) : ℝ) / r)‖ ≤
      A + 8 * ((A : ℝ) + q) * (1 + Real.log (2 * q)) +
        (4 * Y / q) * (1 + Real.log ((A : ℝ) + 1)) := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  let cost := fun m : ℕ => RationalPhaseSpacing.truncatedInv (Y / m)
    (RationalPhaseSpacing.intDistance (α * m))
  have hrow (m : ℕ) (hm : m ∈ Finset.Ioc 0 A) :
      ‖c m * ∑ k ∈ Finset.range (len m), phase (α * m * ((offset m + r * k : ℕ) : ℝ) / r)‖
        ≤ 1 + cost m := by
    have splitPhase (k : ℕ) :
        phase (α * m * ((offset m + r * k : ℕ) : ℝ) / r) =
          phase (α * m * offset m / r) * phase ((α * m) * k) := by
      rw [← progression_phase_add]
      congr 1
      push_cast
      field_simp [hr']
    simp_rw [splitPhase]
    rw [← Finset.mul_sum, norm_mul, norm_mul, norm_phase, one_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hc m hm)).trans
    apply ((phase_sum_le_geometricBound _ _).trans (geometricBound_le_truncatedInv _ _)).trans
    dsimp only [cost]
    unfold RationalPhaseSpacing.truncatedInv
    split_ifs
    · linarith only [hlen m hm]
    · rcases le_total (Y / m) (1 / RationalPhaseSpacing.intDistance (α * m)) with h | h
      · rw [min_eq_left h]
        linarith only [min_le_left (len m : ℝ) (1 / RationalPhaseSpacing.intDistance (α * m)), hlen m hm]
      · rw [min_eq_right h]
        linarith only [min_le_right (len m : ℝ) (1 / RationalPhaseSpacing.intDistance (α * m))]
  have hcast : (∑ m ∈ Finset.Ioc 0 A, cost m) = ∑ n ∈ Finset.Icc (1 : ℤ) A,
      RationalPhaseSpacing.truncatedInv (Y / (n : ℝ)) (RationalPhaseSpacing.intDistance (α * n)) := by
    apply Finset.sum_nbij' (fun m : ℕ => (m : ℤ)) Int.toNat
    · intro m hm
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp hm
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
    · intro n hn
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hn
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro m _
      exact Int.toNat_natCast m
    · intro n hn
      exact Int.toNat_of_nonneg (by have := (Finset.mem_Icc.mp hn).1; omega)
    · intro m _
      simp [cost]
  calc
    _ ≤ ∑ m ∈ Finset.Ioc 0 A, (1 + cost m) := (norm_sum_le _ _).trans (Finset.sum_le_sum hrow)
    _ = (A : ℝ) + ∑ m ∈ Finset.Ioc 0 A, cost m := by simp [Finset.sum_add_distrib]
    _ ≤ _ := by
      rw [hcast, add_assoc]
      exact add_le_add le_rfl (RationalPhaseSpacing.sum_truncatedInv_hyperbolic_le α a q hq ha hα Y hY A)

/-- The exact hyperbolic cutoff in a pair of arithmetic progression classes. -/
noncomputable def progressionCell (X r i j : ℕ) (α : ℝ) (u v : ℕ) : ℂ :=
  if (i + r * u) * (j + r * v) ≤ X then
    phase (α * ((i + r * u : ℕ) : ℝ) * ((j + r * v : ℕ) : ℝ) / r) else 0

private theorem progression_cell_correlation (X H r i j v w : ℕ) (hr : 0 < r) (α : ℝ) :
    ‖∑ u ∈ Finset.range H, progressionCell X r i j α u v *
      (starRingEnd ℂ) (progressionCell X r i j α u w)‖ ≤
      geometricBound H ((r * α) * ((v : ℝ) - w)) := by
  let P := fun u : ℕ => (i + r * u) * (j + r * v) ≤ X ∧ (i + r * u) * (j + r * w) ≤ X
  have down : ∀ u k, u ≤ k → P k → P u := by
    intro u k huk hk
    exact ⟨(Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left r huk) i)).trans hk.1,
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left r huk) i)).trans hk.2⟩
  obtain ⟨D, hD, hcut⟩ := range_prefix_of_downward H P down
  let δ := (r * α) * ((v : ℝ) - w)
  let c := phase ((i : ℝ) * α * ((v : ℝ) - w))
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have piece (u : ℕ) :
      progressionCell X r i j α u v * (starRingEnd ℂ) (progressionCell X r i j α u w) =
        if P u then c * phase (δ * u) else 0 := by
    by_cases hv : (i + r * u) * (j + r * v) ≤ X
    · by_cases hw : (i + r * u) * (j + r * w) ≤ X
      · simp only [progressionCell, P, c, δ, hv, hw, and_self, ite_true]
        rw [phase_mul_conj, ← progression_phase_add]
        congr 1
        push_cast
        field_simp [hr']
        ring
      · simp [progressionCell, P, hv, hw]
    · simp [progressionCell, P, hv]
  simp_rw [piece]
  rw [← Finset.sum_filter, hcut, ← Finset.mul_sum, norm_mul, show ‖c‖ = 1 from norm_phase _, one_mul]
  exact (phase_sum_le_geometricBound δ D).trans (HyperbolaCorrelation.geometricBound_mono hD δ)

/-- A Type II bound for two specified progression classes. The rational
    approximation is to r times α and both squared coefficient sums are retained. -/
theorem progression_typeII (X H J r i j : ℕ) (hr : 0 < r) (α : ℝ) (a : ℤ) (q : ℕ)
    (hq : 0 < q) (ha : IsCoprime a (q : ℤ))
    (hα : |r * α - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2) (c b : ℕ → ℂ) :
    ‖∑ u ∈ Finset.range H, c u * ∑ v ∈ Finset.range J, b v * progressionCell X r i j α u v‖ ^ 2
      ≤ (∑ u ∈ Finset.range H, ‖c u‖ ^ 2) * ((2 * (J : ℝ) / q + 1) *
          (2 * (H : ℝ) + 4 * q * (1 + Real.log (2 * q)))) * ∑ v ∈ Finset.range J, ‖b v‖ ^ 2 := by
  apply norm_bilinear_sq_le_energy
  intro v _
  apply (Finset.sum_le_sum (fun w _ => progression_cell_correlation X H r i j v w hr α)).trans
  have h := sum_geometricBound_difference_le (r * α) a q hq ha hα H
    (Finset.range J) (fun w : ℕ => (w : ℤ)) 0 J
    (fun w hw => Finset.mem_Ico.mpr ⟨by positivity, by simpa using (show (w : ℤ) < J by
      exact_mod_cast Finset.mem_range.mp hw)⟩)
    (fun w _ k _ he => Int.ofNat_inj.mp he) (v : ℤ)
  simpa only [Int.cast_sub, Int.cast_natCast] using h



/-- Positive representatives of a residue in an initial interval form one
    progression, including the residue zero. -/
theorem positive_residue_progression {r : ℕ} [NeZero r] (z : ZMod r) (k : ℕ) :
    ∃ e l : ℕ, 0 < e ∧ e ≤ r ∧ l ≤ k / r + 1 ∧
      ∀ f : ℕ → ℂ, (∑ n ∈ (Finset.Ioc 0 k).filter (fun n : ℕ => (n : ZMod r) = z), f n) =
        ∑ j ∈ Finset.range l, f (e + r*j) := by
  let e := if z = 0 then r else z.val
  have hr : 0 < r := NeZero.pos r
  have he : 0 < e ∧ e ≤ r := by
    by_cases hz : z = 0
    · simp [e, hz, hr]
    · refine ⟨?_, ?_⟩
      · simp [e, hz, Nat.pos_iff_ne_zero]
      · simpa [e, hz] using z.val_lt.le
  have hemod : (e : ZMod r) = z := by
    by_cases h : z = 0 <;> simp [e, h]
  let P := fun j : ℕ => e + r*j ≤ k
  obtain ⟨l, _, hl⟩ := range_prefix_of_downward (k+1) P
    (fun i j hij hj => (Nat.add_le_add_left (Nat.mul_le_mul_left r hij) e).trans hj)
  have hlmem (j : ℕ) : j < l ↔ j ≤ k ∧ e + r*j ≤ k := by
    simpa only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, P] using
      ((hl ▸ Iff.rfl) : j ∈ Finset.range l ↔ j ∈ (Finset.range (k+1)).filter P)
  have hlen : l ≤ k/r + 1 := by
    cases l with
    | zero => exact Nat.zero_le _
    | succ L =>
      have h := ((hlmem L).mp (Nat.lt_succ_self L)).2
      have h' : L ≤ k/r := (Nat.le_div_iff_mul_le hr).mpr (by rw [Nat.mul_comm L]; omega)
      omega
  refine ⟨e, l, he.1, he.2, hlen, fun f => ?_⟩
  symm
  apply Finset.sum_bij (fun j _ => e+r*j)
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, ((hlmem j).mp (Finset.mem_range.mp hj)).2⟩, ?_⟩
    simp [hemod]
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel hab)
  · intro n hn
    obtain ⟨hnI, hnmod⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn0, hnk⟩ := Finset.mem_Ioc.mp hnI
    have hen : e ≤ n := by
      by_cases hz : z = 0
      · exact (show e = r by simp [e, hz]) ▸ Nat.le_of_dvd hn0
          ((ZMod.natCast_eq_zero_iff _ _).mp (hnmod.trans hz))
      · have hval : z.val = n % r := by rw [← hnmod]; exact ZMod.val_natCast _ _
        dsimp only [e]
        rw [ite_eq_right hz, hval]
        exact Nat.mod_le n r
    have hcong : e ≡ n [MOD r] := (ZMod.natCast_eq_natCast_iff _ _ r).mp (hemod.trans hnmod.symm)
    have hdiv := (Nat.modEq_iff_dvd' hen).mp hcong
    let j := (n - e)/r
    have hj : e + r*j = n := by dsimp [j]; rw [Nat.mul_div_cancel' hdiv]; omega
    refine ⟨j, Finset.mem_range.mpr ((hlmem j).mpr ⟨?_, hj ▸ hnk⟩), hj⟩
    exact (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans hnk)
  · intro _ _
    rfl

noncomputable def progressionWeight (r : ℕ) (b : ZMod r) (α : ℝ) (n : ℕ) : ℂ :=
  if (n : ZMod r) = b then phase (α * n / r) else 0

private theorem progression_weighted_prefix {r : ℕ} [NeZero r] {b : ZMod r} (hb : IsUnit b)
    (α : ℝ) {m X k : ℕ} (hm : 0 < m) (hk : k ≤ X / m) :
    ‖∑ n ∈ Finset.Ioc 0 k, progressionWeight r b α (m*n)‖ ≤
      1 + RationalPhaseSpacing.truncatedInv ((X : ℝ) / r / m)
          (RationalPhaseSpacing.intDistance (α * m)) := by
  let D := RationalPhaseSpacing.intDistance (α * m)
  have hr : 0 < r := NeZero.pos r
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases hu : IsUnit (m : ZMod r)
  · obtain ⟨u, hu⟩ := hu
    let v := (↑(u⁻¹) : ZMod r) * b
    have eq_class (n : ℕ) : ((m*n : ℕ) : ZMod r) = b ↔ (n : ZMod r) = v := by
      rw [Nat.cast_mul, ← hu]
      constructor
      · intro h
        dsimp only [v]
        rw [← h, ← mul_assoc]
        simp
      · intro h
        rw [h]
        dsimp only [v]
        rw [← mul_assoc]
        simp
    obtain ⟨e, l, _, _, hlen, hsum⟩ := positive_residue_progression v k
    have hrw : (∑ n ∈ Finset.Ioc 0 k, progressionWeight r b α (m*n)) =
        ∑ j ∈ Finset.range l, phase (α * m * ((e+r*j : ℕ) : ℝ) / r) := by
      calc
        _ = ∑ n ∈ (Finset.Ioc 0 k).filter (fun n : ℕ => (n : ZMod r) = v),
            phase (α * ((m*n : ℕ) : ℝ) / r) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro n _
          unfold progressionWeight
          simp only [eq_class]
        _ = _ := by rw [hsum]; simp only [Nat.cast_mul, mul_assoc]
    have hφ (j : ℕ) : phase (α * m * ((e+r*j : ℕ) : ℝ) / r) =
        phase (α * m * e / r) * phase ((α*m)*j) := by
      rw [← progression_phase_add]
      congr 1
      push_cast
      field_simp [hr'.ne']
    rw [hrw]
    simp_rw [hφ]
    rw [← Finset.mul_sum, norm_mul, norm_phase, one_mul]
    apply ((phase_sum_le_geometricBound _ _).trans (geometricBound_le_truncatedInv _ _)).trans
    have hkm : (k : ℝ) ≤ X / (m : ℝ) := (by exact_mod_cast hk : (k : ℝ) ≤ (↑(X / m : ℕ) : ℝ)).trans Nat.cast_div_le
    have hlr : (l : ℝ) ≤ (X : ℝ) / r / m + 1 := by
      calc
        (l : ℝ) ≤ (↑(k/r : ℕ) : ℝ) + 1 := by exact_mod_cast hlen
        _ ≤ (k : ℝ) / r + 1 := add_le_add Nat.cast_div_le le_rfl
        _ ≤ (X : ℝ) / m / r + 1 := by gcongr
        _ = _ := by ring
    change RationalPhaseSpacing.truncatedInv l D ≤ 1 + RationalPhaseSpacing.truncatedInv _ D
    unfold RationalPhaseSpacing.truncatedInv
    split_ifs
    · linarith only [hlr]
    · rcases le_total ((X : ℝ)/r/m) (1/D) with h | h
      · rw [min_eq_left h]
        linarith only [min_le_left (l : ℝ) (1/D), hlr]
      · rw [min_eq_right h]
        linarith only [min_le_right (l : ℝ) (1/D)]
  · have hz (n : ℕ) : progressionWeight r b α (m*n) = 0 := by
      unfold progressionWeight
      apply ite_eq_right
      intro h
      apply hu
      rw [Nat.cast_mul] at h
      exact (IsUnit.mul_iff.mp (h ▸ hb)).1
    simp_rw [hz]
    rw [Finset.sum_const_zero, norm_zero]
    exact add_nonneg zero_le_one (RationalPhaseSpacing.truncatedInv_nonneg (by positivity)
      (RationalPhaseSpacing.intDistance_nonneg _))

noncomputable def progressionTypeICost (X r A q : ℕ) : ℝ :=
  A + 8 * ((A : ℝ) + q) * (1 + Real.log (2 * q)) +
    (4 * ((X : ℝ) / r) / q) * (1 + Real.log ((A : ℝ) + 1))

private theorem progression_cost_sum {r q : ℕ} (α : ℝ) (a : ℤ)
    (hq : 0 < q) (ha : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2)
    (X A : ℕ) :
    (∑ m ∈ Finset.Ioc 0 A, (1 + RationalPhaseSpacing.truncatedInv ((X : ℝ) / r / m)
        (RationalPhaseSpacing.intDistance (α * m)))) ≤ progressionTypeICost X r A q := by
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul, mul_one]
  unfold progressionTypeICost
  rw [add_assoc]
  apply add_le_add le_rfl
  have hcast : (∑ m ∈ Finset.Ioc 0 A, RationalPhaseSpacing.truncatedInv ((X : ℝ) / r / m)
        (RationalPhaseSpacing.intDistance (α * m))) = ∑ n ∈ Finset.Icc (1 : ℤ) A,
      RationalPhaseSpacing.truncatedInv ((X : ℝ) / r / n) (RationalPhaseSpacing.intDistance (α * n)) := by
    apply Finset.sum_nbij' (fun m : ℕ => (m : ℤ)) Int.toNat
    · intro m hm
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp hm
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
    · intro n hn
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hn
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro m _
      exact Int.toNat_natCast m
    · intro n hn
      exact Int.toNat_of_nonneg (by have := (Finset.mem_Icc.mp hn).1; omega)
    · intro m _
      simp
  rw [hcast]
  exact RationalPhaseSpacing.sum_truncatedInv_hyperbolic_le α a q hq ha hα _ (by positivity) A

/-- Both Type I terms of Vaughan's identity on the prescribed progression.
    This includes its logarithmically weighted inner variable. -/
theorem vaughan_progression_typeI {r : ℕ} [NeZero r] {b : ZMod r} (hb : IsUnit b)
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q) (ha : IsCoprime a (q : ℤ))
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2) (X U V : ℕ) :
    ‖Vaughan.weightedSum (Finset.Ioc 0 X) (progressionWeight r b α)
      (Vaughan.shortPart U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log)‖
        ≤ 2 * Real.log X * progressionTypeICost X r (min U X) q ∧
    ‖Vaughan.weightedSum (Finset.Ioc 0 X) (progressionWeight r b α)
      (Vaughan.typeICoefficient U V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))‖
        ≤ Real.log X * progressionTypeICost X r (min (U*V) X) q := by
  let B := fun m : ℕ => 1 + RationalPhaseSpacing.truncatedInv ((X : ℝ) / r / m)
    (RationalPhaseSpacing.intDistance (α * m))
  have row {m k : ℕ} (hm : 0 < m) (hk : k ≤ X/m) :
      ‖∑ n ∈ Finset.Ioc 0 k, progressionWeight r b α (m*n)‖ ≤ B m :=
    progression_weighted_prefix hb α hm hk
  constructor
  · exact (Vaughan.first_typeI_bound _ X U B (fun m hm k hk => row (Finset.mem_Ioc.mp hm).1 hk)).trans
      (mul_le_mul_of_nonneg_left (progression_cost_sum α a hq ha hα _ _) (by positivity))
  · exact (Vaughan.second_typeI_bound _ X U V B (fun m hm => row (Finset.mem_Ioc.mp hm).1 le_rfl)).trans
      (mul_le_mul_of_nonneg_left (progression_cost_sum α a hq ha hα _ _) (Real.log_natCast_nonneg X))


noncomputable def cutProgressionWeight (X r : ℕ) (b : ZMod r) (α : ℝ) (m n : ℕ) : ℂ :=
  if (m : ZMod r) * n = b then
    if m*n ≤ X then phase (α * (m : ℝ) * n / r) else 0
  else 0

private theorem all_column_correlation {r : ℕ} [NeZero r] (X M : ℕ)
    {b : ZMod r} (hb : IsUnit b) (α : ℝ) (n k : ℕ) :
    ‖∑ m ∈ Finset.Ioc 0 M, cutProgressionWeight X r b α m n *
        (starRingEnd ℂ) (cutProgressionWeight X r b α m k)‖ ≤
      if (k : ZMod r) = (n : ZMod r) then
        geometricBound (M/r+1) ((r * α) * (((n/r : ℕ) : ℝ) - ((k/r : ℕ) : ℝ))) else 0 := by
  by_cases hsame : (k : ZMod r) = (n : ZMod r)
  · rw [ite_eq_left hsame]
    by_cases hunit : IsUnit (n : ZMod r)
    · obtain ⟨u, hu⟩ := hunit
      let y := (↑(u⁻¹) : ZMod r) * b
      have hclass (m : ℕ) : (m : ZMod r) * n = b ↔ (m : ZMod r) = y := by
        rw [mul_comm, ← hu]
        constructor
        · intro h
          dsimp only [y]
          rw [← h, ← mul_assoc]
          simp
        · intro h
          rw [h]
          dsimp only [y]
          rw [← mul_assoc]
          simp
      obtain ⟨e,l,_,_,hl,hs⟩ := positive_residue_progression y M
      let j := n % r
      have hn : j + r*(n/r) = n := by rw [add_comm]; exact Nat.div_add_mod _ _
      have hk : j + r*(k/r) = k := by
        have hmod : k % r = n % r := (ZMod.natCast_eq_natCast_iff _ _ _).mp hsame
        simpa only [j, ← hmod, add_comm] using Nat.div_add_mod k r
      let f := fun m a : ℕ => if m*a ≤ X then phase (α * (m : ℝ) * a / r) else 0
      have heq : (∑ m ∈ Finset.Ioc 0 M, cutProgressionWeight X r b α m n *
            (starRingEnd ℂ) (cutProgressionWeight X r b α m k)) =
          ∑ t ∈ Finset.range l, progressionCell X r e j α t (n/r) *
            (starRingEnd ℂ) (progressionCell X r e j α t (k/r)) := by
        calc
          _ = ∑ m ∈ (Finset.Ioc 0 M).filter (fun m : ℕ => (m : ZMod r) = y),
              f m n * (starRingEnd ℂ) (f m k) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro m _
            by_cases h : (m : ZMod r) = y
            · have hy := (hclass m).mpr h
              rw [h] at hy
              simp only [cutProgressionWeight, hsame, h, hy, ite_true, f]
            · simp only [cutProgressionWeight, hsame, mt (hclass m).mp h, h, ite_false, zero_mul]
          _ = _ := by
            rw [hs]
            simp only [progressionCell, f, hn, hk]
      rw [heq]
      exact (progression_cell_correlation X l r e j (n/r) (k/r) (NeZero.pos r) α).trans
        (HyperbolaCorrelation.geometricBound_mono hl _)
    · have hn (m : ℕ) : (m : ZMod r) * n ≠ b := fun h => hunit (IsUnit.mul_iff.mp (h ▸ hb)).2
      simp only [cutProgressionWeight, hn, ite_false, zero_mul, Finset.sum_const_zero, norm_zero]
      unfold geometricBound
      split_ifs <;> positivity
  · rw [ite_eq_right hsame]
    have term (m : ℕ) : cutProgressionWeight X r b α m n *
        (starRingEnd ℂ) (cutProgressionWeight X r b α m k) = 0 := by
      by_cases h : (m : ZMod r) * n = b
      · have hm := (IsUnit.mul_iff.mp (h ▸ hb)).1
        have h' : (m : ZMod r) * k ≠ b := fun e => hsame (hm.mul_right_injective (e.trans h.symm))
        simp [cutProgressionWeight, h']
      · simp [cutProgressionWeight, h]
    simp only [term, Finset.sum_const_zero, norm_zero, le_rfl]

/-- All residue classes in the original bilinear sum, with the exact product
    cutoff and a prescribed invertible residue. Only equal column residues
    correlate. This is the Type II bound at the frequency r times α. -/
theorem all_classes_progression_typeII {r : ℕ} [NeZero r] (X M N : ℕ)
    (K : Finset ℕ) (hK : K ⊆ Finset.Ioc 0 N) {b : ZMod r} (hb : IsUnit b)
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q) (ha : IsCoprime a (q : ℤ))
    (hα : |r * α - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2) (c f : ℕ → ℂ) :
    ‖∑ m ∈ Finset.Ioc 0 M, c m * ∑ n ∈ K, f n * cutProgressionWeight X r b α m n‖ ^ 2 ≤
      (∑ m ∈ Finset.Ioc 0 M, ‖c m‖ ^ 2) * ((2 * ((N/r+1 : ℕ) : ℝ) / q + 1) *
        (2 * ((M/r+1 : ℕ) : ℝ) + 4 * q * (1 + Real.log (2 * q)))) * ∑ n ∈ K, ‖f n‖ ^ 2 := by
  apply norm_bilinear_sq_le_energy
  intro n hn
  apply (Finset.sum_le_sum (fun k _ => all_column_correlation X M hb α n k)).trans
  rw [← Finset.sum_filter]
  let S := K.filter (fun k : ℕ => (k : ZMod r) = n)
  have hf (k : ℕ) (hk : k ∈ S) : ((k/r : ℕ) : ℤ) ∈ Finset.Ico 0 (0 + ((N/r+1 : ℕ) : ℤ)) := by
    have hkN := (Finset.mem_Ioc.mp (hK (Finset.mem_filter.mp hk).1)).2
    have hq' : k/r < N/r+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hkN)
    exact Finset.mem_Ico.mpr ⟨by positivity, by simpa only [zero_add] using (Int.ofNat_lt.mpr hq')⟩
  have hi : Set.InjOn (fun k : ℕ => ((k/r : ℕ) : ℤ)) (S : Set ℕ) := by
    intro k hk l hl he
    have hquot := Int.ofNat_inj.mp he
    have hr : k % r = l % r := (ZMod.natCast_eq_natCast_iff k l r).mp
      ((Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hl).2.symm)
    calc
      k = r*(k/r) + k % r := (Nat.div_add_mod _ _).symm
      _ = r*(l/r) + l % r := by rw [hquot, hr]
      _ = l := Nat.div_add_mod _ _
  have h := sum_geometricBound_difference_le (r * α) a q hq ha hα (M/r+1) S
    (fun k : ℕ => ((k/r : ℕ) : ℤ)) 0 (N/r+1) hf hi ((n/r : ℕ) : ℤ)
  simpa only [Int.cast_sub, Int.cast_natCast] using h


private theorem cutProgressionWeight_eq {r : ℕ} (X : ℕ) (b : ZMod r) (α : ℝ) (m n : ℕ) :
    cutProgressionWeight X r b α m n = if m*n ≤ X then progressionWeight r b α (m*n) else 0 := by
  by_cases h : m*n ≤ X <;> by_cases h' : (m : ZMod r)*n = b <;>
    simp [cutProgressionWeight, progressionWeight, h, h', Nat.cast_mul, mul_assoc]

/-- Actual dyadic Type II block in Vaughan's identity, with a fixed residue
    for the product. The row energy is supplied by the divisor-square mean. -/
theorem vaughan_progression_block_sq {r : ℕ} [NeZero r] {b : ZMod r} (hb : IsUnit b)
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q) (ha : IsCoprime a (q : ℤ))
    (hα : |r * α - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2) (X U V j : ℕ) :
    let M : ℕ := 2^(j+1)
    let N := X / 2^j
    ‖Vaughan.typeIIBlock X U V j (progressionWeight r b α)‖ ^ 2 ≤
      ((M : ℝ)*(1 + Real.log M)^3) * ((2 * ((N/r+1 : ℕ) : ℝ) / q + 1) *
        (2 * ((M/r+1 : ℕ) : ℝ) + 4 * q * (1 + Real.log (2 * q)))) *
        ((N : ℝ) * (Real.log N)^2) := by
  intro M N
  let S := VaughanDyadic.shell U X j
  let c := fun m : ℕ => if m ∈ S then (Vaughan.typeIICoefficient U m : ℂ) else 0
  let f := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)
  have hfilt : (Finset.Ioc 0 M).filter (fun m => m ∈ S) = S := by
    apply Finset.filter_mem_eq_inter.trans
    apply Finset.inter_eq_right.mpr
    intro m hm
    obtain ⟨h₁, _, _, h₄⟩ := VaughanDyadic.mem_shell.mp hm
    exact Finset.mem_Ioc.mpr ⟨Nat.zero_lt_of_lt h₁, h₄.le⟩
  have heq : Vaughan.typeIIBlock X U V j (progressionWeight r b α) =
      ∑ m ∈ Finset.Ioc 0 M, c m * ∑ n ∈ Finset.Ioc V N, f n * cutProgressionWeight X r b α m n := by
    symm
    calc
      _ = ∑ m ∈ (Finset.Ioc 0 M).filter (fun m => m ∈ S), (Vaughan.typeIICoefficient U m : ℂ) *
          ∑ n ∈ Finset.Ioc V N, f n * cutProgressionWeight X r b α m n := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m _
        by_cases h : m ∈ S <;> simp [c, h]
      _ = _ := by
        rw [hfilt]
        unfold Vaughan.typeIIBlock VaughanDyadic.block
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        by_cases h : m*n ≤ X <;> simp [cutProgressionWeight_eq, h, f, mul_assoc]
  have hraw := all_classes_progression_typeII X M N (Finset.Ioc V N)
    (fun n hn => Finset.mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hn).1, (Finset.mem_Ioc.mp hn).2⟩)
    hb α a q hq ha hα c f
  have hrow : (∑ m ∈ Finset.Ioc 0 M, ‖c m‖^2) ≤ (M : ℝ) * (1 + Real.log M)^3 := by
    have hsplit (m : ℕ) : ‖c m‖^2 = if m ∈ S then ‖(Vaughan.typeIICoefficient U m : ℂ)‖^2 else 0 := by
      by_cases h : m ∈ S <;> simp [c, h]
    simp_rw [hsplit]
    rw [← Finset.sum_filter, hfilt]
    exact Vaughan.typeII_shell_energy_le X U j
  rw [heq]
  apply hraw.trans
  apply mul_le_mul _ (Vaughan.mangoldt_column_energy_le V N) (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  · apply mul_le_mul_of_nonneg_right hrow
    have hlog : 0 ≤ Real.log (2*(q:ℝ)) := Real.log_nonneg (by
      have : (1:ℝ) ≤ q := by exact_mod_cast hq
      linarith)
    positivity
  · have hlogq : 0 ≤ Real.log (2*(q:ℝ)) := Real.log_nonneg (by
      have : (1:ℝ) ≤ q := by exact_mod_cast hq
      linarith)
    have hlogM := Real.log_natCast_nonneg M
    positivity


private theorem progression_block_scalar {m n x r q B L : ℝ}
    (hr : 0 < r) (hB : 1 ≤ B) (hL : 1 ≤ L) (hx : 0 ≤ x) (hmn : m*n ≤ 2*x)
    (hm : r*B^2 ≤ m) (hn : r*B^2 ≤ n) (hq : B^2 ≤ q) (hQ : q*(r^2*B^2) ≤ x) :
    (m*L^3) * ((2*(n/r+1)/q+1) * (2*(m/r+1)+4*q*L)) * (n*L^2) ≤
      (13*x/(r*B)*L^3)^2 := by
  let Z := x / (r^2*B^2)
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hBs : 1 ≤ B^2 := one_le_pow₀ hB
  have hq' : 0 < q := (sq_pos_of_pos hB').trans_le hq
  have hZ : 0 ≤ Z := div_nonneg hx (by positivity)
  have hQR : q ≤ Z := (le_div_iff₀ (by positivity)).mpr hQ
  have hrm : r ≤ m := (le_mul_of_one_le_right hr.le hBs).trans hm
  have hrn : r ≤ n := (le_mul_of_one_le_right hr.le hBs).trans hn
  have scal (s t : ℝ) (hs : 0 ≤ s) (ht : r*B^2 ≤ t) (hst : s*t ≤ 2*x) : s/r ≤ 2*Z := by
    apply (div_le_iff₀ hr).mpr
    calc
      s ≤ 2*x/(r*B^2) := (le_div_iff₀ (by positivity)).mpr
        ((mul_le_mul_of_nonneg_left ht hs).trans hst)
      _ = 2*Z*r := by dsimp [Z]; field_simp
  have hmr := scal m n (hr.le.trans hrm) hn hmn
  have hnr := scal n m (hr.le.trans hrn) hm (by simpa only [mul_comm n m] using hmn)
  have hpair : m*n/(r^2*q) ≤ 2*Z := calc
    _ ≤ 2*x/(r^2*q) := by gcongr
    _ ≤ 2*x/(r^2*B^2) := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hq (sq_nonneg r))
    _ = _ := by dsimp [Z]; ring
  have hJ : n/r+1 ≤ 2*(n/r) := by linarith only [(one_le_div hr).mpr hrn]
  have hH : m/r+1 ≤ 2*(m/r) := by linarith only [(one_le_div hr).mpr hrm]
  have hC : (2*(n/r+1)/q+1) * (2*(m/r+1)+4*q*L) ≤ 80*Z*L := by
    calc
      _ ≤ (2*(2*(n/r))/q+1) * (2*(2*(m/r))+4*q*L) := by
        have hmp := hr.le.trans hrm
        have hnp := hr.le.trans hrn
        gcongr
      _ = 16*(m*n/(r^2*q)) + 16*(n/r)*L + 4*(m/r) + 4*q*L := by field_simp; ring
      _ ≤ 16*(2*Z) + 16*(2*Z)*L + 4*(2*Z) + 4*Z*L := by gcongr
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hL hZ, mul_nonneg hZ hL'.le]
  calc
    _ = (m*n)*L^5*((2*(n/r+1)/q+1) * (2*(m/r+1)+4*q*L)) := by ring
    _ ≤ (2*x)*L^5*(80*Z*L) := by
      have hmp := hr.le.trans hrm
      have hnp := hr.le.trans hrn
      gcongr
    _ = 160*(x/(r*B)*L^3)^2 := by dsimp [Z]; ring
    _ ≤ 169*(x/(r*B)*L^3)^2 := by gcongr; norm_num
    _ = _ := by ring

/-- On each nonzero dyadic block the two congruence classes are long enough
    and the denominator q is away from both ends of the Type II range. -/
theorem vaughan_progression_block_uniform {r : ℕ} [NeZero r] {b : ZMod r} (hb : IsUnit b)
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q) (ha : IsCoprime a (q : ℤ))
    (hα : |r * α - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2) (X Y j : ℕ) {B L : ℝ}
    (hB : 1 ≤ B) (hL : 1 + Real.log (2*(X : ℝ)) ≤ L) (hY : r*B^2 ≤ Y)
    (hqlo : B^2 ≤ q) (hqhi : (q : ℝ)*((r:ℝ)^2*B^2) ≤ X) (hqX : q ≤ X) :
    ‖Vaughan.typeIIBlock X Y Y j (progressionWeight r b α)‖ ≤ 13*X/(r*B)*L^3 := by
  have hX : 0 < X := hq.trans_le hqX
  have hr : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hL₁ : 1 ≤ L := (Vaughan.one_le_typeIILogScale X).trans hL
  have hL₀ := zero_le_one.trans hL₁
  by_cases hblock : Vaughan.typeIIBlock X Y Y j (progressionWeight r b α) = 0
  · rw [hblock, norm_zero]
    positivity
  let M : ℕ := 2^(j+1)
  let N := X / 2^j
  have hs : (VaughanDyadic.shell Y X j).Nonempty := by
    by_contra! h
    exact hblock (by simp [Vaughan.typeIIBlock, VaughanDyadic.block, h])
  obtain ⟨m, hm⟩ := hs
  obtain ⟨hYm, hmX, hmmin, hmmax⟩ := VaughanDyadic.mem_shell.mp hm
  have hYN : Y < N := by
    by_contra! h
    have he : Finset.Ioc Y N = ∅ := Finset.Ioc_eq_empty_of_le h
    exact hblock (by dsimp [N] at he; simp [Vaughan.typeIIBlock, VaughanDyadic.block, he])
  have hMX : M ≤ 2*X := by
    dsimp [M]
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (hmmin.trans hmX)
  have hNpos : 0 < N := Nat.zero_lt_of_lt hYN
  have hhM : (1+Real.log M) ≤ L := (add_le_add le_rfl
    (Real.log_le_log (by dsimp [M]; positivity) (by exact_mod_cast hMX))).trans hL
  have hhN : Real.log N ≤ L := (Vaughan.log_nat_le_typeIILogScale X N (Nat.div_le_self _ _)).trans hL
  have hhq : 1 + Real.log (2*(q : ℝ)) ≤ L := by
    apply le_trans _ hL
    gcongr
  have hMN : (M : ℝ)*N ≤ 2*X := by
    have hh : M*N ≤ 2*X := by
      dsimp [M,N]
      rw [pow_succ', mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.mul_div_le X (2^j))
    exact_mod_cast hh
  have hmR : (r : ℝ)*B^2 ≤ M := hY.trans (by exact_mod_cast hYm.le.trans hmmax.le)
  have hnR : (r : ℝ)*B^2 ≤ N := hY.trans (by exact_mod_cast hYN.le)
  have hfloor (k : ℕ) : ((k/r+1 : ℕ) : ℝ) ≤ (k : ℝ)/r+1 := by
    push_cast
    exact add_le_add Nat.cast_div_le le_rfl
  have hraw := vaughan_progression_block_sq hb α a q hq ha hα X Y Y j
  have hsq : ‖Vaughan.typeIIBlock X Y Y j (progressionWeight r b α)‖ ^ 2 ≤
      (13*X/(r*B)*L^3)^2 := by
    apply hraw.trans
    apply le_trans _ (progression_block_scalar hr hB hL₁ (Nat.cast_nonneg X) hMN hmR hnR hqlo hqhi)
    change ((M : ℝ) * (1+Real.log M)^3) *
      ((2*((N/r+1:ℕ):ℝ)/q+1)*(2*((M/r+1:ℕ):ℝ)+4*q*(1+Real.log (2*q)))) *
      (N * (Real.log N)^2) ≤ _
    have hlogM := Real.log_natCast_nonneg M
    have hlogN := Real.log_natCast_nonneg N
    have hlogq : 0 ≤ Real.log (2*(q:ℝ)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      linarith)
    gcongr <;> exact hfloor _
  exact le_of_sq_le_sq hsq (by positivity)


private theorem progression_typeI_cost_uniform {r X A q : ℕ} [NeZero r]
    (hA : A ≤ X) (hq : 0 < q) (hqX : q ≤ X) {B L : ℝ} (hB : 1 ≤ B)
    (hL : 1 + Real.log (2*(X : ℝ)) ≤ L) (hqlo : B^2 ≤ q)
    (hAhi : (A : ℝ) * (r*B^2) ≤ X) (hqhi : (q : ℝ) * (r*B^2) ≤ X) :
    progressionTypeICost X r A q ≤ 21 * ((X : ℝ)/(r*B^2)) * L := by
  let Z := (X : ℝ)/(r*B^2)
  have hX : 0 < X := hq.trans_le hqX
  have hr : 0 < (r : ℝ) := by exact_mod_cast NeZero.pos r
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hd : 0 < (r : ℝ)*B^2 := by positivity
  have hZ : 0 ≤ Z := div_nonneg (Nat.cast_nonneg _) hd.le
  have hL₁ : 1 ≤ L := (Vaughan.one_le_typeIILogScale X).trans hL
  have hq' : (q : ℝ) ≤ Z := (le_div_iff₀ hd).mpr hqhi
  have hA' : (A : ℝ) ≤ Z := (le_div_iff₀ hd).mpr hAhi
  have hfrac : ((X : ℝ)/r)/q ≤ Z := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd (mul_le_mul_of_nonneg_left hqlo hr.le)
  have hlogq : 1 + Real.log (2*(q : ℝ)) ≤ L := by apply le_trans _ hL; gcongr
  have hlogA : 1 + Real.log ((A : ℝ) + 1) ≤ L := by
    apply le_trans _ hL
    gcongr
    have h₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
    have h₂ : (A : ℝ) ≤ X := by exact_mod_cast hA
    linarith
  unfold progressionTypeICost
  calc
    _ = (A : ℝ) + 8*(A+q)*(1+Real.log (2*q)) + 4*(((X:ℝ)/r)/q)*(1+Real.log (A+1)) := by ring
    _ ≤ Z + 8*(Z+Z)*L + 4*Z*L := by
      have hqlog0 : 0 ≤ 1+Real.log (2*(q:ℝ)) := by
        have := Vaughan.one_le_typeIILogScale q
        change 1 ≤ 1+Real.log (2*(q:ℝ)) at this
        linarith
      have hAlog0 : 0 ≤ 1+Real.log ((A:ℝ)+1) := by
        have := Real.log_nonneg (show (1:ℝ) ≤ A+1 by linarith only [(Nat.cast_nonneg A : (0:ℝ) ≤ A)])
        linarith
      gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hL₁ hZ]

/-- The restricted prime sum on the good minor arcs. The two denominators
    approximate α and r times α separately. All hypotheses after the
    approximations are explicit inequalities between the scales. -/
theorem vonMangoldt_progression_minor_bound {r : ℕ} [NeZero r] {b : ZMod r} (hb : IsUnit b)
    (X Y : ℕ) (α : ℝ) (a₁ a₂ : ℤ) (q₁ q₂ : ℕ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (ha₁ : IsCoprime a₁ (q₁ : ℤ))
    (ha₂ : IsCoprime a₂ (q₂ : ℤ)) (hα₁ : |α - (a₁ : ℝ)/q₁| ≤ 1/(q₁ : ℝ)^2)
    (hα₂ : |r*α - (a₂ : ℝ)/q₂| ≤ 1/(q₂ : ℝ)^2) {B : ℝ} (hB : 1 ≤ B)
    (hY : r*B^2 ≤ Y) (hYY : (Y : ℝ)^2 * (r*B^2) ≤ X)
    (hlo₁ : B^2 ≤ q₁) (hhi₁ : (q₁ : ℝ)*(r*B^2) ≤ X)
    (hlo₂ : B^2 ≤ q₂) (hhi₂ : (q₂ : ℝ)*((r:ℝ)^2*B^2) ≤ X) :
    ‖Vaughan.weightedSum (Finset.Ioc 0 X) (progressionWeight r b α) ArithmeticFunction.vonMangoldt‖
      ≤ 104 * ((X : ℝ)/(r*B)) * (1 + Real.log (2*X))^4 := by
  let L := 1 + Real.log (2*(X:ℝ))
  let Z := (X : ℝ)/(r*B^2)
  let W := (X : ℝ)/(r*B)
  let w := progressionWeight r b α
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast NeZero.pos r
  have hr := zero_lt_one.trans_le hr1
  have hB' := zero_lt_one.trans_le hB
  have hBs : 1 ≤ B^2 := one_le_pow₀ hB
  have hd : 1 ≤ (r : ℝ)*B^2 := one_le_mul_of_one_le_of_one_le hr1 hBs
  have hdd : 1 ≤ (r:ℝ)^2*B^2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr1) hBs
  have hqX₁ : q₁ ≤ X := by
    exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg q₁) hd).trans hhi₁
  have hqX₂ : q₂ ≤ X := by
    exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg q₂) hdd).trans hhi₂
  have hY₁ : (1 : ℝ) ≤ Y := hd.trans hY
  have hYsq : (Y : ℝ) ≤ (Y : ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_left hY₁ (Nat.cast_nonneg Y)]
  have hYZ : (Y : ℝ) ≤ Z := hYsq.trans ((le_div_iff₀ (zero_lt_one.trans_le hd)).mpr hYY)
  have hZW : Z ≤ W := div_le_div_of_nonneg_left (Nat.cast_nonneg X) (by positivity)
    (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left hB hB'.le]) hr.le)
  have hYX : Y ≤ X := by
    exact_mod_cast hYZ.trans (div_le_self (Nat.cast_nonneg X) hd)
  have hL₁ : 1 ≤ L := Vaughan.one_le_typeIILogScale X
  have hL₀ := zero_le_one.trans hL₁
  have hLX : Real.log X ≤ L := Vaughan.log_nat_le_typeIILogScale X X le_rfl
  have hLY : Real.log Y ≤ L := Vaughan.log_nat_le_typeIILogScale X Y hYX
  have hZ₀ : 0 ≤ Z := by dsimp [Z]; positivity
  have hW₀ : 0 ≤ W := hZ₀.trans hZW
  have hi1 := vaughan_progression_typeI hb α a₁ q₁ hq₁ ha₁ hα₁ X Y Y
  have c₁ : progressionTypeICost X r (min Y X) q₁ ≤ 21*Z*L :=
    progression_typeI_cost_uniform (min_le_right _ _) hq₁ hqX₁ hB le_rfl hlo₁
      ((mul_le_mul_of_nonneg_right (show ((min Y X : ℕ):ℝ) ≤ (Y:ℝ)^2 by
        exact (by exact_mod_cast min_le_left Y X : ((min Y X : ℕ):ℝ) ≤ Y).trans hYsq)
          (zero_le_one.trans hd)).trans hYY) hhi₁
  have c₂ : progressionTypeICost X r (min (Y*Y) X) q₁ ≤ 21*Z*L :=
    progression_typeI_cost_uniform (min_le_right _ _) hq₁ hqX₁ hB le_rfl hlo₁
      ((mul_le_mul_of_nonneg_right (show ((min (Y*Y) X : ℕ):ℝ) ≤ (Y:ℝ)^2 by
        exact_mod_cast (by simp [sq] : min (Y*Y) X ≤ Y^2))
          (zero_le_one.trans hd)).trans hYY) hhi₁
  have hlogc : 1 + Real.log X / Real.log 2 ≤ 3*L := by
    have htwo : (1/2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hscale : Real.log X / Real.log 2 ≤ 2*L := (div_le_iff₀ (Real.log_pos (by norm_num))).mpr (by
      calc
        Real.log X ≤ L := hLX
        _ = 2*L*(1/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left htwo (by positivity))
    linarith
  have h₀ := Vaughan.norm_short_vonMangoldt_sum_le X Y w (by
    intro n _
    dsimp [w, progressionWeight]
    split_ifs <;> simp)
  have hrest := Vaughan.norm_typeII_le_dyadic_log_budget X Y Y w (13*X/(r*B)*L^3) (by positivity)
    (fun j _ => vaughan_progression_block_uniform hb α a₂ q₂ hq₂ ha₂ hα₂ X Y j hB le_rfl hY hlo₂ hhi₂ hqX₂)
  change ‖Vaughan.weightedSum (Finset.Ioc 0 X) w ArithmeticFunction.vonMangoldt‖ ≤ 104*W*L^4
  rw [Vaughan.weighted_identity _ w Y Y]
  calc
    _ ≤ (Y : ℝ)*Real.log Y + 2*Real.log X * progressionTypeICost X r (min Y X) q₁
        + Real.log X * progressionTypeICost X r (min (Y*Y) X) q₁
        + (1+Real.log X/Real.log 2) * (13*X/(r*B)*L^3) := by
      apply (norm_add_le _ _).trans
      apply add_le_add _ hrest
      apply (norm_sub_le _ _).trans
      exact add_le_add ((norm_add_le _ _).trans (add_le_add h₀ hi1.1)) hi1.2
    _ ≤ Z*L + 2*L*(21*Z*L) + L*(21*Z*L) + 3*L*(13*W*L^3) := by
      have hlogX := Real.log_natCast_nonneg X
      have hlogY := Real.log_natCast_nonneg Y
      have costnn (A : ℕ) : 0 ≤ progressionTypeICost X r A q₁ := by
        have hqlog : 0 ≤ Real.log (2*(q₁:ℝ)) := Real.log_nonneg (by
          have : (1:ℝ) ≤ q₁ := by exact_mod_cast hq₁
          linarith)
        have hAlog : 0 ≤ Real.log ((A:ℝ)+1) :=
          Real.log_nonneg (by linarith only [(Nat.cast_nonneg A : (0:ℝ) ≤ A)])
        unfold progressionTypeICost
        positivity
      have h13 : 13*X/(r*B) = 13*W := by dsimp [W]; ring
      rw [h13]
      gcongr <;> apply costnn
    _ = Z*L + 63*Z*L^2 + 39*W*L^4 := by ring
    _ ≤ W*L^4 + 63*W*L^4 + 39*W*L^4 := by
      have h₁ : L ≤ L^4 := by simpa using pow_le_pow_right₀ hL₁ (show 1 ≤ 4 by decide)
      have h₂ : L^2 ≤ L^4 := pow_le_pow_right₀ hL₁ (by decide)
      gcongr
    _ ≤ _ := by nlinarith only [mul_nonneg hW₀ (pow_nonneg hL₀ 4)]




private theorem reduced_quotient_dvd {q r h : ℕ} (hr : 0 < r) (hq : q ∣ r * h) :
    q / q.gcd r ∣ h := by
  have hg : 0 < q.gcd r := Nat.gcd_pos_of_pos_right q hr
  have hcop : (q / q.gcd r).Coprime (r / q.gcd r) := Nat.coprime_div_gcd_div_gcd hg
  apply hcop.dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left hg).mp
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left q r), ← Nat.mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right q r)]
  exact hq

/-- After reducing a small-denominator approximation to r times α, its
    denominator at α loses only the factors already present in r. -/
theorem dilated_arc_denominator (a : ℚ) {r : ℕ} (hr : 0 < r) :
    (a / r).den ∣ r * a.den ∧
      (a / r).den / ((a / r).den.gcd r) ∣ a.den := by
  have hne : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hd : (a / r).den ∣ r * a.den := by
    simpa [div_eq_mul_inv, Rat.den_inv_of_ne_zero hne, Nat.mul_comm] using
      Rat.mul_den_dvd a ((r : ℚ)⁻¹)
  exact ⟨hd, reduced_quotient_dvd hr hd⟩

/-- Two natural frequency scales for the progression Type I and Type II
    estimates. On the original minor arcs, either r times α has an admissible
    Type II denominator or a nearby reduced fraction at α shares a large factor
    with r and its remaining denominator is small. -/
theorem dilated_minor_cases {r H G D : ℕ} (hr : 0 < r) (hD : 0 < D) (α : ℝ)
    (hminor : ∀ b : ℚ, b.den ≤ G * H → 1 / (((D : ℝ) + 1) * r) < |α - (b : ℝ)|) :
    (∃ a : ℚ, H < a.den ∧ a.den ≤ D ∧
        |(r : ℝ) * α - (a : ℝ)| ≤ 1 / (a.den : ℝ)^2) ∨
      (∃ b : ℚ, G < b.den.gcd r ∧ b.den / (b.den.gcd r) ≤ H ∧
        b.den ≤ r * H ∧ |α - (b : ℝ)| ≤ 1 / (((D : ℝ) + 1) * r)) := by
  obtain ⟨a, ha, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le ((r : ℝ) * α) hD
  have hapos : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hDpos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  by_cases h : H < a.den
  · refine Or.inl ⟨a, h, hden, ha.trans (one_div_le_one_div_of_le (sq_pos_of_pos hapos) ?_)⟩
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ hapos.le
    exact (show (a.den : ℝ) ≤ D by exact_mod_cast hden).trans (by linarith)
  · have hH : a.den ≤ H := le_of_not_gt h
    let b := a / (r : ℚ)
    obtain ⟨hd, hred⟩ := dilated_arc_denominator a hr
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    have herr : |α - (b : ℝ)| ≤ 1 / (((D : ℝ) + 1) * r) := by
      have h₁ : |(r : ℝ) * α - (a : ℝ)| ≤ 1 / ((D : ℝ)+1) :=
        ha.trans (one_div_le_one_div_of_le hDpos (le_mul_of_one_le_right hDpos.le
          (by exact_mod_cast a.pos)))
      have he : α - (b : ℝ) = ((r : ℝ)*α - (a : ℝ)) / r := by
        simp only [b, Rat.cast_div, Rat.cast_natCast]
        field_simp [hr'.ne']
      rw [he, abs_div, abs_of_pos hr', ← div_div]
      exact div_le_div_of_nonneg_right h₁ hr'.le
    have hrest : b.den / b.den.gcd r ≤ H := (Nat.le_of_dvd a.pos hred).trans hH
    refine Or.inr ⟨b, ?_, hrest, (Nat.le_of_dvd (Nat.mul_pos hr a.pos) hd).trans
      (Nat.mul_le_mul_left r hH), herr⟩
    by_contra! hsmall
    apply (not_lt_of_ge herr) (hminor b ?_)
    calc
      b.den = b.den.gcd r * (b.den / b.den.gcd r) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      _ ≤ G * H := Nat.mul_le_mul hsmall hrest



/-- Uniform minor-arc estimate outside the large common-divisor arcs.
    A single major-arc width covers both rational-approximation steps. -/
theorem prime_progression_minor_or_resonant {r : ℕ} [NeZero r] {b : ZMod r} (hb : IsUnit b)
    (X Y H G D₁ D₂ : ℕ) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hG : 0 < G)
    (α : ℝ) {B : ℝ} (hB : 1 ≤ B) (hH : B^2 ≤ H)
    (hY : r*B^2 ≤ Y) (hYY : (Y : ℝ)^2*(r*B^2) ≤ X)
    (h₁ : (D₁ : ℝ)*(r*B^2) ≤ X) (h₂ : (D₂ : ℝ)*((r:ℝ)^2*B^2) ≤ X)
    (hminor : ∀ a : ℚ, a.den ≤ G*H →
      max (1/((D₁:ℝ)+1)) (1/(((D₂:ℝ)+1)*r)) < |α - (a : ℝ)|) :
    (‖Vaughan.weightedSum (Finset.Ioc 0 X) (progressionWeight r b α) ArithmeticFunction.vonMangoldt‖
      ≤ 104*((X:ℝ)/(r*B))*(1 + Real.log (2*X))^4) ∨
    (∃ a : ℚ, G < a.den.gcd r ∧ a.den / a.den.gcd r ≤ H ∧
        a.den ≤ r*H ∧ |α - (a : ℝ)| ≤ 1/(((D₂:ℝ)+1)*r)) := by
  obtain h | h := dilated_minor_cases (NeZero.pos r) hD₂ α
    (fun a ha => (le_max_right _ _).trans_lt (hminor a ha))
  · obtain ⟨a₂, h₂lo, h₂hi, hα₂⟩ := h
    obtain ⟨a₁, hα₁, h₁hi⟩ := Real.exists_rat_abs_sub_le_and_den_le α hD₁
    have hpos : (0:ℝ) < (D₁:ℝ)+1 := by positivity
    have hden1 : (0:ℝ) < a₁.den := by exact_mod_cast a₁.pos
    have hmax : H < a₁.den := by
      by_contra! notLarge
      have ha : a₁.den ≤ G*H := notLarge.trans (Nat.le_mul_of_pos_left H hG)
      have hminor' := (le_max_left _ _).trans_lt (hminor a₁ ha)
      exact hminor'.not_ge (hα₁.trans (one_div_le_one_div_of_le hpos
        (le_mul_of_one_le_right hpos.le (by exact_mod_cast a₁.pos))))
    have hα₁' : |α - (a₁:ℝ)| ≤ 1/(a₁.den:ℝ)^2 := by
      apply hα₁.trans
      apply one_div_le_one_div_of_le (sq_pos_of_pos hden1)
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        ((show (a₁.den:ℝ) ≤ D₁ by exact_mod_cast h₁hi).trans (by linarith)) hden1.le
    rw [Rat.cast_def a₁] at hα₁'
    rw [Rat.cast_def a₂] at hα₂
    apply Or.inl
    apply vonMangoldt_progression_minor_bound hb X Y α a₁.num a₂.num a₁.den a₂.den
      a₁.pos a₂.pos a₁.isCoprime_num_den a₂.isCoprime_num_den hα₁' hα₂ hB hY hYY
    · exact hH.trans (by exact_mod_cast hmax.le)
    · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h₁hi) (by positivity)).trans h₁
    · exact hH.trans (by exact_mod_cast h₂lo.le)
    · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h₂hi) (by positivity)).trans h₂
  · exact Or.inr h


/-- Quantitative small common-divisor estimate up to the cube-root scale.
    The only arc inputs are the width and the denominator cutoff written here. -/
theorem cube_range_progression_minor_or_resonant {r : ℕ} [NeZero r] {b : ZMod r} (hb : IsUnit b)
    (X G : ℕ) (hG : 0 < G) (α : ℝ) {B : ℝ} (hB : 1 ≤ B)
    (hsize : 4*(r:ℝ)^3*B^6 ≤ X)
    (hminor : ∀ a : ℚ, a.den ≤ G*⌈B^2⌉₊ → (r:ℝ)*B^2/X < |α-(a:ℝ)|) :
    (‖Vaughan.weightedSum (Finset.Ioc 0 X) (progressionWeight r b α) ArithmeticFunction.vonMangoldt‖
      ≤ 104*((X:ℝ)/(r*B))*(1+Real.log (2*X))^4) ∨
    (∃ a : ℚ, G < a.den.gcd r ∧ a.den / a.den.gcd r ≤ ⌈B^2⌉₊ ∧
      a.den ≤ r*⌈B^2⌉₊ ∧ |α-(a:ℝ)| ≤ (r:ℝ)*B^2/X) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast NeZero.pos r
  have hr := zero_lt_one.trans_le hr1
  have hB' := zero_lt_one.trans_le hB
  have hU : 1 ≤ (r:ℝ)*B^2 := one_le_mul_of_one_le_of_one_le hr1 (one_le_pow₀ hB)
  have hX₂ : (r:ℝ)^2*B^2 ≤ X := calc
    _ ≤ (r:ℝ)^3*B^6 := mul_le_mul (pow_le_pow_right₀ hr1 (by decide)) (pow_le_pow_right₀ hB (by decide))
      (sq_nonneg B) (by positivity)
    _ ≤ 4*(r:ℝ)^3*B^6 := by nlinarith only [mul_nonneg (pow_nonneg hr.le 3) (pow_nonneg hB'.le 6)]
    _ ≤ _ := hsize
  have hX₁ : (r:ℝ)*B^2 ≤ X :=
    (mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hr1 hr.le] : (r:ℝ) ≤ (r:ℝ)^2)
      (sq_nonneg B)).trans hX₂
  have hX := (zero_lt_one.trans_le hU).trans_le hX₁
  let Y := ⌈(r:ℝ)*B^2⌉₊
  let D₁ := ⌊(X:ℝ)/(r*B^2)⌋₊
  let D₂ := ⌊(X:ℝ)/((r:ℝ)^2*B^2)⌋₊
  have floorPos (d : ℝ) (hd : 0 < d) (hdX : d ≤ X) : 0 < ⌊(X:ℝ)/d⌋₊ :=
    Nat.floor_pos.mpr ((one_le_div hd).mpr hdX)
  have floorBudget (d : ℝ) (hd : 0 < d) : (⌊(X:ℝ)/d⌋₊ : ℝ)*d ≤ X :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hX.le hd.le))
  have width (d : ℝ) (hd : 0 < d) : 1 / ((⌊(X:ℝ)/d⌋₊:ℝ)+1) ≤ d/X := calc
    _ ≤ 1 / ((X:ℝ)/d) := one_div_le_one_div_of_le (div_pos hX hd) (Nat.lt_floor_add_one _).le
    _ = _ := by simp
  have width₂ : 1 / (((D₂:ℝ)+1)*r) ≤ (r:ℝ)*B^2/X := calc
    _ = (1 / ((D₂:ℝ)+1))/r := (div_div _ _ _).symm
    _ ≤ (((r:ℝ)^2*B^2)/X)/r := div_le_div_of_nonneg_right (width _ (by positivity)) hr.le
    _ = _ := by field_simp
  have hY : (Y:ℝ) ≤ 2*((r:ℝ)*B^2) := (Nat.ceil_lt_add_one (zero_le_one.trans hU)).le.trans
    (by linarith only [hU])
  have hYY : (Y:ℝ)^2*(r*B^2) ≤ X := calc
    _ ≤ (2*((r:ℝ)*B^2))^2*(r*B^2) := by gcongr
    _ = 4*(r:ℝ)^3*B^6 := by ring
    _ ≤ _ := hsize
  obtain h | h := prime_progression_minor_or_resonant hb X Y ⌈B^2⌉₊ G D₁ D₂
    (floorPos _ (by positivity) hX₁) (floorPos _ (by positivity) hX₂) hG α hB (Nat.le_ceil _)
    (Nat.le_ceil _) hYY (floorBudget _ (by positivity)) (floorBudget _ (by positivity))
    (fun a ha => (max_le (width _ (by positivity)) width₂).trans_lt (hminor a ha))
  · exact Or.inl h
  · obtain ⟨a, hlarge, hrem, hden, happ⟩ := h
    exact Or.inr ⟨a, hlarge, hrem, hden, happ.trans width₂⟩

end

/-! ## The generating function on the major arcs -/

section

noncomputable def unitFourierSum {q : ℕ} [NeZero q] (t : ZMod q) : ℂ :=
  ∑ x : ZMod q, if IsUnit x then ZMod.stdAddChar (x * t) else 0

theorem unitFourierSum_int {q : ℕ} [NeZero q] (t : ℤ) :
    unitFourierSum (t : ZMod q) = generalRamanujanSum q t := by
  rw [unitFourierSum, ← sum_range_residues, generalRamanujanSum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ => by simp [ZMod.isUnit_iff_coprime, mul_comm]

theorem unitFourierSum_mul_unit {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) (t : ZMod q) :
    unitFourierSum ((u : ZMod q) * t) = unitFourierSum t := by
  let F := fun x : ZMod q => if IsUnit x then ZMod.stdAddChar (x * t) else 0
  calc
    _ = ∑ x : ZMod q, F (↑u * x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp [F, IsUnit.mul_iff, u.isUnit, mul_assoc, mul_left_comm]
    _ = _ := u.mulLeft_bijective.sum_comp F

theorem unitFourierSum_unit {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    unitFourierSum (u : ZMod q) = (ArithmeticFunction.moebius q : ℂ) := by
  have h₁ : unitFourierSum (1 : ZMod q) = generalRamanujanSum q 1 := by
    simpa only [Int.cast_one] using unitFourierSum_int (q := q) 1
  rw [← mul_one (u : ZMod q), unitFourierSum_mul_unit, h₁, generalRamanujanSum_eq]
  have hd (z : ℕ) : ((z : ℤ) ∣ 1) ↔ z = 1 := by exact_mod_cast Nat.dvd_one
  simp [hd, Nat.one_mem_divisors.mpr (NeZero.ne q)]

/-- The rational Fourier coefficient of admissible compressed residues in
    a fixed progression, before the common totient normalization. -/
noncomputable def progressionMode {q : ℕ} [NeZero q] (r b a : ZMod q) : ℂ :=
  ∑ h : ZMod q, if IsUnit (r * h + b) then ZMod.stdAddChar (a * h) else 0

theorem progressionMode_of_unit {q : ℕ} [NeZero q] (u a : (ZMod q)ˣ) (b : ZMod q) :
    progressionMode (u : ZMod q) b (a : ZMod q) =
      ZMod.stdAddChar (-((a * u⁻¹ : (ZMod q)ˣ) : ZMod q) * b) * (ArithmeticFunction.moebius q : ℂ) := by
  let v := a * u⁻¹
  let F := fun t : ZMod q => if IsUnit t then ZMod.stdAddChar ((v : ZMod q) * (t - b)) else 0
  have hev : Function.Bijective (fun h : ZMod q => (u : ZMod q) * h + b) :=
    (Equiv.addRight b).bijective.comp u.mulLeft_bijective
  calc
    _ = ∑ h : ZMod q, F (↑u * h + b) := by
      apply Finset.sum_congr rfl
      intro h _
      simp only [F, add_sub_cancel_right, v, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
    _ = ∑ t : ZMod q, F t := hev.sum_comp F
    _ = ZMod.stdAddChar (-(v : ZMod q) * b) * unitFourierSum (v : ZMod q) := by
      rw [unitFourierSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : IsUnit t
      · simp only [F, ht, ite_true, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      · simp [F, ht]
    _ = _ := by rw [unitFourierSum_unit]

theorem progressionMode_of_nonunit {q : ℕ} [NeZero q] {r : ZMod q} (hr : ¬ IsUnit r)
    (b : ZMod q) (a : (ZMod q)ˣ) : progressionMode r b (a : ZMod q) = 0 := by
  obtain ⟨z, hz, hne⟩ : ∃ z : ZMod q, r * z = 0 ∧ z ≠ 0 := by
    by_contra! h
    have hinj : Function.Injective (fun x : ZMod q => r * x) := by
      intro x y he
      change r * x = r * y at he
      exact sub_eq_zero.mp (h _ (by rw [mul_sub, he, sub_self]))
    obtain ⟨w, hw⟩ := Finite.surjective_of_injective hinj 1
    exact hr (IsUnit.of_mul_eq_one w hw)
  let F := fun h : ZMod q => if IsUnit (r * h + b) then ZMod.stdAddChar ((a : ZMod q) * h) else 0
  have hp : ZMod.stdAddChar ((a : ZMod q) * z) ≠ 1 := by
    intro he
    have hzero := ZMod.injective_stdAddChar (he.trans (ZMod.stdAddChar.map_zero_eq_one).symm)
    exact hne (a.mulLeft_bijective.injective (hzero.trans (mul_zero _).symm))
  apply eq_zero_of_mul_eq_self_left hp
  calc
    _ = ∑ h : ZMod q, F (h + z) := by
      rw [progressionMode, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      by_cases hunit : IsUnit (r * h + b)
      · simp [F, mul_add, hz, hunit, AddChar.map_add_eq_mul, mul_comm]
      · simp [F, mul_add, hz, hunit]
    _ = _ := Equiv.sum_comp (Equiv.addRight z) F

/-- The sum over the rational numerators for two compressed progressions.
    A shared prime of the two moduli kills this term; for coprime moduli
    its frequency is the original Goldbach target. -/
theorem progressionMode_pair_sum (r q b c k : ℕ) [NeZero q] :
    (∑ a : (ZMod q)ˣ, progressionMode (r : ZMod q) (b : ZMod q) a *
      progressionMode (r : ZMod q) (c : ZMod q) a * ZMod.stdAddChar (-(a : ZMod q) * (k : ZMod q))) =
      if r.Coprime q then (ArithmeticFunction.moebius q : ℂ) ^ 2 *
        generalRamanujanSum q ((r * k + b + c : ℕ) : ℤ) else 0 := by
  by_cases hr : r.Coprime q
  · rw [ite_eq_left hr]
    let u := ((ZMod.isUnit_iff_coprime r q).mpr hr).unit
    have hu : (u : ZMod q) = r := ((ZMod.isUnit_iff_coprime r q).mpr hr).unit_spec
    let t : ZMod q := -((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((r : ZMod q) * k + b + c)
    have ht (a : (ZMod q)ˣ) : -((a * u⁻¹ : (ZMod q)ˣ) : ZMod q) * b +
        -((a * u⁻¹ : (ZMod q)ˣ) : ZMod q) * c + -(a : ZMod q) * k = (a : ZMod q) * t := by
      dsimp only [t]
      rw [← hu, Units.val_mul, mul_add, mul_add]
      have hmu := u.inv_mul
      linear_combination ((a : ZMod q) * k) * hmu
    have unitSum : (∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * t)) = unitFourierSum t := by
      rw [unitFourierSum, ← Finset.sum_filter]
      apply Finset.sum_bij (fun (a : (ZMod q)ˣ) _ => (a : ZMod q))
      · exact fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isUnit⟩
      · exact fun a _ b _ h => Units.ext h
      · intro x hx
        obtain ⟨a, rfl⟩ := (Finset.mem_filter.mp hx).2
        exact ⟨a, Finset.mem_univ _, rfl⟩
      · exact fun _ _ => rfl
    calc
      _ = (ArithmeticFunction.moebius q : ℂ) ^ 2 * ∑ a : (ZMod q)ˣ,
          ZMod.stdAddChar ((a : ZMod q) * t) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [← hu, progressionMode_of_unit, progressionMode_of_unit]
        rw [← ht, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
        ring
      _ = _ := by
        rw [unitSum]
        have h : unitFourierSum t = unitFourierSum (q := q) ((r : ZMod q) * k + b + c) := by
          simpa only [t, Units.val_neg] using
            unitFourierSum_mul_unit (q := q) (-u⁻¹) ((r : ZMod q) * k + b + c)
        have hh : unitFourierSum ((r * k + b + c : ℕ) : ZMod q) =
            generalRamanujanSum q ((r * k + b + c : ℕ) : ℤ) := by
          simpa only [Int.cast_natCast] using unitFourierSum_int (q := q) ((r * k + b + c : ℕ) : ℤ)
        have eqcast : ((r * k + b + c : ℕ) : ZMod q) = (r : ZMod q) * (k : ZMod q) + b + c := by
          push_cast
          rfl
        rw [eqcast] at hh
        rw [h, hh]
  · rw [ite_eq_right hr]
    have hn : ¬ IsUnit (r : ZMod q) := fun h => hr ((ZMod.isUnit_iff_coprime r q).mp h)
    simp [progressionMode_of_nonunit hn]

private theorem progressionPhase_norm {q : ℕ} [NeZero q] (x : ZMod q) :
    ‖ZMod.stdAddChar x‖ = 1 := by simp [ZMod.stdAddChar_apply]

private theorem progressionPhase_rational {q : ℕ} [NeZero q] (a k : ℕ) :
    abelE ((k : ℝ) * ((a : ℝ) / q)) = ZMod.stdAddChar ((a : ZMod q) * (k : ZMod q)) := by
  rw [show (a : ZMod q) * (k : ZMod q) = (((a * k : ℕ) : ℤ) : ZMod q) by push_cast; rfl,
    ZMod.stdAddChar_coe, abelE]
  congr 1
  push_cast
  ring

noncomputable def compressedSignal (w : ℕ → ℂ) (r b M : ℕ) (α : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 M, w (r * k + b) * abelE ((k : ℝ) * α)

noncomputable def compressedResiduePrefix (w : ℕ → ℂ) (r b q N : ℕ) (h : ZMod q) : ℂ :=
  ∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod q) = h), w (r * k + b)

private theorem rational_prefix (w : ℕ → ℂ) (r b q N : ℕ) [NeZero q] (a : ZMod q)
    (E : ℝ) (h : ∀ h : ZMod q, ‖compressedResiduePrefix w r b q N h -
      (if IsUnit ((r : ZMod q) * h + b) then (r : ℂ) * N / (r * q : ℕ).totient else 0)‖ ≤ E) :
    ‖(∑ k ∈ Finset.Icc 1 N, w (r * k + b) * ZMod.stdAddChar (a * (k : ZMod q))) -
      (N : ℂ) * ((r : ℂ) / (r * q : ℕ).totient * progressionMode (r : ZMod q) b a)‖ ≤ q * E := by
  let phase := fun x : ZMod q => ZMod.stdAddChar (a * x)
  let model := fun h : ZMod q =>
    if IsUnit ((r : ZMod q) * h + b) then (r : ℂ) * N / (r * q : ℕ).totient else 0
  have hrow : (∑ k ∈ Finset.Icc 1 N, w (r * k + b) * phase (k : ZMod q)) =
      ∑ x : ZMod q, compressedResiduePrefix w r b q N x * phase x := by
    rw [← Finset.sum_fiberwise (Finset.Icc 1 N) (fun k : ℕ => (k : ZMod q))]
    apply Finset.sum_congr rfl
    intro x _
    rw [compressedResiduePrefix, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [(Finset.mem_filter.mp hk).2]
  have hmain : (N : ℂ) * ((r : ℂ) / (r * q : ℕ).totient * progressionMode (r : ZMod q) b a) =
      ∑ x : ZMod q, model x * phase x := by
    rw [progressionMode, ← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : IsUnit ((r : ZMod q) * x + b)
    · simp only [model, phase, ite_eq_left hx]
      ring
    · simp only [model, phase, ite_eq_right hx, mul_zero, zero_mul]
  change ‖(∑ k ∈ Finset.Icc 1 N, w (r * k + b) * phase (k : ZMod q)) - _‖ ≤ _
  rw [hrow, hmain, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x : ZMod q, ‖compressedResiduePrefix w r b q N x * phase x - model x * phase x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _x : ZMod q, E := by
      apply Finset.sum_le_sum
      intro x _
      rw [← sub_mul, norm_mul, progressionPhase_norm, mul_one]
      exact h x
    _ = _ := by simp

private theorem additive_abel_bound (d : ℕ → ℂ) (M : ℕ) (β E : ℝ) (hE : 0 ≤ E)
    (hp : ∀ m ≤ M, ‖∑ k ∈ Finset.Icc 1 m, d k‖ ≤ E) :
    ‖∑ k ∈ Finset.Icc 1 M, d k * abelE ((k : ℝ) * β)‖ ≤ E * (1 + 2 * Real.pi * M * |β|) := by
  let z := fun m : ℕ => abelE ((m : ℝ) * β)
  have hdelta (m : ℕ) : ‖z (m + 1) - z m‖ ≤ 2 * Real.pi * |β| := by
    have hphase : z (m+1) - z m = z m * (abelE β - 1) := by
      simp only [z, Nat.cast_add, Nat.cast_one, add_mul, one_mul, class_split_aux_abelE_add, mul_sub, mul_one]
    rw [hphase, norm_mul, class_split_aux_norm_abelE, one_mul]
    have hb := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * β)
    simpa [abelE, Real.norm_eq_abs, abs_mul, Real.pi_pos.le, mul_comm Complex.I] using hb
  change ‖∑ k ∈ Finset.Icc 1 M, d k * z k‖ ≤ _
  rw [abel_class_aux_summation]
  apply (norm_sub_le _ _).trans
  have hfirst : ‖(∑ k ∈ Finset.Icc 1 M, d k) * z M‖ ≤ E := by
    simpa only [norm_mul, z, class_split_aux_norm_abelE, mul_one] using hp M le_rfl
  have hrest : ‖∑ m ∈ Finset.range M, (∑ k ∈ Finset.Icc 1 m, d k) * (z (m + 1) - z m)‖ ≤
      M * (E * (2 * Real.pi * |β|)) := by
    apply (norm_sum_le _ _).trans
    convert_to _ ≤ ∑ _m ∈ Finset.range M, E * (2 * Real.pi * |β|) using 1
    · simp
    apply Finset.sum_le_sum
    intro m hm
    rw [norm_mul]
    exact mul_le_mul (hp m (Finset.mem_range.mp hm).le) (hdelta m) (norm_nonneg _) hE
  exact (add_le_add hfirst hrest).trans_eq (by ring)

/-- The major-arc approximation in progression coordinates. Bounds on the
    ordinary residue-class prefixes are sufficient at every nearby frequency. -/
theorem compressed_major_abel (w : ℕ → ℂ) (r b q a M : ℕ) [NeZero q] (β E : ℝ) (hE : 0 ≤ E)
    (hrows : ∀ N ≤ M, ∀ x : ZMod q, ‖compressedResiduePrefix w r b q N x -
      (if IsUnit ((r : ZMod q) * x + b) then (r : ℂ) * N / (r * q : ℕ).totient else 0)‖ ≤ E) :
    ‖compressedSignal w r b M ((a : ℝ) / q + β) -
      ((r : ℂ) / (r * q : ℕ).totient * progressionMode (r : ZMod q) b a) * abelK M β‖ ≤
      (q : ℝ) * E * (1 + 2 * Real.pi * M * |β|) := by
  let C := (r : ℂ) / (r * q : ℕ).totient * progressionMode (r : ZMod q) b a
  let d := fun k : ℕ => w (r * k + b) * ZMod.stdAddChar ((a : ZMod q) * (k : ZMod q)) - C
  have hd (N : ℕ) (hN : N ≤ M) : ‖∑ k ∈ Finset.Icc 1 N, d k‖ ≤ (q : ℝ) * E := by
    simpa [d, C, Finset.sum_sub_distrib, Nat.card_Icc, nsmul_eq_mul] using
      rational_prefix w r b q N a E (hrows N hN)
  have heq : compressedSignal w r b M ((a : ℝ) / q + β) - C * abelK M β =
      ∑ k ∈ Finset.Icc 1 M, d k * abelE ((k : ℝ) * β) := by
    rw [compressedSignal, abelK, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_add, class_split_aux_abelE_add, progressionPhase_rational]
    dsimp only [d]
    ring
  change ‖_ - C * _‖ ≤ _
  rw [heq]
  exact additive_abel_bound d M β _ (by positivity) hd

noncomputable def progressionPrefix (w : ℕ → ℂ) (Y d b : ℕ) : ℂ :=
  ∑ m ∈ (Finset.range (Y + 1)).filter (fun m => Nat.ModEq d m b), w m

private theorem compressed_cast_iff {r q : ℕ} [NeZero q] (hr : 0 < r) (b k : ℕ) (h : ZMod q) :
    Nat.ModEq (r * q) (r * k + b) (r * h.val + b) ↔ (k : ZMod q) = h := by
  rw [Nat.ModEq.add_iff_right (Nat.ModEq.refl b), Nat.ModEq.mul_left_cancel_iff' hr.ne',
    ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]

/-- Subtracting the ordinary progression sums at the two endpoints gives the
    exact sum in the compressed coordinates. -/
theorem compressed_prefix_eq_difference (w : ℕ → ℂ) (r b q N : ℕ) [NeZero q]
    (hr : 0 < r) (h : ZMod q) :
    compressedResiduePrefix w r b q N h =
      progressionPrefix w (r * N + b) (r * q) (r * h.val + b) -
        progressionPrefix w b (r * q) (r * h.val + b) := by
  let C := r * h.val + b
  have hb : b ≤ r * N + b := Nat.le_add_left _ _
  calc
    _ = ∑ m ∈ (Finset.Ioc b (r * N + b)).filter (fun m => Nat.ModEq (r * q) m C), w m := by
      apply Finset.sum_bij (fun (k : ℕ) _ => r * k + b)
      · intro k hk
        obtain ⟨hI, he⟩ := Finset.mem_filter.mp hk
        obtain ⟨hk₁, hkN⟩ := Finset.mem_Icc.mp hI
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, (compressed_cast_iff hr b k h).mpr he⟩
        · have hpos := Nat.mul_pos hr hk₁
          omega
        · exact Nat.add_le_add_right (Nat.mul_le_mul_left r hkN) b
      · intro k _ j _ hkj
        exact Nat.eq_of_mul_eq_mul_left hr (Nat.add_right_cancel hkj)
      · intro m hm
        obtain ⟨hI, hmod⟩ := Finset.mem_filter.mp hm
        obtain ⟨hbm, hmN⟩ := Finset.mem_Ioc.mp hI
        have hstep : Nat.ModEq r C b := by simp [C, Nat.ModEq, Nat.add_mod]
        have hmodr := (hmod.of_dvd (dvd_mul_right r q)).trans hstep
        obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hbm.le).mp hmodr.symm
        have hkm : r * k + b = m := by omega
        have hk₀ : 0 < k := by
          by_contra! hh
          have : k = 0 := Nat.eq_zero_of_le_zero hh
          simp [this] at hkm
          omega
        have hkN : k ≤ N := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (hkm ▸ hmN)) hr
        have hc := (compressed_cast_iff hr b k h).mp (hkm ▸ hmod)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk₀, hkN⟩, hc⟩, hkm⟩
      · exact fun k _ => rfl
    _ = _ := by
      have hI : Finset.Ioc b (r * N + b) = Finset.Ico (b + 1) (r * N + b + 1) := by
        ext m
        simp only [Finset.mem_Ioc, Finset.mem_Ico]
        omega
      simp only [C, progressionPrefix, Finset.sum_filter, hI, Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hb)]

private theorem admissible_compressed_class (r b q : ℕ) [NeZero q] (hb : b.Coprime r) (h : ZMod q) :
    IsUnit ((r : ZMod q) * h + b) ↔ (r * h.val + b).Coprime (r * q) := by
  have hbr : (r * h.val + b).Coprime r := by simpa [Nat.coprime_comm, Nat.add_comm] using hb
  have hv : ((r * h.val + b : ℕ) : ZMod q) = (r : ZMod q) * h + b := by simp
  rw [← hv, ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right]
  exact ⟨fun hq => ⟨hbr, hq⟩, And.right⟩

/-- Progression discrepancies measured in the original integer variable,
    simultaneously at every endpoint. A nonunit class has zero main term. -/
def progressionPrefixEstimate (w : ℕ → ℂ) (Y d : ℕ) (E : ℝ) : Prop :=
  ∀ y ≤ Y, ∀ c < d, ‖progressionPrefix w y d c -
    (if c.Coprime d then (y : ℂ) / d.totient else 0)‖ ≤ E

theorem compressed_major_of_ap (w : ℕ → ℂ) (r b q a M : ℕ) [NeZero q]
    (hr : 0 < r) (hb : b < r) (hb' : b.Coprime r) (β E : ℝ) (hE : 0 ≤ E)
    (hPrefix : progressionPrefixEstimate w (r * M + b) (r * q) E) :
    ‖compressedSignal w r b M ((a : ℝ) / q + β) -
      ((r : ℂ) / (r * q : ℕ).totient * progressionMode (r : ZMod q) b a) * abelK M β‖ ≤
      q * (2 * E) * (1 + 2 * Real.pi * M * |β|) := by
  apply compressed_major_abel _ _ _ _ _ _ _ _ (by positivity)
  intro N hN h
  let c := r * h.val + b
  have hc : c < r * q := calc
    _ < r * h.val + r := Nat.add_lt_add_left hb _
    _ = r * (h.val + 1) := (Nat.mul_succ ..).symm
    _ ≤ r * q := Nat.mul_le_mul_left _ h.val_lt
  have h₁ := hPrefix (r * N + b) (Nat.add_le_add_right (Nat.mul_le_mul_left r hN) b) c hc
  have h₀ := hPrefix b (Nat.le_add_left _ _) c hc
  have hcrit := admissible_compressed_class r b q hb' h
  let main := fun y : ℕ => if c.Coprime (r * q) then (y : ℂ) / (r * q : ℕ).totient else 0
  have heq : compressedResiduePrefix w r b q N h -
      (if IsUnit ((r : ZMod q) * h + b) then (r : ℂ) * N / (r * q : ℕ).totient else 0) =
      (progressionPrefix w (r*N+b) (r*q) c - main (r*N+b)) -
        (progressionPrefix w b (r*q) c - main b) := by
    rw [compressed_prefix_eq_difference _ _ _ _ _ hr]
    by_cases hd : c.Coprime (r*q)
    · simp only [main, ite_eq_left hd, ite_eq_left (hcrit.mpr hd), Nat.cast_add, Nat.cast_mul, c]
      ring
    · simp [main, hd, mt hcrit.mp hd, c]
  rw [heq]
  exact (norm_sub_le _ _).trans (by linarith only [h₁, h₀])

end

/-! ## The finite singular series -/

section

open scoped Classical

/-- The local additive correction to the unrestricted Goldbach main term. -/
noncomputable def goldbachEulerTerm (n p : ℕ) : ℝ :=
  (if p ∣ n then (p : ℝ) - 1 else -1) / ((p : ℝ) - 1) ^ 2

private def multipleWeight (n : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun z => if z ∣ n then (z : ℂ) else 0, by simp⟩

private theorem multipleWeight_mult (n : ℕ) : (multipleWeight n).IsMultiplicative := by
  constructor
  · simp [multipleWeight]
  · intro a b hab
    change (if a * b ∣ n then ((a * b : ℕ) : ℂ) else 0) =
      (if a ∣ n then (a : ℂ) else 0) * (if b ∣ n then (b : ℂ) else 0)
    have hh : a * b ∣ n ↔ a ∣ n ∧ b ∣ n :=
      ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
        fun h => hab.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [hh, ha, hb]

/-- The Ramanujan sum in the major-arc series splits at every squarefree modulus. -/
theorem squarefree_ramanujan_product {q : ℕ} [NeZero q] (hs : Squarefree q) (n : ℕ) :
    generalRamanujanSum q n =
      ∏ p ∈ q.primeFactors, (if p ∣ n then (p : ℂ) - 1 else -1) := by
  let u := multipleWeight n
  let m : ArithmeticFunction ℂ := ArithmeticFunction.moebius
  have hm : m.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.intCast
  have he := (multipleWeight_mult n).prodPrimeFactors_add_of_squarefree hm hs
  rw [ArithmeticFunction.prodPrimeFactors_apply hs.ne_zero] at he
  have hram : generalRamanujanSum q n = (u * m) q := by
    rw [generalRamanujanSum_eq, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => u x * m y)]
    apply Finset.sum_congr rfl
    intro z hz
    change (if (z : ℤ) ∣ (n : ℤ) then _ else _) = (if z ∣ n then (z : ℂ) else 0) * _
    by_cases hd : z ∣ n <;> simp [Int.natCast_dvd_natCast, hd, m]
  rw [hram, ← he]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  change (if p ∣ n then (p : ℂ) else 0) + (ArithmeticFunction.moebius p : ℂ) = _
  rw [ArithmeticFunction.moebius_apply_prime hprime]
  by_cases hd : p ∣ n <;> simp [hd, sub_eq_add_neg]

theorem major_series_term {q : ℕ} [NeZero q] (hs : Squarefree q) (n : ℕ) :
    (ArithmeticFunction.moebius q : ℂ) ^ 2 * generalRamanujanSum q n / (q.totient : ℂ) ^ 2 =
      ((∏ p ∈ q.primeFactors, goldbachEulerTerm n p : ℝ) : ℂ) := by
  have hmu : (ArithmeticFunction.moebius q : ℂ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs
  have hphiNat : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_prod_factorization hs.ne_zero]
    apply Finset.prod_congr rfl
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    simp [Nat.factorization_eq_one_of_squarefree hs hpr (Nat.dvd_of_mem_primeFactors hp)]
  rw [hmu, one_mul, squarefree_ramanujan_product hs, hphiNat, Nat.cast_prod, ← Finset.prod_pow,
    ← Finset.prod_div_distrib, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  by_cases hd : p ∣ n <;> simp [goldbachEulerTerm, hd, Nat.cast_sub hpr.one_le]

def primesInModel (X r : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun p => p.Prime ∧ p.Coprime r)

noncomputable def finiteSingular (X r n : ℕ) : ℝ :=
  ∏ p ∈ primesInModel X r, (1 + goldbachEulerTerm n p)

private theorem prod_one_add_over_divisors (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (w : ℕ → ℝ) :
    ∏ p ∈ P, (1 + w p) = ∑ d ∈ (∏ p ∈ P, p).divisors, ∏ p ∈ d.primeFactors, w p := by
  let D := ∏ p ∈ P, p
  have hD : Squarefree D := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun a ha b hb hab => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP a ha) (hP b hb)).mpr hab))
    (fun p hp => (hP p hp).prime.squarefree)
  have hdPF : D.primeFactors = P := Nat.primeFactors_prod hP
  let f := ArithmeticFunction.prodPrimeFactors w
  have hf : f.IsMultiplicative := ArithmeticFunction.IsMultiplicative.prodPrimeFactors w
  have h := hf.prodPrimeFactors_one_add_of_squarefree hD
  rw [hdPF] at h
  calc
    _ = ∏ p ∈ P, (1 + f p) := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [f, ArithmeticFunction.prodPrimeFactors_apply (hP p hp).ne_zero, (hP p hp).primeFactors]
    _ = _ := h.trans (Finset.sum_congr rfl (fun d hd =>
      ArithmeticFunction.prodPrimeFactors_apply (Nat.pos_of_mem_divisors hd).ne'))

/-- A finite singular model contains every squarefree coprime denominator up to X. -/
theorem small_mem_model_divisors {X r q : ℕ} (hqX : q ≤ X) (hs : Squarefree q) (hqr : q.Coprime r) :
    q ∈ (∏ p ∈ primesInModel X r, p).divisors := by
  let P := primesInModel X r
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (Finset.mem_filter.mp hp).2.1
  have hd : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp => (hP p hp).pos
  have hsub : q.primeFactors ⊆ P := by
    intro p hp
    obtain ⟨hprime, hpq, hq⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hpq).trans hqX)),
      hprime, Nat.Coprime.of_dvd_left hpq hqr⟩
  apply Nat.mem_divisors.mpr
  exact ⟨(Nat.prod_primeFactors_of_squarefree hs) ▸ Finset.prod_dvd_prod_of_subset _ _ id hsub, hd.ne'⟩

private theorem prime_euler_upper {p : ℕ} (hp : p.Prime) (n : ℕ) :
    1 + Real.sqrt p * |goldbachEulerTerm n p| ≤
      (1 + 4 * (p : ℝ) ^ (-(3 / 2) : ℝ)) * (if p ∣ n then 4 else 1) := by
  have hx : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < (p : ℝ) := by linarith
  have hsub : 0 < (p : ℝ) - 1 := by linarith
  have hs0 := Real.sqrt_nonneg (p : ℝ)
  have hpow : (p : ℝ) ^ (-(3 / 2) : ℝ) = Real.sqrt p / (p : ℝ) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_sub hpos]
    norm_num
  have hbase : 0 ≤ 4 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by positivity
  by_cases hd : p ∣ n
  · have he : goldbachEulerTerm n p = 1 / ((p : ℝ) - 1) := by
      unfold goldbachEulerTerm
      rw [ite_eq_left hd]
      field_simp
    have hs : Real.sqrt p ≤ (p : ℝ) := (Real.sqrt_le_left hpos.le).mpr
      (by nlinarith [mul_le_mul_of_nonneg_right hx hpos.le])
    have hl : Real.sqrt p / ((p : ℝ) - 1) ≤ 2 := (div_le_iff₀ hsub).mpr (by linarith)
    rw [ite_eq_left hd, he, abs_of_nonneg (by positivity), mul_one_div]
    linarith
  · have he : |goldbachEulerTerm n p| = 1 / ((p : ℝ) - 1) ^ 2 := by
      simp [goldbachEulerTerm, hd, abs_div]
    rw [ite_eq_right hd, mul_one, he, hpow, mul_one_div]
    apply add_le_add le_rfl
    have hsq : (p : ℝ) ^ 2 ≤ 4 * ((p : ℝ) - 1) ^ 2 := by
      have hz := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 3 * (p : ℝ) - 2 by linarith)
      nlinarith only [hz]
    rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hsub) (sq_pos_of_pos hpos)]
    nlinarith only [mul_le_mul_of_nonneg_left hsq hs0]

private theorem divisor_prime_product_bound {n : ℕ} (hn : n ≠ 0) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (if p ∣ n then (4 : ℝ) else 1)) ≤ (n.divisors.card : ℝ) ^ 2 := by
  let S := P.filter (fun p => p ∣ n)
  have hsub : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpP, hd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hP p hpP, hd, hn⟩
  have hc : 2 ^ S.card ≤ n.divisors.card := by
    calc
      _ = ∏ _p ∈ S, 2 := by simp
      _ ≤ ∏ _p ∈ n.primeFactors, (2 : ℕ) := Finset.prod_le_prod_of_subset_of_one_le hsub (by simp)
      _ ≤ n.divisors.card := by
        rw [Nat.card_divisors hn]
        exact Finset.prod_le_prod (fun p hp => by
          have h := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
          omega)
  calc
    _ = 4 ^ S.card := by simp only [← Finset.prod_filter, Finset.prod_const, S]
    _ = ((2 ^ S.card : ℕ) : ℝ) ^ 2 := by push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hc) 2

/-- An absolute constant in the Rankin estimate for the singular-series tail. -/
noncomputable def singularTailConstant : ℝ :=
  Real.exp (∑' k : ℕ, 4 * (k : ℝ) ^ (-(3 / 2) : ℝ))

private theorem weighted_euler_product_bound {n : ℕ} (hn : n ≠ 0) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (1 + Real.sqrt p * |goldbachEulerTerm n p|)) ≤
      singularTailConstant * (n.divisors.card : ℝ) ^ 2 := by
  let g := fun p : ℕ => 4 * (p : ℝ) ^ (-(3 / 2) : ℝ)
  have hg (p : ℕ) : 0 ≤ g p := by dsimp [g]; positivity
  have hs : Summable g := ((Real.summable_nat_rpow.mpr (by norm_num : (-(3 / 2) : ℝ) < -1)).mul_left 4)
  have hbound : (∏ p ∈ P, (1 + g p)) ≤ singularTailConstant :=
    (Real.prod_one_add_le_exp_sum P hg).trans
      (Real.exp_le_exp.mpr (hs.sum_le_tsum P (fun p _ => hg p)))
  calc
    _ ≤ ∏ p ∈ P, ((1 + g p) * (if p ∣ n then (4 : ℝ) else 1)) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun p hp => prime_euler_upper (hP p hp) n)
    _ = _ := Finset.prod_mul_distrib
    _ ≤ _ := mul_le_mul hbound (divisor_prime_product_bound hn P hP)
      (Finset.prod_nonneg fun p _ => by split <;> positivity) (Real.exp_pos _).le

/-- Uniform truncation of the finite Euler model. Every modulus in this model
    is squarefree, so its square root also factors prime by prime. -/
theorem finiteSingular_tail {n : ℕ} (hn : n ≠ 0) (X r H : ℕ) :
    let D := ∏ p ∈ primesInModel X r, p
    |finiteSingular X r n - ∑ d ∈ D.divisors.filter (fun d => d ≤ H),
      ∏ p ∈ d.primeFactors, goldbachEulerTerm n p| * Real.sqrt H ≤
      singularTailConstant * (n.divisors.card : ℝ) ^ 2 := by
  intro D
  let P := primesInModel X r
  let a := fun d : ℕ => ∏ p ∈ d.primeFactors, goldbachEulerTerm n p
  let b := fun d : ℕ => ∏ p ∈ d.primeFactors, Real.sqrt p * |goldbachEulerTerm n p|
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (Finset.mem_filter.mp hp).2.1
  have hD : Squarefree D := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun x hx y hy hxy => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP x hx) (hP y hy)).mpr hxy))
    (fun p hp => (hP p hp).prime.squarefree)
  have hfull : finiteSingular X r n = ∑ d ∈ D.divisors, a d := prod_one_add_over_divisors P hP _
  let T := D.divisors.filter (fun d => ¬ d ≤ H)
  have hsplit : finiteSingular X r n - ∑ d ∈ D.divisors.filter (fun d => d ≤ H), a d = ∑ d ∈ T, a d := by
    have h := Finset.sum_filter_add_sum_filter_not D.divisors (fun d => d ≤ H) a
    rw [hfull, ← h]
    ring
  have hweight (d : ℕ) (hd : d ∈ D.divisors) : |a d| * Real.sqrt d = b d := by
    have hsq := Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd) hD
    have hs : Real.sqrt (d : ℝ) = ∏ p ∈ d.primeFactors, Real.sqrt p := by
      rw [← Real.sqrt_prod _ (fun p _ => Nat.cast_nonneg p), ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    dsimp only [b]
    rw [hs, Finset.prod_mul_distrib, mul_comm]
    simp [a, Finset.abs_prod]
  change |finiteSingular X r n - ∑ d ∈ D.divisors.filter (fun d => d ≤ H), a d| * Real.sqrt H ≤ _
  rw [hsplit]
  calc
    _ ≤ (∑ d ∈ T, |a d|) * Real.sqrt H :=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)
    _ = ∑ d ∈ T, |a d| * Real.sqrt H := Finset.sum_mul ..
    _ ≤ ∑ d ∈ T, b d := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hD', hgt⟩ := Finset.mem_filter.mp hd
      rw [← hweight d hD']
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_of_not_ge hgt))) (abs_nonneg _)
    _ ≤ ∑ d ∈ D.divisors, b d := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun d _ _ => Finset.prod_nonneg (fun p _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)))
    _ = ∏ p ∈ P, (1 + Real.sqrt p * |goldbachEulerTerm n p|) := (prod_one_add_over_divisors P hP _).symm
    _ ≤ _ := weighted_euler_product_bound hn P hP

private theorem consecutive_product_floor (N : ℕ) :
    (∏ p ∈ Finset.Icc 3 (N + 2), (1 - 1 / ((p : ℝ) - 1) ^ 2)) =
      ((N : ℝ) + 2) / (2 * ((N : ℝ) + 1)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 3 ≤ N + 2 + 1), ih]
    have hstep : ((N : ℝ) + 2) / (2 * (N + 1)) * (1 - 1 / ((N : ℝ) + 2) ^ 2) =
        (N + 3) / (2 * ((N : ℝ) + 2)) := by field_simp; ring
    convert hstep using 1 <;> push_cast <;> ring

theorem finiteSingular_lower (X r n : ℕ) (heven : 2 ∣ n) : (1 / 2 : ℝ) ≤ finiteSingular X r n := by
  let P := primesInModel X r
  let S := P.filter (fun p => 2 < p)
  let w := fun p : ℕ => 1 - 1 / ((p : ℝ) - 1)^2
  have hnon (p : ℕ) (hp : 3 ≤ p) : 0 ≤ w p := by
    have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
    have hx : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hs : 1 ≤ ((p : ℝ) - 1)^2 := by nlinarith [sq_nonneg ((p : ℝ) - 1 - 2)]
    exact sub_nonneg.mpr (div_le_self zero_le_one hs)
  have hsub : S ⊆ Finset.Icc 3 (X + 2) := by
    intro p hp
    obtain ⟨hpP, hp3⟩ := Finset.mem_filter.mp hp
    have hpX := Finset.mem_range.mp (Finset.mem_filter.mp hpP).1
    exact Finset.mem_Icc.mpr ⟨hp3, by omega⟩
  calc
    _ ≤ ((X : ℝ) + 2) / (2 * ((X : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    _ = ∏ p ∈ Finset.Icc 3 (X + 2), w p := (consecutive_product_floor X).symm
    _ ≤ ∏ p ∈ S, w p := Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      (fun p hp => hnon p (Finset.mem_Icc.mp hp).1) (fun p _ _ => sub_le_self _ (by positivity))
    _ = ∏ p ∈ P, if 2 < p then w p else 1 := Finset.prod_filter _ _
    _ ≤ _ := by
      apply Finset.prod_le_prod₀
      · intro p _
        split_ifs with hp
        · exact hnon p hp
        · norm_num
      · intro p hp
        have hprime := (Finset.mem_filter.mp hp).2.1
        by_cases hp3 : 2 < p
        · rw [ite_eq_left hp3]
          dsimp [w, goldbachEulerTerm]
          split_ifs with hd
          · have hx : 0 ≤ (p : ℝ) - 1 := by
              exact sub_nonneg.mpr (by exact_mod_cast hprime.one_le)
            nlinarith only [div_nonneg hx (sq_nonneg ((p : ℝ) - 1)), div_nonneg zero_le_one (sq_nonneg ((p : ℝ) - 1))]
          · apply le_of_eq
            ring
        · have h2 : p = 2 := le_antisymm (le_of_not_gt hp3) hprime.two_le
          subst p
          norm_num [heven, goldbachEulerTerm]

noncomputable def goldbachRamanujanTerm (n q : ℕ) : ℂ :=
  if h : q = 0 then 0 else
    let : NeZero q := ⟨h⟩
    (ArithmeticFunction.moebius q : ℂ) ^ 2 * generalRamanujanSum q n / (q.totient : ℂ) ^ 2

noncomputable def truncatedSingular (r H n : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 H).filter (fun q => r.Coprime q), goldbachRamanujanTerm n q

theorem truncatedSingular_error {n X H : ℕ} (hn : n ≠ 0) (hHX : H ≤ X) (r : ℕ) :
    ‖(finiteSingular X r n : ℂ) - truncatedSingular r H n‖ * Real.sqrt H ≤
      singularTailConstant * (n.divisors.card : ℝ) ^ 2 := by
  let P := primesInModel X r
  let D := ∏ p ∈ P, p
  let F := (Finset.Icc 1 H).filter (fun q => r.Coprime q)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (Finset.mem_filter.mp hp).2.1
  have hD : Squarefree D := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun x hx y hy hxy => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP x hx) (hP y hy)).mpr hxy))
    (fun p hp => (hP p hp).prime.squarefree)
  have hDr : D.Coprime r := Nat.coprime_prod_left_iff.mpr (fun p hp => (Finset.mem_filter.mp hp).2.2)
  have hset : F.filter Squarefree = D.divisors.filter (fun q => q ≤ H) := by
    ext q
    simp only [F, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨_, hq⟩, hc⟩, hs⟩
      exact ⟨small_mem_model_divisors (hq.trans hHX) hs hc.symm, hq⟩
    · rintro ⟨hd, hq⟩
      have hdiv := Nat.dvd_of_mem_divisors hd
      exact ⟨⟨⟨Nat.pos_of_mem_divisors hd, hq⟩, (Nat.Coprime.of_dvd_left hdiv hDr).symm⟩,
        Squarefree.squarefree_of_dvd hdiv hD⟩
  let a := fun q => ∏ p ∈ Nat.primeFactors q, goldbachEulerTerm n p
  have hsum : truncatedSingular r H n = ((∑ q ∈ D.divisors.filter (fun q => q ≤ H), a q : ℝ) : ℂ) := by
    rw [← hset, Complex.ofReal_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    let : NeZero q := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1⟩
    rw [goldbachRamanujanTerm, dite_eq_right (NeZero.ne q)]
    by_cases hs : Squarefree q
    · rw [ite_eq_left hs]
      exact major_series_term hs n
    · simp [hs, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
  rw [hsum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact finiteSingular_tail hn X r H

private theorem finiteSingular_split {X r : ℕ} (hr : 0 < r) (hrX : r ≤ X) (n : ℕ) :
    finiteSingular X 1 n = finiteSingular X r n * ∏ p ∈ r.primeFactors, (1 + goldbachEulerTerm n p) := by
  have hset : primesInModel X 1 = primesInModel X r ∪ r.primeFactors := by
    ext p
    simp only [primesInModel, Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨hx, hp, _⟩
      by_cases h : p ∣ r
      · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hp, h, hr.ne'⟩)
      · exact Or.inl ⟨hx, hp, hp.coprime_iff_not_dvd.mpr h⟩
    · rintro (⟨hx,hp,_⟩ | hmem)
      · exact ⟨hx, hp, by simp⟩
      · obtain ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp hmem
        exact ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hr hdiv).trans hrX), hp, by simp⟩
  have hdis : Disjoint (primesInModel X r) r.primeFactors := by
    apply Finset.disjoint_left.mpr
    intro p hp hpr
    obtain ⟨_, hprime, hcop⟩ := Finset.mem_filter.mp hp
    exact (hprime.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hpr)
  rw [finiteSingular, hset, Finset.prod_union hdis]
  rfl

/-- Salmensuu's singular series outside the modulus, with the coordinate
    rescaling, has the same admissible-class denominator as the quadratic sieve. -/
theorem major_main_normalization {X r : ℕ} (hr : Squarefree r) (ho : ¬ 2 ∣ r) (hrX : r ≤ X) (n : ℕ) :
    ((r : ℝ) / r.totient) ^ 2 * finiteSingular X r n / r =
      finiteSingular X 1 n / ((∏ p ∈ r.primeFactors, if p ∣ n then p - 1 else p - 2 : ℕ) : ℝ) := by
  let psi := ∏ p ∈ r.primeFactors, if p ∣ n then p - 1 else p - 2
  have hrpos := Nat.pos_of_ne_zero hr.ne_zero
  have hpr (p : ℕ) (hp : p ∈ r.primeFactors) : 2 < p := by
    have h := (Nat.prime_of_mem_primeFactors hp).two_le
    have hne : p ≠ 2 := fun he => ho (he ▸ Nat.dvd_of_mem_primeFactors hp)
    omega
  have hpsi : 0 < psi := Finset.prod_pos (fun p hp => by have := hpr p hp; split <;> omega)
  have hphi : (r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hrpos).ne'
  have hψ : (psi : ℝ) ≠ 0 := by exact_mod_cast hpsi.ne'
  have hnat : r.totient = ∏ p ∈ r.primeFactors, (p - 1) := by
    have he := Nat.totient_mul_prod_primeFactors r
    rw [Nat.prod_primeFactors_of_squarefree hr, mul_comm r] at he
    exact Nat.eq_of_mul_eq_mul_right hrpos he
  have hpiden : (∏ p ∈ r.primeFactors, (1 + goldbachEulerTerm n p)) * (r.totient : ℝ) ^ 2 =
      (r : ℝ) * psi := by
    have hrprod : (∏ p ∈ r.primeFactors, (p : ℝ)) = r := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hr]
    rw [hnat, Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    conv_rhs => rw [← hrprod]; unfold psi; rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp₁ := (Nat.prime_of_mem_primeFactors hp).one_le
    have hp₂ := (Nat.prime_of_mem_primeFactors hp).two_le
    have hne : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp₂
      linarith
    by_cases hd : p ∣ n <;>
      simp only [goldbachEulerTerm, hd, ite_true, ite_false, Nat.cast_sub hp₁, Nat.cast_one,
        Nat.cast_sub hp₂, Nat.cast_ofNat] <;> field_simp [hne] <;> ring
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne_zero
  change _ = finiteSingular X 1 n / (psi : ℝ)
  rw [finiteSingular_split hrpos hrX]
  field_simp [hphi, hψ, hrR]
  linear_combination -finiteSingular X r n * hpiden

end

/-! ## Truncation of the real major-arc kernel -/

section

open MeasureTheory

private theorem continuous_kernel (M : ℕ) : Continuous (abelK M) := by
  unfold abelK abelE
  fun_prop

private theorem continuous_kernel_integrand (M H : ℕ) :
    Continuous (fun t => (abelK M t)^2 * abelE (-(H : ℝ) * t)) := by
  exact ((continuous_kernel _).pow 2).mul (Conjectures.Goldbach.AnalyticLargeSieve_aux.continuous_Ex.comp
    (continuous_const.mul continuous_id))

set_option maxHeartbeats 600000 in
private theorem kernel_integrand_orth (M H : ℕ) (x : ℝ) :
    (∫ t in x..(x+1), (abelK M t)^2 * abelE (-(H : ℝ) * t)) =
      ∑ k ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 M, if k+j=H then (1 : ℂ) else 0 := by
  let I := Finset.Icc 1 M
  have hsum (t : ℝ) : (abelK M t)^2 * abelE (-(H : ℝ) * t) =
      ∑ k ∈ I, ∑ j ∈ I, abelE (((k : ℝ) + j - H) * t) := by
    rw [sq, abelK, Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← class_split_aux_abelE_add, ← class_split_aux_abelE_add]
    congr 1
    ring
  have hi (k j : ℕ) : IntervalIntegrable (fun t => abelE (((k : ℝ) + j - H) * t)) volume x (x+1) :=
    (Conjectures.Goldbach.AnalyticLargeSieve_aux.continuous_Ex.comp
      (continuous_const.mul continuous_id)).intervalIntegrable ..
  simp_rw [hsum]
  rw [intervalIntegral.integral_finsetSum (s := I) (f := fun k t => ∑ j ∈ I, abelE (((k : ℝ) + j - H)*t))
    (fun k _ => (show Continuous (fun t : ℝ => ∑ j ∈ I, abelE (((k : ℝ) + j - H)*t)) from
      continuous_finsetSum _ (fun j _ => Conjectures.Goldbach.AnalyticLargeSieve_aux.continuous_Ex.comp
        (continuous_const.mul continuous_id))).intervalIntegrable ..)]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_finsetSum (s := I) (f := fun j t => abelE (((k : ℝ) + j - H)*t)) (fun j _ => hi k j)]
  apply Finset.sum_congr rfl
  intro j _
  have h := Conjectures.Goldbach.AnalyticLargeSieve_aux.orth ((k : ℤ) + j - H) x
  have heq : ((k : ℤ) + j - H = 0) ↔ k + j = H := by omega
  simpa only [Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex, abelE, Int.cast_sub, Int.cast_add, Int.cast_natCast, heq] using h

theorem kernel_integral_full (M H : ℕ) (hH : H ≤ M) (x : ℝ) :
    (∫ t in x..(x+1), (abelK M t)^2 * abelE (-(H : ℝ) * t)) = ((H - 1 : ℕ) : ℂ) := by
  rw [kernel_integrand_orth]
  have hrow (k : ℕ) : (∑ j ∈ Finset.Icc 1 M, if k+j=H then (1:ℂ) else 0) =
      if k < H then 1 else 0 := by
    by_cases hk : k < H
    · have he (j : ℕ) : k + j = H ↔ j = H - k := by omega
      have hm : H - k ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp [he, hk, hm]
    · rw [ite_eq_right hk]
      exact Finset.sum_eq_zero (fun j hj => ite_eq_right (by have := (Finset.mem_Icc.mp hj).1; omega))
  simp_rw [hrow]
  rw [← Finset.sum_filter]
  have hI : (Finset.Icc 1 M).filter (fun k => k < H) = Finset.Icc 1 (H-1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  simp [hI, Nat.card_Icc]

private theorem phase_pow (t : ℝ) (k : ℕ) : abelE ((k : ℝ) * t) = (abelE t)^k := by
  induction k with
  | zero => simp [abelE]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, class_split_aux_abelE_add, ih, pow_succ]

theorem norm_abelK_away (M : ℕ) {t : ℝ} (ht : 0 < |t|) (hh : |t| ≤ 1/2) :
    ‖abelK M t‖ ≤ 1 / |t| := by
  have hs : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
    have h := OAI.Problem337.sin_pi_mul_lower_on_middle ht (le_refl _) (by linarith : |t| ≤ 1 - |t|)
    rcases le_or_gt 0 t with hpos | hneg
    · rw [abs_of_nonneg hpos] at h ⊢
      exact h.trans (le_abs_self _)
    · simp only [abs_of_neg hneg, mul_neg, Real.sin_neg] at h
      rw [abs_of_neg hneg]
      simpa only [mul_neg] using h.trans (neg_le_abs _)
  have hz : Real.sin (Real.pi*t) ≠ 0 := fun h => by rw [h, abs_zero] at hs; linarith
  have he : abelE t = Complex.exp (Complex.I * (2 * Real.pi * t : ℝ)) := by
    unfold abelE
    rw [mul_comm]
  have hgeom : ‖∑ j ∈ Finset.range (M+1), abelE ((j:ℝ)*t)‖ ≤ 1 / |Real.sin (Real.pi*t)| := by
    simp_rw [phase_pow, he]
    exact OAI.Problem337.norm_geometric_phase_sum_le hz (M+1)
  have heq : abelK M t = (∑ j ∈ Finset.range (M+1), abelE ((j:ℝ)*t)) - 1 := by
    have hI : Finset.range (M+1) = insert 0 (Finset.Icc 1 M) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hI, Finset.sum_insert (by simp), abelK]
    simp [abelE]
  rw [heq]
  calc
    _ ≤ ‖∑ j ∈ Finset.range (M+1), abelE ((j:ℝ)*t)‖ + 1 := by
      simpa using norm_sub_le (∑ j ∈ Finset.range (M+1), abelE ((j:ℝ)*t)) (1:ℂ)
    _ ≤ 1 / (2*|t|) + 1 := add_le_add (hgeom.trans (one_div_le_one_div_of_le (by positivity) hs)) le_rfl
    _ ≤ 1 / |t| := by field_simp; linarith

private theorem integral_inv_sq_le (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / t ^ 2) ≤ 1 / a := by
  have hzero : (0 : ℝ) ∉ Set.uIcc a b := by rw [Set.uIcc_of_le hab]; simp [ha.not_ge]
  have h := integral_zpow (a := a) (b := b) (n := (-2 : ℤ)) (Or.inr ⟨by norm_num, hzero⟩)
  have he : (∫ t in a..b, 1 / t ^ 2) = 1 / a - 1 / b := by
    norm_num [one_div] at h ⊢
    linarith only [h]
  rw [he]
  exact sub_le_self _ (one_div_nonneg.mpr (ha.trans_le hab).le)

private theorem kernel_outer_pos (M H : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (s : ℝ)
    (hs : |s| = 1) :
    ‖∫ t in δ..(1/2:ℝ), (abelK M (s*t))^2 * abelE (-(H:ℝ)*(s*t))‖ ≤ 1/δ := by
  let f := fun t : ℝ => (abelK M (s*t))^2 * abelE (-(H:ℝ)*(s*t))
  have hc : Continuous f := (continuous_kernel_integrand M H).comp (continuous_const.mul continuous_id)
  have hi : IntervalIntegrable (fun t : ℝ => 1/t^2) volume δ (1/2) := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht' : 0 < t := hδ.trans_le ((Set.uIcc_of_le hδ') ▸ ht).1
    exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht'.ne')).continuousWithinAt
  calc
    _ ≤ ∫ t in δ..(1/2:ℝ), ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm hδ'
    _ ≤ ∫ t in δ..(1/2:ℝ), 1 / t^2 := by
      apply intervalIntegral.integral_mono_on hδ' (hc.norm.intervalIntegrable ..) hi
      intro t ht
      have ht' : 0 < t := hδ.trans_le ht.1
      have hs' : |s*t| = t := by rw [abs_mul, hs, one_mul, abs_of_pos ht']
      have h := norm_abelK_away M (show 0 < |s*t| by rwa [hs']) (show |s*t| ≤ 1/2 by rw [hs']; exact ht.2)
      change ‖(abelK M (s*t))^2 * abelE _‖ ≤ _
      rw [norm_mul, norm_pow, class_split_aux_norm_abelE, mul_one]
      simpa only [div_pow, one_pow, hs'] using pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ _ := integral_inv_sq_le _ _ hδ hδ'

set_option maxHeartbeats 600000 in
theorem kernel_integral_truncated (M H : ℕ) (hH : H ≤ M) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ‖(∫ t in -δ..δ, (abelK M t)^2 * abelE (-(H : ℝ) * t)) - ((H-1 : ℕ) : ℂ)‖ ≤ 2 / δ := by
  let f := fun t : ℝ => (abelK M t)^2 * abelE (-(H:ℝ)*t)
  have hc : Continuous f := continuous_kernel_integrand _ _
  have hpos : ‖∫ t in δ..(1/2:ℝ), f t‖ ≤ 1/δ := by simpa only [one_mul] using kernel_outer_pos M H δ hδ hδ' 1 (by norm_num)
  have hneg : ‖∫ t in (-1/2:ℝ)..(-δ), f t‖ ≤ 1/δ := by
    have h := kernel_outer_pos M H δ hδ hδ' (-1) (by norm_num)
    simp only [neg_one_mul] at h
    change ‖∫ t in δ..(1/2:ℝ), f (-t)‖ ≤ 1/δ at h
    rw [intervalIntegral.integral_comp_neg] at h
    simpa only [neg_div] using h
  have hwhole : (∫ t in (-1/2:ℝ)..(1/2), f t) = ((H-1:ℕ):ℂ) := by
    convert kernel_integral_full M H hH (-1/2) using 2; norm_num
  have hfull : (∫ t in (-1/2:ℝ)..(-δ), f t) + (∫ t in -δ..δ, f t) + (∫ t in δ..(1/2:ℝ), f t) = ((H-1:ℕ):ℂ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable ..) (hc.intervalIntegrable ..),
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable ..) (hc.intervalIntegrable ..), hwhole]
  change ‖(∫ t in -δ..δ, f t) - _‖ ≤ _
  have heq : (∫ t in -δ..δ, f t) - ((H-1:ℕ):ℂ) =
      -((∫ t in (-1/2:ℝ)..(-δ), f t) + ∫ t in δ..(1/2:ℝ), f t) := by
    linear_combination hfull
  rw [heq, norm_neg]
  exact (norm_add_le _ _).trans ((add_le_add hneg hpos).trans_eq (by ring))

end

/-! ## Extraction of an ordered prime pair -/

section

namespace QuadraticRichert
noncomputable def gamma : ℝ := 297 / 2000
noncomputable def cutoff : ℝ := gamma * (2187 / 2188)
noncomputable def start : ℝ := gamma / 4
noncomputable def lowerCut (X : ℕ) : ℕ := ⌈(X : ℝ) ^ (297 / 4000 : ℝ)⌉₊
noncomputable def outerPrimes (X : ℕ) : Finset ℕ :=
  (Finset.Icc (lowerCut X) ⌊(X : ℝ) ^ (2 * cutoff)⌋₊).filter Nat.Prime
noncomputable def coordinate (X j : ℕ) : ℝ := Real.log j / (2 * Real.log X)
noncomputable def coeff (X j : ℕ) : ℝ := (cutoff - coordinate X j) / (8 * cutoff - 1)
noncomputable def auxCut (X j : ℕ) : ℕ :=
  ⌈(((X : ℝ) ^ (297 / 1000 : ℝ)) / j) ^ (1 / 3 : ℝ)⌉₊
noncomputable def profile (u : ℝ) : ℝ := (cutoff - u) / (8 * cutoff - 1) / (gamma - u)
end QuadraticRichert

open QuadraticRichert

def goldbachPrimePairs (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime)

noncomputable def goldbachPairWeight (n p : ℕ) : ℝ :=
  Real.log p * Real.log ((n-p : ℕ) : ℝ)

noncomputable def weightedDetection (X n : ℕ) : ℝ :=
  shiftedRichertSum (goldbachPrimePairs n) (goldbachPairWeight n) n (lowerCut X) (outerPrimes X) (coeff X)

def repeatedRichertPairs (X n : ℕ) : Finset ℕ :=
  (richertRoughPairs X n).filter (fun p => ¬ (shiftedProductValue n p).primeFactorsList.Nodup)

private theorem lowerCut_power {X j : ℕ} (h : lowerCut X ≤ j) : X ^ 297 ≤ j ^ 4000 := by
  have hh := (Nat.ceil_le).mp h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg X) (297 / 4000 : ℝ)) hh 4000
  have hexp : ((X : ℝ) ^ (297 / 4000 : ℝ)) ^ (4000 : ℕ) = (X : ℝ) ^ (297 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]
    norm_num
  rw [hexp] at hpow
  exact_mod_cast hpow

private theorem cutoff_lt_eight_mul : 1 < 8 * cutoff := by norm_num [cutoff, gamma]

private theorem outer_cutoff_iff {X j : ℕ} (hX : 1 < X) (hj : 0 < j) :
    coordinate X j ≤ cutoff ↔ j ≤ ⌊(X : ℝ) ^ (2 * cutoff)⌋₊ := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hX
  have hL := Real.log_pos (by exact_mod_cast hX : 1 < (X : ℝ))
  rw [Nat.le_floor_iff (Real.rpow_nonneg hx.le _), ← Real.log_le_log_iff
    (by exact_mod_cast hj : 0 < (j : ℝ)) (Real.rpow_pos_of_pos hx _),
    Real.log_rpow hx, coordinate, div_le_iff₀ (by positivity)]
  ring_nf

theorem outer_coeff_nonneg {X j : ℕ} (hX : 1 < X) (hj : j ∈ outerPrimes X) : 0 ≤ coeff X j := by
  obtain ⟨hI, hp⟩ := Finset.mem_filter.mp hj
  have hu := (outer_cutoff_iff hX hp.pos).mpr (Finset.mem_Icc.mp hI).2
  exact div_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr cutoff_lt_eight_mul.le)

/-- Every squarefree surviving value with eight factors receives charge at least one. -/
theorem squarefree_richert_charge {X m : ℕ} (hX : 1 < X) (hm : Squarefree m)
    (hsize : m ≤ X ^ 2) (hcount : 8 ≤ m.primeFactorsList.length)
    (hrough : ∀ p ∈ m.primeFactors, lowerCut X ≤ p) :
    1 ≤ ∑ p ∈ (outerPrimes X).filter (fun p => p ∣ m), coeff X p := by
  let P := m.primeFactors
  have hL := Real.log_pos (by exact_mod_cast hX : 1 < (X : ℝ))
  have hcard : 8 ≤ P.card := by
    simpa only [P, ← Nat.toFinset_factors, List.toFinset_card_of_nodup hm.nodup_primeFactorsList] using hcount
  have hlogm : (∑ p ∈ P, Real.log p) = Real.log m := by
    rw [← Real.log_prod, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hm]
    exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hlogX : Real.log m ≤ 2 * Real.log X := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log
      (by exact_mod_cast Nat.pos_of_ne_zero hm.ne_zero)
      (show (m : ℝ) ≤ (X : ℝ)^2 by exact_mod_cast hsize)
  have hbudget : (∑ p ∈ P, coordinate X p) ≤ 1 := by
    simp only [coordinate, ← Finset.sum_div, hlogm]
    exact (div_le_one (by positivity)).mpr hlogX
  have heq : (outerPrimes X).filter (fun p => p ∣ m) = P.filter (fun p => coordinate X p ≤ cutoff) := by
    ext p
    simp only [outerPrimes, Finset.mem_filter, Finset.mem_Icc, P, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨_, hy⟩, hp⟩, hd⟩
      exact ⟨⟨hp,hd,hm.ne_zero⟩, (outer_cutoff_iff hX hp.pos).mpr hy⟩
    · rintro ⟨⟨hp, hd, hm₀⟩, hu⟩
      exact ⟨⟨⟨hrough p (Nat.mem_primeFactors.mpr ⟨hp, hd, hm₀⟩), (outer_cutoff_iff hX hp.pos).mp hu⟩, hp⟩, hd⟩
  rw [heq, Finset.sum_filter]
  have hrow (p : ℕ) : (if coordinate X p ≤ cutoff then coeff X p else 0) =
      max 0 (cutoff - coordinate X p) / (8 * cutoff - 1) := by
    by_cases h : coordinate X p ≤ cutoff
    · simp only [ite_eq_left h, max_eq_right (sub_nonneg.mpr h), coeff]
    · simp [h,max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
  simp_rw [hrow]
  rw [← Finset.sum_div, le_div_iff₀ (sub_pos.mpr cutoff_lt_eight_mul), one_mul]
  have hc := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ P.card by exact_mod_cast hcard)
    (show 0 ≤ cutoff by norm_num [cutoff,gamma])
  calc
    _ ≤ (P.card : ℝ) * cutoff - ∑ p ∈ P, coordinate X p := by linarith only [hc,hbudget]
    _ = ∑ p ∈ P, (cutoff - coordinate X p) := by simp [Finset.sum_sub_distrib]
    _ ≤ _ := Finset.sum_le_sum (fun p _ => le_max_right _ _)

/-- Failure of the seven-factor target leaves only the weighted contribution
    of prime pairs whose rough shifted product contains a square factor. -/
theorem weightedDetection_le_square_error {n X : ℕ} (hX : 1 < X) (hn : n ≤ X)
    (hbad : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n ∧ (2*p*q+1).primeFactorsList.length ≤ 7) :
    weightedDetection X n ≤ ((repeatedRichertPairs X n).card : ℝ) * (Real.log X)^2 := by
  let R := (goldbachPrimePairs n).filter (fun p =>
    (quadraticSieveProduct n (lowerCut X)).Coprime (shiftedProductValue n p))
  let B := fun p : ℕ => ¬ (shiftedProductValue n p).primeFactorsList.Nodup
  let S := R.filter B
  let C := fun p => ∑ j ∈ (outerPrimes X).filter (fun j => j ∣ shiftedProductValue n p), coeff X j
  have hsub : S ⊆ repeatedRichertPairs X n := by
    intro p hp
    obtain ⟨hpR, hB⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpP, hpC⟩ := Finset.mem_filter.mp hpR
    have hpn := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hpP).1)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpP, List.all_eq_true.mpr ?_⟩, hB⟩
    intro j hj
    exact decide_eq_true (lowerCut_power ((quadraticSieveProduct_coprime_iff hpn).mp hpC j hj))
  have hterm (p : ℕ) (hp : p ∈ R) :
      goldbachPairWeight n p * (1 - C p) ≤ if B p then (Real.log X)^2 else 0 := by
    obtain ⟨hpP, hpC⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpI, hpp, hqq⟩ := Finset.mem_filter.mp hpP
    have hpn := Nat.le_of_lt_succ (Finset.mem_range.mp hpI)
    have hs := Nat.add_sub_of_le hpn
    have hw : 0 ≤ goldbachPairWeight n p :=
      mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    by_cases hB : B p
    · rw [ite_eq_left hB]
      have hC : 0 ≤ C p := Finset.sum_nonneg fun j hj => outer_coeff_nonneg hX (Finset.mem_filter.mp hj).1
      calc
        _ ≤ goldbachPairWeight n p := (mul_le_mul_of_nonneg_left (sub_le_self _ hC) hw).trans_eq (mul_one _)
        _ ≤ _ := by
          rw [goldbachPairWeight, sq]
          exact mul_le_mul
            (Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast hpn.trans hn))
            (Real.log_le_log (by exact_mod_cast hqq.pos) (by exact_mod_cast (Nat.sub_le n p).trans hn))
            (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    · rw [ite_eq_right hB]
      have hm : Squarefree (shiftedProductValue n p) :=
        (Nat.squarefree_iff_nodup_primeFactorsList (Nat.succ_ne_zero _)).mpr (not_not.mp hB)
      have hsize : shiftedProductValue n p ≤ X^2 := calc
        _ ≤ (p + (n-p))^2 := by
          unfold shiftedProductValue
          nlinarith only [hpp.two_le, Nat.mul_self_le_mul_self hpp.two_le]
        _ ≤ _ := by rw [hs]; exact Nat.pow_le_pow_left hn _
      have hcount : 8 ≤ (shiftedProductValue n p).primeFactorsList.length := by
        by_contra! h
        exact hbad ⟨p,n-p,hpp,hqq,hs,Nat.le_of_lt_succ h⟩
      have hc := squarefree_richert_charge hX hm hsize hcount (fun j hj =>
        (quadraticSieveProduct_coprime_iff hpn).mp hpC j (List.mem_toFinset.mp hj))
      exact mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr hc)
  calc
    weightedDetection X n ≤ ∑ p ∈ R, if B p then (Real.log X)^2 else 0 := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (Real.log X)^2 := by rw [← Finset.sum_filter]; simp [S]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (sq_nonneg _)

/-- An almost-all lower bound for the actual weighted sieve count suffices,
    with arbitrary constants in the exceptional estimates. -/
theorem seven_of_detection_lower
    (h : ∀ B : ℕ, ∃ c K : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X ≥ N, ∃ E : Finset ℕ,
      (E.card : ℝ) * (Real.log X)^B ≤ K * X ∧
      ∀ n ∈ Finset.Ioc (X/2) X, 6 ∣ n → n ∉ E → c * X ≤ (Real.log X)^2 * weightedDetection X n) :
    let bad := fun n : ℕ => 6 ∣ n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (2*p*q+1).primeFactorsList.length ≤ 7; ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card : ℝ)*(Real.log (X : ℝ))^A) ≤ (X : ℝ) := by
  classical
  intro bad A
  obtain ⟨c,K,hc,N,hN⟩ := h (A+1)
  obtain ⟨M,hM⟩ := richert_square_exceptions (A+1)
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      (max 1 (max (1/c) (K+1))))
  refine ⟨max 2 (max T (max M N)), fun X hX => ?_⟩
  have hX₂ := (le_max_left 2 _).trans hX
  have hXT := (le_max_right 2 _).trans hX
  have hXMN := (le_max_right T _).trans hXT
  let L := Real.log (X : ℝ)
  have hlarge : max 1 (max (1/c) (K+1)) ≤ L := hT X ((le_max_left T _).trans hXT)
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hlarge
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hK : K+1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hlarge)
  have hLc : 1/c ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hlarge)
  have hp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  obtain ⟨E, he, hlow⟩ := hN X ((le_max_right _ _).trans hXMN)
  let I := Finset.Ioc (X/2) X
  let E₂ := I.filter (fun n => 6 ∣ n ∧ X / L^6 / 8 < ((repeatedRichertPairs X n).card : ℝ))
  let B := @Finset.filter ℕ bad (Classical.decPred bad) I
  have hsub : B ⊆ E ∪ E₂ := by
    intro n hn
    obtain ⟨hnI,h₆,hbad⟩ := (@Finset.mem_filter ℕ bad (Classical.decPred bad) I n).mp hn
    by_cases hne : n ∈ E
    · exact Finset.mem_union_left _ hne
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨hnI,h₆,?_⟩
      by_contra! hsmall
      have hdet := weightedDetection_le_square_error (n := n) (X := X) (by omega) (Finset.mem_Ioc.mp hnI).2 hbad
      have hnlow := hlow n hnI h₆ hne
      have hweight := (mul_le_mul_of_nonneg_left hdet (sq_nonneg L)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall (sq_nonneg L)) (sq_nonneg L))
      have hcontra : c * X ≤ X / (8 * L^2) := by
        apply (hnlow.trans hweight).trans_eq
        field_simp [hL.ne']
        ring
      have hlt : 1 < 8 * c * L^2 := by
        have h₁ := (div_le_iff₀ hc).mp hLc
        have h₂ : c * L ≤ c * L^2 := mul_le_mul_of_nonneg_left
          (by nlinarith only [mul_le_mul_of_nonneg_left hL₁ hL.le]) hc.le
        nlinarith only [h₁,h₂]
      have hx := (le_div_iff₀ (by positivity : 0 < 8 * L^2)).mp hcontra
      nlinarith only [hx, mul_lt_mul_of_pos_right hlt hp]
  have hs : (E₂.card : ℝ) * L ^ (A+1) ≤ X/3 := hM X ((le_max_left _ _).trans hXMN)
  have hcard : (B.card : ℝ) ≤ (E.card : ℝ) + E₂.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsum : (B.card : ℝ) * L ^ (A+1) ≤ K*X + X/3 := by
    apply (mul_le_mul_of_nonneg_right hcard (pow_nonneg hL.le _)).trans
    rw [add_mul]
    exact add_le_add he hs
  change (B.card : ℝ) * L^A ≤ X
  apply le_of_mul_le_mul_right (a := L) _ hL
  rw [mul_assoc, ← pow_succ]
  exact hsum.trans (by linarith only [mul_le_mul_of_nonneg_right hK hp.le, hp])

end

/-! ## Good arcs and the aggregate cost of a resonant block -/

section

section
open MeasureTheory
open scoped Classical
open Conjectures.Goldbach.AnalyticLargeSieve_aux

def resonantArcSet (r H G : ℕ) (T : ℝ) : Set ℝ := {α | ∃ a : ℚ,
  G < a.den.gcd r ∧ a.den / a.den.gcd r ≤ H ∧ a.den ≤ r * H ∧ |α - (a : ℝ)| ≤ r * T}

theorem measurableSet_resonantArcSet (r H G : ℕ) (T : ℝ) : MeasurableSet (resonantArcSet r H G T) := by
  unfold resonantArcSet
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro a
  by_cases h : G < a.den.gcd r ∧ a.den / a.den.gcd r ≤ H ∧ a.den ≤ r * H
  · simp only [h.1, h.2.1, h.2.2, true_and]
    exact measurableSet_le (continuous_id.sub continuous_const |>.abs).measurable measurable_const
  · have hno : {α : ℝ | G < a.den.gcd r ∧ a.den / a.den.gcd r ≤ H ∧ a.den ≤ r*H ∧ |α-a| ≤ r*T} = ∅ := by
      ext α
      exact ⟨fun ⟨h₁, h₂, h₃, _⟩ => (h ⟨h₁, h₂, h₃⟩).elim, fun hz => hz.elim⟩
    rw [hno]
    exact MeasurableSet.empty

noncomputable def progressionClassMoment (r X k : ℕ) (α : ℝ) : ℝ :=
  if h : r ≠ 0 then
    letI : NeZero r := ⟨h⟩
    ∑ b : ZMod r, ‖progressionMangoldtSum r X b α‖ ^ k
  else 0

theorem progressionClassMoment_continuous (r X k : ℕ) : Continuous (progressionClassMoment r X k) := by
  unfold progressionClassMoment
  split
  next hr =>
    let : NeZero r := ⟨hr⟩
    refine continuous_finsetSum _ fun b _ => Continuous.pow (Continuous.norm ?_) k
    unfold progressionMangoldtSum
    exact continuous_finsetSum _ fun n _ => continuous_const.mul
      (continuous_Ex.comp (continuous_const.mul continuous_id))
  next => exact continuous_const

theorem progressionClassMoment_nonneg (r X k : ℕ) (α : ℝ) : 0 ≤ progressionClassMoment r X k α := by
  unfold progressionClassMoment
  split
  · exact Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
  · exact le_rfl

def resonantDenominators (r H G : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (r*H)).filter (fun q => G < q.gcd r ∧ q / q.gcd r ≤ H)

private theorem resonant_hit_in_unit_interval {r H G : ℕ} (hG : 0 < G) {T x : ℝ}
    (hT : 0 ≤ T) (hnarrow : (r : ℝ) * T * (r * H : ℕ) < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hres : x ∈ resonantArcSet r H G T) :
    ∃ q ∈ resonantDenominators r H G, ∃ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      x ∈ Set.Icc ((a : ℝ) / q - r*T) ((a : ℝ) / q + r*T) := by
  obtain ⟨z, hg, hh, hq, hd⟩ := hres
  have hq' : 0 < (z.den : ℝ) := by exact_mod_cast z.pos
  have hden : (z.den : ℝ) ≤ (r * H : ℕ) := by exact_mod_cast hq
  have hw : (r : ℝ) * T * z.den < 1 :=
    (mul_le_mul_of_nonneg_left hden (by positivity)).trans_lt hnarrow
  rw [Rat.cast_def, abs_le] at hd
  have hlo : (x-r*T)*z.den ≤ (z.num : ℝ) := (le_div_iff₀ hq').mp (by linarith [hd.2])
  have hhi : (z.num : ℝ) ≤ (x+r*T)*z.den := (div_le_iff₀ hq').mp (by linarith [hd.1])
  have hnumlo : (-1 : ℝ) < z.num := by nlinarith only [hlo, hw, mul_nonneg hx.1 hq'.le]
  have hnumhi : (z.num : ℝ) < z.den + 1 := by
    nlinarith only [hhi, hw, mul_le_mul_of_nonneg_right hx.2 hq'.le]
  have hnum₀ : 0 ≤ z.num := by
    have hh : (-1 : ℤ) < z.num := by exact_mod_cast hnumlo
    omega
  have hnumle : z.num ≤ (z.den : ℤ) := by
    have hh : z.num < (z.den : ℤ) + 1 := by exact_mod_cast hnumhi
    omega
  have hcast : (z.num.natAbs : ℤ) = z.num := (Int.eq_natAbs_of_nonneg hnum₀).symm
  have hle : z.num.natAbs ≤ z.den := by exact_mod_cast hcast.trans_le hnumle
  have hne : z.num.natAbs ≠ z.den := by
    intro he
    have hcop := z.reduced
    rw [he, Nat.coprime_self] at hcop
    have hgd := Nat.gcd_le_left r z.pos
    omega
  refine ⟨z.den, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨z.pos, hq⟩, hg, hh⟩, z.num.natAbs,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_ne hle hne), z.reduced⟩, ?_⟩
  have hzr : (z.num.natAbs : ℝ) = z.num := by
    simpa only [Int.cast_natCast] using congrArg (fun k : ℤ => (k : ℝ)) hcast
  rw [hzr]
  constructor <;> linarith [hd.1, hd.2]

private theorem interval_indicator_upper {l u : ℝ} (hlu : l ≤ u) (f : ℝ → ℝ)
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    (∫ x in (0 : ℝ)..1, (Set.Icc l u).indicator f x) ≤ ∫ x in l..u, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hlu,
    MeasureTheory.setIntegral_indicator measurableSet_Icc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact setIntegral_mono_set hf.integrableOn_Icc (ae_of_all _ hn) (Filter.Eventually.of_forall fun x hx => hx.2)

theorem resonant_integral_le_windows {r H G X : ℕ} (hr : 0 < r) (hG : 0 < G) {T : ℝ}
    (hT : 0 ≤ T) (hnarrow : (r : ℝ)*T*(r*H : ℕ) < 1) :
    (∫ x in (0 : ℝ)..1, (resonantArcSet r H G T).indicator (progressionClassMoment r X 2) x) ≤
      ∑ q ∈ resonantDenominators r H G, progressionRationalWindows r q X T := by
  let : NeZero r := ⟨hr.ne'⟩
  let F := progressionClassMoment r X 2
  let V := resonantDenominators r H G
  let A := fun q => (Finset.range q).filter (fun a => a.Coprime q)
  let J := fun (q a : ℕ) => Set.Icc ((a : ℝ)/q-r*T) ((a : ℝ)/q+r*T)
  let W := resonantArcSet r H G T
  have hF : Continuous F := progressionClassMoment_continuous _ _ _
  have hFn : ∀ x, 0 ≤ F x := progressionClassMoment_nonneg _ _ _
  have hJ (q a : ℕ) : MeasurableSet (J q a) := measurableSet_Icc
  have hu : ∀ q a x, 0 ≤ (J q a).indicator F x :=
    fun q a x => Set.indicator_nonneg (fun y _ => hFn y) x
  have hcov (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      W.indicator F x ≤ ∑ q ∈ V, ∑ a ∈ A q, (J q a).indicator F x := by
    by_cases hW : x ∈ W
    · obtain ⟨q, hq, a, ha, hh⟩ := resonant_hit_in_unit_interval hG hT hnarrow hx hW
      rw [Set.indicator_of_mem hW, ← Set.indicator_of_mem hh F]
      exact (Finset.single_le_sum (fun i _ => hu q i x) ha).trans
        (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun i _ => hu j i x) hq)
    · rw [Set.indicator_of_notMem hW]
      exact Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun a _ => hu q a x
  have indInt (U : Set ℝ) (hU : MeasurableSet U) : IntervalIntegrable (U.indicator F) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    have hFi : IntegrableOn F (Set.Ioc (0 : ℝ) 1) := (hF.intervalIntegrable _ _).1
    exact Integrable.indicator hFi hU
  have hjInt (q a : ℕ) : IntervalIntegrable ((J q a).indicator F) volume 0 1 :=
    indInt _ (hJ q a)
  have harr (q : ℕ) : IntervalIntegrable (fun x => ∑ a ∈ A q, (J q a).indicator F x) volume 0 1 := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum (A q) (fun a _ => hjInt q a)
  have harr' : IntervalIntegrable (fun x => ∑ q ∈ V, ∑ a ∈ A q, (J q a).indicator F x) volume 0 1 := by
    have heq : (fun x : ℝ => ∑ q ∈ V, ∑ a ∈ A q, (J q a).indicator F x) =
        ∑ q ∈ V, (fun x : ℝ => ∑ a ∈ A q, (J q a).indicator F x) := by
      funext x
      simp only [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum V (fun q _ => harr q)
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, ∑ q ∈ V, ∑ a ∈ A q, (J q a).indicator F x := by
      exact intervalIntegral.integral_mono_on zero_le_one
        (indInt W (measurableSet_resonantArcSet _ _ _ _))
        harr' hcov
    _ = ∑ q ∈ V, ∑ a ∈ A q, ∫ x in (0 : ℝ)..1, (J q a).indicator F x := by
      rw [intervalIntegral.integral_finsetSum (fun q _ => harr q)]
      exact Finset.sum_congr rfl (fun q _ => intervalIntegral.integral_finsetSum (fun a _ => hjInt q a))
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      rw [progressionRationalWindows, dite_eq_left (show r ≠ 0 ∧ q ≠ 0 from ⟨hr.ne', Nat.ne_of_gt hqpos⟩)]
      apply Finset.sum_le_sum
      intro a _
      apply (interval_indicator_upper (by nlinarith only [mul_nonneg (Nat.cast_nonneg r) hT] :
        (a : ℝ)/q-r*T ≤ (a : ℝ)/q+r*T) F hF hFn).trans_eq
      dsimp only [F, progressionClassMoment]
      simp only [dite_eq_left hr.ne']
      apply intervalIntegral.integral_finsetSum
      intro b _
      have hs : Continuous (progressionMangoldtSum r X b) := by
        unfold progressionMangoldtSum
        exact continuous_finsetSum _ fun n _ => continuous_const.mul
          (continuous_Ex.comp (continuous_const.mul continuous_id))
      exact hs.norm.pow 2 |>.intervalIntegrable _ _
end
section
open scoped Classical

private theorem absorb_constant_power {L c : ℝ} (hL : 1 ≤ L) (hc : c ≤ L) {i j : ℕ} (h : i < j) :
    c * L^i ≤ L^j := calc
  _ ≤ L * L^i := mul_le_mul_of_nonneg_right hc (pow_nonneg (zero_le_one.trans hL) _)
  _ = L^(i+1) := (pow_succ' _ _).symm
  _ ≤ _ := pow_le_pow_right₀ hL h

private theorem resonance_block_scalar {L R Q G x T D J C Y : ℝ} (u h e : ℕ)
    (hL : 100000 ≤ L) (hR : 1 ≤ R) (hQ : 0 ≤ Q) (hx : 1 ≤ x) (hT : 0 ≤ T)
    (_hJ₀ : 0 ≤ J) (hC₀ : 0 ≤ C) (hY₀ : 0 ≤ Y)
    (hJ : J ≤ 3*L) (hC : C ≤ 4*R*Q) (hY : Y ≤ 2*L^2) (hT' : T ≤ L^h)
    (hq : Q ≤ 2*R*L^h) (hG : L^(u+e+6) ≤ G)
    (hroom : R^3 * L^(u + 3*h + e + 6) ≤ x) (hD : D = 2*L^(2*h)) :
    64 * L^u * J * (R*x/G + 32*D*R^3*Q) * L^2 + 48*R*Q*C*T*Y^2 ≤ R*x / L^e := by
  subst D
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ := zero_lt_one.trans_le hL₁
  have hR₀ := zero_lt_one.trans_le hR
  have hx₀ := zero_lt_one.trans_le hx
  have hG₀ : 0 < G := (pow_pos hL₀ _).trans_le hG
  have hC' : C ≤ 4*R*(2*R*L^h) := hC.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  have ha : 576 * L^(u+e+3) ≤ G :=
    (absorb_constant_power hL₁ (by linarith : 576 ≤ L) (by omega : u+e+3 < u+e+6)).trans hG
  have hb : 73728 * L^(u+3*h+e+3) ≤ L^(u+3*h+e+6) :=
    absorb_constant_power hL₁ (by linarith) (by omega)
  have hc : 9216 * L^(3*h+e+4) ≤ L^(u+3*h+e+6) :=
    absorb_constant_power hL₁ (by linarith) (by omega)
  have ha' : 192 * L^(u+e+3) / G ≤ 1/3 := (div_le_iff₀ hG₀).mpr (by linarith only [ha])
  have hb' : 24576 * L^(u+3*h+e+3) * R^3 ≤ x/3 := by
    linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ R^3), hroom]
  have hc' : 3072 * L^(3*h+e+4) * R^3 ≤ x/3 := by
    linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ R^3), hroom]
  apply (le_div_iff₀ (pow_pos hL₀ _)).mpr
  calc
    _ ≤ (64*L^u*(3*L)*(R*x/G + 32*(2*L^(2*h))*R^3*(2*R*L^h))*L^2 +
          48*R*(2*R*L^h)*(4*R*(2*R*L^h))*(L^h)*(2*L^2)^2)*L^e := by gcongr
    _ = (192 * L^(u+e+3) / G) * (R*x) +
          R*(24576 * L^(u+3*h+e+3) * R^3) + R*(3072 * L^(3*h+e+4) * R^3) := by
      simp only [pow_add, pow_mul]
      ring
    _ ≤ (1/3)*(R*x) + R*(x/3) + R*(x/3) := by gcongr
    _ = _ := by ring

theorem resonant_nat_log_le {n X : ℕ} (hn : 0 < n) (hX : n ≤ X) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log X := by
  have hbase : 1/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hx := Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hX : (n : ℝ) ≤ X)
  have hx₀ : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hn.trans_le hX : (1 : ℝ) ≤ X)
  apply (Real.natLog_le_logb n 2).trans
  rw [Real.logb]
  apply (div_le_iff₀ (by positivity : 0 < Real.log 2)).mpr
  nlinarith only [hx, mul_le_mul_of_nonneg_left hbase hx₀]

/-- A whole dyadic denominator block on the resonant set. -/
theorem polylog_resonance_window_block {R Q G X : ℕ} (u h e : ℕ)
    (hR : 0 < R) (hQ : 0 < Q) (hG : 0 < G) (hX : 0 < X) (hlog : 100000 ≤ Real.log X)
    (hQhi : (Q : ℝ) ≤ 2*R*(Real.log X)^h)
    (hGhi : (Real.log X)^(u+e+6) ≤ G)
    (hroom : (R : ℝ)^3*(Real.log X)^(u+3*h+e+6) ≤ X)
    (V : Finset (ℕ × ℕ)) {T : ℝ} (hT : 0 ≤ T) (ht : T ≤ (Real.log X)^h / X)
    (hV : ∀ v ∈ V, v.1 ∈ Finset.Icc R (2*R) ∧ v.2 ∈ Finset.Icc Q (2*Q) ∧ G ≤ v.2.gcd v.1)
    (hweight : ∀ v ∈ V, let m := v.1*v.2
      (m.divisors.card : ℝ)*m ≤ (Real.log X)^u*m.totient) :
    (∑ v ∈ V, progressionRationalWindows v.1 v.2 X T) ≤ R*(X:ℝ)/(Real.log X)^e := by
  let L := Real.log X
  have hL : 100000 ≤ L := hlog
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ := zero_lt_one.trans_le hL₁
  have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR₀ : (0 : ℝ) < R := by exact_mod_cast hR
  have hQ₀ : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX₀ : (0 : ℝ) < X := by exact_mod_cast hX
  let D := 4*R*Q
  have hD₀ : 0 < D := by dsimp [D]; positivity
  have hDX : D ≤ X := by
    have h₂ : (R : ℝ)^2 ≤ (R : ℝ)^3 := pow_le_pow_right₀ hR₁ (by decide)
    have hd : (D : ℝ) ≤ 8 * R^2 * L^h := calc
      _ = 4 * (R : ℝ) * Q := by simp [D]
      _ ≤ 4 * R * (2*R*L^h) := by gcongr
      _ = _ := by ring
    have hp : 8*L^h ≤ L^(u+3*h+e+6) := absorb_constant_power hL₁ (by linarith) (by omega)
    have hdx := hd.trans ((show 8*(R : ℝ)^2*L^h = R^2*(8*L^h) by ring).le.trans
      ((mul_le_mul h₂ hp (by positivity) (by positivity)).trans hroom))
    exact_mod_cast hdx
  have hJ : (Nat.log 2 D + 1 : ℝ) ≤ 3*L := by
    have h := resonant_nat_log_le hD₀ hDX
    change (Nat.log 2 D : ℝ) ≤ 2*L at h
    linarith
  have hY : (Nat.log 2 X : ℝ) * Real.log D ≤ 2*L^2 := calc
    _ ≤ (2*L)*L := mul_le_mul (resonant_nat_log_le hX le_rfl)
      (Real.log_le_log (by exact_mod_cast hD₀) (by exact_mod_cast hDX))
      (Real.log_nonneg (by exact_mod_cast hD₀)) (by positivity)
    _ = _ := by ring
  have hcard : V.card ≤ 4*R*Q := by
    have hs : V ⊆ (Finset.Icc R (2*R)) ×ˢ (Finset.Icc Q (2*Q)) :=
      fun v hv => Finset.mem_product.mpr ⟨(hV v hv).1, (hV v hv).2.1⟩
    have hc := Finset.card_le_card hs
    rw [Finset.card_product] at hc
    have hcR : (Finset.Icc R (2*R)).card ≤ 2*R := by rw [Nat.card_Icc]; omega
    have hcQ : (Finset.Icc Q (2*Q)).card ≤ 2*Q := by rw [Nat.card_Icc]; omega
    apply hc.trans
    exact (Nat.mul_le_mul hcR hcQ).trans_eq (by ring)
  have htq : T ≤ (R : ℝ)*(2*L^(2*h))/((Q:ℝ)*X) := by
    apply (le_div_iff₀ (mul_pos hQ₀ hX₀)).mpr
    calc
      _ = (T*X)*Q := by ring
      _ ≤ L^h * (2*R*L^h) := mul_le_mul ((le_div_iff₀ hX₀).mp ht) hQhi hQ₀.le (by positivity)
      _ = _ := by rw [show 2*h = h+h by omega, pow_add]; ring
  have hs := total_progression_rational_windows hR hQ hG hX V (K := L^u) (L := 2*L^(2*h))
    (by positivity) (by positivity) hT htq hV hweight (fun _ => T) (fun _ _ => ⟨hT, le_rfl⟩)
  apply hs.trans
  apply resonance_block_scalar u h e hL hR₁ hQ₀.le hX₁ hT (by positivity) (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hD₀))) hJ (by exact_mod_cast hcard) hY
    (ht.trans (div_le_self (by positivity) hX₁)) hQhi hGhi hroom rfl
end
section
open MeasureTheory
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open OAI.Problem337

def prescribedMajorArcs (Q : ℕ) (w : ℝ) : Set ℝ :=
  {t | ∃ a : ℚ, a.den ≤ Q ∧ |t-(a:ℝ)| ≤ w}

def progressionGoodArcs (r H G : ℕ) (T : ℝ) : Set ℝ :=
  (prescribedMajorArcs (G*H) (r*T) ∪ resonantArcSet r H G T)ᶜ

private theorem measurable_rational_bands (P : ℚ → Prop) (w : ℝ) :
    MeasurableSet {t : ℝ | ∃ a : ℚ, P a ∧ |t - (a:ℝ)| ≤ w} := by
  have h : {t : ℝ | ∃ a : ℚ, P a ∧ |t - (a:ℝ)| ≤ w} =
      ⋃ a : {a : ℚ // P a}, {t : ℝ | |t - (a.val : ℝ)| ≤ w} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨⟨a, ha⟩, h⟩
    · rintro ⟨⟨a, ha⟩, h⟩
      exact ⟨a, ha, h⟩
  rw [h]
  exact MeasurableSet.iUnion fun a => measurableSet_le (by fun_prop) (by fun_prop)

theorem measurableSet_progressionGoodArcs (r H G : ℕ) (T : ℝ) :
    MeasurableSet (progressionGoodArcs r H G T) := by
  apply MeasurableSet.compl
  apply MeasurableSet.union (measurable_rational_bands (fun a => a.den ≤ G*H) _)
  simpa only [resonantArcSet, and_assoc] using measurable_rational_bands
    (fun a => G < a.den.gcd r ∧ a.den / a.den.gcd r ≤ H ∧ a.den ≤ r*H) (r*T)

private theorem norm_progression_prefix_shift {r : ℕ} [NeZero r] (X : ℕ) (b : ZMod r) (t : ℝ) :
    ‖progressionMangoldtSum r X b t‖ ≤
      ‖Vaughan.weightedSum (Finset.Ioc 0 X) (progressionWeight r b t) ArithmeticFunction.vonMangoldt‖ +
        Real.log X := by
  classical
  let f := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * progressionWeight r b t n
  let z := Ex ((b.val : ℝ) * t / r)
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have hchar (x : ℝ) : VaughanBilinear.phase x = Ex x := by
    simp only [VaughanBilinear.phase, Real.fourierChar_apply, Ex]
  have hphase (n : ℕ) (hn : (n : ZMod r) = b) :
      z * Ex (((n/r : ℕ) : ℝ)*t) = VaughanBilinear.phase (t * n / r) := by
    have hmod : n % r = b.val := by rw [← hn]; exact (ZMod.val_natCast _ _).symm
    have he : (r : ℝ) * ((n/r : ℕ) : ℝ) + b.val = n := by
      exact_mod_cast (by simpa only [hmod] using Nat.div_add_mod n r :
        r*(n/r)+b.val=n)
    rw [hchar]
    unfold z
    rw [← Ex_add]
    congr 1
    field_simp [hr]
    linear_combination t * he
  have he : z * progressionMangoldtSum r X b t = ∑ n ∈ Finset.Ico 0 X, f n := by
    unfold progressionMangoldtSum
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : (n : ZMod r) = b
    · simp only [h, ite_true, f, progressionWeight]
      calc
        z * ((ArithmeticFunction.vonMangoldt n : ℂ) * Ex (_*t)) =
            (ArithmeticFunction.vonMangoldt n : ℂ) * (z*Ex (_*t)) := by ring
        _ = _ := by rw [hphase n h]
    · simp [h, f, progressionWeight]
  have hf0 : f 0 = 0 := by simp [f]
  have hset : Finset.Ioc 0 X = (Finset.range (X+1)).erase 0 := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_erase, Finset.mem_range]
    omega
  have hend : (∑ n ∈ Finset.Ico 0 X, f n) + f X = ∑ n ∈ Finset.Ioc 0 X, f n := by
    rw [Nat.Ico_zero_eq_range, ← Finset.sum_range_succ, hset]
    simp [hf0]
  have hfX : ‖f X‖ ≤ Real.log X := by
    simp only [f, progressionWeight, norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    split_ifs
    · simpa using ArithmeticFunction.vonMangoldt_le_log (n := X)
    · simp [Real.log_natCast_nonneg]
  have hz : ‖z‖ = 1 := norm_Ex _
  calc
    _ = ‖z * progressionMangoldtSum r X b t‖ := by rw [norm_mul, hz, one_mul]
    _ = ‖(∑ n ∈ Finset.Ioc 0 X, f n) - f X‖ := by rw [he, ← hend, add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl hfX)

theorem good_arc_progression_pointwise {r X G : ℕ} [NeZero r] (hG : 0 < G) (b : (ZMod r)ˣ)
    {B : ℝ} (hB : 1 ≤ B) (hlogB : Real.log X ≤ B) (hsize : 4*(r:ℝ)^3*B^6 ≤ X)
    {t : ℝ} (ht : t ∈ progressionGoodArcs r ⌈B^2⌉₊ G (B^2/X)) :
    ‖progressionMangoldtSum r X b t‖ ≤ 105*((X:ℝ)/(r*B))*(1+Real.log (2*X))^4 := by
  obtain ⟨hmaj, hres⟩ := not_or.mp (show t ∉ prescribedMajorArcs (G*⌈B^2⌉₊) (r*(B^2/X)) ∪
    resonantArcSet r ⌈B^2⌉₊ G (B^2/X) from ht)
  have hminor (a : ℚ) (ha : a.den ≤ G*⌈B^2⌉₊) : (r:ℝ)*B^2/X < |t-(a:ℝ)| := by
    apply lt_of_not_ge
    intro h
    exact hmaj ⟨a, ha, by simpa only [mul_div_assoc] using h⟩
  obtain hpoint | herr := cube_range_progression_minor_or_resonant b.isUnit X G hG t hB hsize hminor
  · have hr : (1:ℝ) ≤ r := by exact_mod_cast NeZero.pos r
    have hB' := zero_lt_one.trans_le hB
    have hr' := zero_lt_one.trans_le hr
    have hZ : B ≤ (X:ℝ)/(r*B) := (le_div_iff₀ (mul_pos hr' hB')).mpr (by
      calc
        B*((r:ℝ)*B) = (r:ℝ)*B^2 := by ring
        _ ≤ (r:ℝ)^3*B^6 := mul_le_mul (le_self_pow₀ hr (by decide : 3 ≠ 0))
          (pow_le_pow_right₀ hB (by decide : 2 ≤ 6)) (sq_nonneg _) (by positivity)
        _ ≤ 4*(r:ℝ)^3*B^6 := by nlinarith only [mul_nonneg (pow_nonneg hr'.le 3) (pow_nonneg hB'.le 6)]
        _ ≤ _ := hsize)
    have hL := Vaughan.one_le_typeIILogScale X
    change (1 : ℝ) ≤ 1+Real.log (2*(X:ℝ)) at hL
    let Z := (X:ℝ)/(r*B)
    let L := 1+Real.log (2*(X:ℝ))
    have hm : Real.log X ≤ Z*L^4 := (hlogB.trans hZ).trans
      (le_mul_of_one_le_right ((zero_le_one.trans hB).trans hZ) (one_le_pow₀ hL))
    have hs : ‖Vaughan.weightedSum (Finset.Ioc 0 X) (progressionWeight r (b : ZMod r) t)
        ArithmeticFunction.vonMangoldt‖ ≤ 104*Z*L^4 := hpoint
    calc
      _ ≤ ‖Vaughan.weightedSum (Finset.Ioc 0 X) (progressionWeight r (b : ZMod r) t)
        ArithmeticFunction.vonMangoldt‖ + Real.log X := norm_progression_prefix_shift (r := r) X (b : ZMod r) t
      _ ≤ 104*Z*L^4 + Z*L^4 := add_le_add hs hm
      _ = 105*Z*L^4 := by ring
  · obtain ⟨a, h₁, h₂, h₃, h₄⟩ := herr
    exact (hres ⟨a, h₁, h₂, h₃, by simpa only [mul_div_assoc] using h₄⟩).elim

theorem continuous_progression_mangoldt_sum (r X : ℕ) (b : ZMod r) :
    Continuous (progressionMangoldtSum r X b) := by
  unfold progressionMangoldtSum
  exact continuous_finsetSum _ fun n _ => continuous_const.mul
    (continuous_Ex.comp (continuous_const.mul continuous_id))

/-- The integer progression coordinate is injective on each residue class. -/
theorem parseval_progression_mangoldt {r : ℕ} [NeZero r] (X : ℕ) (b : ZMod r) :
    (∫ t in (0:ℝ)..1, ‖progressionMangoldtSum r X b t‖^2) =
      ∑ n ∈ (Finset.Ico 0 X).filter (fun n : ℕ => (n : ZMod r) = b),
        ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖^2 := by
  classical
  let I := (Finset.Ico 0 X).filter (fun n : ℕ => (n : ZMod r) = b)
  let J := I.image (fun n => n/r)
  let c := fun j : ℕ => (ArithmeticFunction.vonMangoldt (r*j+b.val) : ℂ)
  have hrw (n : ℕ) (hn : n ∈ I) : r*(n/r)+b.val = n := by
    have h := (Finset.mem_filter.mp hn).2
    have hmod : n % r = b.val := by rw [← h]; exact (ZMod.val_natCast _ _).symm
    simpa only [hmod] using Nat.div_add_mod n r
  have hinj : Set.InjOn (fun n : ℕ => n/r) (I : Set ℕ) := by
    intro n hn m hm h
    exact (hrw n hn).symm.trans ((congrArg (fun j => r*j+b.val) h).trans (hrw m hm))
  have he (t : ℝ) : progressionMangoldtSum r X b t = ∑ j ∈ J, c j * Ex ((j:ℝ)*t) := by
    dsimp only [J]
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun n hn => by simp only [c, hrw n hn]
  simp_rw [he]
  rw [show (1:ℝ) = (0:ℝ)+1 by norm_num, Conjectures.Goldbach.AnalyticLargeSieve_aux.parseval]
  dsimp only [J]
  rw [Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun n hn => by simp only [c, hrw n hn]

theorem unit_progression_mangoldt_energy {r X : ℕ} [NeZero r] (hX : 0 < X) :
    (∫ t in (0:ℝ)..1, ∑ b : (ZMod r)ˣ, ‖progressionMangoldtSum r X b t‖^2) ≤ X*(Real.log X)^2 := by
  classical
  rw [intervalIntegral.integral_finsetSum (f := fun (b : (ZMod r)ˣ) (t : ℝ) => ‖progressionMangoldtSum r X b t‖^2)
    (fun b _ => ((continuous_progression_mangoldt_sum r X b).norm.pow 2).intervalIntegrable _ _)]
  simp_rw [parseval_progression_mangoldt, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply le_trans _ (mangoldt_coeff_energy_le hX)
  apply Finset.sum_le_sum
  intro n _
  by_cases h : IsUnit (n : ZMod r)
  · have same (b : (ZMod r)ˣ) : (n : ZMod r) = b ↔ b = h.unit := by
      constructor
      · intro he
        exact Units.ext (he.symm.trans h.unit_spec.symm)
      · rintro rfl
        exact h.unit_spec.symm
    simp [same]
  · have diff (b : (ZMod r)ˣ) : (n : ZMod r) ≠ b := fun he => h (he ▸ b.isUnit)
    simp [diff]

theorem good_arc_total_fourth {r X G : ℕ} [NeZero r] (hX : 0 < X) (hG : 0 < G)
    {B : ℝ} (hB : 1 ≤ B) (hlogB : Real.log X ≤ B) (hsize : 4*(r:ℝ)^3*B^6 ≤ X) :
    let W := progressionGoodArcs r ⌈B^2⌉₊ G (B^2/X)
    (∫ t in (0:ℝ)..1, W.indicator (fun α => ∑ b : (ZMod r)ˣ, ‖progressionMangoldtSum r X b α‖^4) t) ≤
      (105*((X:ℝ)/(r*B))*(1+Real.log (2*X))^4)^2 * (X*(Real.log X)^2) := by
  classical
  intro W
  let S := fun (b : (ZMod r)ˣ) => progressionMangoldtSum r X b
  let K := 105*((X:ℝ)/(r*B))*(1+Real.log (2*X))^4
  have hc (p : ℕ) : Continuous (fun t : ℝ => ∑ b, ‖S b t‖^p) :=
    continuous_finsetSum _ fun b _ => (continuous_progression_mangoldt_sum r X b).norm.pow p
  have hW : MeasurableSet W := measurableSet_progressionGoodArcs _ _ _ _
  have hpt (t : ℝ) : W.indicator (fun α => ∑ b, ‖S b α‖^4) t ≤ K^2 * ∑ b, ‖S b t‖^2 := by
    by_cases ht : t ∈ W
    · rw [Set.indicator_of_mem ht, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b _
      rw [show ‖S b t‖^4 = ‖S b t‖^2 * ‖S b t‖^2 by ring]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (good_arc_progression_pointwise hG b hB hlogB hsize ht) 2) (sq_nonneg _)
    · rw [Set.indicator_of_notMem ht]
      exact mul_nonneg (sq_nonneg K) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hi : IntegrableOn (W.indicator (fun t => ∑ b, ‖S b t‖^4)) (Set.Ioc 0 1) :=
    (((hc 4).intervalIntegrable (μ := volume) 0 1).1).indicator hW
  have hr := ((continuous_const.mul (hc 2) : Continuous (fun t => K^2 * ∑ b, ‖S b t‖^2)).intervalIntegrable
    (μ := volume) 0 1).1
  apply le_trans _ (mul_le_mul_of_nonneg_left (unit_progression_mangoldt_energy (r := r) hX) (sq_nonneg K))
  change (∫ t in (0:ℝ)..1, W.indicator (fun t => ∑ b, ‖S b t‖^4) t) ≤ K^2 * ∫ t in (0:ℝ)..1, ∑ b, ‖S b t‖^2
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  exact integral_mono hi hr hpt

theorem good_arc_paired_error {r X G : ℕ} [NeZero r] (hX : 0 < X) (hG : 0 < G)
    (σ : Equiv.Perm (ZMod r)ˣ) (J : Finset ℤ) (hJ : (J.card : ℝ)*r ≤ 4*X)
    {B : ℝ} (hB : 1 ≤ B) (hlogB : Real.log X ≤ B)
    (hsize : 4*(r:ℝ)^3*B^6 ≤ X) :
    let W := progressionGoodArcs r ⌈B^2⌉₊ G (B^2/X)
    (∑ b : (ZMod r)ˣ, ∑ j ∈ J, ‖fourierCoeffOn zero_lt_one
      (W.indicator (fun t => progressionMangoldtSum r X b t * progressionMangoldtSum r X (σ b) t)) j‖) ≤
      210 * ((X:ℝ)^2/(r*B)) * (1+Real.log (2*X))^4 * Real.log X := by
  intro W
  let S := fun b : (ZMod r)ˣ => progressionMangoldtSum r X b
  have h := paired_fourier_abs_bound σ S (fun b => continuous_progression_mangoldt_sum r X _) W
    (measurableSet_progressionGoodArcs _ _ _ _) J
  have hcnt : (Fintype.card (ZMod r)ˣ : ℝ)*J.card ≤ 4*X := by
    rw [ZMod.card_units_eq_totient, mul_comm]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_le r) (Nat.cast_nonneg J.card)).trans hJ
  have he := good_arc_total_fourth (r:=r) hX hG hB hlogB hsize
  have ht := h.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans
    (mul_le_mul_of_nonneg_right hcnt (by positivity)))
  apply le_of_sq_le_sq _ (by
    have hlog := Real.log_natCast_nonneg X
    positivity)
  apply ht.trans_eq
  ring

end

end

/-! ## Simultaneous Bombieri--Vinogradov control up to every endpoint -/

section

open OAI.LargePrimeGaps Filter
open scoped Classical

noncomputable def gridProgressionError (h J q : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 (J+1), (endpointError (↑(j*h : ℕ) : ℝ) q : ℝ)) +
    (h : ℝ) / q.totient

theorem gridProgressionError_nonneg (h J q : ℕ) : 0 ≤ gridProgressionError h J q := by
  unfold gridProgressionError
  positivity

private theorem mangoldt_prefix_mono {a b : ℕ} (h : a ≤ b) (q c : ℕ) :
    residuePrefix ArithmeticFunction.vonMangoldt a q c ≤ residuePrefix ArithmeticFunction.vonMangoldt b q c := by
  unfold residuePrefix residueSlice
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.filter_subset_filter
    exact Finset.Ioc_subset_Ioc_right h
  · exact fun i _ _ => ArithmeticFunction.vonMangoldt_nonneg

private theorem endpointError_zero (q : ℕ) : endpointError 0 q = 0 := by
  classical
  unfold endpointError
  apply le_antisymm _ (by positivity)
  apply Finset.sup_le
  intro c hc
  by_cases h : c.Coprime q <;> simp [h, residuePrefix, residueSlice]

/-- Positivity of the von Mangoldt weights upgrades finitely many common
    endpoints to a maximum over all initial intervals, uniformly in the modulus. -/
theorem mangoldt_prefix_le_grid {X h J q c : ℕ} (hh : 0 < h) (hX : X ≤ J*h)
    (hc : c < q) (hcop : c.Coprime q) {y : ℕ} (hy : y ≤ X) :
    |residuePrefix ArithmeticFunction.vonMangoldt y q c - (y : ℝ) / q.totient| ≤
      gridProgressionError h J q := by
  let j := y / h
  have hj : j ≤ J := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self y h).trans (hy.trans hX)) hh
  let E := ∑ i ∈ Finset.Icc 1 (J+1), (endpointError (↑(i*h : ℕ) : ℝ) q : ℝ)
  have hE (i : ℕ) (hi : i ≤ J+1) : (endpointError (↑(i*h : ℕ) : ℝ) q : ℝ) ≤ E := by
    rcases Nat.eq_zero_or_pos i with rfl | hip
    · simp only [Nat.zero_mul, Nat.cast_zero, endpointError_zero, NNReal.coe_zero]
      exact Finset.sum_nonneg (fun _ _ => NNReal.coe_nonneg _)
    · exact Finset.single_le_sum (fun k _ => NNReal.coe_nonneg (endpointError (k*h:ℕ) q))
        (Finset.mem_Icc.mpr ⟨hip,hi⟩)
  have hlo : j*h ≤ y := Nat.div_mul_le_self y h
  have hup : y < (j+1)*h := by simpa only [mul_comm h, j] using Nat.lt_mul_div_succ y hh
  have hpre₀ := mangoldt_prefix_mono hlo q c
  have hpre₁ := mangoldt_prefix_mono hup.le q c
  have h₀ := (endpointClassError_le (j*h) hc hcop).trans (hE j (by omega))
  have h₁ := (endpointClassError_le ((j+1)*h) hc hcop).trans (hE (j+1) (by omega))
  have hq₀ : 0 ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  have hlen : (((j+1)*h : ℕ) : ℝ) / q.totient =
      ((j*h : ℕ) : ℝ) / q.totient + (h : ℝ) / q.totient := by
    rw [Nat.succ_mul, Nat.cast_add, add_div]
  have hyleft : ((j*h : ℕ) : ℝ) / q.totient ≤ (y : ℝ) / q.totient :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlo) hq₀
  have hyright : (y : ℝ) / q.totient ≤ (((j+1)*h : ℕ) : ℝ) / q.totient :=
    div_le_div_of_nonneg_right (by exact_mod_cast hup.le) hq₀
  change |_ - _| ≤ E + (h : ℝ) / q.totient
  exact abs_le.mpr ⟨by linarith only [hpre₀, (abs_le.mp h₀).1, hyright, hlen],
    by linarith only [hpre₁, (abs_le.mp h₁).2, hyleft, hlen]⟩

/-- Sum of the grid majorant in terms of the ordinary Bombieri--Vinogradov
    errors at its endpoints. -/
theorem grid_sum_le (h J Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, gridProgressionError h J q) ≤
      (∑ j ∈ Finset.Icc 1 (J+1), ∑ q ∈ Finset.Icc 1 Q,
        (endpointError (↑(j*h : ℕ) : ℝ) q : ℝ)) + h * (harmonic Q : ℝ)^2 := by
  simp only [gridProgressionError, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply add_le_add le_rfl
  simpa only [Finset.mul_sum, mul_one_div] using
    mul_le_mul_of_nonneg_left (sum_totient_reciprocal_le Q) (Nat.cast_nonneg h)

/-- Bombieri--Vinogradov on a sub-half range with simultaneous control of
    all endpoints up to X. The same majorant is used at all the frequencies. -/
theorem maximal_bv_three_eighths (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∃ E : ℕ → ℝ,
      (∀ q, 0 ≤ E q) ∧
      (∀ y ≤ X, ∀ q c : ℕ, c < q → c.Coprime q →
        |residuePrefix ArithmeticFunction.vonMangoldt y q c - (y : ℝ) / q.totient| ≤ E q) ∧
      (∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3/8 : ℝ)⌋₊, E q) * (Real.log X) ^ A ≤ C * X := by
  let s := A + 2
  let t := s + s
  have ht : (0 : ℝ) < t := by dsimp [t,s]; positivity
  obtain ⟨M,hM,he⟩ := roughFifthBVSubHalf (2/5) (t : ℝ) (by norm_num) ht
  obtain ⟨x₀,h₀⟩ := Filter.eventually_atTop.mp he
  let C := 6 * M * (2 : ℝ) ^ t
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨3*C + 8, by positivity, ?_⟩
  have hxlim := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLlim := Real.tendsto_log_atTop.comp hxlim
  have hbig := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<15/16)).comp hxlim).eventually_ge_atTop x₀
  have hroom := hxlim.eventually (eventually_log_rpow_le_rpow (s:ℝ) (by norm_num : (0:ℝ)<1/16))
  filter_upwards [hLlim.eventually_ge_atTop 1, hxlim.eventually_ge_atTop 2, hbig, hroom]
    with X hL₁ hx₂ hx₀ hlpow
  let x := (X : ℝ)
  let L := Real.log x
  let Q := ⌊x ^ (3/8 : ℝ)⌋₊
  let H := ⌈x / L^s⌉₊
  let J := ⌈L^s⌉₊
  change 1 ≤ L at hL₁
  change 2 ≤ x at hx₂
  change x₀ ≤ x ^ (15/16 : ℝ) at hx₀
  change (Real.log x) ^ (s : ℝ) ≤ x ^ (1/16 : ℝ) at hlpow
  rw [Real.rpow_natCast] at hlpow
  have hx₁ : 1 ≤ x := by linarith
  have hx : 0 < x := by linarith
  have hL := zero_lt_one.trans_le hL₁
  have hLs := pow_pos hL s
  have hLs₁ := one_le_pow₀ hL₁ (n := s)
  have hLsX : L^s ≤ x := hlpow.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁ (show (1/16:ℝ) ≤ 1 by norm_num))
  have hHlo : x / L^s ≤ H := Nat.le_ceil _
  have hJlo : L^s ≤ J := Nat.le_ceil _
  have hHhi : (H:ℝ) ≤ 2*(x / L^s) := by
    have h₁ := Nat.ceil_lt_add_one (div_nonneg hx.le hLs.le)
    change (H:ℝ) < x / L^s + 1 at h₁
    linarith only [h₁, (one_le_div hLs).mpr hLsX]
  have hJhi : (↑(J+1:ℕ):ℝ) ≤ 3*L^s := by
    have h₁ := Nat.ceil_lt_add_one hLs.le
    change (J:ℝ) < L^s + 1 at h₁
    push_cast
    linarith only [h₁,hLs₁]
  have hHpos' : (0:ℝ) < H := (div_pos hx hLs).trans_le hHlo
  have hHpos : 0 < H := by exact_mod_cast hHpos'
  have hcover : X ≤ J*H := by
    have h' := mul_le_mul hJlo hHlo (div_nonneg hx.le hLs.le) (Nat.cast_nonneg J)
    have hcancel : L^s * (x/L^s) = x := by field_simp
    rw [hcancel] at h'
    apply (Nat.cast_le (α := ℝ)).mp
    simpa only [Nat.cast_mul] using h'
  have hyfloor : x ^ (15/16 : ℝ) ≤ H := by
    apply le_trans _ hHlo
    apply (le_div_iff₀ hLs).mpr
    calc
      _ ≤ x ^ (15/16:ℝ) * x ^ (1/16:ℝ) := mul_le_mul_of_nonneg_left hlpow (by positivity)
      _ = x := by rw [← Real.rpow_add hx]; norm_num
  let I := Finset.Icc 1 (J+1)
  have hrow (j : ℕ) (hj : j ∈ I) :
      (∑ q ∈ Finset.Icc 1 Q, (endpointError (↑(j*H:ℕ):ℝ) q : ℝ)) ≤ C*x / L^t := by
    let y := ((j*H : ℕ) : ℝ)
    obtain ⟨hj₁,hjJ⟩ := Finset.mem_Icc.mp hj
    have hyH : (H : ℝ) ≤ y := by
      dsimp only [y]
      exact_mod_cast (Nat.le_mul_of_pos_left H hj₁)
    have hybig := hyfloor.trans hyH
    have hypos := hHpos'.trans_le hyH
    have hyX : y ≤ 6*x := calc
      _ ≤ (3*L^s)*(2*(x/L^s)) := by
        dsimp only [y]
        rw [Nat.cast_mul]
        exact mul_le_mul ((by exact_mod_cast hjJ : (j:ℝ) ≤ ↑(J+1:ℕ)).trans hJhi) hHhi
          hHpos'.le (by positivity)
      _ = _ := by field_simp; ring
    have hlog : L/2 ≤ Real.log y := by
      have hxlog := Real.log_le_log (Real.rpow_pos_of_pos hx _) hybig
      rw [Real.log_rpow hx] at hxlog
      change (15/16)*L ≤ Real.log y at hxlog
      linarith only [hxlog,hL]
    have hqmax : Q ≤ ⌊y ^ (2/5:ℝ)⌋₊ := by
      apply Nat.floor_mono
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hybig (by norm_num : (0:ℝ) ≤ 2/5)
      rwa [← Real.rpow_mul hx.le, show (15/16:ℝ)*(2/5)=3/8 by norm_num] at h
    have hy := h₀ y (hx₀.trans hybig)
    have hlogpos : 0 < Real.log y := (half_pos hL).trans_le hlog
    change (∑ q ∈ Finset.Icc 1 Q, (endpointError y q : ℝ)) ≤ _
    calc
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌊y^(2/5:ℝ)⌋₊, (endpointError y q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hqmax)
          (fun _ _ _ => NNReal.coe_nonneg _)
      _ ≤ M*y * (Real.log y)^(-(t:ℝ)) := hy
      _ = M*y / (Real.log y)^t := by rw [Real.rpow_neg hlogpos.le, Real.rpow_natCast, div_eq_mul_inv]
      _ ≤ (M*(6*x)) / (L/2)^t := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hyX hM.le) (pow_pos (half_pos hL) _) (pow_le_pow_left₀ (half_pos hL).le hlog _)
      _ = C*x / L^t := by dsimp only [C]; rw [div_pow, div_div_eq_mul_div]; ring
  have hQle : Q ≤ X := by
    have hq := Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num : (3/8:ℝ) ≤ 1)
    rw [Real.rpow_one] at hq
    apply (Nat.cast_le (α := ℝ)).mp
    exact (Nat.floor_le (Real.rpow_nonneg hx.le (3/8:ℝ))).trans hq
  have hhar : (harmonic Q : ℝ) ≤ 2*L := harmonic_le_twice_log hQle hL₁
  have hhar₀ : 0 ≤ (harmonic Q : ℝ) := by
    rcases eq_or_ne Q 0 with h | h
    · simp [h]
    · exact_mod_cast (harmonic_pos h).le
  have hsum :
      (∑ q ∈ Finset.Icc 1 Q, gridProgressionError H J q) ≤ (3*C+8)*x / L^A := by
    apply (grid_sum_le H J Q).trans
    have hendpoint := Finset.sum_le_sum hrow
    change (∑ j ∈ I, ∑ q ∈ Finset.Icc 1 Q, (endpointError (↑(j*H:ℕ):ℝ) q : ℝ)) ≤
      ∑ _j ∈ I, C*x/L^t at hendpoint
    have hI : I.card = J+1 := by simp [I,Nat.card_Icc]
    rw [Finset.sum_const, nsmul_eq_mul,hI] at hendpoint
    apply (add_le_add (hendpoint.trans (mul_le_mul_of_nonneg_right hJhi (by positivity)))
      (mul_le_mul hHhi (pow_le_pow_left₀ hhar₀ hhar 2) (sq_nonneg _) (by positivity))).trans
    have hlarge : L^A ≤ L^s := pow_le_pow_right₀ hL₁ (by dsimp [s]; omega)
    calc
      _ = 3*C*x / L^s + 8*x / L^A := by
        dsimp only [t,s]
        simp only [pow_add]
        field_simp
        ring
      _ ≤ 3*C*x / L^A + 8*x / L^A := by
        apply add_le_add _ le_rfl
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hL _) hlarge
      _ = _ := by ring
  refine ⟨gridProgressionError H J, gridProgressionError_nonneg H J, ?_, ?_⟩
  · intro y hy q c hc hcop
    exact mangoldt_prefix_le_grid hHpos hcover hc hcop hy
  · exact (le_div_iff₀ (pow_pos hL A)).mp hsum

end

/-! ## Summation of the outer-prime sieve weights -/

section

open MeasureTheory

/-- Finite summation by parts for a decreasing profile. A one-sided bound for the
    cumulative masses suffices. The term at the lower endpoint retains atoms. -/
theorem decreasing_profile_bound {ι : Type*} (J : Finset ι) (u g : ι → ℝ) {a b δ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hu : ∀ j ∈ J, u j ∈ Set.Icc a b)
    (H D : ℝ → ℝ) (hDc : ContinuousOn D (Set.Icc a b)) (hD : ∀ t ∈ Set.Icc a b, 0 ≤ D t)
    (hb : H b = 0) (hder : ∀ t ∈ Set.Icc a b, HasDerivAt H (-D t) t)
    (hcount : ∀ t ∈ Set.Icc a b, (∑ j ∈ J.filter (fun j => u j < t), g j) ≤
      Real.log t - Real.log a + δ) :
    (∑ j ∈ J, g j * H (u j)) ≤ (∫ t in a..b, H t / t) + δ * H a := by
  classical
  let mask (j : ι) := (Set.Ioi (u j)).indicator (fun t => g j * D t)
  have hI : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hHc : ContinuousOn H (Set.Icc a b) := fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have hmask (j : ι) : IntervalIntegrable (mask j) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    apply Integrable.indicator _ measurableSet_Ioi
    exact ((continuousOn_const.mul hDc).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hpart (j : ι) (hj : j ∈ J) : ∫ t in a..b, mask j t = g j * H (u j) := by
    obtain ⟨hl, hr⟩ := hu j hj
    have he : Set.Ioi (u j) ∩ Set.Ioc a b = Set.Ioc (u j) b := by
      ext t
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hl.trans_lt h.1, h.2⟩⟩
    dsimp only [mask]
    rw [intervalIntegral.integral_of_le hab, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, he, ← intervalIntegral.integral_of_le hr,
      intervalIntegral.integral_const_mul]
    congr 1
    have hs : Set.uIcc (u j) b ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le hr]
      exact Set.Icc_subset_Icc hl le_rfl
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hder t (hs ht))
      ((hDc.mono hs).neg.intervalIntegrable)
    rw [intervalIntegral.integral_neg, hb, zero_sub, neg_inj] at hFTC
    exact hFTC
  let L := fun t : ℝ => Real.log t - Real.log a + δ
  have hLc : ContinuousOn L (Set.Icc a b) := by
    intro t ht
    exact (((Real.continuousAt_log (ha.trans_le ht.1).ne').sub continuousAt_const).add
      continuousAt_const).continuousWithinAt
  have hq : ContinuousOn (fun t => H t / t) (Set.Icc a b) :=
    hHc.div continuousOn_id (fun _ ht => (ha.trans_le ht.1).ne')
  have hdL : ContinuousOn (fun t => D t * L t) (Set.Icc a b) := hDc.mul hLc
  have hIntQ : IntervalIntegrable (fun t => H t / t) volume a b :=
    (hI ▸ hq : ContinuousOn (fun t => H t / t) (Set.uIcc a b)).intervalIntegrable
  have hIntD : IntervalIntegrable (fun t => D t * L t) volume a b :=
    (hI ▸ hdL : ContinuousOn (fun t => D t * L t) (Set.uIcc a b)).intervalIntegrable
  have hid : (∫ t in a..b, D t * L t) = (∫ t in a..b, H t / t) + δ * H a := by
    have derivH (t : ℝ) (ht : t ∈ Set.uIcc a b) :
        HasDerivAt (fun x => H x * L x) (H t / t - D t * L t) t := by
      rw [hI] at ht
      have hl := ((Real.hasDerivAt_log (ha.trans_le ht.1).ne').sub_const (Real.log a)).add_const δ
      convert (hder t ht).mul hl using 1; simp [L, div_eq_mul_inv]; ring
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt derivH (hIntQ.sub hIntD)
    rw [intervalIntegral.integral_sub hIntQ hIntD, hb, zero_mul, zero_sub] at hFTC
    have hLa : L a = δ := by simp [L]
    rw [hLa] at hFTC
    linarith
  rw [← hid]
  calc
    _ = ∑ j ∈ J, ∫ t in a..b, mask j t := Finset.sum_congr rfl fun j hj => (hpart j hj).symm
    _ = ∫ t in a..b, ∑ j ∈ J, mask j t :=
      (intervalIntegral.integral_finsetSum (fun j _ => hmask j)).symm
    _ ≤ _ := by
      have hmaskSum : IntervalIntegrable (fun t => ∑ j ∈ J, mask j t) volume a b := by
        have heq : (fun t => ∑ j ∈ J, mask j t) = ∑ j ∈ J, mask j := by
          funext t; simp only [Finset.sum_apply]
        rw [heq]
        exact IntervalIntegrable.sum J (fun j _ => hmask j)
      apply intervalIntegral.integral_mono_on hab hmaskSum hIntD
      intro t ht
      calc
        _ = (∑ j ∈ J.filter (fun j => u j < t), g j) * D t := by
          rw [Finset.sum_mul, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : u j < t <;> simp [mask, Set.mem_Ioi, h]
        _ ≤ D t * L t := by
          rw [mul_comm (D t)]
          exact mul_le_mul_of_nonneg_right (hcount t ht) (hD t ht)

/-- Logarithmic cumulative bound for the actual sieve density on any prime subfamily. -/
theorem quadratic_density_interval {n z : ℕ} {K v w : ℝ} (hn : 6 ∣ n) (hK : 0 ≤ K)
    (hlocal : quadraticDimension n z K) (hw : 2 ≤ w) (hwv : w ≤ v)
    (T : Finset ℕ) (hT : T ⊆ (activeSievePrimes n z).filter
      (fun p : ℕ => w ≤ p ∧ (p : ℝ) < v)) :
    (∑ p ∈ T, quadraticDensity n p) ≤ Real.log (Real.log v / Real.log w) + K / Real.log w := by
  let P := (activeSievePrimes n z).filter (fun p : ℕ => w ≤ p ∧ (p : ℝ) < v)
  have hpr (p : ℕ) (h : p ∈ P) : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1
  have hpos (p : ℕ) (h : p ∈ P) : 0 < 1 - quadraticPrimeDensity n p :=
    sub_pos.mpr (quadraticPrimeDensity_lt_one hn (hpr p h))
  have hc (p : ℕ) (h : p ∈ P) : quadraticDensity n p ≤ Real.log (1 - quadraticPrimeDensity n p)⁻¹ := by
    rw [quadraticDensity_at_prime n (hpr p h), Real.log_inv]
    linarith only [Real.log_le_sub_one_of_pos (hpos p h)]
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogv : 0 < Real.log v := Real.log_pos (by linarith)
  have hpz : 0 < ∏ p ∈ P, (1 - quadraticPrimeDensity n p)⁻¹ :=
    Finset.prod_pos fun p h => inv_pos.mpr (hpos p h)
  have hh := Real.log_le_log hpz (hlocal w v hw hwv)
  have hcor : 0 < 1 + K / Real.log w := by positivity
  rw [Real.log_prod (fun p hp => (inv_pos.mpr (hpos p hp)).ne'),
    Real.log_mul (div_pos hlogv hlogw).ne' hcor.ne'] at hh
  have ht := Finset.sum_le_sum_of_subset_of_nonneg hT (fun p _ _ => quadraticDensity_nonneg n p)
  apply (ht.trans (Finset.sum_le_sum hc)).trans
  linarith only [hh, Real.log_le_sub_one_of_pos hcor]

end

/-! ## A disjoint fundamental interval for the major arcs -/

section

open MeasureTheory
open scoped Classical

def majorDenominators (Q : ℕ) : Finset (Σ _q : ℕ, ℕ) :=
  (Finset.Icc 1 Q).sigma fun q => (Finset.range q).filter (fun a => a.Coprime q)

private theorem majorDenominator_mem {Q : ℕ} {i : Σ _q : ℕ, ℕ} :
    i ∈ majorDenominators Q ↔ (1 ≤ i.1 ∧ i.1 ≤ Q) ∧ i.2 < i.1 ∧ i.2.Coprime i.1 := by
  simp [majorDenominators]

private theorem major_arc_measurable (Q : ℕ) (d : ℝ) : MeasurableSet (prescribedMajorArcs Q d) := by
  have heq : prescribedMajorArcs Q d = ⋃ a : {v : ℚ // v.den ≤ Q}, {x : ℝ | |x - (a.val : ℝ)| ≤ d} := by
    ext x
    simp only [prescribedMajorArcs, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨v,hv,hh⟩ => ⟨⟨v,hv⟩,hh⟩, fun ⟨v,hv⟩ => ⟨v.val,v.property,hv⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion (fun a => measurableSet_le (by fun_prop) (by fun_prop))

theorem major_arc_unit_translation (Q : ℕ) (d x : ℝ) :
    x+1 ∈ prescribedMajorArcs Q d ↔ x ∈ prescribedMajorArcs Q d := by
  constructor
  · rintro ⟨z,hz,h⟩
    refine ⟨z-1, ?_, ?_⟩
    · have hh : (z-1).den = z.den := by simpa only [Int.cast_one] using Rat.sub_intCast_den z (1 : ℤ)
      exact hh.le.trans hz
    · rw [Rat.cast_sub, Rat.cast_one]
      convert h using 1; congr 1; ring
  · rintro ⟨z,hz,h⟩
    refine ⟨z+1, ?_, ?_⟩
    · have hh : (z+1).den = z.den := by simpa only [Int.cast_one] using Rat.add_intCast_den z (1 : ℤ)
      exact hh.le.trans hz
    · simpa using h

private theorem major_arc_indicator_periodic (Q : ℕ) (d : ℝ) (f : ℝ → ℂ)
    (hper : Function.Periodic f 1) : Function.Periodic ((prescribedMajorArcs Q d).indicator f) 1 := by
  intro t
  by_cases h : t ∈ prescribedMajorArcs Q d
  · simp only [Set.indicator_of_mem h, Set.indicator_of_mem ((major_arc_unit_translation Q d t).mpr h), hper t]
  · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (major_arc_unit_translation Q d t).mp h)]

/-- Place a fundamental interval boundary halfway between zero and the
    closest possible nonintegral center. All rational arcs then fit inside it. -/
theorem major_arc_quadrature {Q : ℕ} (hQ : 1 ≤ Q) {d : ℝ} (hd : 0 ≤ d)
    (hsep : 2 * d < 1 / (Q : ℝ)^2) (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f 1) :
    (∫ t in (0:ℝ)..1, (prescribedMajorArcs Q d).indicator f t) =
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ∫ t in -d..d, f ((a : ℝ) / q + t) := by
  let P := majorDenominators Q
  let c := fun i : (Σ _q : ℕ, ℕ) => (i.2 : ℝ) / i.1
  let I := fun i : (Σ _q : ℕ, ℕ) => Set.Icc (c i - d) (c i + d)
  let h : ℝ := (1 / (Q : ℝ)) / 2
  have hQ₁ : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hQp := zero_lt_one.trans_le hQ₁
  have hpos : 0 < h := by dsimp [h]; positivity
  have hsmall : d < h := by
    have hq2 : (Q : ℝ) ≤ (Q : ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_left hQ₁ hQp.le]
    have h' := hsep.trans_le (one_div_le_one_div_of_le hQp hq2)
    dsimp [h]; linarith only [h']
  have hhalf : 2*h = 1/(Q : ℝ) := by dsimp [h]; ring
  have hwithin (i : Σ _q : ℕ, ℕ) (hi : i ∈ P) : I i ⊆ Set.Ioc (-h) (-h+1) := by
    obtain ⟨hqr,ha,_⟩ := majorDenominator_mem.mp hi
    have hx := Conjectures.Goldbach.AnalyticLargeSieve_aux.frac_bounds Q i.1 i.2 hQ hqr.1 hqr.2 ha
    have htop : c i ≤ 1-1/(Q : ℝ) := by
      have hden : 0 < (i.1:ℝ) := by exact_mod_cast hqr.1
      have ha' : (i.2:ℝ)+1 ≤ i.1 := by exact_mod_cast ha
      calc
        _ ≤ 1 - 1/(i.1:ℝ) := by dsimp [c]; rw [le_sub_iff_add_le, ← add_div, div_le_one hden]; exact ha'
        _ ≤ _ := sub_le_sub_left (one_div_le_one_div_of_le hden (by exact_mod_cast hqr.2)) 1
    intro t ht
    obtain ⟨hlo,hhi⟩ := ht
    have hx0 : 0 ≤ c i := hx.1
    exact ⟨by linarith only [hlo,hx0,hsmall], by linarith only [hhi,htop,hhalf,hsmall]⟩
  have hunion : prescribedMajorArcs Q d ∩ Set.Ioc (-h) (-h+1) = ⋃ i ∈ P, I i := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨z,hz,hw⟩,ht⟩
      have hzpos : (0:ℝ) < z.den := by exact_mod_cast z.pos
      have hzQ : (z.den:ℝ) ≤ Q := by exact_mod_cast hz
      have hw' := abs_le.mp hw
      have hnotneg : 0 ≤ z.num := by
        by_contra! hneg
        have hn : (z.num : ℝ) ≤ -1 := by exact_mod_cast (show z.num ≤ -1 by omega)
        have hzneg : (z : ℝ) ≤ -(1/(Q:ℝ)) := calc
          _ ≤ -(1/(z.den:ℝ)) := by rw [Rat.cast_def, ← neg_div, div_le_div_iff_of_pos_right hzpos]; exact hn
          _ ≤ _ := neg_le_neg (one_div_le_one_div_of_le hzpos hzQ)
        linarith only [hzneg,ht.1,hhalf,hsmall,hw'.2]
      have hnum : (z.num.natAbs : ℤ) = z.num := (Int.eq_natAbs_of_nonneg hnotneg).symm
      have hnumR : (z.num.natAbs : ℝ) = z.num := by
        simpa only [Int.cast_natCast] using congrArg (fun k : ℤ => (k : ℝ)) hnum
      have hzlt : (z : ℝ) < 1 := by linarith only [ht.2, hw'.1,hsmall]
      rw [Rat.cast_def, div_lt_one hzpos, ← hnumR] at hzlt
      have hpP : (⟨z.den,z.num.natAbs⟩ : Σ _q : ℕ, ℕ) ∈ P :=
        majorDenominator_mem.mpr ⟨⟨z.pos,hz⟩,by exact_mod_cast hzlt,z.reduced⟩
      refine ⟨⟨z.den,z.num.natAbs⟩,hpP,?_⟩
      change t ∈ Set.Icc ((z.num.natAbs:ℝ)/z.den - d) ((z.num.natAbs:ℝ)/z.den + d)
      rw [hnumR, ← Rat.cast_def]
      exact ⟨by linarith only [hw'.1], by linarith only [hw'.2]⟩
    · rintro ⟨i,hi,ht⟩
      obtain ⟨hqr,_,hc⟩ := majorDenominator_mem.mp hi
      let z : ℚ := ⟨i.2,i.1,Nat.ne_of_gt hqr.1,by simpa using hc⟩
      have hz : (z : ℝ) = c i := by rw [Rat.cast_def]; simp [z,c]
      refine ⟨⟨z,hqr.2,?_⟩,hwithin i hi ht⟩
      rw [hz,abs_le]
      obtain ⟨ha,hb⟩ := ht
      exact ⟨by linarith only [ha],by linarith only [hb]⟩
  have hdis : Set.Pairwise (↑P) (fun i j => Disjoint (I i) (I j)) := by
    intro i hi j hj hij
    obtain ⟨hqi,_,hai⟩ := majorDenominator_mem.mp hi
    obtain ⟨hqj,_,haj⟩ := majorDenominator_mem.mp hj
    have hn : i.1 ≠ j.1 ∨ i.2 ≠ j.2 := by
      by_contra! hn
      exact hij (Sigma.ext hn.1 (heq_of_eq hn.2))
    have hdist : 1/(Q:ℝ)^2 ≤ |c i - c j| :=
      Conjectures.Goldbach.AnalyticLargeSieve_aux.frac_sep Q _ _ _ _ hqi.1 hqj.1 hqi.2 hqj.2 hai haj hn
    apply Set.disjoint_left.mpr
    intro t hti htj
    have hclose : |c i - c j| ≤ 2*d := abs_le.mpr
      ⟨by linarith only [hti.2,htj.1],by linarith only [hti.1,htj.2]⟩
    exact (not_lt_of_ge (hdist.trans hclose)) hsep
  have hper := (major_arc_indicator_periodic Q d f hp).intervalIntegral_add_eq 0 (-h)
  rw [zero_add] at hper
  calc
    _ = ∫ t in -h..(-h+1), (prescribedMajorArcs Q d).indicator f t := hper
    _ = ∫ t in ⋃ i ∈ P, I i, f t := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_indicator (major_arc_measurable Q d),
        Measure.restrict_restrict (major_arc_measurable Q d), hunion]
    _ = ∑ i ∈ P, ∫ t in I i, f t :=
      integral_biUnion_finset _ (fun _ _ => measurableSet_Icc) hdis (fun _ _ => hf.integrableOn_Icc)
    _ = ∑ i ∈ P, ∫ t in -d..d, f (c i+t) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_comp_add_left, ← sub_eq_add_neg,
        intervalIntegral.integral_of_le (by linarith : c i-d ≤ c i+d)]
      exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
    _ = _ := by
      rw [Finset.sum_sigma']
      rfl

end

/-! ## Major-arc approximation for the actual prime-power signal -/

section

open OAI.LargePrimeGaps
open scoped Classical

noncomputable def mangoldtC (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n

private theorem progressionPrefix_mangoldt {d c : ℕ} (hc : c < d) (Y : ℕ) :
    progressionPrefix mangoldtC Y d c = (residuePrefix ArithmeticFunction.vonMangoldt Y d c : ℂ) := by
  have hI : Finset.range (Y+1) = insert 0 (Finset.Ioc 0 Y) := by
    ext p
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ioc]
    omega
  rw [progressionPrefix, residuePrefix, residueSlice, Complex.ofReal_sum]
  simp only [Finset.sum_filter]
  rw [hI, Finset.sum_insert (by simp)]
  simp [mangoldtC, Nat.ModEq, Nat.mod_eq_of_lt hc]

theorem mangoldt_ap_estimate_of_units {X d : ℕ} (hd : 0 < d) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ y ≤ X, ∀ c < d, c.Coprime d →
      |residuePrefix ArithmeticFunction.vonMangoldt y d c - (y : ℝ)/d.totient| ≤ E) :
    progressionPrefixEstimate mangoldtC X d (E + (Nat.log 2 X : ℝ)*Real.log d) := by
  intro y hy c hc
  rw [progressionPrefix_mangoldt hc]
  by_cases hcd : c.Coprime d
  · rw [ite_eq_left hcd, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (h y hy c hc hcd).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg d)))
  · rw [ite_eq_right hcd, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    have hsum : 0 ≤ residuePrefix ArithmeticFunction.vonMangoldt y d c := by
      unfold residuePrefix residueSlice
      exact Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    rw [abs_of_nonneg hsum]
    apply (le_add_of_nonneg_left hE).trans'
    apply (vonMangoldt_noncoprime_sum_le X hd).trans'
    unfold residuePrefix residueSlice
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      obtain ⟨haI,ham⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp haI).1,(Finset.mem_Ioc.mp haI).2.trans hy⟩, ?_⟩
      intro had
      apply hcd
      have hg : c.gcd d = a.gcd d := by
        rw [← ham]
        exact (Nat.gcd_rec d a).symm.trans (Nat.gcd_comm d a)
      exact hg.trans had
    · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

private theorem bounded_mangoldt (Y k : ℕ) (_hY : 1 ≤ Y) (hk : k ≤ Y) :
    ‖mangoldtC k‖ ≤ Real.log Y := by
  rw [mangoldtC, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h, Real.log_natCast_nonneg]
  · exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hk))

theorem progressionMangoldtSum_as_row (r X : ℕ) [NeZero r] (b : ZMod r) (α : ℝ) :
    progressionMangoldtSum r X b α =
      ∑ k ∈ (Finset.range (X / r + 1)).filter (fun k => r*k+b.val < X),
        mangoldtC (r*k+b.val) * abelE ((k:ℝ)*α) := by
  symm
  apply Finset.sum_bij (fun (k : ℕ) _ => r*k+b.val)
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _,(Finset.mem_filter.mp hk).2⟩, by simp⟩
  · intro k _ j _ hh
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos r) (Nat.add_right_cancel hh)
  · intro n hn
    obtain ⟨hI, hb⟩ := Finset.mem_filter.mp hn
    have hnX := (Finset.mem_Ico.mp hI).2
    have hval : Nat.mod n r = b.val := by rw [←hb]; exact (ZMod.val_natCast _ _).symm
    have heq : r*(n/r)+b.val = n := by rw [← hval]; exact Nat.div_add_mod n r
    refine ⟨n/r,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnX.le)), ?_⟩,heq⟩
    rwa [heq]
  · intro k _
    have heq : (r*k+b.val)/r = k := by
      rw [Nat.mul_add_div (NeZero.pos r),Nat.div_eq_of_lt b.val_lt,add_zero]
    simp only [heq,mangoldtC,abelE,Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex]

/-- Dropping the two endpoints compares the common integer cutoff used on the
    minor arcs to a progression of the same length in all reduced classes. -/
theorem progression_signal_endpoints {X r : ℕ} [NeZero r] (hr : r ≤ X) (b : ZMod r) (α : ℝ) :
    ‖progressionMangoldtSum r X b α - compressedSignal mangoldtC r b.val (X/r) α‖ ≤
      2 * Real.log (2*(X:ℝ)) := by
  let M := X/r
  let F := fun k : ℕ => mangoldtC (r*k+b.val) * abelE ((k:ℝ)*α)
  have hbound (k : ℕ) (hk : k ≤ M) : ‖F k‖ ≤ Real.log (2*(X:ℝ)) := by
    have hx := (NeZero.pos r).trans_le hr
    have hbk := b.val_lt.trans_le hr
    have hpk : r*k ≤ X := (Nat.mul_le_mul_left _ hk).trans (Nat.mul_div_le _ _)
    have h := bounded_mangoldt (2*X) (r*k+b.val) (by omega) (by omega)
    simpa only [F,norm_mul,class_split_aux_norm_abelE,mul_one,Nat.cast_mul,Nat.cast_ofNat] using h
  have hall (k : ℕ) (hk : k ∈ Finset.range M) : r*k+b.val < X := calc
    _ < r * (k+1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left b.val_lt _
    _ ≤ r * M := Nat.mul_le_mul_left _ (Finset.mem_range.mp hk)
    _ ≤ _ := Nat.mul_div_le _ _
  have hactual : progressionMangoldtSum r X b α =
      (∑ k ∈ Finset.range M, F k) + if r*M+b.val < X then F M else 0 := by
    rw [progressionMangoldtSum_as_row]
    change (∑ k ∈ (Finset.range (M+1)).filter _, F k) = _
    rw [Finset.sum_filter, Finset.sum_range_succ]
    congr 1
    exact Finset.sum_congr rfl (fun k hk => ite_eq_left (hall k hk))
  have hrow : compressedSignal mangoldtC r b.val M α = ((∑ k ∈ Finset.range M, F k) + F M) - F 0 := by
    rw [← Finset.sum_range_succ]
    have hI (N : ℕ) : Finset.range (N+1) = insert 0 (Finset.Icc 1 N) := by
      ext k
      simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc]
      omega
    rw [hI M,Finset.sum_insert (by simp)]
    change (∑ k ∈ Finset.Icc 1 M,F k) = _
    abel
  change ‖_ - compressedSignal mangoldtC r b.val M α‖ ≤ _
  rw [hactual,hrow]
  by_cases hend : r*M+b.val < X
  · rw [ite_eq_left hend]
    have heq : (∑ k ∈ Finset.range M,F k)+F M - ((∑ k ∈ Finset.range M,F k)+F M-F 0) = F 0 := by abel
    rw [heq]
    have h := hbound 0 (Nat.zero_le _)
    linarith only [h,norm_nonneg (F 0)]
  · rw [ite_eq_right hend, add_zero]
    have heq : (∑ k ∈ Finset.range M,F k)-((∑ k ∈ Finset.range M,F k)+F M-F 0) = F 0 - F M := by abel
    rw [heq]
    exact (norm_sub_le _ _).trans ((add_le_add (hbound 0 (Nat.zero_le _)) (hbound M le_rfl)).trans_eq (by ring))

theorem norm_progression_mangoldt_le {X r : ℕ} [NeZero r] (hr : r ≤ X) (b : ZMod r) (α : ℝ) :
    ‖progressionMangoldtSum r X b α‖ ≤ ((X/r : ℕ) + 1 : ℝ) * Real.log X := by
  rw [progressionMangoldtSum_as_row]
  let s := (Finset.range (X/r+1)).filter (fun k => r*k+b.val < X)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _k ∈ s, Real.log X := Finset.sum_le_sum fun k hk => by
      rw [norm_mul,class_split_aux_norm_abelE,mul_one]
      exact bounded_mangoldt X _ ((NeZero.pos r).trans_le hr) (Finset.mem_filter.mp hk).2.le
    _ = (s.card : ℝ) * Real.log X := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
      have hs := (Finset.card_le_card (Finset.filter_subset (fun k => r*k+b.val < X) (Finset.range (X/r+1))))
      rw [Finset.card_range] at hs
      exact_mod_cast hs

noncomputable def majorAmplitude (r q b a : ℕ) [NeZero q] : ℂ :=
  (r : ℂ) / (r*q).totient * progressionMode (r : ZMod q) b a

theorem actual_progression_major_approx {r q X : ℕ} [NeZero r] [NeZero q] (hr : r ≤ X)
    (b : (ZMod r)ˣ) (a : ℕ) (β E : ℝ) (hE : 0 ≤ E)
    (hPrefix : progressionPrefixEstimate mangoldtC (2 * X) (r*q) E) :
    ‖progressionMangoldtSum r X b ((a:ℝ)/q+β) - majorAmplitude r q b.val.val a * abelK (X/r) β‖ ≤
      2*Real.log (2*(X:ℝ)) + q*(2*E)*(1+2*Real.pi*(X/r:ℕ)*|β|) := by
  have hb : b.val.val.Coprime r := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    simpa only [ZMod.natCast_zmod_val] using b.isUnit
  have hsize : r*(X/r)+b.val.val ≤ 2*X := by have := Nat.mul_div_le X r; have := b.val.val_lt.trans_le hr; omega
  have hprefix : progressionPrefixEstimate mangoldtC (r*(X/r)+b.val.val) (r*q) E :=
    fun y hy => hPrefix y (hy.trans hsize)
  let S := progressionMangoldtSum r X b ((a:ℝ)/q+β)
  let P := compressedSignal mangoldtC r b.val.val (X/r) ((a:ℝ)/q+β)
  let U := majorAmplitude r q b.val.val a * abelK (X/r) β
  have h₁ : ‖S - P‖ ≤ 2 * Real.log (2*(X:ℝ)) :=
    progression_signal_endpoints (r := r) (X := X) hr (b : ZMod r) _
  have h₂ : ‖P - U‖ ≤ q*(2*E)*(1+2*Real.pi*(X/r:ℕ)*|β|) :=
    compressed_major_of_ap mangoldtC r b.val.val q a (X/r) (NeZero.pos r) b.val.val_lt hb β E hE hprefix
  have h₃ := norm_add_le (S-P) (P-U)
  rw [sub_add_sub_cancel] at h₃
  exact h₃.trans (add_le_add h₁ h₂)

end

/-! ## Counting all sieve remainders and comparing Euler products -/

section

open QuadraticRichert
open MeasureTheory
open scoped Classical

def distributionModuli (D : ℕ) : Finset ℕ :=
  (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ ¬ 2 ∣ d)

noncomputable def distributionLoss (D : ℕ) (R : ℕ → ℝ) : ℝ :=
  ∑ d ∈ distributionModuli D, (d.divisors.card : ℝ) * |R d|

private theorem sieveProduct_odd (n z : ℕ) : ¬ 2 ∣ quadraticSieveProduct n z := by
  intro h
  have hp := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,h,(quadraticSieveProduct_squarefree n z).ne_zero⟩
  rw [primeFactors_quadraticSieveProduct] at hp
  have hpos := (Finset.mem_filter.mp hp).2.2
  simp [quadraticPrimeDensity, Nat.prime_two, roots_two] at hpos

/-- Regroup the errors from all upper-sieve rows by their actual modulus.
    A modulus can occur at most once for each of its divisors. -/
theorem richert_level_errors_le {D n z : ℕ} (R : ℕ → ℝ) (J : Finset ℕ) (F : ℕ → ℝ) (cut : ℕ → ℕ)
    (hD : z^4 ≤ D) (hJ : ∀ j ∈ J, j.Prime ∧ 2 < j ∧ cut j ≤ j ∧ F j ≤ 1 ∧ j * (cut j)^3 ≤ D) :
    shiftedLevelError (quadraticSieveProduct n z) (z^4) 1 R +
      (∑ j ∈ J, F j * shiftedLevelError (quadraticSieveProduct n (cut j)) ((cut j)^3) j R) ≤
        2 * distributionLoss D R := by
  let T := distributionModuli D
  have hbase : shiftedLevelError (quadraticSieveProduct n z) (z^4) 1 R ≤ distributionLoss D R := by
    unfold shiftedLevelError distributionLoss
    simp only [one_mul]
    calc
      _ ≤ ∑ d ∈ distributionModuli D, |R d| := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro d hd
          obtain ⟨hh,hlt⟩ := Finset.mem_filter.mp hd
          have hdiv := Nat.dvd_of_mem_divisors hh
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hh,hlt.le.trans hD⟩,
            Squarefree.squarefree_of_dvd hdiv (quadraticSieveProduct_squarefree n z),
            fun h => sieveProduct_odd n z (h.trans hdiv)⟩
        · exact fun d _ _ => abs_nonneg _
      _ ≤ _ := Finset.sum_le_sum fun d hd => le_mul_of_one_le_left (abs_nonneg _)
        (by exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr
          (Finset.mem_filter.mp hd).2.1.ne_zero⟩)
  have hrows (j : ℕ) (hj : j ∈ J) : F j * shiftedLevelError (quadraticSieveProduct n (cut j)) ((cut j)^3) j R ≤
      ∑ d ∈ T.filter (fun d => j ∣ d), |R d| := by
    obtain ⟨hp,hj₂,hcut,hF,hsize⟩ := hJ j hj
    let P := quadraticSieveProduct n (cut j)
    let K := P.divisors.filter (fun k => k < (cut j)^3)
    have hcop := outerPrime_coprime_sieveProduct (n := n) hp hcut
    have hsub : K.image (fun k => j*k) ⊆ T.filter (fun d => j ∣ d) := by
      intro d hd
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hkd,hk'⟩ := Finset.mem_filter.mp hk
      have hdiv := Nat.dvd_of_mem_divisors hkd
      have hsf := Squarefree.squarefree_of_dvd hdiv (quadraticSieveProduct_squarefree n (cut j))
      have hodd : ¬ 2 ∣ j*k := by
        intro hh
        rcases Nat.prime_two.dvd_mul.mp hh with hj' | hk₂
        · exact (ne_of_lt hj₂) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hj')
        · exact sieveProduct_odd n (cut j) (hk₂.trans hdiv)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hp.pos (Nat.pos_of_mem_divisors hkd),(Nat.mul_le_mul_left j hk'.le).trans hsize⟩,
        Nat.squarefree_mul_iff.mpr ⟨hcop.coprime_dvd_right hdiv,hp.squarefree,hsf⟩,hodd⟩,
        dvd_mul_right _ _⟩
    calc
      _ ≤ ∑ k ∈ K, |R (j*k)| := mul_le_of_le_one_left (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hF
      _ = ∑ d ∈ K.image (fun k => j*k), |R d| := by
        symm
        apply Finset.sum_image
        exact fun k _ l _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
  have hall : (∑ j ∈ J, F j * shiftedLevelError (quadraticSieveProduct n (cut j)) ((cut j)^3) j R) ≤ distributionLoss D R := by
    apply (Finset.sum_le_sum hrows).trans
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro d hd
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact_mod_cast Finset.card_le_card (show J.filter (fun j => j ∣ d) ⊆ d.divisors from
      fun j hj => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hj).2,(Finset.mem_filter.mp hd).2.1.ne_zero⟩)
  linarith only [hbase,hall]

private theorem quadraticEulerProduct_pos {n : ℕ} (hn : 6 ∣ n) (z : ℕ) : 0 < quadraticEulerProduct n z :=
  Finset.prod_pos (fun _ hp => sub_pos.mpr (quadraticPrimeDensity_lt_one hn (Finset.mem_filter.mp hp).2.1))

theorem quadraticEuler_ratio {n z k : ℕ} (hn : 6 ∣ n) (hk : 2 ≤ k) (hkz : k ≤ z)
    {K : ℝ} (hdim : quadraticDimension n z K) :
    quadraticEulerProduct n k ≤ quadraticEulerProduct n z *
      (Real.log z / Real.log k * (1 + K / Real.log k)) := by
  let P := activeSievePrimes n z
  let T := activeSievePrimes n k
  let g := fun p => 1 - quadraticPrimeDensity n p
  have ht : T ⊆ P := by
    intro p hp
    obtain ⟨hpk,hp'⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hpk).trans_le hkz),hp'⟩
  have hslice : P \ T = P.filter (fun p : ℕ => (k:ℝ) ≤ p ∧ (p:ℝ) < z) := by
    ext p
    simp only [P,T,activeSievePrimes,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_range,
      Nat.cast_le,Nat.cast_lt]
    constructor
    · rintro ⟨hp, hnlt⟩
      exact ⟨hp, le_of_not_gt (fun h => hnlt ⟨h,hp.2⟩), hp.1⟩
    · rintro ⟨hp, hkp, _⟩
      exact ⟨hp, fun hh => (not_lt_of_ge hkp) hh.1⟩
  have hprod := Finset.prod_sdiff (f := g) ht
  have hnon : 0 < ∏ p ∈ P \ T, g p :=
    Finset.prod_pos (fun p hp => sub_pos.mpr (quadraticPrimeDensity_lt_one hn
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1))
  have heq : quadraticEulerProduct n k = quadraticEulerProduct n z * (∏ p ∈ P \ T, (g p)⁻¹) := by
    rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]
    apply (eq_div_iff hnon.ne').mpr
    exact (mul_comm _ _).trans hprod
  rw [heq,hslice]
  apply mul_le_mul_of_nonneg_left _ (quadraticEulerProduct_pos hn z).le
  exact hdim k z (by exact_mod_cast hk) (by exact_mod_cast hkz)

private theorem euler_at_two (n : ℕ) : quadraticEulerProduct n 2 = 1 := by
  have he : activeSievePrimes n 2 = ∅ := by
    ext p
    simp only [activeSievePrimes,Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false]
    rintro ⟨hlt,hp,_⟩
    exact Nat.not_lt.mpr hp.two_le hlt
  simp [quadraticEulerProduct,he]

/-- The positive density of all rough pairs has a uniform finite lower bound. -/
theorem quadraticEuler_lower {n z : ℕ} (hn : 6 ∣ n) (hz : 2 ≤ z)
    {K : ℝ} (hdim : quadraticDimension n z K) :
    1 ≤ quadraticEulerProduct n z * (Real.log z / Real.log 2 * (1 + K / Real.log 2)) := by
  simpa only [euler_at_two, Nat.cast_ofNat] using quadraticEuler_ratio hn (le_refl 2) hz hdim

end

/-! ## The major-arc coefficient with its ordinary progression errors -/

section

open MeasureTheory
open scoped Classical

theorem abel_coefficient_on (W : Set ℝ) (F : ℝ → ℂ) (k : ℤ) :
    fourierCoeffOn zero_lt_one (W.indicator F) k =
      ∫ t in (0:ℝ)..1, W.indicator (fun u => F u * abelE (-(k:ℝ)*u)) t := by
  rw [fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ W
  · simp only [Set.indicator_of_mem ht, smul_eq_mul, fourier_coe_apply]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  · simp [ht]

private theorem abel_integral_frequency_periodic (k : ℤ) :
    Function.Periodic (fun t : ℝ => abelE ((k : ℝ)*t)) 1 := by
  intro t
  change abelE ((k : ℝ)*(t+1)) = abelE ((k : ℝ)*t)
  rw [mul_add, mul_one, class_split_aux_abelE_add]
  have h : abelE (k : ℝ) = 1 := Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex_int k
  rw [h,mul_one]

private theorem progression_signal_periodic (r X : ℕ) (b : ZMod r) :
    Function.Periodic (progressionMangoldtSum r X b) 1 := by
  intro t
  apply Finset.sum_congr rfl
  intro n _
  have h := abel_integral_frequency_periodic ((n/r : ℕ) : ℤ) t
  simpa only [Int.cast_natCast, Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex, abelE] using
    congrArg (fun w : ℂ => (ArithmeticFunction.vonMangoldt n : ℂ)*w) h

private theorem phase_negative_rational (q a H : ℕ) [NeZero q] :
    abelE (-(H : ℝ)*((a : ℝ)/q)) = ZMod.stdAddChar (-(a : ZMod q)*(H : ZMod q)) := by
  rw [show -(a : ZMod q)*(H : ZMod q) = ((-(a : ℤ)*H : ℤ) : ZMod q) by push_cast; rfl,
    ZMod.stdAddChar_coe,abelE]
  congr 1
  push_cast
  ring

private theorem reduced_unit_sum {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), f (a : ZMod q)) = ∑ u : (ZMod q)ˣ, f u := by
  symm
  apply Finset.sum_bij (fun (u : (ZMod q)ˣ) _ => u.val.val)
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.val.val_lt, (ZMod.isUnit_iff_coprime _ _).mp
      (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)⟩
  · intro u _ v _ h
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun k : ℕ => (k : ZMod q)) h
  · intro a ha
    obtain ⟨haq,hc⟩ := Finset.mem_filter.mp ha
    let u := ((ZMod.isUnit_iff_coprime _ _).mpr hc).unit
    have heq : (u : ZMod q) = a := ((ZMod.isUnit_iff_coprime _ _).mpr hc).unit_spec
    exact ⟨u,Finset.mem_univ _, by rw [heq, ZMod.val_natCast_of_lt (Finset.mem_range.mp haq)]⟩
  · exact fun u _ => congrArg f u.val.natCast_zmod_val.symm

theorem major_pair_amplitude_sum (r q b c H : ℕ) [NeZero q] :
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      majorAmplitude r q b a * majorAmplitude r q c a * abelE (-(H : ℝ) * ((a:ℝ)/q))) =
      ((r : ℂ) / r.totient)^2 *
        (if r.Coprime q then goldbachRamanujanTerm (r*H+b+c) q else 0) := by
  let A : ZMod q → ℂ := fun a => progressionMode (r:ZMod q) b a * progressionMode (r:ZMod q) c a *
    ZMod.stdAddChar (-a * (H:ZMod q))
  let U := (Finset.range q).filter (fun a => a.Coprime q)
  calc
    _ = ((r:ℂ)/(r*q).totient)^2 * ∑ a ∈ U, A (a : ZMod q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [phase_negative_rational]
      dsimp only [majorAmplitude,A]
      ring
    _ = _ := by
      rw [show (∑ a ∈ U, A (a : ZMod q)) = ∑ u : (ZMod q)ˣ, A u from reduced_unit_sum A]
      dsimp only [A]
      rw [progressionMode_pair_sum]
      by_cases hc : r.Coprime q
      · rw [ite_eq_left hc,ite_eq_left hc,goldbachRamanujanTerm,dite_eq_right (NeZero.ne q),
          Nat.totient_mul hc,Nat.cast_mul]
        ring
      · simp [hc]

private theorem norm_majorAmplitude {r q : ℕ} [NeZero r] [NeZero q] (b a : ℕ) (ha : a.Coprime q) :
    ‖majorAmplitude r q b a‖ ≤ r.divisors.card := by
  have hφr : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos r)
  have hφq : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  obtain ⟨v,hv⟩ := (ZMod.isUnit_iff_coprime a q).mpr ha
  unfold majorAmplitude
  rw [← hv]
  by_cases hc : r.Coprime q
  · obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime r q).mpr hc
    rw [← hu,progressionMode_of_unit,norm_mul,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul]
    rw [norm_div,Complex.norm_natCast,Complex.norm_natCast,Nat.totient_mul hc,Nat.cast_mul]
    have hmu : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    calc
      _ ≤ (r : ℝ) / (r.totient*q.totient) := mul_le_of_le_one_right (by positivity) hmu
      _ ≤ (r : ℝ) / r.totient := div_le_div_of_nonneg_left (by positivity) hφr
        (le_mul_of_one_le_right hφr.le hφq)
      _ ≤ _ := (div_le_iff₀ hφr).mpr (by exact_mod_cast modulus_le_divisor_count_mul_totient (NeZero.pos r))
  · rw [progressionMode_of_nonunit (fun hu => hc ((ZMod.isUnit_iff_coprime r q).mp hu)),mul_zero,norm_zero]
    positivity

private theorem abelK_peak (M : ℕ) (β : ℝ) : ‖abelK M β‖ ≤ M := calc
  _ ≤ ∑ k ∈ Finset.Icc 1 M, ‖abelE ((k:ℝ)*β)‖ := norm_sum_le _ _
  _ = _ := by simp [class_split_aux_norm_abelE,Nat.card_Icc]

noncomputable def majorArcError (r X q : ℕ) (d E : ℝ) : ℝ :=
  4*d*(((X/r:ℕ):ℝ)+1)*(Real.log X + r.divisors.card) *
    (2*Real.log (2*(X:ℝ)) + q*(2*E)*(1+2*Real.pi*((X/r:ℕ):ℝ)*d))

private theorem major_integral_one_center {X r q : ℕ} [NeZero r] [NeZero q] (hr : r ≤ X)
    (b c : (ZMod r)ˣ) (a H : ℕ) (ha : a.Coprime q) (d E : ℝ) (hd : 0 ≤ d) (hE : 0 ≤ E)
    (hAP : progressionPrefixEstimate mangoldtC (2*X) (r*q) E) :
    ‖(∫ t in -d..d, progressionMangoldtSum r X b ((a:ℝ)/q+t) * progressionMangoldtSum r X c ((a:ℝ)/q+t) *
      abelE (-(H:ℝ)*((a:ℝ)/q+t))) -
      (majorAmplitude r q b.val.val a * majorAmplitude r q c.val.val a * abelE (-(H:ℝ)*((a:ℝ)/q))) *
      ∫ t in -d..d, (abelK (X/r) t)^2 * abelE (-(H:ℝ)*t)‖ ≤ majorArcError r X q d E := by
  let M := X/r
  let B := 2*Real.log (2*(X:ℝ)) + q*(2*E)*(1+2*Real.pi*(M:ℝ)*d)
  let V := ((M:ℝ)+1)*(Real.log X + r.divisors.card)
  let Ab := majorAmplitude r q b.val.val a
  let Ac := majorAmplitude r q c.val.val a
  let p := (a : ℝ)/q
  let A := Ab * Ac * abelE (-(H:ℝ)*p)
  let F := fun t => progressionMangoldtSum r X b (p+t) * progressionMangoldtSum r X c (p+t) * abelE (-(H:ℝ)*(p+t))
  let U := fun t => (abelK M t)^2 * abelE (-(H:ℝ)*t)
  have hcx (y : (ZMod r)ˣ) : Continuous (fun t => progressionMangoldtSum r X y (p+t)) :=
    (continuous_progression_mangoldt_sum _ _ _).comp (continuous_const.add continuous_id)
  have hcf : Continuous F := (hcx b |>.mul (hcx c)).mul
    (Conjectures.Goldbach.AnalyticLargeSieve_aux.continuous_Ex.comp
      (continuous_const.mul (continuous_const.add continuous_id)))
  have hcu : Continuous (fun t => A*U t) := by
    apply continuous_const.mul
    apply Continuous.mul _ (Conjectures.Goldbach.AnalyticLargeSieve_aux.continuous_Ex.comp
      (continuous_const.mul continuous_id))
    unfold abelK abelE
    fun_prop
  have hnon : 0 ≤ B := by
    have hh : 0 ≤ Real.log (2*(X:ℝ)) := Real.log_nonneg (by
      have h₁ : (1:ℝ) ≤ X := by exact_mod_cast (NeZero.pos r).trans_le hr
      linarith)
    dsimp [B]
    positivity
  have hrow (y : (ZMod r)ˣ) (t : ℝ) (ht : |t| ≤ d) :
      ‖progressionMangoldtSum r X y (p+t) - majorAmplitude r q y.val.val a * abelK M t‖ ≤ B := by
    apply (actual_progression_major_approx hr y a t E hE hAP).trans
    dsimp only [B,M]
    gcongr
  have hV : ∀ t, ‖progressionMangoldtSum r X c (p+t)‖ ≤ V := fun t =>
    (norm_progression_mangoldt_le hr _ _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity))
  have hAb (t) : ‖Ab * abelK M t‖ ≤ V := calc
    ‖Ab * abelK M t‖ ≤ (r.divisors.card:ℝ) * M := by
      rw [norm_mul]
      exact mul_le_mul (norm_majorAmplitude (r := r) b.val.val a ha) (abelK_peak M t) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = (M:ℝ) * r.divisors.card := mul_comm _ _
    _ ≤ V := mul_le_mul (show (M:ℝ) ≤ M+1 by linarith) (le_add_of_nonneg_left (Real.log_natCast_nonneg X))
      (Nat.cast_nonneg _) (by positivity)
  have hpnt (t : ℝ) (ht : |t| ≤ d) : ‖F t - A*U t‖ ≤ 2*B*V := by
    let Sb := progressionMangoldtSum r X b (p+t)
    let Sc := progressionMangoldtSum r X c (p+t)
    let K := abelK M t
    let ph := abelE (-(H:ℝ)*(p+t))
    have he : F t - A*U t = ((Sb-Ab*K)*Sc+(Ab*K)*(Sc-Ac*K))*ph := by
      dsimp only [F,A,U,Sb,Sc,K,ph]
      rw [mul_add, class_split_aux_abelE_add]
      ring
    rw [he,norm_mul,class_split_aux_norm_abelE,mul_one]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul (hrow b t ht) (hV t) (norm_nonneg _) hnon)
      (mul_le_mul (hAb t) (hrow c t ht) (norm_nonneg _) (by dsimp [V]; positivity))).trans_eq (by ring)
  have hnorm : ‖∫ t in -d..d, F t-A*U t‖ ≤ 2*B*V*|d- -d| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => hpnt t (by
      rw [Set.uIoc_of_le (by linarith : -d ≤ d)] at ht
      exact abs_le.mpr ⟨ht.1.le,ht.2⟩))
  rw [intervalIntegral.integral_sub (hcf.intervalIntegrable ..) (hcu.intervalIntegrable ..),
    intervalIntegral.integral_const_mul] at hnorm
  apply hnorm.trans_eq
  rw [abs_of_nonneg (by linarith : 0 ≤ d - -d)]
  dsimp [majorArcError,V,B,M]
  ring

noncomputable def matchedMajorIntegral (r X Q H : ℕ) (b c : ZMod r) (d : ℝ) : ℂ :=
  ∫ t in (0:ℝ)..1, (prescribedMajorArcs Q d).indicator (fun u =>
    progressionMangoldtSum r X b u * progressionMangoldtSum r X c u * abelE (-(H:ℝ)*u)) t

private noncomputable def amplitudeProduct (r q b c H a : ℕ) : ℂ :=
  if h : q = 0 then 0 else
    let : NeZero q := ⟨h⟩
    majorAmplitude r q b a * majorAmplitude r q c a * abelE (-(H:ℝ)*((a:ℝ)/q))

/-- Major-arc approximation for a pair of progressions, with the error at
    each joint modulus retained for subsequent Bombieri--Vinogradov summation. -/
theorem major_integral_to_truncated_series {X r Q : ℕ} [NeZero r] (hr : r ≤ X) (hQ : 1 ≤ Q)
    (b c : (ZMod r)ˣ) (H : ℕ) (d : ℝ) (hd : 0 ≤ d) (hsep : 2*d < 1/(Q:ℝ)^2) (E : ℕ → ℝ)
    (hE : ∀ m, 0 ≤ E m)
    (hAP : ∀ q ∈ Finset.Icc 1 Q, progressionPrefixEstimate mangoldtC (2*X) (r*q) (E (r*q))) :
    let n := r*H+b.val.val+c.val.val
    let kernel := ∫ t in -d..d, (abelK (X/r) t)^2 * abelE (-(H:ℝ)*t)
    ‖matchedMajorIntegral r X Q H b c d - ((r:ℂ)/r.totient)^2 * truncatedSingular r Q n * kernel‖ ≤
      ∑ q ∈ Finset.Icc 1 Q, q * majorArcError r X q d (E (r*q)) := by
  intro n kernel
  let S := fun t => progressionMangoldtSum r X b t * progressionMangoldtSum r X c t * abelE (-(H:ℝ)*t)
  let I := fun q a : ℕ => ∫ t in -d..d, S ((a:ℝ)/q+t)
  let C := fun q a : ℕ => amplitudeProduct r q b.val.val c.val.val H a
  let V := fun q => (Finset.range q).filter (fun a => a.Coprime q)
  have hS : Continuous S := ((continuous_progression_mangoldt_sum r X b).mul
    (continuous_progression_mangoldt_sum r X c)).mul
    (Conjectures.Goldbach.AnalyticLargeSieve_aux.continuous_Ex.comp (continuous_const.mul continuous_id))
  have hper : Function.Periodic S 1 := by
    intro t
    dsimp only [S]
    rw [progression_signal_periodic r X b t, progression_signal_periodic r X c t]
    have h := abel_integral_frequency_periodic (-(H:ℤ)) t
    simp only [Int.cast_neg,Int.cast_natCast] at h
    rw [show abelE (-(H:ℝ)*(t+1)) = abelE (-(H:ℝ)*t) from h]
  have hactual : matchedMajorIntegral r X Q H b c d = ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ V q, I q a :=
    major_arc_quadrature hQ hd hsep S hS hper
  have hmodel : (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ V q, C q a * kernel) =
      ((r:ℂ)/r.totient)^2 * truncatedSingular r Q n * kernel := by
    rw [truncatedSingular, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    let : NeZero q := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp hq).1⟩
    rw [← Finset.sum_mul]
    apply congrArg (fun t : ℂ => t * kernel)
    simpa only [V,C,amplitudeProduct,dite_eq_right (NeZero.ne q),n] using
      major_pair_amplitude_sum r q b.val.val c.val.val H
  rw [hactual, ← hmodel, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro q hq
  let : NeZero q := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp hq).1⟩
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ V q, ‖I q a - C q a*kernel‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ V q, majorArcError r X q d (E (r*q)) := by
      apply Finset.sum_le_sum
      intro a ha
      simpa only [I,S,C,amplitudeProduct,dite_eq_right (NeZero.ne q),kernel] using
        major_integral_one_center hr b c a H (Finset.mem_filter.mp ha).2 d (E (r*q)) hd (hE _) (hAP q hq)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have hcard : (V q).card ≤ q := (Finset.card_filter_le ..).trans_eq (Finset.card_range q)
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      have hlog : 0 ≤ Real.log (2*(X:ℝ)) := Real.log_nonneg (by
        have hx : (1:ℝ) ≤ X := by exact_mod_cast (NeZero.pos r).trans_le hr
        linarith)
      dsimp only [majorArcError]
      have hEq := hE (r*q)
      have hLX := Real.log_natCast_nonneg X
      positivity

private theorem truncated_one (n r : ℕ) : truncatedSingular r 1 n = 1 := by
  have hu : (Finset.Icc 1 1).filter (fun q => r.Coprime q) = ({1}:Finset ℕ) := by
    rw [Finset.Icc_self,Finset.filter_eq_self.mpr]
    intro q hq
    rw [Finset.mem_singleton.mp hq]
    simp
  rw [truncatedSingular,hu,Finset.sum_singleton]
  simp [goldbachRamanujanTerm,generalRamanujanSum_eq]

/-- A uniform bound for both the truncated and full finite singular models. -/
theorem singular_model_bounds {n X Q : ℕ} (hn : n ≠ 0) (hQ : 1 ≤ Q) (hQX : Q ≤ X) (r : ℕ) :
    |finiteSingular X r n| ≤ (1+singularTailConstant)*(n.divisors.card:ℝ)^2 ∧
    ‖truncatedSingular r Q n‖ ≤ (1+2*singularTailConstant)*(n.divisors.card:ℝ)^2 := by
  have h₁ := truncatedSingular_error hn (hQ.trans hQX) r
  rw [truncated_one, Nat.cast_one, Real.sqrt_one, mul_one] at h₁
  have hdn : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn⟩
  have hh : 1 ≤ (n.divisors.card : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hdn : (1:ℝ) ≤ n.divisors.card)
  have hS : |finiteSingular X r n| ≤ (1+singularTailConstant)*(n.divisors.card:ℝ)^2 := by
    have h := norm_sub_le_norm_sub_add_norm_sub (finiteSingular X r n : ℂ) 1 0
    rw [sub_zero,sub_zero,norm_one,Complex.norm_real,Real.norm_eq_abs] at h
    nlinarith only [h,h₁,hh]
  refine ⟨hS,?_⟩
  have htail := truncatedSingular_error hn hQX r
  have hrt : 1 ≤ Real.sqrt (Q : ℝ) := by simpa using Real.sqrt_le_sqrt (by exact_mod_cast hQ : (1:ℝ) ≤ Q)
  have h' := (le_mul_of_one_le_right (norm_nonneg _) hrt).trans htail
  have htri := norm_sub_le_norm_sub_add_norm_sub (truncatedSingular r Q n) (finiteSingular X r n : ℂ) 0
  rw [sub_zero,sub_zero,norm_sub_rev,Complex.norm_real,Real.norm_eq_abs] at htri
  nlinarith only [htri,h',hS]

/-- The singular model in the major integral is evaluated at the original
    sum of primes. Its error here is independent of the numerator class. -/
theorem major_model_replacement {r X Q H : ℕ} [NeZero r] (hs : Squarefree r) (ho : ¬2 ∣ r)
    (hr : r ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X) (hH : H ≤ X/r)
    (b c : ZMod r) (d : ℝ) (hd : 0 < d) (hd' : d ≤ 1/2)
    (hn : r*H+b.val+c.val ≠ 0) :
    let n := r*H+b.val+c.val
    let V := (r.divisors.card : ℝ)^2 * (1+2*singularTailConstant) * (n.divisors.card : ℝ)^2
    ‖((r:ℂ)/r.totient)^2 * truncatedSingular r Q n *
      (∫ t in -d..d, (abelK (X/r) t)^2 * abelE (-(H:ℝ)*t)) -
      (((n:ℝ)*finiteSingular X 1 n / quadraticPsi n r : ℝ) : ℂ)‖ ≤
      V * (2/d + (X/r:ℕ) / Real.sqrt Q + 3) := by
  intro n V
  let M := X/r
  let A := (r:ℝ)/r.totient
  let T := truncatedSingular r Q n
  let S := finiteSingular X r n
  let J := ∫ t in -d..d, (abelK M t)^2 * abelE (-(H:ℝ)*t)
  let m : ℝ := (H-1:ℕ)
  let u : ℝ := (n:ℝ)/r
  let C := (1+2*singularTailConstant)*(n.divisors.card:ℝ)^2
  have hc : 0 < singularTailConstant := Real.exp_pos _
  have hrp : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have hrφ : (0:ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos r)
  have hrt : 0 < Real.sqrt (Q:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hQ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAhi : A ≤ r.divisors.card := (div_le_iff₀ hrφ).mpr
    (by exact_mod_cast modulus_le_divisor_count_mul_totient (NeZero.pos r))
  obtain ⟨hS,hT⟩ := singular_model_bounds hn hQ hQX r
  have hSC : ‖(S:ℂ)‖ ≤ C := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    dsimp only [S,C]
    nlinarith only [hS,mul_nonneg hc.le (sq_nonneg (n.divisors.card : ℝ))]
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans hT
  have hTS : ‖T-(S:ℂ)‖ ≤ C / Real.sqrt Q := by
    apply (le_div_iff₀ hrt).mpr
    rw [norm_sub_rev]
    apply (truncatedSingular_error hn hQX r).trans
    dsimp only [C]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hJ := kernel_integral_truncated M H hH d hd hd'
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hmM : m ≤ M := by dsimp only [m,M]; exact_mod_cast (Nat.sub_le H 1).trans hH
  have hoff : |m-u| ≤ 3 := by
    have hnr : u = H + ((b.val:ℝ) + c.val) / r := by dsimp only [u,n]; push_cast; field_simp; ring
    have hb' : (b.val:ℝ) < r := by exact_mod_cast b.val_lt
    have hc' : (c.val:ℝ) < r := by exact_mod_cast c.val_lt
    have hrat : ((b.val:ℝ)+c.val)/r ≤ 2 := (div_le_iff₀ hrp).mpr (by linarith)
    have hrat₀ : 0 ≤ ((b.val:ℝ)+c.val)/r := by positivity
    have hdiff : (H:ℝ)-1 ≤ m := by
      rcases Nat.eq_zero_or_pos H with h | h
      · simp [m,h]
      · dsimp only [m]; rw [Nat.cast_sub h,Nat.cast_one]
    have hdiff' : m ≤ H := by dsimp only [m]; exact_mod_cast Nat.sub_le H 1
    rw [hnr,abs_le]
    constructor <;> linarith
  have hscl := major_main_normalization hs ho hr n
  change A^2*S/r = finiteSingular X 1 n / quadraticPsi n r at hscl
  have hmain : (n:ℝ)*finiteSingular X 1 n / quadraticPsi n r = A^2 * S * u := by
    rw [mul_div_assoc, ← hscl]
    dsimp only [u]
    ring
  have hJ' : ‖J-(m:ℂ)‖ ≤ 2/d := by simpa only [m,Complex.ofReal_natCast] using hJ
  have hdiff : ‖T*J-(S:ℂ)*(u:ℂ)‖ ≤ C * (2/d + (M:ℝ)/Real.sqrt Q + 3) := by
    have heq : T*J - (S:ℂ)*(u:ℂ) =
        (T*(J-(m:ℂ))+(T-(S:ℂ))*(m:ℂ)) + (S:ℂ)*((m:ℂ)-(u:ℂ)) := by ring
    rw [heq]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_add_le _ _) le_rfl).trans
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm, ← Complex.ofReal_sub,
      Real.norm_eq_abs]
    have hSc : |S| ≤ C := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hSC
    calc
      _ ≤ (C*(2/d) + (C/Real.sqrt Q)*M) + C*3 := add_le_add
        (add_le_add (mul_le_mul hT hJ' (norm_nonneg _) hC₀)
          (mul_le_mul hTS hmM hm (div_nonneg hC₀ hrt.le)))
        (mul_le_mul hSc hoff (abs_nonneg _) hC₀)
      _ = _ := by ring
  have hScal : ((r:ℂ)/r.totient)^2 = ((A^2:ℝ):ℂ) := by simp only [A,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_natCast]
  rw [hmain,hScal]
  change ‖(↑(A^2):ℂ)*T*J - (↑(A^2*S*u):ℂ)‖ ≤ _
  rw [Complex.ofReal_mul,Complex.ofReal_mul,mul_assoc,mul_assoc,← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (r.divisors.card:ℝ)^2 * (C*(2/d+(M:ℝ)/Real.sqrt Q+3)) :=
      mul_le_mul (pow_le_pow_left₀ hA hAhi 2) hdiff (norm_nonneg _) (sq_nonneg _)
    _ = _ := by dsimp only [C,V,M]; ring

end

/-! ## The seven-factor theorem from a mean progression estimate -/

section

namespace QuadraticRichert
open MeasureTheory
open scoped Classical

noncomputable def integralCost : ℝ := ∫ u in start..cutoff, profile u / u

theorem parameter_signs : 0 < start ∧ start < cutoff ∧ cutoff < gamma ∧ 1 < 8*cutoff := by
  norm_num [start,cutoff,gamma]

private theorem coordinate_log {X : ℕ} (hX : 1 < X) (j : ℕ) :
    (2 * Real.log X) * coordinate X j = Real.log j := by
  have hl := Real.log_pos (by exact_mod_cast hX : (1:ℝ) < X)
  unfold coordinate
  field_simp

private theorem lowerCut_base (X : ℕ) : lowerCut X = ⌈(X : ℝ) ^ (2*start)⌉₊ := by
  unfold lowerCut start gamma
  norm_num

theorem coordinate_interval {X j : ℕ} (hX : 1 < X) (hj : j ∈ outerPrimes X) :
    coordinate X j ∈ Set.Icc start cutoff := by
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hj
  obtain ⟨hz,hy⟩ := Finset.mem_Icc.mp hi
  have hx : 0 < (X:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hX
  have hl := Real.log_pos (by exact_mod_cast hX : (1:ℝ) < X)
  have hp₀ : 0 < (j:ℝ) := by exact_mod_cast hp.pos
  rw [lowerCut_base] at hz
  have hlo := Real.log_le_log (Real.rpow_pos_of_pos hx _) (Nat.ceil_le.mp hz)
  have hhi := Real.log_le_log hp₀ ((Nat.le_floor_iff (Real.rpow_nonneg hx.le _)).mp hy)
  rw [Real.log_rpow hx] at hlo hhi
  unfold coordinate
  constructor
  · exact (le_div_iff₀ (by positivity)).mpr (by linarith only [hlo])
  · exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hhi])

theorem coordinate_lt {X j : ℕ} (hX : 1 < X) (hj : 0 < j) (t : ℝ) :
    coordinate X j < t ↔ (j : ℝ) < (X : ℝ) ^ (2*t) := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hX
  have hl := Real.log_pos (by exact_mod_cast hX : (1:ℝ) < X)
  rw [coordinate, div_lt_iff₀ (by positivity), ← Real.log_lt_log_iff
    (by exact_mod_cast hj) (Real.rpow_pos_of_pos hx _), Real.log_rpow hx]
  ring_nf

/-- The strict Richert margin remains after giving a sufficiently small error
    allowance to the upper sieve, the lower sieve, and the prime sum. -/
theorem profile_margin : 0 < Real.log 3 / 2 - 2 * start * integralCost := by
  have h := richert_seven_integral_pos
  dsimp only at h
  rw [show (297 / 1000 : ℝ) / 2 = gamma by norm_num [gamma]] at h
  change 0 < Real.log 3 / 2 - ∫ u in gamma/4..cutoff,
    (cutoff-u)/(8*cutoff-1)*(gamma/2)/(gamma-u)/u at h
  have he : 2 * start * integralCost =
      ∫ u in gamma/4..cutoff, (cutoff-u)/(8*cutoff-1)*(gamma/2)/(gamma-u)/u := by
    rw [integralCost, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    unfold profile start
    ring
  rwa [he]

private noncomputable def profileSlope (t : ℝ) : ℝ :=
  (gamma-cutoff) / ((8*cutoff-1)*(gamma-t)^2)

private theorem profile_deriv {u : ℝ} (hu : u ∈ Set.Icc start cutoff) :
    HasDerivAt profile (-profileSlope u) u := by
  have hgm := sub_pos.mpr (hu.2.trans_lt parameter_signs.2.2.1)
  have hd := sub_pos.mpr parameter_signs.2.2.2
  unfold profile
  convert ((((hasDerivAt_const u cutoff).sub (hasDerivAt_id u)).div_const (8*cutoff-1)).div
    ((hasDerivAt_const u gamma).sub (hasDerivAt_id u)) hgm.ne') using 1
  · rfl
  · dsimp only [profileSlope, Pi.sub_apply, id_eq]
    field_simp [hd.ne', hgm.ne']
    ring

theorem profile_prime_sum {n X : ℕ} (hn : 6 ∣ n) (hX : 1 < X) (K : ℝ) (hK : 0 ≤ K)
    (hw : 2 ≤ (X:ℝ)^(2*start))
    (hlocal : quadraticDimension n (⌊(X:ℝ)^(2*cutoff)⌋₊+1) K) :
    (∑ j ∈ outerPrimes X, quadraticDensity n j * profile (coordinate X j)) ≤
      integralCost + (K / (2 * start * Real.log X)) * profile start := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hX
  have hx₁ := Real.log_pos (by exact_mod_cast hX : (1:ℝ) < X)
  have hden := sub_pos.mpr parameter_signs.2.2.2
  let v := (X:ℝ)^(2*start)
  have hv : Real.log v = 2*start*Real.log X := Real.log_rpow hx _
  let z := ⌊(X:ℝ)^(2*cutoff)⌋₊+1
  apply decreasing_profile_bound (outerPrimes X) (coordinate X) (quadraticDensity n)
    parameter_signs.1 parameter_signs.2.1.le (fun j hj => coordinate_interval hX hj) profile profileSlope
  · intro t ht
    have hgt := sub_pos.mpr (ht.2.trans_lt parameter_signs.2.2.1)
    change ContinuousWithinAt (fun v : ℝ => (gamma-cutoff)/((8*cutoff-1)*(gamma-v)^2)) _ t
    fun_prop (disch := positivity)
  · intro t ht
    apply div_nonneg (sub_nonneg.mpr parameter_signs.2.2.1.le)
    exact mul_nonneg hden.le (sq_nonneg _)
  · simp [profile]
  · exact fun t ht => profile_deriv ht
  · intro t ht
    let S := (outerPrimes X).filter (fun p => coordinate X p < t)
    let T := S.filter (fun p => 0 < quadraticDensity n p)
    have heq : (∑ p ∈ S, quadraticDensity n p) = ∑ p ∈ T, quadraticDensity n p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hneg
      exact le_antisymm (le_of_not_gt (fun hg => hneg (Finset.mem_filter.mpr ⟨hj,hg⟩))) (quadraticDensity_nonneg n j)
    have hsub : T ⊆ (activeSievePrimes n z).filter (fun p : ℕ => v ≤ p ∧ (p:ℝ) < (X:ℝ)^(2*t)) := by
      intro j hj
      obtain ⟨hS,hg⟩ := Finset.mem_filter.mp hj
      obtain ⟨hP,hjt⟩ := Finset.mem_filter.mp hS
      obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hP
      obtain ⟨hz',hy⟩ := Finset.mem_Icc.mp hi
      rw [quadraticDensity_at_prime n hp] at hg
      rw [lowerCut_base] at hz'
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hy),hp,hg⟩,
        Nat.ceil_le.mp hz', (coordinate_lt hX hp.pos t).mp hjt⟩
    have hmono : v ≤ (X:ℝ)^(2*t) := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hX.le) (by nlinarith only [ht.1] : 2*start ≤ 2*t)
    change (∑ p ∈ S, quadraticDensity n p) ≤ _
    rw [heq]
    apply (quadratic_density_interval hn hK hlocal hw hmono T hsub).trans_eq
    have hratio : Real.log ((X:ℝ)^(2*t)) / Real.log v = t / start := by
      rw [Real.log_rpow hx, hv]
      field_simp [parameter_signs.1.ne', hx₁.ne']
    rw [hratio, hv, Real.log_div (parameter_signs.1.trans_le ht.1).ne' parameter_signs.1.ne']

noncomputable def minAuxExponent : ℝ := 2*(gamma-cutoff)/3
private noncomputable def auxBase (X j : ℕ) : ℝ := (((X:ℝ)^(2*gamma))/j)^(1/3:ℝ)

private theorem minAuxExponent_pos : 0 < minAuxExponent := by
  unfold minAuxExponent
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr parameter_signs.2.2.1)) (by norm_num)

private theorem auxCut_base (X j : ℕ) : auxCut X j = ⌈auxBase X j⌉₊ := by
  unfold auxCut auxBase gamma
  norm_num

private theorem auxBase_as_power {X j : ℕ} (hX : 1 < X) (hj : 0 < j) :
    auxBase X j = (X:ℝ)^((2/3:ℝ)*(gamma-coordinate X j)) := by
  have hx : (0:ℝ) < X := by exact_mod_cast Nat.zero_lt_of_lt hX
  have hpos : (0:ℝ) < j := by exact_mod_cast hj
  unfold auxBase
  apply Real.log_injOn_pos (show 0 < (((X:ℝ)^(2*gamma))/j)^(1/3:ℝ) by positivity)
    (show 0 < (X:ℝ)^((2/3:ℝ)*(gamma-coordinate X j)) by positivity)
  change Real.log ((((X:ℝ)^(2*gamma))/j)^(1/3:ℝ)) =
    Real.log ((X:ℝ)^((2/3:ℝ)*(gamma-coordinate X j)))
  rw [Real.log_rpow (by positivity), Real.log_rpow hx, Real.log_div (Real.rpow_pos_of_pos hx _).ne' hpos.ne',
    Real.log_rpow hx, ← coordinate_log hX j]
  ring

private theorem auxBase_comparisons {X j : ℕ} (hX : 1 < X) (hj : j ∈ outerPrimes X) :
    (X:ℝ)^minAuxExponent ≤ auxBase X j ∧ auxBase X j ≤ (X:ℝ)^(2*start) := by
  have hu := coordinate_interval hX hj
  rw [auxBase_as_power hX (Finset.mem_filter.mp hj).2.pos]
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX.le
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le hx
    dsimp only [minAuxExponent]
    linarith only [hu.2]
  · apply Real.rpow_le_rpow_of_exponent_le hx
    dsimp only [start] at *
    linarith only [hu.1]

private theorem aux_log_le {X j : ℕ} (hX : 1 < X) (hj : j ∈ outerPrimes X) :
    (2/3:ℝ)*(gamma-coordinate X j)*Real.log X ≤ Real.log (auxCut X j) := by
  have hx : (0:ℝ) < X := by exact_mod_cast Nat.zero_lt_of_lt hX
  have h := Nat.le_ceil (auxBase X j)
  rw [← auxCut_base, auxBase_as_power hX (Finset.mem_filter.mp hj).2.pos] at h
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hx _) h
  rwa [Real.log_rpow hx] at hl

theorem auxCut_le_lowerCut {X j : ℕ} (hX : 1 < X) (hj : j ∈ outerPrimes X) :
    auxCut X j ≤ lowerCut X :=
  (auxCut_base X j) ▸ (lowerCut_base X) ▸ Nat.ceil_mono (auxBase_comparisons hX hj).2

private theorem profile_nonneg {t : ℝ} (ht : t ∈ Set.Icc start cutoff) : 0 ≤ profile t :=
  div_nonneg (div_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr parameter_signs.2.2.2).le)
    (sub_nonneg.mpr (ht.2.trans parameter_signs.2.2.1.le))

noncomputable def positiveMargin (δ : ℝ) : ℝ :=
  sieveNormalization / 2 * Real.log 3 - δ -
    (2*sieveNormalization/3 + δ) * (1+δ)^2 * (3*start) *
      (integralCost + δ*profile start)

theorem choose_sieve_tolerance : ∃ δ : ℝ, 0 < δ ∧ 0 < positiveMargin δ := by
  have hzero : 0 < positiveMargin 0 := by
    have h := mul_pos sieveNormalization_pos profile_margin
    apply lt_of_lt_of_eq h
    unfold positiveMargin
    ring
  have hcont : Continuous positiveMargin := by unfold positiveMargin; fun_prop
  have hpos : ∀ᶠ t in nhdsWithin 0 (Set.Ioi (0:ℝ)), 0 < positiveMargin t :=
    hcont.continuousAt.continuousWithinAt.tendsto.eventually (Ioi_mem_nhds hzero)
  have hright : ∀ᶠ t : ℝ in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  exact (hright.and hpos).exists

/-- The constants here depend only on the sieve tolerance and the requested
    logarithmic saving. They do not depend on the Goldbach target or the outer prime. -/
private structure SieveScale (X Z : ℕ) (B δ : ℝ) : Prop where
  xLarge : 2 ≤ X
  logLarge : 1 ≤ Real.log X
  auxLarge : ((max Z 2 : ℕ) : ℝ) ≤ (X:ℝ)^minAuxExponent
  kLarge : 2 ≤ B * Real.log (Real.log X)
  logCompare : -2*Real.log minAuxExponent ≤ Real.log (Real.log X)
  kSmall : B*Real.log (Real.log X) ≤ min 1 (δ*minAuxExponent)*Real.log X
  rounding : Real.log 2 ≤ δ*(2*start)*Real.log X
  distributionRoom : 16 ≤ (X:ℝ)^((299/1000:ℝ)-2*gamma)
  localRoom : 8 ≤ (X:ℝ)^((1:ℝ)-6*cutoff)

private theorem eventually_sieve_scale (B δ : ℝ) (hB : 0 < B) (hδ : 0 < δ) (Z : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, SieveScale X Z B δ := by
  have hx := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := Real.tendsto_log_atTop.comp hx
  have hll := Real.tendsto_log_atTop.comp hl
  have hη := minAuxExponent_pos
  have hdist : 0 < (299/1000:ℝ)-2*gamma := by norm_num [gamma]
  have hloc : 0 < (1:ℝ)-6*cutoff := by norm_num [cutoff,gamma]
  have htol : 0 < δ*(2*start) := mul_pos hδ (mul_pos (by norm_num) parameter_signs.1)
  have ha : 0 < min 1 (δ*minAuxExponent)/B := div_pos (lt_min (by norm_num) (mul_pos hδ hη)) hB
  have hsm := hl.eventually ((isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ)<1)).bound ha)
  filter_upwards [Filter.eventually_ge_atTop 2, hl.eventually_ge_atTop 1, hsm,
    hl.eventually_ge_atTop (Real.log 2 / (δ*(2*start))),
    hll.eventually_ge_atTop (max (2/B) (-2*Real.log minAuxExponent)),
    ((tendsto_rpow_atTop hη).comp hx).eventually_ge_atTop ((max Z 2:ℕ):ℝ),
    ((tendsto_rpow_atTop hdist).comp hx).eventually_ge_atTop 16,
    ((tendsto_rpow_atTop hloc).comp hx).eventually_ge_atTop 8]
    with X hX hL hsmall hround hbig haux hD hW
  let L := Real.log (X:ℝ)
  change 1 ≤ L at hL
  change Real.log 2/(δ*(2*start)) ≤ L at hround
  change max (2/B) (-2*Real.log minAuxExponent) ≤ Real.log L at hbig
  change ‖Real.log L ^ (1:ℝ)‖ ≤ (min 1 (δ*minAuxExponent)/B)*‖L^(1:ℝ)‖ at hsmall
  simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
    abs_of_nonneg (zero_le_one.trans hL)] at hsmall
  refine ⟨hX,hL,haux,?_,(le_max_right _ _).trans hbig,?_,?_,hD,hW⟩
  · have h := (div_le_iff₀ hB).mp ((le_max_left _ _).trans hbig)
    linarith
  · calc
      _ ≤ B*(min 1 (δ*minAuxExponent)/B * L) := mul_le_mul_of_nonneg_left hsmall hB.le
      _ = _ := by dsimp only [L]; field_simp
  · have h := (div_le_iff₀ htol).mp hround
    linarith

private theorem lower_and_aux_range {X Z : ℕ} {B δ : ℝ} (_hB : 0 < B) (_hδ : 0 < δ)
    (sc : SieveScale X Z B δ) :
    Z ≤ lowerCut X ∧ 2 ≤ lowerCut X ∧ (lowerCut X)^4 ≤ ⌊(X:ℝ)^(299/1000:ℝ)⌋₊ ∧
      (⌊(X:ℝ)^(2*cutoff)⌋₊ + 1)^3 ≤ X ∧
      ∀ j ∈ outerPrimes X, Z ≤ auxCut X j ∧ 2 ≤ auxCut X j ∧ auxCut X j ≤ lowerCut X ∧
        j*(auxCut X j)^3 ≤ ⌊(X:ℝ)^(299/1000:ℝ)⌋₊ := by
  have hx₁ : 1 ≤ (X:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) sc.xLarge
  have hx := zero_lt_one.trans_le hx₁
  have hX : 1 < X := sc.xLarge
  have hstart : minAuxExponent ≤ 2*start := by norm_num [minAuxExponent,cutoff,gamma,start]
  let z₀ := (X:ℝ)^(2*start)
  have hzw := (Real.rpow_le_rpow_of_exponent_le hx₁ hstart)
  have hz₂ : ((max Z 2:ℕ):ℝ) ≤ z₀ := sc.auxLarge.trans hzw
  have hZ₀ : 1 ≤ z₀ := by have h₂ : (2:ℝ) ≤ z₀ := (by exact_mod_cast le_max_right Z 2 : (2:ℝ) ≤ (max Z 2:ℕ)).trans hz₂; linarith
  have hzl : ((max Z 2:ℕ):ℝ) ≤ lowerCut X := (hz₂.trans (Nat.le_ceil z₀)).trans_eq (by rw [lowerCut_base])
  have hzl' : max Z 2 ≤ lowerCut X := by exact_mod_cast hzl
  have hzup : (lowerCut X : ℝ) ≤ 2*z₀ := by
    rw [lowerCut_base]
    exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hx.le _)).le.trans (by linarith only [hZ₀])
  have hroom : 16*(X:ℝ)^(2*gamma) ≤ (X:ℝ)^(299/1000:ℝ) := calc
    _ ≤ (X:ℝ)^((299/1000:ℝ)-2*gamma) * (X:ℝ)^(2*gamma) :=
      mul_le_mul_of_nonneg_right sc.distributionRoom (by positivity)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  have hz4 : (lowerCut X)^4 ≤ ⌊(X:ℝ)^(299/1000:ℝ)⌋₊ := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    calc
      _ ≤ (2*z₀)^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hzup 4
      _ = 16*(X:ℝ)^(2*gamma) := by
        rw [mul_pow]; dsimp only [z₀]; rw [← Real.rpow_mul_natCast hx.le]; norm_num [start,gamma]
      _ ≤ _ := hroom
  have hco : 1 ≤ (X:ℝ)^(2*cutoff) := Real.one_le_rpow hx₁ (by linarith only [parameter_signs.1,parameter_signs.2.1])
  have hhigh : (⌊(X:ℝ)^(2*cutoff)⌋₊+1)^3 ≤ X := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    calc
      _ ≤ (2*(X:ℝ)^(2*cutoff))^3 := pow_le_pow_left₀ (by positivity)
        (by linarith only [Nat.floor_le (Real.rpow_nonneg hx.le (2*cutoff)),hco]) 3
      _ = 8*(X:ℝ)^(6*cutoff) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hx.le,
          show (2*cutoff)*(↑(3:ℕ):ℝ) = 6*cutoff by push_cast; ring]
        norm_num
      _ ≤ (X:ℝ)^(1-6*cutoff)*(X:ℝ)^(6*cutoff) := mul_le_mul_of_nonneg_right sc.localRoom (by positivity)
      _ = X := by rw [← Real.rpow_add hx, sub_add_cancel,Real.rpow_one]
  refine ⟨(le_max_left _ _).trans hzl', (le_max_right _ _).trans hzl', hz4,hhigh,?_⟩
  intro j hj
  have hp := (Finset.mem_filter.mp hj).2
  have hbounds := auxBase_comparisons hX hj
  have hbase : ((max Z 2:ℕ):ℝ) ≤ auxBase X j := sc.auxLarge.trans hbounds.1
  have hbase₁ : 1 ≤ auxBase X j := by
    have h₂ := (show (2:ℝ) ≤ ((max Z 2:ℕ):ℝ) by exact_mod_cast le_max_right Z 2).trans hbase
    linarith
  have hc : max Z 2 ≤ auxCut X j := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [auxCut_base]; exact hbase.trans (Nat.le_ceil _)
  refine ⟨(le_max_left _ _).trans hc,(le_max_right _ _).trans hc,auxCut_le_lowerCut hX hj,?_⟩
  apply (Nat.le_floor_iff (by positivity)).mpr
  push_cast
  have hjpos : 0 < (j:ℝ) := by exact_mod_cast hp.pos
  have hcube : auxBase X j ^ 3 = (X:ℝ)^(2*gamma)/j := by
    unfold auxBase
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hcut : (auxCut X j : ℝ) ≤ 2*auxBase X j := by
    rw [auxCut_base]
    exact (Nat.ceil_lt_add_one (zero_le_one.trans hbase₁)).le.trans (by linarith only [hbase₁])
  calc
    _ ≤ (j:ℝ)*(2*auxBase X j)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcut 3) hjpos.le
    _ = 8*(X:ℝ)^(2*gamma) := by rw [mul_pow,hcube]; field_simp; norm_num
    _ ≤ _ := (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 16) (by positivity)).trans hroom

private theorem upper_index_dominates {X : ℕ} (hX : 1 < X) :
    lowerCut X ≤ ⌊(X:ℝ)^(2*cutoff)⌋₊+1 := by
  rw [lowerCut_base,Nat.ceil_le]
  push_cast
  have hh := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX.le : 1 ≤ (X:ℝ))
    (mul_le_mul_of_nonneg_left parameter_signs.2.1.le (by norm_num : (0:ℝ) ≤ 2))
  exact hh.trans (Nat.lt_floor_add_one _).le

private theorem log_scale_bound {X Z : ℕ} {B δ : ℝ} (sc : SieveScale X Z B δ) (hB : 0 < B)
    {Y j : ℕ} (hj : 0 < j) (hY : (X:ℝ)^minAuxExponent ≤ Y) :
    B*Real.log (Real.log X) ≤ (2*B)*Real.log (Real.log ((Y^j:ℕ):ℝ)) := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by have := sc.xLarge; omega)
  have hL := zero_lt_one.trans_le sc.logLarge
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx _) hY
  rw [Real.log_rpow hx] at hlog
  have hl₀ := (mul_pos minAuxExponent_pos hL).trans_le hlog
  have hmul : minAuxExponent * Real.log X ≤ (j:ℝ)*Real.log Y := hlog.trans
    (le_mul_of_one_le_left hl₀.le (by exact_mod_cast hj))
  have hlast := Real.log_le_log (mul_pos minAuxExponent_pos hL) hmul
  rw [Real.log_mul minAuxExponent_pos.ne' hL.ne'] at hlast
  rw [Nat.cast_pow,Real.log_pow]
  apply (mul_le_mul_of_nonneg_left (show Real.log (Real.log X) ≤
    2*Real.log ((j:ℝ)*Real.log Y) by linarith only [hlast, sc.logCompare]) hB.le).trans_eq
  ring

private theorem euler_ratio_uniform {X Z n j : ℕ} {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (sc : SieveScale X Z B δ) (hn : 6 ∣ n) (hj : j ∈ outerPrimes X)
    (hdim : quadraticDimension n (lowerCut X) (B*Real.log (Real.log X))) :
    quadraticEulerProduct n (auxCut X j) ≤ quadraticEulerProduct n (lowerCut X) *
      ((1+δ)^2 * (3*start)/(gamma-coordinate X j)) := by
  let L := Real.log (X:ℝ)
  let u := coordinate X j
  let z := lowerCut X
  let v := auxCut X j
  let K := B*Real.log L
  have hL : 0 < L := zero_lt_one.trans_le sc.logLarge
  have hX : 1 < X := sc.xLarge
  have hx₁ : 1 ≤ (X:ℝ) := by exact_mod_cast hX.le
  have hx := zero_lt_one.trans_le hx₁
  obtain ⟨_, hz₂, _, _, hall⟩ := lower_and_aux_range hB hδ sc
  obtain ⟨_, hv₂, hvz, _⟩ := hall j hj
  have hv : 0 < Real.log v := Real.log_pos (by exact_mod_cast hv₂)
  have hu := coordinate_interval hX hj
  have hgap : 0 < gamma-u := sub_pos.mpr (hu.2.trans_lt parameter_signs.2.2.1)
  have hloglo : (2/3:ℝ)*(gamma-u)*L ≤ Real.log v := aux_log_le hX hj
  have hs := parameter_signs.1
  have hlogz : Real.log z ≤ (1+δ)*(2*start)*L := by
    have hp := Real.one_le_rpow hx₁ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs.le)
    have hzle : (z:ℝ) ≤ 2*(X:ℝ)^(2*start) := by
      dsimp only [z]
      rw [lowerCut_base]
      exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hx.le _)).le.trans (by linarith only [hp])
    have hh := Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) hzle
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx _).ne',Real.log_rpow hx] at hh
    linarith only [hh,sc.rounding]
  have hηlo : minAuxExponent * L ≤ Real.log v := by
    have hh := (auxBase_comparisons hX hj).1.trans (Nat.le_ceil (auxBase X j))
    rw [← auxCut_base] at hh
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hx _) hh
    rwa [Real.log_rpow hx] at hl
  have hkδ : K / Real.log v ≤ δ := (div_le_iff₀ hv).mpr (calc
    _ ≤ min 1 (δ*minAuxExponent) * L := sc.kSmall
    _ ≤ (δ*minAuxExponent) * L := mul_le_mul_of_nonneg_right (min_le_right ..) hL.le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hηlo hδ.le)
  have hpos : 0 ≤ (1+δ)*(3*start)/(gamma-u) := by positivity
  have hratio : Real.log z / Real.log v ≤ (1+δ)*(3*start)/(gamma-u) := by
    apply (div_le_iff₀ hv).mpr
    apply hlogz.trans
    calc
      _ = ((1+δ)*(3*start)/(gamma-u)) * ((2/3)*(gamma-u)*L) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hloglo hpos
  apply (quadraticEuler_ratio hn hv₂ hvz hdim).trans
  have hVz : 0 < quadraticEulerProduct n z :=
    Finset.prod_pos (fun p hp => sub_pos.mpr (quadraticPrimeDensity_lt_one hn (Finset.mem_filter.mp hp).2.1))
  apply mul_le_mul_of_nonneg_left _ hVz.le
  have hKnn : 0 ≤ K := zero_le_two.trans sc.kLarge
  exact (mul_le_mul hratio (add_le_add le_rfl hkδ) (by positivity) hpos).trans_eq (by ring)

private theorem kernel_profile_cost {X n Z : ℕ} {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (sc : SieveScale X Z B δ) (hn : 6 ∣ n) (M : ℝ) (hM : 0 ≤ M)
    (dim : ∀ z : ℕ, z^3 ≤ X → quadraticDimension n z (B*Real.log (Real.log X))) :
    let J := outerPrimes X
    let z := lowerCut X
    let E := sieveNormalization
    (∑ j ∈ J, coeff X j * ((M * quadraticDensity n j) * ((2*E/3+δ)*quadraticEulerProduct n (auxCut X j)))) ≤
      M * quadraticEulerProduct n z * ((2*E/3+δ)*(1+δ)^2*(3*start)) *
        (integralCost + δ*profile start) := by
  intro J z E
  obtain ⟨_, hz₂, _, hh, _⟩ := lower_and_aux_range hB hδ sc
  have hX : 1 < X := sc.xLarge
  have hlow := upper_index_dominates hX
  have hdim := dim z ((Nat.pow_le_pow_left hlow 3).trans hh)
  have hzpos : 0 < quadraticEulerProduct n z :=
    Finset.prod_pos (fun p hp => sub_pos.mpr (quadraticPrimeDensity_lt_one hn (Finset.mem_filter.mp hp).2.1))
  have hE : 0 < E := sieveNormalization_pos
  have hcut : ∀ j ∈ J, 0 ≤ coeff X j := fun _ hj => outer_coeff_nonneg hX hj
  have haux (j : ℕ) (hj : j ∈ J) := euler_ratio_uniform hB hδ sc hn hj hdim
  have hx₁ : 1 ≤ (X:ℝ) := by exact_mod_cast hX.le
  have hw : 2 ≤ (X:ℝ)^(2*start) := by
    have hs : minAuxExponent ≤ 2*start := by norm_num [minAuxExponent,cutoff,gamma,start]
    exact (show (2:ℝ) ≤ ((max Z 2:ℕ):ℝ) by exact_mod_cast le_max_right Z 2).trans
      (sc.auxLarge.trans (Real.rpow_le_rpow_of_exponent_le hx₁ hs))
  have hs := profile_prime_sum hn hX (B*Real.log (Real.log X)) (zero_le_two.trans sc.kLarge) hw (dim _ hh)
  have hS : 0 ≤ profile start := profile_nonneg ⟨le_rfl,parameter_signs.2.1.le⟩
  have hL := zero_lt_one.trans_le sc.logLarge
  have hstart : 0 < start := parameter_signs.1
  have hsmall : (B * Real.log (Real.log X)) / (2 * start * Real.log X) ≤ δ := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply sc.kSmall.trans
    have hh := mul_le_mul_of_nonneg_left (show minAuxExponent ≤ 2*start by norm_num [minAuxExponent,cutoff,gamma,start]) hδ.le
    exact (mul_le_mul_of_nonneg_right ((min_le_right ..).trans hh) hL.le).trans_eq (by ring)
  calc
    _ ≤ ∑ j ∈ J, coeff X j * ((M * quadraticDensity n j) * ((2*E/3+δ)*
        (quadraticEulerProduct n z*((1+δ)^2*(3*start)/(gamma-coordinate X j))))) := by
      apply Finset.sum_le_sum
      intro j hj
      have hg := quadraticDensity_nonneg n j
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (haux j hj) (by positivity)) (mul_nonneg hM hg)) (hcut j hj)
    _ = (M * quadraticEulerProduct n z * ((2*E/3+δ)*(1+δ)^2*(3*start))) *
        (∑ j ∈ J, quadraticDensity n j * profile (coordinate X j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [profile,coeff]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsmall hS))) (by positivity)

/-- Arbitrary logarithmic savings for remainders through level 299/1000
    imply a positive quadratic Richert sum with the required multiplicities. -/
theorem richert_positive_of_level (B : ℝ) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop, ∀ (n : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (M : ℝ),
      6 ∣ n → (∀ p, 0 ≤ w p) → (X:ℝ)/4 ≤ M →
      (∀ z : ℕ, z^3 ≤ X → quadraticDimension n z (B*Real.log (Real.log X))) →
      distributionLoss ⌊(X:ℝ)^(299/1000:ℝ)⌋₊ (shiftedRemainder A w n M) * (Real.log X)^3 ≤ X →
      c * X ≤ (Real.log X)^2 * shiftedRichertSum A w n (lowerCut X) (outerPrimes X) (coeff X) := by
  obtain ⟨δ,hδ,hpos⟩ := choose_sieve_tolerance
  obtain ⟨Z,hlinear⟩ := shifted_Richert_linear_sieve (2*B) δ hδ
  let κ := positiveMargin δ * (Real.log 2)^2 / 8
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  refine ⟨κ/2,half_pos hκ,?_⟩
  have hlim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_sieve_scale B δ hB hδ Z, hlim.eventually_ge_atTop (4/κ)] with X sc hbig
  intro n A w M hn hw hMlower hdim herror
  let L := Real.log (X:ℝ)
  let z := lowerCut X
  let J := outerPrimes X
  let D := ⌊(X:ℝ)^(299/1000:ℝ)⌋₊
  let K := B * Real.log L
  let V := quadraticEulerProduct n z
  let E := sieveNormalization
  let R := shiftedRemainder A w n M
  let loss := distributionLoss D R
  have hX : 1 < X := sc.xLarge
  have hx : 0 ≤ (X:ℝ) := Nat.cast_nonneg X
  have hL : 0 < L := zero_lt_one.trans_le sc.logLarge
  have hM := (div_nonneg hx (by norm_num : (0:ℝ) ≤ 4)).trans hMlower
  obtain ⟨hzZ, hz₂, hD, hh, hrows⟩ := lower_and_aux_range hB hδ sc
  have hzCube : z^3 ≤ X := (Nat.pow_le_pow_left (upper_index_dominates hX) 3).trans hh
  have hzDim := hdim z hzCube
  have hbase : (X:ℝ)^minAuxExponent < (X:ℝ)^(2*start) :=
    Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hX)
      (by norm_num [minAuxExponent,cutoff,gamma,start])
  have hzReal : (X:ℝ)^minAuxExponent < (z:ℝ) := by
    rw [show z = ⌈(X:ℝ)^(2*start)⌉₊ from lowerCut_base X]
    exact hbase.trans_le (Nat.le_ceil _)
  have hz₃ : 2 < z := by
    have hz' := ((show (2:ℝ) ≤ ((max Z 2:ℕ):ℝ) by exact_mod_cast le_max_right Z 2).trans sc.auxLarge).trans_lt hzReal
    exact_mod_cast hz'
  have hcReal (j : ℕ) (hj : j ∈ J) : (X:ℝ)^minAuxExponent ≤ (auxCut X j : ℝ) := by
    rw [auxCut_base]
    exact (auxBase_comparisons hX hj).1.trans (Nat.le_ceil _)
  have hF (j : ℕ) (hj : j ∈ J) : coeff X j ≤ 1 := by
    apply (div_le_one (sub_pos.mpr parameter_signs.2.2.2)).mpr
    have h := (coordinate_interval hX hj).1
    have hx' : cutoff - start ≤ 8*cutoff-1 := by norm_num [start,cutoff,gamma]
    linarith
  have hl := hlinear n z A w M K J (coeff X) (auxCut X) hn hw hM hzZ sc.kLarge
    (log_scale_bound sc hB (by decide : 0 < 4) hzReal.le) hzDim (fun j hj => by
      obtain ⟨hcZ,_,hcz,_⟩ := hrows j hj
      obtain ⟨hI,hp⟩ := Finset.mem_filter.mp hj
      exact ⟨hp,(Finset.mem_Icc.mp hI).1,outer_coeff_nonneg hX hj,hcZ,hcz,
        log_scale_bound sc hB (by decide : 0 < 3) (hcReal j hj),
        hdim _ ((Nat.pow_le_pow_left hcz 3).trans hzCube)⟩)
  have herr := richert_level_errors_le (n := n) R J (coeff X) (auxCut X) hD (fun j hj => by
    obtain ⟨_,_,hcz,hjb⟩ := hrows j hj
    obtain ⟨hI,hp⟩ := Finset.mem_filter.mp hj
    have hzj := (Finset.mem_Icc.mp hI).1
    exact ⟨hp,hz₃.trans_le hzj,hcz.trans hzj,hF j hj,hjb⟩)
  have hprof := kernel_profile_cost hB hδ sc hn M hM hdim
  have hmain : M * V * positiveMargin δ - 2*loss ≤ shiftedRichertSum A w n z J (coeff X) := by
    apply le_trans _ hl
    simp only [mul_add, Finset.sum_add_distrib]
    dsimp only [positiveMargin]
    change M*V*(E/2*Real.log 3-δ-(2*E/3+δ)*(1+δ)^2*(3*start)*(integralCost+δ*profile start)) - 2*loss ≤ _
    linarith only [hprof,herr]
  have hV : 0 < V := Finset.prod_pos (fun p hp => sub_pos.mpr
    (quadraticPrimeDensity_lt_one hn (Finset.mem_filter.mp hp).2.1))
  have hzX : z ≤ X := (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) z).trans hzCube
  have hzl : Real.log z ≤ L := Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) (by exact_mod_cast hzX)
  have hKL : K ≤ L := sc.kSmall.trans ((mul_le_mul_of_nonneg_right (min_le_left ..) hL.le).trans_eq (one_mul L))
  have hab := quadraticEuler_lower hn hz₂ hzDim
  have h2L : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast sc.xLarge)
  have hVbudget : (Real.log 2)^2 / 2 ≤ V*L^2 := by
    have hk₀ : 0 ≤ K := zero_le_two.trans sc.kLarge
    have hratio : Real.log z / Real.log 2 * (1 + K / Real.log 2) ≤ 2*L^2/(Real.log 2)^2 := by
      calc
        _ ≤ (L/Real.log 2)*((2*L)/Real.log 2) := by
          apply mul_le_mul (div_le_div_of_nonneg_right hzl hlog₂.le) _ (by positivity) (by positivity)
          apply (le_div_iff₀ hlog₂).mpr
          rw [add_mul,one_mul,div_mul_cancel₀ _ hlog₂.ne']
          linarith only [h2L,hKL]
        _ = _ := by ring
    have h := hab.trans (mul_le_mul_of_nonneg_left hratio hV.le)
    rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hlog₂),one_mul] at h
    linarith only [h]
  have hMbudget : κ * X ≤ (M * V * positiveMargin δ) * L^2 := calc
    _ = ((X:ℝ)/4) * ((Real.log 2)^2/2) * positiveMargin δ := by dsimp [κ]; ring
    _ ≤ (M*(V*L^2))*positiveMargin δ := mul_le_mul_of_nonneg_right
      (mul_le_mul hMlower hVbudget (by positivity) hM) hpos.le
    _ = _ := by ring
  have hbudget : 2*loss*L^2 ≤ (κ/2) * X := calc
    _ ≤ 2*(X:ℝ)/L := (le_div_iff₀ hL).mpr (by nlinarith only [herror])
    _ ≤ _ := (div_le_iff₀ hL).mpr (by
      have h := (div_le_iff₀ hκ).mp (show 4/κ ≤ L from hbig)
      nlinarith only [mul_le_mul_of_nonneg_right h hx])
  have hfinal := mul_le_mul_of_nonneg_right hmain (sq_nonneg L)
  change κ/2 * (X:ℝ) ≤ L^2 * shiftedRichertSum A w n z J (coeff X)
  linarith only [hfinal,hbudget,hMbudget]
end QuadraticRichert

/-- Total absolute remainder for the actual binary prime weights at the
    modulus level used for every lower and upper sieve row. -/
noncomputable def goldbachQuadraticLoss (X n : ℕ) : ℝ :=
  distributionLoss ⌊(X : ℝ) ^ (299 / 1000 : ℝ)⌋₊
    (shiftedRemainder (goldbachPrimePairs n) (goldbachPairWeight n) n
      ((n : ℝ) * finiteSingular X 1 n))

theorem goldbachQuadraticLoss_nonneg (X n : ℕ) : 0 ≤ goldbachQuadraticLoss X n := by
  unfold goldbachQuadraticLoss distributionLoss
  exact Finset.sum_nonneg fun d _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

/-- The endpoint X itself is covered separately in the exceptional-set budget. -/
def quadraticMeanEndpoints (X : ℕ) : Finset ℕ :=
  (Finset.Ioc (X / 2) X).filter (fun n => 6 ∣ n ∧ n < X)

def QuadraticMeanEstimate : Prop :=
  ∀ B : ℕ, ∃ C : ℝ, ∃ N : ℕ, ∀ X ≥ N,
    (∑ n ∈ quadraticMeanEndpoints X, goldbachQuadraticLoss X n) * (Real.log X) ^ B ≤
      C * (X : ℝ) ^ 2

/-- Average distribution for the concrete quadratic remainders implies the
    frozen seven-factor conclusion, with the stated unit exceptional constant. -/
theorem seven_of_quadratic_mean (h : QuadraticMeanEstimate) :
    let bad := fun n : ℕ => 6 ∣ n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (2*p*q+1).primeFactorsList.length ≤ 7; ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card : ℝ)*(Real.log (X : ℝ))^A) ≤ (X : ℝ) := by
  classical
  let loss := fun X n : ℕ => if 6 ∣ n ∧ n < X then goldbachQuadraticLoss X n else 0
  have habs (X n : ℕ) : |loss X n| = (if 6 ∣ n ∧ n < X then goldbachQuadraticLoss X n else 0) := by
    by_cases hn : 6 ∣ n ∧ n < X <;> simp [loss, hn, abs_of_nonneg (goldbachQuadraticLoss_nonneg X n)]
  have hmean : ∀ B : ℕ, ∃ C : ℝ, ∃ N : ℕ, ∀ X ≥ N,
      (∑ n ∈ Finset.Ioc (X / 2) X, |loss X n|) * (Real.log X) ^ B ≤ C * (X : ℝ) ^ 2 := by
    intro B
    obtain ⟨C, N, hB⟩ := h B
    refine ⟨C, N, fun X hX => ?_⟩
    simpa only [quadraticMeanEndpoints, Finset.sum_filter, habs] using hB X hX
  apply seven_of_detection_lower
  intro B
  obtain ⟨K, hK, N₁, hdim⟩ := almost_all_quadratic_dimension B
  obtain ⟨c, hc, hpos⟩ := QuadraticRichert.richert_positive_of_level K hK
  obtain ⟨N₂, hdist⟩ := exceptional_of_mean_remainder loss hmean B 3
  have hpoly : ∀ᶠ X : ℕ in Filter.atTop, (Real.log X) ^ B ≤ X := by
    have hraw := (isLittleO_log_rpow_rpow_atTop (B : ℝ) (by norm_num : (0 : ℝ) < 1)).def
      (by norm_num : (0 : ℝ) < 1)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hraw,
      Filter.eventually_ge_atTop (1 : ℕ)] with X hX hX₁
    have hlog := Real.log_nonneg (by exact_mod_cast hX₁ : (1 : ℝ) ≤ X)
    simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg (pow_nonneg hlog _),
      Real.norm_of_nonneg (Nat.cast_nonneg X : (0 : ℝ) ≤ X), one_mul] using hX
  refine ⟨c, 3, hc, Filter.eventually_atTop.mp ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N₁, Filter.eventually_ge_atTop N₂, hpos, hpoly,
    Filter.eventually_ge_atTop (1 : ℕ)] with X hX₁ hX₂ hrich hpolyX hX
  let L := Real.log (X : ℝ)
  let I := Finset.Ioc (X / 2) X
  let E₂ := I.filter (fun n => (X : ℝ) ≤ |loss X n| * L ^ 3)
  obtain ⟨E₁, hc₁, h₁⟩ := hdim X hX₁
  let E := insert X (E₁ ∪ E₂)
  refine ⟨E, ?_, ?_⟩
  · have hs : E.card ≤ E₁.card + E₂.card + 1 :=
      (Finset.card_insert_le X _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) 1)
    have hr : (E.card : ℝ) ≤ E₁.card + (E₂.card : ℝ) + 1 := by exact_mod_cast hs
    have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hX)
    have he₁ : (E₁.card : ℝ) * L ^ B ≤ X := hc₁
    have he₂ : (E₂.card : ℝ) * L ^ B ≤ X := hdist X hX₂
    change (E.card : ℝ) * L ^ B ≤ 3 * X
    have hsing : L ^ B ≤ X := hpolyX
    linarith only [mul_le_mul_of_nonneg_right hr (pow_nonneg hL B), he₁, he₂, hsing]
  · intro n hn h₆ hne
    have hin : n ∉ E₁ ∪ E₂ := fun hm => hne (Finset.mem_insert_of_mem hm)
    have hnx : n ≠ X := fun hnX => hne (hnX ▸ Finset.mem_insert_self X _)
    have hlt : n < X := lt_of_le_of_ne (Finset.mem_Ioc.mp hn).2 hnx
    have hgood₁ : n ∉ E₁ := fun hm => hin (Finset.mem_union_left _ hm)
    have hgood₂ : ¬(X : ℝ) ≤ |loss X n| * L ^ 3 := fun hr =>
      hin (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hr⟩))
    have herr : goldbachQuadraticLoss X n * L ^ 3 ≤ X := by
      have hsel : 6 ∣ n ∧ n < X := ⟨h₆, hlt⟩
      simpa only [habs, ite_eq_left hsel] using (lt_of_not_ge hgood₂).le
    have htwice : X ≤ 2 * n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hM : (X : ℝ) / 4 ≤ (n : ℝ) * finiteSingular X 1 n := calc
      _ ≤ (n : ℝ) * (1 / 2) := by linarith only [show (X : ℝ) ≤ 2 * n by exact_mod_cast htwice]
      _ ≤ _ := mul_le_mul_of_nonneg_left (finiteSingular_lower X 1 n
        ((by decide : 2 ∣ 6).trans h₆)) (Nat.cast_nonneg _)
    have hw (p : ℕ) : 0 ≤ goldbachPairWeight n p :=
      mul_nonneg (Real.log_natCast_nonneg p) (Real.log_natCast_nonneg (n - p))
    exact hrich n (goldbachPrimePairs n) (goldbachPairWeight n) _ h₆ hw hM
      (h₁ n (Finset.mem_range.mpr hlt) hgood₁ h₆) herr

end

/-! ## Exact Goldbach coefficients and the prime-power error -/

section

open MeasureTheory
open scoped Classical

noncomputable def mangoldtPairWeight (n a : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (n-a)

noncomputable def mangoldtClass (n r : ℕ) (b : ZMod r) : ℝ :=
  ∑ p ∈ (Finset.range (n+1)).filter (fun p : ℕ => (p:ZMod r)=b), mangoldtPairWeight n p

private theorem finite_frequency_pair (A B : Finset ℕ) (F G : ℕ → ℂ) (h k : ℕ → ℕ) (H : ℕ) :
    fourierCoeffOn zero_lt_one (fun t : ℝ =>
      (∑ p ∈ A, F p * abelE ((h p:ℝ)*t))*(∑ q ∈ B, G q * abelE ((k q:ℝ)*t))) (H : ℤ) =
      ∑ p ∈ A, ∑ q ∈ B, if h p+k q=H then F p*G q else 0 := by
  let S := fun t : ℝ => (∑ p ∈ A, F p * abelE ((h p:ℝ)*t))*(∑ q ∈ B, G q * abelE ((k q:ℝ)*t))
  have hf := abel_coefficient_on Set.univ S (H:ℤ)
  simp only [Set.indicator_univ,Int.cast_natCast] at hf
  change fourierCoeffOn zero_lt_one S _ = _
  rw [hf]
  let g := fun p q (t : ℝ) => F p * G q * abelE (((h p:ℝ)+k q-H)*t)
  have hc (p q : ℕ) : Continuous (g p q) := continuous_const.mul
    (Conjectures.Goldbach.AnalyticLargeSieve_aux.continuous_Ex.comp (continuous_const.mul continuous_id))
  have heq (t : ℝ) : S t * abelE (-(H:ℝ)*t) = ∑ p ∈ A, ∑ q ∈ B, g p q t := by
    dsimp only [S]
    rw [Finset.sum_mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    dsimp only [g]
    rw [show ((h p : ℝ)+k q-H)*t = (h p:ℝ)*t + (k q:ℝ)*t + (-(H:ℝ)*t) by ring,
      class_split_aux_abelE_add, class_split_aux_abelE_add]
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_finsetSum (s:=A) (f:=fun p t => ∑ q ∈ B, g p q t)
    (fun p _ => (continuous_finsetSum B (fun q _ => hc p q)).intervalIntegrable ..)]
  apply Finset.sum_congr rfl
  intro p _
  rw [intervalIntegral.integral_finsetSum (s:=B) (f:=fun q => g p q) (fun q _ => (hc p q).intervalIntegrable ..)]
  apply Finset.sum_congr rfl
  intro q _
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul]
  have ho := Conjectures.Goldbach.AnalyticLargeSieve_aux.orth ((h p : ℤ) + k q - H) 0
  have ha : (h p : ℤ) + k q - H = 0 ↔ h p+k q = H := by omega
  simp only [Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex,Int.cast_sub,Int.cast_add,Int.cast_natCast,
    ha,zero_add] at ho
  change _ * (∫ t in (0:ℝ)..1, Complex.exp _) = _
  rw [ho]
  split <;> simp

private theorem lift_progression_index {r : ℕ} [NeZero r] {n : ℕ} {b : ZMod r} (h : (n:ZMod r)=b) :
    r*(n/r)+b.val=n := by
  have hm : Nat.mod n r = b.val := by rw [← h]; exact (ZMod.val_natCast _ _).symm
  rw [← hm]
  exact Nat.div_add_mod n r

/-- The exact coefficient of the actual signals at a target in the matched classes. -/
theorem full_progression_coefficient {X r n H : ℕ} [NeZero r] (b c : ZMod r)
    (hN : n=r*H+b.val+c.val) (hnX : n<X) :
    fourierCoeffOn zero_lt_one (fun t => progressionMangoldtSum r X b t * progressionMangoldtSum r X c t) (H:ℤ) =
      (mangoldtClass n r b : ℂ) := by
  let A := (Finset.Ico 0 X).filter (fun p : ℕ => (p:ZMod r)=b)
  let B := (Finset.Ico 0 X).filter (fun p : ℕ => (p:ZMod r)=c)
  have hcoeff := finite_frequency_pair A B mangoldtC mangoldtC (fun p => p/r) (fun q => q/r) H
  have hcast : (n:ZMod r) = b+c := by rw [hN]; simp
  have htarget (p : ℕ) (hp : p ∈ A) (q : ℕ) (hq : q ∈ B) : p/r+q/r=H ↔ p+q=n := by
    have h₁ := lift_progression_index (Finset.mem_filter.mp hp).2
    have h₂ := lift_progression_index (Finset.mem_filter.mp hq).2
    have he : r*(p/r+q/r)+(b.val+c.val)=p+q := by rw [Nat.mul_add]; omega
    rw [← he,hN,add_assoc,add_left_inj,Nat.mul_right_inj (NeZero.ne r)]
  have hrow (p : ℕ) (hp : p ∈ A) :
      (∑ q ∈ B, if p/r+q/r=H then mangoldtC p*mangoldtC q else 0) =
        if p ≤ n then mangoldtC p*mangoldtC (n-p) else 0 := by
    by_cases hpn : p ≤ n
    · rw [ite_eq_left hpn]
      have hb : n-p ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _,(Nat.sub_le n p).trans_lt hnX⟩,by
        rw [Nat.cast_sub hpn,hcast,(Finset.mem_filter.mp hp).2]; abel⟩
      have he := Finset.sum_eq_single_of_mem (n-p) hb (f := fun q =>
        if p/r+q/r=H then mangoldtC p*mangoldtC q else 0) (fun q hq hne =>
          ite_eq_right (fun hh => hne (by have := (htarget p hp q hq).mp hh; omega)))
      exact he.trans (ite_eq_left ((htarget p hp _ hb).mpr (Nat.add_sub_of_le hpn)))
    · rw [ite_eq_right hpn]
      exact Finset.sum_eq_zero (fun q hq => ite_eq_right (fun hh => hpn
        (by have := (htarget p hp q hq).mp hh; omega)))
  change fourierCoeffOn zero_lt_one _ _ = _
  rw [show fourierCoeffOn zero_lt_one (fun t => progressionMangoldtSum r X b t * progressionMangoldtSum r X c t) (H:ℤ) =
      ∑ p ∈ A, ∑ q ∈ B, if p/r+q/r=H then mangoldtC p*mangoldtC q else 0 from hcoeff]
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_filter]
  have hset : A.filter (fun p => p ≤ n) = (Finset.range (n+1)).filter (fun p : ℕ => (p:ZMod r)=b) := by
    ext p
    simp only [A,Finset.mem_filter,Finset.mem_Ico,Finset.mem_range]
    constructor
    · rintro ⟨⟨_,hb'⟩,hp⟩
      exact ⟨by omega,hb'⟩
    · rintro ⟨hp,hb'⟩
      exact ⟨⟨⟨Nat.zero_le _,by omega⟩,hb'⟩,by omega⟩
  rw [hset,mangoldtClass,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [mangoldtPairWeight, mangoldtC, Complex.ofReal_mul]

private theorem nonprime_mangoldt_mass {X : ℕ} (hX : 1 ≤ X) :
    (∑ p ∈ (Finset.range (X+1)).filter (fun p => ¬p.Prime), ArithmeticFunction.vonMangoldt p) ≤
      2*Real.sqrt X*Real.log X := by
  have hI : Finset.range (X+1) = insert 0 (Finset.Ioc 0 X) := by
    ext p; simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ioc]; omega
  have h := Chebyshev.psi_sub_theta_le (by exact_mod_cast hX : (1:ℝ) ≤ X)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at h
  rw [Finset.sum_filter,hI,Finset.sum_insert (by simp)]
  simpa [Finset.sum_filter] using h

/-- Discarding proper prime powers costs a power saving even before restricting
    either summand to a residue or either shifted product to a divisor. -/
theorem prime_power_pair_error {n X : ℕ} (hX : 1 ≤ X) (hn : n ≤ X) (P : Finset ℕ)
    (hP : P ⊆ Finset.range (n+1)) :
    |(∑ p ∈ P, mangoldtPairWeight n p) -
      ∑ p ∈ P.filter (fun p => p.Prime ∧ (n-p).Prime), goldbachPairWeight n p| ≤
      4*Real.sqrt X*(Real.log X)^2 := by
  let w := ArithmeticFunction.vonMangoldt
  let F := fun p : ℕ => if p.Prime then (0:ℝ) else w p
  let L := Real.log (X:ℝ)
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hb (k : ℕ) (hk : k ≤ X) : w k ≤ L := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simpa only [w,h,ArithmeticFunction.map_zero] using hL
    · exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hk))
  have hpos (k : ℕ) : 0 ≤ F k := by unfold F; split <;> simp [w, ArithmeticFunction.vonMangoldt_nonneg]
  have hterm (p : ℕ) (hp : p ∈ P) : |mangoldtPairWeight n p -
      (if p.Prime ∧ (n-p).Prime then goldbachPairWeight n p else 0)| ≤ (F p + F (n-p))*L := by
    have hpn := Nat.le_of_lt_succ (Finset.mem_range.mp (hP hp))
    have h₁ := hb p (hpn.trans hn)
    have h₂ := hb (n-p) ((Nat.sub_le n p).trans hn)
    have h₃ : 0 ≤ w p := ArithmeticFunction.vonMangoldt_nonneg
    have h₄ : 0 ≤ w (n-p) := ArithmeticFunction.vonMangoldt_nonneg
    have habs : |ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (n-p)| = w p * w (n-p) :=
      abs_of_nonneg (mul_nonneg h₃ h₄)
    by_cases hp' : p.Prime <;> by_cases hq' : (n-p).Prime
    · simp [F,mangoldtPairWeight,goldbachPairWeight,hp',hq',ArithmeticFunction.vonMangoldt_apply_prime]
    · simp only [F,hp',hq',true_and,ite_true,ite_false,zero_add,sub_zero,mangoldtPairWeight,habs]
      exact (mul_le_mul_of_nonneg_right h₁ h₄).trans_eq (mul_comm ..)
    · simp only [F,hp',hq',ite_true,ite_false,false_and,add_zero,sub_zero,mangoldtPairWeight,habs]
      exact mul_le_mul_of_nonneg_left h₂ h₃
    · simp only [F,hp',hq',ite_false,false_and,sub_zero,mangoldtPairWeight,habs]
      exact (mul_le_mul_of_nonneg_left h₂ h₃).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₄) hL)
  have hs : ∑ p ∈ Finset.range (n+1), F (n-p) = ∑ p ∈ Finset.range (n+1), F p := by
    simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect F (n+1)
  have hF : (∑ p ∈ Finset.range (n+1), F p) ≤ 2*Real.sqrt X*L := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hn)) (fun p _ _ => hpos p)).trans
    have hh := nonprime_mangoldt_mass hX
    simpa [F, w, L, Finset.sum_filter, ite_not] using hh
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, (F p + F (n-p))*L := Finset.sum_le_sum hterm
    _ ≤ ∑ p ∈ Finset.range (n+1), (F p + F (n-p))*L := Finset.sum_le_sum_of_subset_of_nonneg hP
      (fun p _ _ => mul_nonneg (add_nonneg (hpos _) (hpos _)) hL)
    _ = ((∑ p ∈ Finset.range (n+1),F p)+(∑ p ∈ Finset.range (n+1),F p))*L := by
      rw [← Finset.sum_mul,Finset.sum_add_distrib,hs]
    _ ≤ _ := by dsimp only [L] at *; nlinarith only [mul_le_mul_of_nonneg_right hF hL]

end

/-! ## Squarefree divisor moments for exceptional moduli -/

section

open ArithmeticFunction
open scoped ArithmeticFunction.zeta

private theorem tuple_count_at_prime {p : ℕ} (hp : p.Prime) (k : ℕ) : (ζ ^ k) p = k := by
  induction k with
  | zero => simp [hp.ne_one]
  | succ k ih =>
    rw [pow_succ,ArithmeticFunction.mul_zeta_apply,hp.divisors]
    have hone := (ArithmeticFunction.isMultiplicative_zeta.pow (k := k)).1
    simp [hp.ne_one.symm,ih,hone,Nat.add_comm]

theorem divisor_power_squarefree {d : ℕ} (hd : Squarefree d) (k : ℕ) :
    d.divisors.card ^ k = (ζ ^ (2^k)) d := by
  have hcard : d.divisors.card = 2 ^ d.primeFactors.card := by
    rw [Nat.card_divisors hd.ne_zero, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree hd (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
  rw [hcard, ← (ArithmeticFunction.isMultiplicative_zeta.pow (k := 2^k)).prod_primeFactors hd]
  calc
    _ = (2^k)^d.primeFactors.card := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ = ∏ _p ∈ d.primeFactors, (2^k) := by simp
    _ = _ := Finset.prod_congr rfl (fun p hp => (tuple_count_at_prime (Nat.prime_of_mem_primeFactors hp) _).symm)

theorem squarefree_divisor_moment (S : Finset ℕ) (N k : ℕ) (hs : S ⊆ Finset.Ioc 0 N)
    (hSq : ∀ d ∈ S, Squarefree d) :
    (∑ d ∈ S, (d.divisors.card : ℝ)^k) ≤ N * (1+Real.log N)^(2^k-1) := by
  have hpow : 0 < 2^k := by positivity
  have hmoment := OAI.Problem337.DivisorSquareMean.sum_zeta_pow_le_harmonic (2^k - 1) N
  rw [Nat.sub_add_cancel hpow] at hmoment
  calc
    _ = ∑ d ∈ S, (((ζ^(2^k)) d : ℕ):ℝ) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact_mod_cast divisor_power_squarefree (hSq d hd) k
    _ ≤ ∑ d ∈ Finset.Ioc 0 N, (((ζ^(2^k)) d : ℕ):ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ (N:ℝ)*(harmonic N:ℝ)^(2^k-1) := by simpa only [Nat.cast_sum] using hmoment
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg _) (harmonic_le_one_add_log _) _) (Nat.cast_nonneg _)

theorem rare_squarefree_moduli {R : ℕ} (hR : 0 < R) (S : Finset ℕ) (k : ℕ) (T : ℝ)
    (hS : ∀ d ∈ S, d ∈ Finset.Icc R (2*R) ∧ Squarefree d ∧ T ≤ d.divisors.card) :
    (∑ d ∈ S, (d.divisors.card:ℝ)^k / d) * T ≤ 2*(1+Real.log (2*(R:ℝ)))^(2^(k+1)-1) := by
  have hp : (0:ℝ)<R := by exact_mod_cast hR
  have hsub : S ⊆ Finset.Ioc 0 (2*R) := fun d hd => Finset.mem_Ioc.mpr
    ⟨hR.trans_le (Finset.mem_Icc.mp (hS _ hd).1).1,(Finset.mem_Icc.mp (hS _ hd).1).2⟩
  calc
    _ = ∑ d ∈ S, ((d.divisors.card:ℝ)^k / d)*T := Finset.sum_mul ..
    _ ≤ ∑ d ∈ S, (d.divisors.card:ℝ)^(k+1) / R := by
      apply Finset.sum_le_sum
      intro d hd
      have hrd : (R:ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp (hS _ hd).1).1
      calc
        _ ≤ ((d.divisors.card:ℝ)^k / d)*d.divisors.card :=
          mul_le_mul_of_nonneg_left (hS _ hd).2.2 (by positivity)
        _ = (d.divisors.card:ℝ)^(k+1) / d := by rw [pow_succ]; ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hp hrd
    _ ≤ ((2*R:ℕ):ℝ)*(1+Real.log ((2*R:ℕ):ℝ))^(2^(k+1)-1) / R := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (squarefree_divisor_moment S _ (k+1) hsub
        (fun _ hd => (hS _ hd).2.1)) hp.le
    _ = _ := by push_cast; field_simp

end

/-! ## The full minor-arc logarithmic saving -/

section

section
open MeasureTheory
open scoped Classical

/-- Sum the primitive denominator windows over every resonant dyadic band.
    The classes b run over all residues in this estimate. -/
theorem resonant_dyadic_second {X R H G : ℕ} (k h e : ℕ) (hR : 0 < R) (hG : 0 < G)
    (hH : 0 < H) (hX : 0 < X) (hL : 100000 ≤ Real.log X)
    (hHmax : (H : ℝ) ≤ (Real.log X)^h) (hU : 2*R*H ≤ X)
    (hgrowth : (Real.log X)^(4*k+2*h+(e+2)+6) ≤ G)
    (hroom : (R : ℝ)^3*(Real.log X)^(4*k+2*h+3*h+(e+2)+6) ≤ X)
    {T : ℝ} (hT : 0 ≤ T) (hTmax : T ≤ (Real.log X)^h/X)
    (hnarrow : (2*R:ℕ)*T*((2*R*H:ℕ):ℝ) < 1)
    (S : Finset ℕ) (hS : ∀ r ∈ S, r ∈ Finset.Icc R (2*R) ∧ (r.divisors.card : ℝ) ≤ (Real.log X)^k) :
    (∑ r ∈ S, ∫ x in (0:ℝ)..1, (resonantArcSet r H G T).indicator (progressionClassMoment r X 2) x) ≤
      R*(X:ℝ)/(Real.log X)^e := by
  let L := Real.log (X:ℝ)
  have hL₁ : 1 ≤ L := by dsimp only [L]; linarith only [hL]
  have hLp := zero_lt_one.trans_le hL₁
  let U := 2*R*H
  have hUp : 0 < U := by dsimp [U]; positivity
  let V := (S ×ˢ (Finset.Icc 1 U)).filter (fun v => v.2 ∈ resonantDenominators v.1 H G)
  let W := fun v : ℕ × ℕ => progressionRationalWindows v.1 v.2 X T
  have hsum : (∑ r ∈ S, ∑ q ∈ resonantDenominators r H G, progressionRationalWindows r q X T) =
      ∑ v ∈ V, W v := by
    dsimp only [V,W]
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [← Finset.sum_filter]
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro hq
      have hj := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
      exact ⟨⟨hj.1,hj.2.trans (Nat.mul_le_mul_right _ (Finset.mem_Icc.mp (hS r hr).1).2)⟩,hq⟩
    · exact And.right
  let N := Finset.range (Nat.log 2 U + 1)
  have hmap (v : ℕ × ℕ) (hv : v ∈ V) : Nat.log 2 v.2 ∈ N := by
    have hq := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hq.2))
  have hlen : (N.card : ℝ) ≤ L^2 := by
    have hlog := resonant_nat_log_le hUp hU
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    change _ ≤ (Real.log X)^2
    nlinarith only [hlog,hL,sq_nonneg (Real.log X - 2)]
  have hblock (i : ℕ) (hi : i ∈ N) :
      (∑ v ∈ V.filter (fun v => Nat.log 2 v.2 = i), W v) ≤ (R : ℝ)*X / L^(e+2) := by
    let Q := 2^i
    have hQpos : 0 < Q := pow_pos (by decide) _
    have hQU : Q ≤ U := (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans
      (Nat.pow_log_le_self 2 hUp.ne')
    have hQmax : (Q : ℝ) ≤ 2*R*L^h := calc
      _ ≤ ((2*R*H:ℕ):ℝ) := by exact_mod_cast hQU
      _ ≤ _ := by push_cast; exact mul_le_mul_of_nonneg_left hHmax (by positivity)
    apply polylog_resonance_window_block (4*k+2*h) h (e+2) hR hQpos hG hX hL hQmax hgrowth hroom
      _ hT hTmax
    · intro v hv
      obtain ⟨hm, hi'⟩ := Finset.mem_filter.mp hv
      obtain ⟨hprod, hfreq⟩ := Finset.mem_filter.mp hm
      obtain ⟨hrS, hqU⟩ := Finset.mem_product.mp hprod
      obtain ⟨hqI, hg, _⟩ := Finset.mem_filter.mp hfreq
      have hqp : 0 < v.2 := (Finset.mem_Icc.mp hqI).1
      have hl := Nat.pow_log_le_self 2 hqp.ne'
      have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) v.2
      rw [hi'] at hl hh
      rw [pow_succ'] at hh
      exact ⟨(hS _ hrS).1, Finset.mem_Icc.mpr ⟨hl,hh.le⟩,hg.le⟩
    · intro v hv
      obtain ⟨hm,_⟩ := Finset.mem_filter.mp hv
      obtain ⟨hprod, hfreq⟩ := Finset.mem_filter.mp hm
      obtain ⟨hrS, _⟩ := Finset.mem_product.mp hprod
      obtain ⟨hqI, _, hh⟩ := Finset.mem_filter.mp hfreq
      have h₁ := hR.trans_le (Finset.mem_Icc.mp (hS _ hrS).1).1
      have h₂ : 0 < v.2 := (Finset.mem_Icc.mp hqI).1
      apply (resonance_divisor_cost h₁ h₂).trans
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      calc
        _ ≤ (L^k)^4 * (L^h)^2 := mul_le_mul
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (hS _ hrS).2 _)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) ((by exact_mod_cast hh : (↑(v.2 / v.2.gcd v.1):ℝ) ≤ H).trans hHmax) _)
          (sq_nonneg _) (by positivity)
        _ = _ := by rw [pow_add, Nat.mul_comm 4 k, Nat.mul_comm 2 h, pow_mul, pow_mul]
  calc
    _ ≤ ∑ r ∈ S, ∑ q ∈ resonantDenominators r H G, progressionRationalWindows r q X T := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hrlo,hrhi⟩ := Finset.mem_Icc.mp (hS r hr).1
      apply resonant_integral_le_windows (hR.trans_le hrlo) hG hT
      apply lt_of_le_of_lt _ hnarrow
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hrhi) hT)
        (by exact_mod_cast Nat.mul_le_mul_right H hrhi) (Nat.cast_nonneg _) (by positivity)
    _ = ∑ v ∈ V, W v := hsum
    _ = ∑ i ∈ N, ∑ v ∈ V.filter (fun v => Nat.log 2 v.2 = i), W v :=
      (Finset.sum_fiberwise_of_maps_to hmap W).symm
    _ ≤ ∑ _i ∈ N, (R:ℝ)*X/L^(e+2) := Finset.sum_le_sum hblock
    _ ≤ L^2 * ((R:ℝ)*X/L^(e+2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = (R:ℝ)*X/L^e := by rw [pow_add]; field_simp

noncomputable def pairedCoeffMass (r X : ℕ) (W : Set ℝ) (J : Finset ℤ)
    (σ : Equiv.Perm (ZMod r)ˣ) : ℝ := by
  classical
  exact if hr : r = 0 then 0 else
    let : NeZero r := ⟨hr⟩
    ∑ b : (ZMod r)ˣ, ∑ k ∈ J, ‖fourierCoeffOn zero_lt_one
      (W.indicator (fun t => progressionMangoldtSum r X b t * progressionMangoldtSum r X (σ b) t)) k‖

private theorem measurable_major_set (Q : ℕ) (w : ℝ) : MeasurableSet (prescribedMajorArcs Q w) := by
  have heq : prescribedMajorArcs Q w = ⋃ a : {v : ℚ // v.den ≤ Q}, {x : ℝ | |x-(a.val:ℝ)| ≤ w} := by
    ext x
    simp only [prescribedMajorArcs,Set.mem_ofPred_eq,Set.mem_iUnion]
    exact ⟨fun ⟨v,hv,hh⟩ => ⟨⟨v,hv⟩,hh⟩, fun ⟨v,hv⟩ => ⟨v.val,v.property,hv⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion (fun a => measurableSet_le (by fun_prop) (by fun_prop))

private theorem unit_moment_le_all {r X k : ℕ} [NeZero r] (t : ℝ) :
    (∑ b : (ZMod r)ˣ, ‖progressionMangoldtSum r X b t‖^k) ≤ progressionClassMoment r X k t := by
  rw [progressionClassMoment,dite_eq_left (NeZero.ne r)]
  let U := (Finset.univ : Finset (ZMod r)ˣ).image (fun a : (ZMod r)ˣ => (a : ZMod r))
  have heq : (∑ x ∈ U, ‖progressionMangoldtSum r X x t‖^k) =
      ∑ x : (ZMod r)ˣ, ‖progressionMangoldtSum r X x t‖^k := by
    apply Finset.sum_image
    exact fun a _ b _ hh => Units.ext hh
  rw [← heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => pow_nonneg (norm_nonneg _) _)

private theorem minor_fourth_by_regions {X r G : ℕ} [NeZero r] (hr : r ≤ X) (hG : 0 < G)
    {B : ℝ} (hB : 1 ≤ B) (hlogB : Real.log X ≤ B) (hsize : 4*(r:ℝ)^3*B^6 ≤ X) :
    let H := ⌈B^2⌉₊
    let T := B^2/X
    let A := prescribedMajorArcs (G*H) (r*T)
    (∫ t in (0:ℝ)..1, Aᶜ.indicator (fun α => ∑ b : (ZMod r)ˣ, ‖progressionMangoldtSum r X b α‖^4) t) ≤
      (105*((X:ℝ)/(r*B))*(1+Real.log (2*X))^4)^2 * (X*(Real.log X)^2) +
      (2*(X:ℝ)/r*Real.log X)^2 *
        ∫ t in (0:ℝ)..1, (resonantArcSet r H G T).indicator (progressionClassMoment r X 2) t := by
  intro H T A
  let V := resonantArcSet r H G T
  let W := progressionGoodArcs r H G T
  let F := fun t : ℝ => ∑ b : (ZMod r)ˣ, ‖progressionMangoldtSum r X b t‖^4
  let Y := 2*(X:ℝ)/r*Real.log X
  have hrp : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have hlog := Real.log_natCast_nonneg X
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hF : Continuous F := continuous_finsetSum _ (fun b _ => (continuous_progression_mangoldt_sum r X b).norm.pow 4)
  have hM4 (t : ℝ) : F t ≤ Y^2*progressionClassMoment r X 2 t := by
    calc
      _ ≤ ∑ b : (ZMod r)ˣ, Y^2*‖progressionMangoldtSum r X b t‖^2 := by
        apply Finset.sum_le_sum
        intro b _
        have h := (norm_progression_mangoldt_le hr (b : ZMod r) t)
        have hu : ‖progressionMangoldtSum r X b t‖ ≤ Y := by
          apply h.trans
          apply mul_le_mul_of_nonneg_right _ hlog
          have h₁ : (1 : ℝ) ≤ X/r := (one_le_div hrp).mpr (by exact_mod_cast hr)
          have h₂ : ((X/r:ℕ):ℝ) ≤ X/r := Nat.cast_div_le
          rw [mul_div_assoc]
          linarith only [h₁,h₂]
        rw [show (4:ℕ)=2+2 by decide, pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg _)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (unit_moment_le_all t) (sq_nonneg Y)
  have hW := measurableSet_progressionGoodArcs r H G T
  have hV := measurableSet_resonantArcSet r H G T
  have hA := (measurable_major_set (G*H) (r*T)).compl
  have hfi : IntegrableOn F (Set.Ioc (0:ℝ) 1) volume := (hF.intervalIntegrable ..).1
  have hvi : IntegrableOn (V.indicator (progressionClassMoment r X 2)) (Set.Ioc (0:ℝ) 1) volume :=
    ((progressionClassMoment_continuous r X 2).intervalIntegrable (μ := volume) (0:ℝ) 1).1.indicator hV
  have hii : IntervalIntegrable (W.indicator F) volume (0:ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hfi.indicator hW)
  have hij : IntervalIntegrable (V.indicator (progressionClassMoment r X 2)) volume (0:ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hvi
  have hpt (t : ℝ) : Aᶜ.indicator F t ≤ W.indicator F t + Y^2*V.indicator (progressionClassMoment r X 2) t := by
    have hwp : 0 ≤ W.indicator F t := Set.indicator_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) _
    have hvp : 0 ≤ V.indicator (progressionClassMoment r X 2) t :=
      Set.indicator_nonneg (fun _ _ => progressionClassMoment_nonneg ..) _
    by_cases hma : t ∈ A
    · rw [Set.indicator_of_notMem (show t ∉ Aᶜ from fun hh => hh hma)]
      exact add_nonneg hwp (mul_nonneg (sq_nonneg _) hvp)
    · rw [Set.indicator_of_mem (show t ∈ Aᶜ from hma)]
      by_cases hh : t ∈ V
      · rw [Set.indicator_of_mem hh]
        exact (hM4 t).trans (le_add_of_nonneg_left hwp)
      · rw [Set.indicator_of_mem (show t ∈ W from fun h => h.elim hma hh)]
        exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hvp)
  have hsum := intervalIntegral.integral_mono (a := (0:ℝ)) (b := 1) zero_le_one
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hfi.indicator hA))
    (hii.add (hij.const_mul (Y^2))) hpt
  rw [intervalIntegral.integral_add hii (hij.const_mul (Y^2)), intervalIntegral.integral_const_mul] at hsum
  exact hsum.trans (add_le_add (good_arc_total_fourth (r := r) ((NeZero.pos r).trans_le hr) hG hB hlogB hsize) le_rfl)

theorem minor_coeff_mass_squared {r X G : ℕ} [NeZero r] (hr : r ≤ X) (hG : 0 < G)
    (σ : Equiv.Perm (ZMod r)ˣ) (J : Finset ℤ) (hJ : (J.card:ℝ)*r ≤ 4*X)
    {B : ℝ} (hB : 1 ≤ B) (hlogB : Real.log X ≤ B) (hsize : 4*(r:ℝ)^3*B^6 ≤ X) :
    let H := ⌈B^2⌉₊
    let T := B^2/X
    (pairedCoeffMass r X (prescribedMajorArcs (G*H) (r*T))ᶜ J σ)^2 ≤ 4*X *
      ((105*((X:ℝ)/(r*B))*(1+Real.log (2*X))^4)^2 * (X*(Real.log X)^2) +
      (2*(X:ℝ)/r*Real.log X)^2 *
        ∫ t in (0:ℝ)..1, (resonantArcSet r H G T).indicator (progressionClassMoment r X 2) t) := by
  intro H T
  have hcnt : (Fintype.card (ZMod r)ˣ : ℝ)*J.card ≤ 4*X := by
    rw [ZMod.card_units_eq_totient,mul_comm]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_le r) (Nat.cast_nonneg J.card)).trans hJ
  have hfour := minor_fourth_by_regions hr hG hB hlogB hsize
  have hmin := (measurable_major_set (G*H) (r*T)).compl
  have h := paired_fourier_abs_bound σ (fun b => progressionMangoldtSum r X b)
    (fun b => continuous_progression_mangoldt_sum r X b) _ hmin J
  rw [pairedCoeffMass,dite_eq_right (NeZero.ne r)]
  apply h.trans
  apply mul_le_mul hcnt hfour _ (by positivity)
  apply intervalIntegral.integral_nonneg zero_le_one
  exact fun _ _ => Set.indicator_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) _

private theorem pairedCoeffMass_nonneg (r X : ℕ) (W : Set ℝ) (J : Finset ℤ)
    (σ : Equiv.Perm (ZMod r)ˣ) : 0 ≤ pairedCoeffMass r X W J σ := by
  unfold pairedCoeffMass
  split
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- A dyadic sum over all inverse-paired classes and all relevant targets.
    Cauchy's inequality incurs the number of sieve moduli only once. -/
theorem minor_dyadic_rectangle {R X G : ℕ} (hR : 0 < R) (hG : 0 < G)
    (S : Finset ℕ) (hS : ∀ r ∈ S, r ∈ Finset.Icc R (2*R) ∧ r ≤ X)
    (σ : ∀ r, Equiv.Perm (ZMod r)ˣ) (J : ℕ → Finset ℤ)
    (hJ : ∀ r ∈ S, ((J r).card : ℝ)*r ≤ 4*X)
    {B U : ℝ} (hB : 1 ≤ B) (hLB : Real.log X ≤ B) (hsize : 4*(2*(R:ℝ))^3*B^6 ≤ X)
    (hres : (∑ r ∈ S, ∫ t in (0:ℝ)..1, (resonantArcSet r ⌈B^2⌉₊ G (B^2/X)).indicator
      (progressionClassMoment r X 2) t) ≤ U) :
    (∑ r ∈ S, pairedCoeffMass r X (prescribedMajorArcs (G*⌈B^2⌉₊) (r*(B^2/X)))ᶜ (J r) (σ r))^2 ≤
      (2*R:ℝ) * (4*X) *
        ((2*R:ℝ)*(105*((X:ℝ)/(R*B))*(1+Real.log (2*X))^4)^2*(X*(Real.log X)^2) +
        (2*(X:ℝ)/R*Real.log X)^2 * U) := by
  let v := fun r : ℕ => pairedCoeffMass r X (prescribedMajorArcs (G*⌈B^2⌉₊) (r*(B^2/X)))ᶜ (J r) (σ r)
  let m := fun r : ℕ => ∫ t in (0:ℝ)..1,
    (resonantArcSet r ⌈B^2⌉₊ G (B^2/X)).indicator (progressionClassMoment r X 2) t
  let K := 105*((X:ℝ)/(R*B))*(1+Real.log (2*X))^4
  let Z := 2*(X:ℝ)/R*Real.log X
  have hRp : (0:ℝ) < R := by exact_mod_cast hR
  have hBp := zero_lt_one.trans_le hB
  have hlog := Real.log_natCast_nonneg X
  have hcard : (S.card:ℝ) ≤ 2*R := by
    have ht := Finset.card_le_card (show S ⊆ Finset.Icc R (2*R) from fun r hr => (hS r hr).1)
    rw [Nat.card_Icc] at ht
    exact_mod_cast (by omega : S.card ≤ 2*R)
  have hnon (r : ℕ) : 0 ≤ m r := intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ => Set.indicator_nonneg (fun _ _ => progressionClassMoment_nonneg ..) _)
  have hUn : 0 ≤ U := (Finset.sum_nonneg (fun r _ => hnon r)).trans hres
  have hbound (r : ℕ) (hr : r ∈ S) :
      v r ^ 2 ≤ (4*X:ℝ)*(K^2*(X*(Real.log X)^2) + Z^2*m r) := by
    obtain ⟨hI,hXr⟩ := hS r hr
    obtain ⟨hr₁,hr₂⟩ := Finset.mem_Icc.mp hI
    let : NeZero r := ⟨(hR.trans_le hr₁).ne'⟩
    have hrR : (R:ℝ) ≤ r := by exact_mod_cast hr₁
    have hhi : (r:ℝ) ≤ 2*R := by exact_mod_cast hr₂
    have hh := minor_coeff_mass_squared (r := r) hXr hG (σ r) (J r) (hJ r hr) hB hLB
      (le_trans (by gcongr : 4*(r:ℝ)^3*B^6 ≤ 4*(2*(R:ℝ))^3*B^6) hsize)
    apply hh.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      dsimp only [K]
      gcongr
    · apply mul_le_mul_of_nonneg_right _ (hnon r)
      apply pow_le_pow_left₀ (by positivity)
      dsimp only [Z]
      gcongr
  have hCS : (∑ r ∈ S, v r)^2 ≤ (S.card:ℝ)*∑ r ∈ S, v r^2 := by
    simpa only [one_mul,one_pow,Finset.sum_const,nsmul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) v
  apply hCS.trans
  calc
    _ ≤ (2*R:ℝ) * ∑ r ∈ S, (4*X:ℝ)*(K^2*(X*(Real.log X)^2)+Z^2*m r) :=
      mul_le_mul hcard (Finset.sum_le_sum hbound) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    _ = (2*R:ℝ)*(4*X)*((S.card:ℝ)*(K^2*(X*(Real.log X)^2))+Z^2*∑ r ∈ S, m r) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
      rw [show (∑ r ∈ S, Z^2*m r) = Z^2*∑ r ∈ S, m r from (Finset.mul_sum ..).symm]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add _ (mul_le_mul_of_nonneg_left hres (sq_nonneg _))
      exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ K^2*(X*(Real.log X)^2))).trans_eq (by ring)

private theorem minor_scalar_saving {L x R : ℝ} (e : ℕ) (hL : 10000000000 ≤ L)
    (hx : 0 ≤ x) (hR : 0 < R) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 3*L) :
    2*R*(4*x)*(2*R*(105*(x/(R*L^(e+10)))*u^4)^2*(x*L^2) +
      (2*x/R*L)^2*(R*x/L^(2*e+5))) ≤ (x^2/L^e)^2 := by
  have h₁ : 1 ≤ L := by linarith
  have h₀ := zero_lt_one.trans_le h₁
  have hbig₁ : 2 * (16*105^2*3^8 : ℝ) ≤ L^10 :=
    (by norm_num at hL ⊢; linarith : 2*(16*105^2*3^8:ℝ) ≤ L).trans (le_self_pow₀ h₁ (by decide : 10 ≠ 0))
  have hbig₂ : (64:ℝ) ≤ L^3 :=
    (by linarith : (64:ℝ) ≤ L).trans (le_self_pow₀ h₁ (by decide : 3 ≠ 0))
  have hc₁ : (16*105^2*3^8:ℝ)/L^10 ≤ 1/2 := (div_le_iff₀ (pow_pos h₀ _)).mpr (by linarith)
  have hc₂ : (32:ℝ)/L^3 ≤ 1/2 := (div_le_iff₀ (pow_pos h₀ _)).mpr (by linarith)
  calc
    _ ≤ 2*R*(4*x)*(2*R*(105*(x/(R*L^(e+10)))*(3*L)^4)^2*(x*L^2) +
        (2*x/R*L)^2*(R*x/L^(2*e+5))) := by gcongr
    _ = ((16*105^2*3^8:ℝ)/L^10 + 32/L^3) * (x^2/L^e)^2 := by
      simp only [pow_add, two_mul e, div_pow]
      field_simp
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (add_le_add hc₁ hc₂) (sq_nonneg _)).trans_eq (by ring)

/-- Parameters are shared across all dyadic blocks of sieve moduli. -/
noncomputable def minorParameter (e X : ℕ) : ℝ := (Real.log X)^(e+10)
def frequencyLogPower (e : ℕ) : ℕ := 2*(e+10)+1
def commonDivisorLogPower (k e : ℕ) : ℕ := 4*k+2*frequencyLogPower e+(2*e+5)+8
noncomputable def commonDivisorCut (k e X : ℕ) : ℕ := ⌈(Real.log X)^(commonDivisorLogPower k e)⌉₊
noncomputable def majorDenominatorCut (k e X : ℕ) : ℕ := commonDivisorCut k e X * ⌈(minorParameter e X)^2⌉₊

/-- A dyadic block of sieve moduli up to the three-tenths power has the full
    arbitrary log saving for the minor-arc errors on the matched classes. -/
theorem minor_dyadic_log_saving (k e : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ (R : ℕ), 0 < R → (R:ℝ) ≤ (X:ℝ)^(3/10:ℝ) →
      ∀ (S : Finset ℕ), (∀ r ∈ S, r ∈ Finset.Icc R (2*R) ∧ (r.divisors.card : ℝ) ≤ (Real.log X)^k) →
      ∀ (σ : ∀ r, Equiv.Perm (ZMod r)ˣ) (J : ℕ → Finset ℤ),
        (∀ r ∈ S, ((J r).card:ℝ)*r ≤ 4*X) →
        (∑ r ∈ S, pairedCoeffMass r X
          (prescribedMajorArcs (majorDenominatorCut k e X) (r*((minorParameter e X)^2/X)))ᶜ (J r) (σ r)) ≤
          (X:ℝ)^2 / (Real.log X)^e := by
  let b := e+10
  let h := frequencyLogPower e
  let u := 4*k+2*h
  let m := u+3*h+(2*e+5)+8
  have hcast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hroom := hcast.eventually (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow ((m+1:ℕ):ℝ)
    (by norm_num : (0:ℝ)<1/10))
  have hlarge := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 10000000000
  filter_upwards [hroom,hlarge,Filter.eventually_ge_atTop 2] with X hpow hlog hX
  intro R hR hRmax S hS σ J hJ
  let L := Real.log (X:ℝ)
  let B := L^b
  let H := ⌈B^2⌉₊
  let G := commonDivisorCut k e X
  let T := B^2/X
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hx₁ : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  change 10000000000 ≤ L at hlog
  have hL : 1 ≤ L := by linarith only [hlog]
  have hL₀ := zero_lt_one.trans_le hL
  have hr₁ : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hrpos := zero_lt_one.trans_le hr₁
  have hB : 1 ≤ B := one_le_pow₀ hL
  have hLB : L ≤ B := le_self_pow₀ hL (by dsimp [b]; omega)
  have hHbase : B^2 = L^(2*b) := by dsimp [B]; rw [mul_comm 2 b,pow_mul]
  have hHpos : 0 < H := Nat.ceil_pos.mpr (sq_pos_of_pos (zero_lt_one.trans_le hB))
  have hHmax : (H:ℝ) ≤ L^h := by
    have hh := (Nat.ceil_lt_add_one (sq_nonneg B)).le
    change (H:ℝ) ≤ B^2+1 at hh
    apply hh.trans
    rw [hHbase]
    change L^(2*b)+1 ≤ L^(2*b+1)
    rw [pow_succ]
    have hpow₁ := one_le_pow₀ hL (n:=2*b)
    nlinarith only [mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ L) (pow_nonneg hL₀.le (2*b)),hpow₁]
  have hGreal : L^(u+(2*e+5)+8) ≤ (G:ℝ) := Nat.le_ceil _
  have hGpos : 0 < G := Nat.ceil_pos.mpr (pow_pos hL₀ _)
  have hTn : 0 ≤ T := div_nonneg (sq_nonneg _) hx.le
  have hTl : T ≤ L^h / X := div_le_div_of_nonneg_right
    (by rw [hHbase]; exact pow_le_pow_right₀ hL (by dsimp [h,frequencyLogPower,b]; omega)) hx.le
  change (Real.log (X:ℝ))^((m+1:ℕ):ℝ) ≤ (X:ℝ)^(1/10:ℝ) at hpow
  rw [Real.rpow_natCast] at hpow
  have hRc : (R:ℝ)^3 ≤ (X:ℝ)^(9/10:ℝ) := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hRmax 3
    rw [← Real.rpow_mul_natCast hx.le] at hh
    convert hh using 2; norm_num
  have htotal : 64*(R:ℝ)^3*L^m ≤ X := calc
    _ ≤ (R:ℝ)^3*L^(m+1) := by
      rw [pow_succ L m]
      nlinarith only [mul_le_mul_of_nonneg_right (by linarith : (64:ℝ) ≤ L)
        (mul_nonneg (pow_nonneg hrpos.le 3) (pow_nonneg hL₀.le m))]
    _ ≤ (X:ℝ)^(9/10:ℝ)*(X:ℝ)^(1/10:ℝ) := mul_le_mul hRc hpow (pow_nonneg hL₀.le _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx]; norm_num
  have hmH : h ≤ m := by dsimp [m]; omega
  have hUreal : (2*R*H:ℕ) ≤ X := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    apply le_trans _ htotal
    have hr3 := le_self_pow₀ hr₁ (by decide : 3 ≠ 0)
    have hH' := hHmax.trans (pow_le_pow_right₀ hL hmH)
    gcongr; linarith
  have hnarrow : (↑(2*R:ℕ):ℝ)*T*(↑(2*R*H:ℕ):ℝ) < 1 := by
    push_cast
    calc
      _ ≤ 2*R*(L^h/X)*(2*R*L^h) := by gcongr
      _ = 4*(R:ℝ)^2 * L^(h+h)/X := by rw [pow_add]; ring
      _ < 1 := (div_lt_one hx).mpr (lt_of_lt_of_le (by
        have hrr := pow_le_pow_right₀ hr₁ (by decide : 2 ≤ 3)
        have hll := pow_le_pow_right₀ hL (show h+h ≤ m by dsimp [m]; omega)
        calc
          _ ≤ 4*(R:ℝ)^3*L^m := by gcongr
          _ < 64*(R:ℝ)^3*L^m := by gcongr; norm_num) htotal)
  have hroom' : (R:ℝ)^3*L^m ≤ X := (by
    nlinarith only [mul_nonneg (pow_nonneg hrpos.le 3) (pow_nonneg hL₀.le m)]
      : (R:ℝ)^3*L^m ≤ 64*(R:ℝ)^3*L^m).trans htotal
  have hres := resonant_dyadic_second k h (2*e+5) hR hGpos hHpos (show 0<X by omega)
    (by linarith only [hlog]) hHmax hUreal hGreal hroom' hTn hTl hnarrow S hS
  have hsize : 4*(2*(R:ℝ))^3*B^6 ≤ X := by
    apply le_trans _ htotal
    have hb₁ : b*6 ≤ m := by dsimp [m,u,h,b,frequencyLogPower]; omega
    have hh : B^6 ≤ L^m := by dsimp [B]; rw [← pow_mul]; exact pow_le_pow_right₀ hL hb₁
    calc
      _ = 32*(R:ℝ)^3 * B^6 := by ring
      _ ≤ _ := by gcongr; norm_num
  have hrX : 2*R ≤ X := (Nat.le_mul_of_pos_right _ hHpos).trans hUreal
  have hbnd := minor_dyadic_rectangle hR hGpos S (fun r hr =>
    ⟨(hS r hr).1,(Finset.mem_Icc.mp (hS r hr).1).2.trans hrX⟩) σ J hJ hB hLB hsize hres
  have hu : 0 ≤ 1+Real.log (2*(X:ℝ)) := by
    have : 0 ≤ Real.log (2*(X:ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have hu' : 1+Real.log (2*(X:ℝ)) ≤ 3*L := by
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hx.ne']
    have ht := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
    dsimp only [L]
    linarith only [ht,hL]
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ (X:ℝ)^2/L^e)
  apply hbnd.trans
  exact minor_scalar_saving e hlog hx.le hrpos hu hu'
end

section
open MeasureTheory
open scoped Classical

/-- The extra logarithmic powers pay for the divisor weight, the number of
    dyadic blocks and a prescribed amount of major-arc precision. -/
def allModuliMinorExponent (A B k w : ℕ) : ℕ := A + B + k*w + 3

def majorParameterLogPower (k e : ℕ) : ℕ :=
  commonDivisorLogPower k e + frequencyLogPower e + 1

/-- The major denominators and the rescaled major-arc width use the same
    parameters as the minor arcs. Both dominate the requested power and both
    remain bounded by a fixed logarithmic power. -/
theorem major_parameters_match_minor (A B k w : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      let L := Real.log (X : ℝ)
      let e := allModuliMinorExponent A B k w
      let Q := majorDenominatorCut k e X
      let T := (minorParameter e X)^2 / X
      let m := majorParameterLogPower k e
      L^B ≤ Real.sqrt Q ∧ L^B ≤ X*T ∧ (Q : ℝ) ≤ L^m ∧ X*T ≤ L^m := by
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  filter_upwards [hl, Filter.eventually_ge_atTop 2] with X hL₂ hX
  intro L e Q T m
  let b := e + 10
  let g := commonDivisorLogPower k e
  have hL : 2 ≤ L := hL₂
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ := zero_lt_one.trans_le hL₁
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hB : B ≤ b := by dsimp [b,e,allModuliMinorExponent]; omega
  have hpar : (minorParameter e X)^2 = L^(2*b) := by
    change (L^b)^2 = L^(2*b)
    rw [Nat.mul_comm 2 b, pow_mul]
  have hxt : (X : ℝ)*T = L^(2*b) := by
    dsimp only [T]
    rw [hpar]
    field_simp
  have hceil (i : ℕ) : (⌈L^i⌉₊ : ℝ) ≤ L^(i+1) := by
    have hh := (Nat.ceil_lt_add_one (pow_nonneg hL₀.le i)).le
    apply hh.trans
    rw [pow_succ]
    nlinarith only [one_le_pow₀ hL₁ (n:=i), mul_le_mul_of_nonneg_left hL (pow_nonneg hL₀.le i)]
  have hQ : (Q : ℝ) = (⌈L^g⌉₊ : ℝ) * (⌈L^(2*b)⌉₊ : ℝ) := by
    simp only [Q, majorDenominatorCut, commonDivisorCut, Nat.cast_mul, hpar, g, L]
  have hql : L^(2*b) ≤ (Q : ℝ) := by
    rw [hQ]
    have hleft : 1 ≤ (⌈L^g⌉₊ : ℝ) := (one_le_pow₀ hL₁).trans (Nat.le_ceil _)
    exact (Nat.le_ceil _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hleft)
  have hqu : (Q : ℝ) ≤ L^m := by
    rw [hQ]
    apply (mul_le_mul (hceil g) (hceil (2*b)) (Nat.cast_nonneg _) (pow_nonneg hL₀.le _)).trans_eq
    rw [← pow_add]
    congr 1
    dsimp [m,majorParameterLogPower,g,frequencyLogPower,b]
    omega
  have hbnd : L^B ≤ L^(2*b) := pow_le_pow_right₀ hL₁ (by omega)
  rw [hxt]
  refine ⟨Real.le_sqrt_of_sq_le ?_, hbnd, hqu, hql.trans hqu⟩
  rw [← pow_mul]
  exact (pow_le_pow_right₀ hL₁ (by omega)).trans hql

private theorem allModuliMass_nonneg (r X : ℕ) (W : Set ℝ) (J : Finset ℤ) (σ : Equiv.Perm (ZMod r)ˣ) :
    0 ≤ pairedCoeffMass r X W J σ := by
  unfold pairedCoeffMass
  split
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- All sieve moduli at the 299/1000 level, with any fixed power of their
    divisor count. The major-arc cutoff and the signal are shared across the
    dyadic blocks. Arbitrary subsets, unit matchings and frequency sets are
    allowed. -/
theorem minor_all_moduli_log_saving (A B k w : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      let e := allModuliMinorExponent A B k w
      let L := Real.log (X : ℝ)
      ∀ S : Finset ℕ, (∀ r ∈ S, 0 < r ∧ (r : ℝ) ≤ (X : ℝ)^(299/1000 : ℝ) ∧
        (r.divisors.card : ℝ) ≤ L^k) →
      ∀ (σ : ∀ r, Equiv.Perm (ZMod r)ˣ) (J : ℕ → Finset ℤ),
        (∀ r ∈ S, ((J r).card : ℝ)*r ≤ 4*X) →
        (∑ r ∈ S, (r.divisors.card : ℝ)^w * pairedCoeffMass r X
            (prescribedMajorArcs (majorDenominatorCut k e X) (r*((minorParameter e X)^2/X)))ᶜ
            (J r) (σ r)) ≤ (X : ℝ)^2 / L^A := by
  let e := allModuliMinorExponent A B k w
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 5
  filter_upwards [minor_dyadic_log_saving k e, hl, Filter.eventually_ge_atTop 2] with X hdyad hLbig hX
  intro _ L S hS σ J hJ
  have hL : 5 ≤ L := hLbig
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ := zero_lt_one.trans_le hL₁
  have hx₁ : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hXpos : 0 < X := by omega
  have h299 : (X : ℝ)^(299/1000 : ℝ) ≤ (X : ℝ)^(3/10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
  have h299' : (X : ℝ)^(299/1000 : ℝ) ≤ X := by
    exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num : (299/1000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  let M := fun r : ℕ => pairedCoeffMass r X
    (prescribedMajorArcs (majorDenominatorCut k e X) (r*((minorParameter e X)^2/X)))ᶜ (J r) (σ r)
  have hm (r : ℕ) : 0 ≤ M r := allModuliMass_nonneg ..
  let I := Finset.range (Nat.log 2 X + 1)
  have hmap (r : ℕ) (hr : r ∈ S) : Nat.log 2 r ∈ I := by
    have hle : (r : ℝ) ≤ X := (hS r hr).2.1.trans h299'
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (by exact_mod_cast hle : r ≤ X)))
  have hlen : (I.card : ℝ) ≤ L^2 := by
    have hlog := resonant_nat_log_le hXpos le_rfl
    change (Nat.log 2 X : ℝ) ≤ 2*L at hlog
    rw [show I.card = Nat.log 2 X + 1 by simp [I], Nat.cast_add, Nat.cast_one]
    nlinarith only [hlog, hL, sq_nonneg (L-2)]
  let S' := fun i : ℕ => S.filter (fun r => Nat.log 2 r = i)
  have heach (i : ℕ) : (∑ r ∈ S' i, (r.divisors.card : ℝ)^w * M r) ≤ L^(k*w) * ((X : ℝ)^2/L^e) := by
    by_cases hne : (S' i).Nonempty
    · obtain ⟨r₀, hr₀⟩ := hne
      obtain ⟨hr₀S, hi₀⟩ := Finset.mem_filter.mp hr₀
      let R := 2^i
      have hR : 0 < R := Nat.two_pow_pos i
      have hlo : R ≤ r₀ := by simpa only [R, ← hi₀] using Nat.pow_log_le_self 2 (hS r₀ hr₀S).1.ne'
      have hRmax : (R : ℝ) ≤ (X : ℝ)^(3/10:ℝ) :=
        (by exact_mod_cast hlo : (R : ℝ) ≤ r₀).trans ((hS r₀ hr₀S).2.1.trans h299)
      have hband (r : ℕ) (hr : r ∈ S' i) : r ∈ Finset.Icc R (2*R) ∧ (r.divisors.card : ℝ) ≤ L^k := by
        obtain ⟨hrS, hi⟩ := Finset.mem_filter.mp hr
        have hl := Nat.pow_log_le_self 2 (hS r hrS).1.ne'
        have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
        rw [hi] at hl hh
        rw [pow_succ'] at hh
        exact ⟨Finset.mem_Icc.mpr ⟨hl,hh.le⟩, (hS r hrS).2.2⟩
      have hb := hdyad R hR hRmax (S' i) hband σ J (fun r hr => hJ r (Finset.mem_filter.mp hr).1)
      calc
        _ ≤ ∑ r ∈ S' i, L^(k*w) * M r := by
          apply Finset.sum_le_sum
          intro r hr
          rw [pow_mul]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (hband r hr).2 w) (hm r)
        _ = L^(k*w) * ∑ r ∈ S' i, M r := (Finset.mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (pow_nonneg hL₀.le _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  change (∑ r ∈ S, (r.divisors.card : ℝ)^w * M r) ≤ _
  calc
    _ = ∑ i ∈ I, ∑ r ∈ S' i, (r.divisors.card : ℝ)^w * M r :=
      (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ _i ∈ I, L^(k*w) * ((X : ℝ)^2/L^e) := Finset.sum_le_sum (fun i _ => heach i)
    _ ≤ L^2 * (L^(k*w) * ((X : ℝ)^2/L^e)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hlen (by positivity)
    _ ≤ (X : ℝ)^2 / L^A := by
      have hx : 0 ≤ (X : ℝ)^2 := sq_nonneg _
      have hle : L^(2+k*w+A) ≤ L^e := pow_le_pow_right₀ hL₁ (by dsimp [e, allModuliMinorExponent]; omega)
      rw [le_div_iff₀ (pow_pos hL₀ _)]
      calc
        _ = (X : ℝ)^2 * L^(2+k*w+A) / L^e := by rw [pow_add,pow_add]; ring
        _ ≤ (X : ℝ)^2 := (div_le_iff₀ (pow_pos hL₀ e)).mpr (mul_le_mul_of_nonneg_left hle hx)
end

section
open scoped Classical

/-- The integer Fourier indices for compressed targets up to X. -/
def minorTargetFrequencies (X r : ℕ) : Finset ℤ :=
  (Finset.range (X / r + 1)).image Int.ofNat

theorem minorTargetFrequencies_card {X r : ℕ} (hr : r ≤ X) :
    ((minorTargetFrequencies X r).card : ℝ)*r ≤ 4*X := by
  have hcard : (minorTargetFrequencies X r).card ≤ X / r + 1 :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  have hsize : (minorTargetFrequencies X r).card * r ≤ 4 * X := calc
    _ ≤ (X / r + 1) * r := Nat.mul_le_mul_right r hcard
    _ = (X / r) * r + r := by ring
    _ ≤ X + X := Nat.add_le_add (Nat.div_mul_le_self ..) hr
    _ ≤ _ := by omega
  exact_mod_cast hsize

/-- On an odd modulus this permutation sends a unit a to the inverse of
    minus two times a. -/
noncomputable def quadraticShiftMatching (r : ℕ) : Equiv.Perm (ZMod r)ˣ :=
  if hr : Odd r then matchingPartner (minus_two_unit_of_odd hr).unit else Equiv.refl _

theorem quadraticShiftMatching_of_odd {r : ℕ} (hr : Odd r) :
    quadraticShiftMatching r = matchingPartner (minus_two_unit_of_odd hr).unit := by
  simp only [quadraticShiftMatching, dite_eq_left hr]

noncomputable def typicalSquarefreeShiftModuli (X k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊(X : ℝ)^(299/1000:ℝ)⌋₊).filter
    (fun r => Squarefree r ∧ Odd r ∧ (r.divisors.card : ℝ) ≤ (Real.log X)^k)

/-- A single common Q and T serve both arcs, with arbitrary savings on the
    divisor-weighted minor coefficients of the actual inverse matching. -/
theorem matched_minor_sum_and_parameters (A B k : ℕ) :
    ∃ m : ℕ, ∀ᶠ X : ℕ in Filter.atTop,
      let L := Real.log (X : ℝ)
      let e := allModuliMinorExponent A B k 1
      let Q := majorDenominatorCut k e X
      let T := (minorParameter e X)^2/X
      L^B ≤ Real.sqrt Q ∧ L^B ≤ X*T ∧ (Q : ℝ) ≤ L^m ∧ X*T ≤ L^m ∧
      (∑ r ∈ typicalSquarefreeShiftModuli X k, (r.divisors.card : ℝ) * pairedCoeffMass r X
          (prescribedMajorArcs Q (r*T))ᶜ (minorTargetFrequencies X r) (quadraticShiftMatching r)) ≤
            (X : ℝ)^2/L^A := by
  let e := allModuliMinorExponent A B k 1
  refine ⟨majorParameterLogPower k e, ?_⟩
  filter_upwards [major_parameters_match_minor A B k 1, minor_all_moduli_log_saving A B k 1,
    Filter.eventually_ge_atTop 2] with X hparams hminor hX
  intro L _ Q T
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hparams
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  let S := typicalSquarefreeShiftModuli X k
  have hs (r : ℕ) (hr : r ∈ S) :
      0 < r ∧ (r : ℝ) ≤ (X : ℝ)^(299/1000:ℝ) ∧ (r.divisors.card : ℝ) ≤ L^k := by
    obtain ⟨hrI, _, _, hτ⟩ := Finset.mem_filter.mp hr
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hrI
    exact ⟨hl,(Nat.le_floor_iff (by positivity)).mp hu,hτ⟩
  have hx₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hxpow : (X : ℝ)^(299/1000:ℝ) ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num : (299/1000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hJ (r : ℕ) (hr : r ∈ S) : ((minorTargetFrequencies X r).card : ℝ)*r ≤ 4*X := by
    apply minorTargetFrequencies_card
    exact_mod_cast (hs r hr).2.1.trans hxpow
  simpa only [pow_one] using hminor S hs quadraticShiftMatching (minorTargetFrequencies X) hJ
end

end

/-! ## The major-arc discrepancy on the quadratic root classes -/

section

open scoped Classical

noncomputable def typicalModuli (X k : ℕ) : Finset ℕ :=
  (distributionModuli ⌊(X:ℝ)^(299/1000:ℝ)⌋₊).filter (fun r => (r.divisors.card : ℝ) ≤ (Real.log X)^k)

def majorIndex (r n : ℕ) (b : ZMod r) : ℕ :=
  (n - b.val - (((n:ZMod r)-b).val))/r

noncomputable def majorRootMass (X r Q : ℕ) (T : ℝ) : ℝ :=
  if h : r = 0 then 0 else
    let : NeZero r := ⟨h⟩
    ∑ n ∈ (Finset.Ioo (X/2) X).filter (fun n => 6 ∣ n), ∑ b ∈ roots r n,
      ‖matchedMajorIntegral r X Q (majorIndex r n b) b ((n:ZMod r)-b) (r*T) -
        (((n:ℝ)*finiteSingular X 1 n / quadraticPsi n r : ℝ) : ℂ)‖

theorem reconstruct_major_index {r n : ℕ} [NeZero r] (hbound : 2*r ≤ n) (b : ZMod r) :
    r*(majorIndex r n b)+b.val+((n:ZMod r)-b).val = n := by
  let c := (n:ZMod r)-b
  have hbc : b.val+c.val ≤ n := by have h₁ := b.val_lt; have h₂ := c.val_lt; omega
  have hmod : Nat.ModEq r (b.val+c.val) n := (ZMod.natCast_eq_natCast_iff ..).mp (by
    rw [Nat.cast_add, ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]; dsimp [c]; abel)
  have hdiv := (Nat.modEq_iff_dvd' hbc).mp hmod
  change r*((n - b.val - c.val)/r) + b.val+c.val=n
  rw [Nat.sub_sub,Nat.mul_div_cancel' hdiv,add_assoc,Nat.sub_add_cancel hbc]

private theorem individual_major_root_bound {r X Q n : ℕ} [NeZero r] (hs : Squarefree r) (ho : ¬2 ∣ r)
    (hNr : 2*r ≤ n) (hnX : n ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X) (T : ℝ) (hT : 0 < T)
    (hsep : 2*((r:ℝ)*T) < 1/(Q:ℝ)^2) (E : ℕ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hAP : ∀ q ∈ Finset.Icc 1 Q, progressionPrefixEstimate mangoldtC (2*X) (r*q) (E (r*q)))
    (b : ZMod r) (hb : b ∈ roots r n) :
    ‖matchedMajorIntegral r X Q (majorIndex r n b) b ((n:ZMod r)-b) (r*T) -
      (((n:ℝ)*finiteSingular X 1 n / quadraticPsi n r : ℝ) : ℂ)‖ ≤
      (∑ q ∈ Finset.Icc 1 Q, q * majorArcError r X q (r*T) (E (r*q))) +
        (r.divisors.card:ℝ)^2 * (1+2*singularTailConstant) * (n.divisors.card:ℝ)^2 *
          (2/(r*T)+((X/r:ℕ):ℝ)/Real.sqrt Q+3) := by
  let c := (n:ZMod r)-b
  let H := majorIndex r n b
  have hN : r*H+b.val+c.val = n := reconstruct_major_index hNr b
  have hH : H ≤ X/r := Nat.div_le_div_right (le_trans (Nat.sub_le ..) ((Nat.sub_le ..).trans hnX))
  have hrr : r ≤ X := (by omega : r ≤ 2*r).trans (hNr.trans hnX)
  have hnp : n ≠ 0 := by have := NeZero.pos r; omega
  obtain ⟨⟨u,hu⟩, ⟨v,hv⟩⟩ := units_of_root hb
  have hrp : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
  have hd := mul_pos hrp hT
  have hd' : (r:ℝ)*T ≤ 1/2 := by
    have hq₁ : (1:ℝ) ≤ Q := by exact_mod_cast hQ
    have h₁ : (1:ℝ)/(Q:ℝ)^2 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hq₁)
    linarith
  have hmain := major_integral_to_truncated_series hrr hQ u v H _ hd.le hsep E hE hAP
  dsimp only at hmain
  change (v : ZMod r) = c at hv
  rw [hu,hv,hN] at hmain
  have hm := major_model_replacement hs ho hrr hQ hQX hH b c _ hd hd' (hN ▸ hnp)
  dsimp only at hm
  rw [hN] at hm
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hmain hm)

theorem majorRootMass_le {r X Q : ℕ} [NeZero r] (hs : Squarefree r) (ho : ¬2 ∣ r)
    (hrX : 4*r ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X) (T : ℝ) (hT : 0 < T)
    (hsep : 2*((r:ℝ)*T) < 1/(Q:ℝ)^2) (E : ℕ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hAP : ∀ q ∈ Finset.Icc 1 Q, progressionPrefixEstimate mangoldtC (2*X) (r*q) (E (r*q))) :
    majorRootMass X r Q T ≤ (X:ℝ)*r.divisors.card*
      (∑ q ∈ Finset.Icc 1 Q, q*majorArcError r X q (r*T) (E (r*q))) +
      (r.divisors.card:ℝ)^3*(1+2*singularTailConstant)*
        (2/(r*T)+((X/r:ℕ):ℝ)/Real.sqrt Q+3) * (X*(1+Real.log X)^3) := by
  let I := (Finset.Ioo (X/2) X).filter (fun n => 6 ∣ n)
  let A := ∑ q ∈ Finset.Icc 1 Q, q*majorArcError r X q (r*T) (E (r*q))
  let B := (r.divisors.card:ℝ)^2*(1+2*singularTailConstant)*(2/(r*T)+((X/r:ℕ):ℝ)/Real.sqrt Q+3)
  let τ := fun n : ℕ => (n.divisors.card:ℝ)
  have hx : 0 < X := by have := NeZero.pos r; omega
  have hlog₂ : 0 ≤ Real.log (2*(X:ℝ)) := Real.log_nonneg (by
    have hh : (1:ℝ) ≤ X := by exact_mod_cast hx
    linarith only [hh])
  have hlog := Real.log_natCast_nonneg X
  have hA : 0 ≤ A := Finset.sum_nonneg fun q _ => by
    have he := hE (r*q)
    dsimp [majorArcError]
    positivity
  have hC : 0 < singularTailConstant := Real.exp_pos _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsub : I ⊆ Finset.Ioc 0 X := by
    intro n hn
    have h := Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Ioc.mpr ⟨by omega,h.2.le⟩
  have hcard : I.card ≤ X := (Finset.card_le_card hsub).trans (by simp)
  have hrow : ∀ n ∈ I, (∑ b ∈ roots r n,
      ‖matchedMajorIntegral r X Q (majorIndex r n b) b ((n:ZMod r)-b) (r*T) -
       (((n:ℝ)*finiteSingular X 1 n / quadraticPsi n r : ℝ) : ℂ)‖) ≤ τ r * (A+B*(τ n)^2) := by
    intro n hn
    have hi := Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1
    have hNr : 2*r ≤ n := by omega
    calc
      _ ≤ ∑ _b ∈ roots r n, (A+B*(τ n)^2) := by
        apply Finset.sum_le_sum
        intro b hb
        apply (individual_major_root_bound hs ho hNr hi.2.le hQ hQX T hT hsep E hE hAP b hb).trans_eq
        dsimp only [A,B,τ]
        ring
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have hcount : ((roots r n).card : ℝ) ≤ r.divisors.card := by exact_mod_cast card_roots_le_divisors r n hs
        exact mul_le_mul_of_nonneg_right hcount (by positivity)
  rw [majorRootMass,dite_eq_right (NeZero.ne r)]
  apply (Finset.sum_le_sum hrow).trans
  have hmoment := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => sq_nonneg (τ n))).trans (OAI.Problem337.DivisorSquareMean.sum_card_divisors_sq_le_log X)
  calc
    _ = I.card*(τ r)*A + (τ r*B)*(∑ n ∈ I, (τ n)^2) := by
      simp only [mul_add,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.mul_sum]
      ring
    _ ≤ (X:ℝ)*τ r*A + (τ r*B)*(X*(1+Real.log X)^3) := by
      apply add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (Nat.cast_nonneg _)) hA) (mul_le_mul_of_nonneg_left hmoment (mul_nonneg (Nat.cast_nonneg _) hB))
    _ = _ := by dsimp only [A,B,τ]; ring

end

/-! ## Matched coefficients for the actual Goldbach remainder -/

section

open MeasureTheory
open scoped Classical

def classFrequency (n r : ℕ) (b c : ZMod r) : ℕ := (n-b.val-c.val)/r

theorem classFrequency_recovers {n r : ℕ} [NeZero r] (b c : ZMod r)
    (hlarge : 2*r ≤ n) (hn : (n : ZMod r) = b+c) :
    n = r * classFrequency n r b c + b.val + c.val := by
  have hl : b.val + c.val ≤ n := by have := b.val_lt; have := c.val_lt; omega
  have hm : b.val+c.val ≡ n [MOD r] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simp [hn])
  have hd := (Nat.modEq_iff_dvd' hl).mp hm
  unfold classFrequency
  rw [Nat.sub_sub, Nat.mul_div_cancel' hd]
  omega

theorem matched_fibers_frequency_sum {X r : ℕ} [NeZero r]
    (c : (ZMod r)ˣ) (hc : (c : ZMod r) = -2) (I : Finset ℕ)
    (hI : ∀ n ∈ I, 2*r ≤ n ∧ n ≤ X)
    (J : Finset ℤ) (hJ : ∀ h : ℕ, h ≤ X/r → (h : ℤ) ∈ J)
    (F : ZMod r → ZMod r → ℤ → ℝ) (hF : ∀ a b h, 0 ≤ F a b h) :
    (∑ n ∈ I, ∑ x ∈ roots r n, F x (n-x) (classFrequency n r x (n-x))) ≤
      ∑ a : (ZMod r)ˣ, ∑ h ∈ J, F a (matchingPartner c a) h := by
  let E := fun (n : ℕ) (x : ZMod r) => F x (n-x) (classFrequency n r x (n-x))
  have hrow (n : ℕ) : 0 ≤ ∑ x ∈ roots r n, E n x :=
    Finset.sum_nonneg fun _ _ => hF ..
  have hroot := sum_root_errors_le_matched c hc I E
  simp_rw [abs_of_nonneg (hrow _)] at hroot
  apply hroot.trans
  apply Finset.sum_le_sum
  intro a _
  let b : ZMod r := (matchingPartner c a : (ZMod r)ˣ)
  let T := I.filter (fun n : ℕ => (n : ZMod r) = a+b)
  let l := fun n : ℕ => (classFrequency n r a b : ℤ)
  have hre (n : ℕ) (hn : n ∈ T) : n = r*classFrequency n r a b + (a : ZMod r).val + b.val :=
    classFrequency_recovers _ _ (hI n (Finset.mem_filter.mp hn).1).1 (Finset.mem_filter.mp hn).2
  have inj : Set.InjOn l (T : Set ℕ) := by
    intro m hm n hn he
    have hh := Int.ofNat_inj.mp he
    exact (hre m hm).trans ((congrArg (fun k : ℕ => r*k+(a:ZMod r).val+b.val) hh).trans (hre n hn).symm)
  have hsub : T.image l ⊆ J := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
    apply hJ
    exact Nat.div_le_div_right ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (hI n (Finset.mem_filter.mp hn).1).2))
  calc
    (∑ n ∈ T, |E n a|) = ∑ j ∈ T.image l, F a b j := by
      rw [Finset.sum_image inj]
      apply Finset.sum_congr rfl
      intro n hn
      have hn' : (n:ZMod r) - a = b := by rw [(Finset.mem_filter.mp hn).2]; abel
      dsimp only [E,l]
      rw [hn',abs_of_nonneg (hF ..)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hF ..

theorem prime_row_remainder_le_classes {X n r : ℕ} [NeZero r] (hx : 1 ≤ X) (hn : n ≤ X)
    (hs : Squarefree r) (M : ℝ) :
    |shiftedRemainder (goldbachPrimePairs n) (goldbachPairWeight n) n M r| ≤
      4*Real.sqrt X*(Real.log X)^2 +
        ∑ b ∈ roots r n, |mangoldtClass n r b - M / quadraticPsi n r| := by
  let I := Finset.range (n+1)
  let P := quadraticSieveRow I n r
  have hset : P.filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p)) =
      quadraticSieveRow (goldbachPrimePairs n) n r := by
    ext p
    simp [P,I,quadraticSieveRow,goldbachPrimePairs,and_assoc,and_left_comm,and_comm]
  have hpow := prime_power_pair_error hx hn P (Finset.filter_subset _ _)
  rw [hset, abs_sub_comm] at hpow
  have hcod : I.filter (fun p : ℕ => (p:ZMod r) ∈ roots r n) = P := by
    apply Finset.filter_congr
    intro p hp
    have hp' := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
    rw [mem_roots, ← ZMod.natCast_eq_zero_iff]
    simp [shift,shiftedProductValue,Nat.cast_sub hp']
  have hsum := Finset.sum_fiberwise_eq_sum_filter I (roots r n) (fun p : ℕ => (p : ZMod r)) (mangoldtPairWeight n)
  rw [hcod] at hsum
  have model : quadraticDensity n r * M = (roots r n).card * (M / quadraticPsi n r) := by
    rw [quadraticDensity_squarefree n r hs, quadraticRootCount_of_ne_zero]
    ring
  change |(∑ p ∈ quadraticSieveRow (goldbachPrimePairs n) n r, goldbachPairWeight n p) - _| ≤ _
  apply (abs_sub_le _ (∑ p ∈ P, mangoldtPairWeight n p) _).trans
  apply add_le_add hpow
  change |(∑ p ∈ P, mangoldtPairWeight n p) - quadraticDensity n r * M| ≤ _
  rw [← hsum, model]
  have h := Finset.abs_sum_le_sum_abs (fun b => mangoldtClass n r b - M / quadraticPsi n r) (roots r n)
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, I, mangoldtClass] using h

theorem coefficient_major_minor_split (X r Q H : ℕ) (b c : ZMod r) (w : ℝ)
    (hm : MeasurableSet (prescribedMajorArcs Q w)) :
    fourierCoeffOn zero_lt_one (fun t => progressionMangoldtSum r X b t * progressionMangoldtSum r X c t) (H:ℤ) =
      matchedMajorIntegral r X Q H b c w +
      fourierCoeffOn zero_lt_one ((prescribedMajorArcs Q w)ᶜ.indicator
        (fun t => progressionMangoldtSum r X b t * progressionMangoldtSum r X c t)) (H:ℤ) := by
  let W := prescribedMajorArcs Q w
  let F := fun t : ℝ => progressionMangoldtSum r X b t * progressionMangoldtSum r X c t
  let f := fun t => F t * abelE (-(H:ℝ)*t)
  have he := abel_coefficient_on Set.univ F (H:ℤ)
  simp only [Set.indicator_univ, Int.cast_natCast] at he
  rw [he, matchedMajorIntegral, abel_coefficient_on, Int.cast_natCast]
  have hf : Continuous f := ((continuous_progression_mangoldt_sum r X b).mul
    (continuous_progression_mangoldt_sum r X c)).mul
      (Conjectures.Goldbach.AnalyticLargeSieve_aux.continuous_Ex.comp (continuous_const.mul continuous_id))
  change (∫ t in (0:ℝ)..1, f t) = (∫ t in (0:ℝ)..1, W.indicator f t) + ∫ t in (0:ℝ)..1, Wᶜ.indicator f t
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [integral_indicator hm, integral_indicator hm.compl]
  exact (integral_add_compl hm ((hf.intervalIntegrable (μ:=volume) 0 1).1)).symm

theorem individual_root_remainder {X n r Q : ℕ} [NeZero r] (hX : 0 < X) (hn : n < X)
    (hrn : 2*r ≤ n) (hs : Squarefree r) (M w : ℝ) (hm : MeasurableSet (prescribedMajorArcs Q w)) :
    |shiftedRemainder (goldbachPrimePairs n) (goldbachPairWeight n) n M r| ≤
      4*Real.sqrt X*(Real.log X)^2 +
      (∑ a ∈ roots r n, ‖matchedMajorIntegral r X Q (classFrequency n r a (n-a)) a (n-a) w -
        ((M / quadraticPsi n r : ℝ) : ℂ)‖) +
      ∑ a ∈ roots r n, ‖fourierCoeffOn zero_lt_one ((prescribedMajorArcs Q w)ᶜ.indicator
        (fun t => progressionMangoldtSum r X a t * progressionMangoldtSum r X (n-a) t))
        (classFrequency n r a (n-a):ℤ)‖ := by
  have hc (a : ZMod r) : (n:ZMod r) = a + (n-a) := by abel
  apply (prime_row_remainder_le_classes hX hn.le hs M).trans
  rw [add_assoc, ← Finset.sum_add_distrib]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro a _
  let c := (n:ZMod r)-a
  let H := classFrequency n r a c
  have hre := classFrequency_recovers a c hrn (hc a)
  have hco := full_progression_coefficient (X:=X) (H:=H) a c hre hn
  have hsplit := coefficient_major_minor_split X r Q H a c w hm
  rw [hco] at hsplit
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,hsplit]
  convert (norm_add_le (matchedMajorIntegral r X Q H a c w - ((M / quadraticPsi n r : ℝ):ℂ))
    (fourierCoeffOn zero_lt_one ((prescribedMajorArcs Q w)ᶜ.indicator
      (fun t => progressionMangoldtSum r X a t * progressionMangoldtSum r X c t)) (H:ℤ))) using 1
  congr 1
  ring

end

/-! ## Uniform weighted major-arc summation -/

section

section

private theorem major_natLog_bound {X : ℕ} (hX : 2 ≤ X) :
    (Nat.log 2 (2 * X) : ℝ) ≤ 4 * Real.log X := by
  have hlog2 : 1 / 2 < Real.log (2 : ℝ) := by linarith only [Real.log_two_gt_d9]
  have hlog : Real.log (2 : ℝ) ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hpow : (2 : ℝ) ^ Nat.log 2 (2 * X) ≤ 2 * X := by
    exact_mod_cast Nat.pow_log_le_self 2 (show 2 * X ≠ 0 by omega)
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_mul (by norm_num) (by exact_mod_cast (show X ≠ 0 by omega))] at h
  nlinarith only [h, hlog, mul_le_mul_of_nonneg_left hlog2.le
    (Nat.cast_nonneg (Nat.log 2 (2 * X)) : 0 ≤ (Nat.log 2 (2 * X) : ℝ))]

/-- One major-arc row after the nonunit residue correction in the prime number theorem. -/
theorem major_arc_row_saving {r X q k m : ℕ} {T E : ℝ} (hX : 2 ≤ X)
    (hL : 1 ≤ Real.log X) (hr : 0 < r) (hrX : r ≤ X) (hrq : r * q ≤ X)
    (hτ : (r.divisors.card : ℝ) ≤ (Real.log X) ^ k)
    (hq : (q : ℝ) ≤ (Real.log X) ^ m) (hT : 0 ≤ T) (hXT : (X : ℝ) * T ≤ (Real.log X) ^ m)
    (hE : 0 ≤ E) :
    q * majorArcError r X q (r * T) (E + Nat.log 2 (2 * X) * Real.log (r * q : ℕ)) ≤
      4096 * (Real.log X) ^ (4 * m + k + 3) * (1 + E) := by
  let L := Real.log X
  let P := L ^ m
  let U := L ^ k
  let N : ℝ := (X / r : ℕ)
  let τ : ℝ := r.divisors.card
  let EE := E + Nat.log 2 (2 * X) * Real.log (r * q : ℕ)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hP : 1 ≤ P := one_le_pow₀ hL
  have hU : 1 ≤ U := one_le_pow₀ hL
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hPr : 0 ≤ P := zero_le_one.trans hP
  have hUr : 0 ≤ U := zero_le_one.trans hU
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hrR : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hNmul : N * r ≤ (X : ℝ) := by
    dsimp only [N]
    exact_mod_cast Nat.div_mul_le_self X r
  have hM : N * (r * T) ≤ P := (show N * (r * T) = (N*r)*T by ring).trans_le
    ((mul_le_mul_of_nonneg_right hNmul hT).trans hXT)
  have hMN : (r * T) * (N + 1) ≤ 2 * P := by
    have hrXT := mul_le_mul_of_nonneg_right (by exact_mod_cast hrX : (r : ℝ) ≤ X) hT
    nlinarith only [hM, hrXT.trans hXT]
  have hTL : L + τ ≤ 2 * U * L := by
    have hτ' : τ ≤ U := hτ
    nlinarith only [hτ', mul_le_mul_of_nonneg_left hL hUr, mul_le_mul_of_nonneg_right hU hLp.le]
  have hlog2 : Real.log (2 * (X : ℝ)) ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (show X ≠ 0 by omega))]
    linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hX : (2 : ℝ) ≤ X)]
  have hlrq : Real.log (r * q : ℕ) ≤ L := by
    by_cases h0 : r * q = 0
    · simp [h0, hLp.le]
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast hrq)
  have hlnat := major_natLog_bound hX
  have hnon : 0 ≤ Nat.log 2 (2 * X) * Real.log (r * q : ℕ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hEE : EE ≤ 4 * L ^ 2 * (1 + E) := by
    dsimp only [EE]
    have hprod := mul_le_mul hlnat hlrq (Real.log_natCast_nonneg _) (by positivity : 0 ≤ 4 * L)
    nlinarith only [hprod, mul_le_mul_of_nonneg_right hL2 hE, hE]
  have hω : 1 + 2 * Real.pi * N * (r * T) ≤ 9 * P := by
    have hmul := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 2 * Real.pi)
    have hπ := mul_le_mul_of_nonneg_right (le_of_lt Real.pi_lt_four) hPr
    nlinarith only [hmul, hπ, hP]
  have hwr : 0 ≤ 1 + 2 * Real.pi * N * (r * T) := by positivity
  have hsum : 2 * Real.log (2 * (X : ℝ)) + q * (2 * EE) * (1+2*Real.pi*N*(r*T)) ≤
      76 * P ^ 2 * L ^ 2 * (1 + E) := by
    have h0 : L ≤ P ^ 2 * L ^ 2 * (1 + E) := calc
      L ≤ L ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hL hLp.le]
      _ ≤ P ^ 2 * L ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hP)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
    have h1 : q * (2 * EE) * (1+2*Real.pi*N*(r*T)) ≤
        P * (2 * (4 * L ^ 2 * (1 + E))) * (9 * P) := by
      have hEE0 : 0 ≤ EE := add_nonneg hE hnon
      exact mul_le_mul (mul_le_mul hq (mul_le_mul_of_nonneg_left hEE (by norm_num))
        (by positivity) hPr) hω hwr (by positivity)
    nlinarith only [hlog2, h0, h1]
  change q * (4*(r*T)*(N+1)*(L+τ)*(2*Real.log (2*(X:ℝ)) + q*(2*EE)*(1+2*Real.pi*N*(r*T)))) ≤ _
  have htau0 : 0 ≤ τ := Nat.cast_nonneg _
  have hEE0 : 0 ≤ EE := add_nonneg hE hnon
  have hlog0 : 0 ≤ Real.log (2*(X:ℝ)) := Real.log_nonneg (by
    have : (2:ℝ) ≤ X := by exact_mod_cast hX
    linarith)
  have hfac : 0 ≤ 2*Real.log (2*(X:ℝ)) + q*(2*EE)*(1+2*Real.pi*N*(r*T)) := by positivity
  calc
    _ = q * (4*((r*T)*(N+1))*(L+τ)*(2*Real.log (2*(X:ℝ)) + q*(2*EE)*(1+2*Real.pi*N*(r*T)))) := by ring
    _ ≤ P * (4*(2*P)*(2*U*L)*(76*P^2*L^2*(1+E))) :=
      mul_le_mul hq (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hMN (by norm_num))
        hTL (by positivity) (by positivity)) hsum hfac (by positivity)) (by positivity) hPr
    _ = 1216 * L ^ (4*m+k+3) * (1+E) := by
      dsimp only [P, U]
      rw [pow_add, pow_add, pow_mul]
      ring
    _ ≤ _ := by gcongr; norm_num

/-- Injecting a row modulus into its product with a fixed positive frequency
    denominator bounds the full twofold sum by the one-variable BV sum. -/
theorem major_multiple_sum {D Q : ℕ} (R : Finset ℕ) (hR : R ⊆ Finset.Icc 1 D)
    (E : ℕ → ℝ) (hE : ∀ n, 0 ≤ E n) :
    (∑ r ∈ R, ∑ q ∈ Finset.Icc 1 Q, (1 + E (r*q))) ≤
      (Q : ℝ) * (D + ∑ d ∈ Finset.Icc 1 (D*Q), E d) := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, ((D : ℝ) + ∑ d ∈ Finset.Icc 1 (D*Q), E d) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hq₁, hqQ⟩ := Finset.mem_Icc.mp hq
      have hs : R.image (fun r => r*q) ⊆ Finset.Icc 1 (D*Q) := by
        intro d hd
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨hr₁, hrD⟩ := Finset.mem_Icc.mp (hR hr)
        exact Finset.mem_Icc.mpr ⟨by exact Nat.mul_pos hr₁ hq₁, Nat.mul_le_mul hrD hqQ⟩
      have he : (∑ r ∈ R, E (r*q)) ≤ ∑ d ∈ Finset.Icc 1 (D*Q), E d := by
        rw [← Finset.sum_image (f := E) (fun a _ b _ he => Nat.mul_right_cancel hq₁ he)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => hE d)
      have hc : (R.card : ℝ) ≤ D := by exact_mod_cast (Finset.card_le_card hR).trans_eq (by simp)
      simpa [Finset.sum_add_distrib] using add_le_add hc he
    _ = _ := by simp [mul_add]

theorem major_reciprocal_sum {D : ℕ} (R : Finset ℕ) (hR : R ⊆ Finset.Icc 1 D) :
    (∑ r ∈ R, (1 : ℝ) / r) ≤ 1 + Real.log D := by
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 D, (1 : ℝ) / r :=
      Finset.sum_le_sum_of_subset_of_nonneg hR (fun r _ _ => by positivity)
    _ = (harmonic D : ℝ) := by simp [harmonic_eq_sum_Icc, one_div]
    _ ≤ _ := harmonic_le_one_add_log D

private theorem major_weighted_row {X r Q k m : ℕ} {T S : ℝ} {E : ℕ → ℝ} (hE : ∀ d, 0 ≤ E d)
    (hX : 2 ≤ X) (hL : 1 ≤ Real.log X) (hr : 0 < r) (hrX : r ≤ X)
    (hrQX : r * Q ≤ X) (hτ : (r.divisors.card : ℝ) ≤ (Real.log X) ^ k)
    (hT : 0 < T) (hQ : 0 < Q) (hQm : (Q : ℝ) ≤ (Real.log X)^m)
    (hXT : (X : ℝ) * T ≤ (Real.log X)^m)
    (hrow : S ≤ (X:ℝ)*r.divisors.card*
      (∑ q ∈ Finset.Icc 1 Q, q*majorArcError r X q (r*T)
        (E (r*q) + Nat.log 2 (2*X) * Real.log (r*q : ℕ))) +
      (r.divisors.card:ℝ)^3*(1+2*singularTailConstant)*
        (2/(r*T)+((X/r:ℕ):ℝ)/Real.sqrt Q+3) * (X*(1+Real.log X)^3)) :
    (r.divisors.card : ℝ)*S ≤
      ((X:ℝ) * (Real.log X)^(2*k) * (4096 * (Real.log X)^(4*m+k+3))) *
        (∑ q ∈ Finset.Icc 1 Q, (1+E (r*q))) +
      ((Real.log X)^(4*k)*(1+2*singularTailConstant)*(X*(1+Real.log X)^3)) *
        ((2/T+(X:ℝ)/Real.sqrt Q)*(1/(r:ℝ))+3) := by
  let L := Real.log X
  let τ : ℝ := r.divisors.card
  let U := L ^ k
  let G := 4096 * L ^ (4*m+k+3)
  let H := 1 + 2 * singularTailConstant
  let Z := (X:ℝ) * (1+L)^3
  let row (q : ℕ) : ℝ := q*majorArcError r X q (r*T)
    (E (r*q) + Nat.log 2 (2*X) * Real.log (r*q : ℕ))
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hτ0 : 0 ≤ τ := Nat.cast_nonneg _
  have hrp : 0 < (r : ℝ) := by exact_mod_cast hr
  have hQp : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hsqp := Real.sqrt_pos_of_pos hQp
  have hH : 0 ≤ H := by dsimp only [H]; positivity [show 0 < singularTailConstant from Real.exp_pos _]
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hposrow : 0 ≤ ∑ q ∈ Finset.Icc 1 Q, row q := by
    apply Finset.sum_nonneg
    intro q _
    have he := hE (r*q)
    have hle := Real.log_natCast_nonneg (r*q)
    have hl := Real.log_natCast_nonneg X
    have h2x : 0 ≤ Real.log (2*(X:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*X by omega))
    dsimp only [row,majorArcError]
    positivity
  have bound : (∑ q ∈ Finset.Icc 1 Q, row q) ≤ G * ∑ q ∈ Finset.Icc 1 Q, (1+E (r*q)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hqm := (Finset.mem_Icc.mp hq).2
    exact major_arc_row_saving hX hL hr hrX ((Nat.mul_le_mul_left r hqm).trans hrQX) hτ
      ((by exact_mod_cast hqm : (q:ℝ) ≤ Q).trans hQm) hT.le hXT (hE _)
  have htime : 2/(r*T)+((X/r:ℕ):ℝ)/Real.sqrt Q+3 ≤ (2/T+(X:ℝ)/Real.sqrt Q)*(1/(r:ℝ))+3 := by
    calc
      _ ≤ 2/(r*T) + ((X:ℝ)/r)/Real.sqrt Q + 3 := by
        exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right Nat.cast_div_le hsqp.le)) le_rfl
      _ = _ := by ring
  have hmass := mul_le_mul_of_nonneg_left hrow hτ0
  change τ*S ≤ τ*((X:ℝ)*τ*(∑ q ∈ Finset.Icc 1 Q, row q) +
    τ^3*H*(2/(r*T)+((X/r:ℕ):ℝ)/Real.sqrt Q+3)*Z) at hmass
  apply hmass.trans
  calc
    _ = ((X:ℝ)*τ^2)*(∑ q ∈ Finset.Icc 1 Q, row q) +
      (τ^4*H*Z)*(2/(r*T)+((X/r:ℕ):ℝ)/Real.sqrt Q+3) := by ring
    _ ≤ ((X:ℝ)*U^2)*(G*∑ q ∈ Finset.Icc 1 Q, (1+E (r*q))) +
      (U^4*H*Z)*((2/T+(X:ℝ)/Real.sqrt Q)*(1/(r:ℝ))+3) := by
      have hU : 0 ≤ U := pow_nonneg hL0 _
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ0 hτ 2) (Nat.cast_nonneg _))
          bound hposrow (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hτ0 hτ 4) hH) hZ) htime (by positivity) (by positivity))
    _ = _ := by
      dsimp only [L,U,G,H,Z]
      rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2, Nat.mul_comm k 4]
      ring

theorem major_budget_aggregate {X D Q k m : ℕ} {T : ℝ} (R : Finset ℕ)
    (S E : ℕ → ℝ) (hE : ∀ d, 0 ≤ E d) (hX : 2 ≤ X) (hL : 1 ≤ Real.log X)
    (hQ : 1 ≤ Q) (hQm : (Q : ℝ) ≤ (Real.log X)^m) (hT : 0 < T)
    (hXT : (X : ℝ)*T ≤ (Real.log X)^m) (hR : R ⊆ Finset.Icc 1 D)
    (hDX : D ≤ X) (hDQ : D*Q ≤ X)
    (hτ : ∀ r ∈ R, (r.divisors.card : ℝ) ≤ (Real.log X)^k)
    (hrow : ∀ r ∈ R, S r ≤ (X:ℝ)*r.divisors.card*
      (∑ q ∈ Finset.Icc 1 Q, q*majorArcError r X q (r*T)
        (E (r*q) + Nat.log 2 (2*X)*Real.log (r*q : ℕ))) +
      (r.divisors.card:ℝ)^3*(1+2*singularTailConstant)*
        (2/(r*T)+((X/r:ℕ):ℝ)/Real.sqrt Q+3) * (X*(1+Real.log X)^3)) :
    (∑ r ∈ R, (r.divisors.card : ℝ)*S r) ≤
      (4096*(X:ℝ)*(Real.log X)^(5*m+3*k+3))*(D + ∑ d ∈ Finset.Icc 1 (D*Q), E d) +
      (8*(1+2*singularTailConstant)*(X:ℝ)*(Real.log X)^(4*k+3))*
        ((2/T+(X:ℝ)/Real.sqrt Q)*(2*Real.log X)+3*D) := by
  let L := Real.log X
  let C := (X:ℝ)*L^(2*k)*(4096*L^(4*m+k+3))
  let H := 1+2*singularTailConstant
  let W := L^(4*k)*H*((X:ℝ)*(1+L)^3)
  let B := (2/T+(X:ℝ)/Real.sqrt Q)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hH : 0 ≤ H := by dsimp [H]; positivity [show 0 < singularTailConstant from Real.exp_pos _]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcards : (R.card:ℝ) ≤ D := by exact_mod_cast (Finset.card_le_card hR).trans_eq (by simp)
  have hlogD : Real.log D ≤ L := by
    rcases Nat.eq_zero_or_pos D with hd | hd
    · simp [hd,hL0]
    · exact Real.log_le_log (by exact_mod_cast hd) (by exact_mod_cast hDX)
  have hrec : (∑ r ∈ R, (1:ℝ)/r) ≤ 2*L := (major_reciprocal_sum R hR).trans (by linarith)
  have hW' : W ≤ 8*H*(X:ℝ)*L^(4*k+3) := by
    have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ 1+L) (by linarith : 1+L ≤ 2*L) 3
    calc
      _ ≤ L^(4*k)*H*((X:ℝ)*(2*L)^3) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcube (Nat.cast_nonneg _)) (by positivity)
      _ = _ := by rw [pow_add]; ring
  calc
    _ ≤ ∑ r ∈ R, (C*(∑ q ∈ Finset.Icc 1 Q, (1+E (r*q))) + W*(B*(1/(r:ℝ))+3)) := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hr₁, hrD⟩ := Finset.mem_Icc.mp (hR hr)
      exact major_weighted_row hE hX hL hr₁ (hrD.trans hDX)
        ((Nat.mul_le_mul_right Q hrD).trans hDQ) (hτ r hr) hT hQ hQm hXT (hrow r hr)
    _ = C*(∑ r ∈ R, ∑ q ∈ Finset.Icc 1 Q, (1+E (r*q))) +
      W*(B*(∑ r ∈ R,1/(r:ℝ))+3*R.card) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ C * ((Q:ℝ)*(D + ∑ d ∈ Finset.Icc 1 (D*Q), E d)) +
        (8*H*(X:ℝ)*L^(4*k+3)) * (B*(2*L)+3*D) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (major_multiple_sum R hR E hE) hC)
        (mul_le_mul hW' (add_le_add (mul_le_mul_of_nonneg_left hrec hB)
          (mul_le_mul_of_nonneg_left hcards (by norm_num))) (by positivity) (by positivity))
    _ ≤ C * (L^m*(D + ∑ d ∈ Finset.Icc 1 (D*Q), E d)) +
        (8*H*(X:ℝ)*L^(4*k+3)) * (B*(2*L)+3*D) := by
      have hnon : 0 ≤ (D:ℝ) + ∑ d ∈ Finset.Icc 1 (D*Q), E d := by
        exact add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun d _ => hE d)
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQm hnon) hC) le_rfl
    _ = _ := by
      dsimp only [C,H,B,L]
      simp only [pow_add,pow_mul]
      ring

end

section

private theorem major_power_rooms (w : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, 2 ≤ X ∧ 1 ≤ Real.log X ∧
      let D := ⌊(X : ℝ) ^ (299/1000 : ℝ)⌋₊
      (D : ℝ) * (Real.log X) ^ w ≤ (X : ℝ) / 4 ∧
      (D : ℝ) * (Real.log X) ^ w ≤ ((2 * X : ℕ) : ℝ) ^ (3 / 8 : ℝ) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hraw := (isLittleO_log_rpow_rpow_atTop (w : ℝ) (by norm_num : (0 : ℝ) < 1 / 20)).def
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [Filter.eventually_ge_atTop (16 : ℕ), ht.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hraw] with X hX hL hrawX
  have hx : (16 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by linarith
  have hx1 : (1 : ℝ) ≤ X := by linarith
  have hL0 : 0 ≤ Real.log X := zero_le_one.trans hL
  have hpow : (Real.log X) ^ w ≤ (X : ℝ) ^ (1 / 20 : ℝ) := by
    simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hL0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using hrawX
  refine ⟨by omega, hL, ?_⟩
  intro D
  have hD : (D : ℝ) ≤ (X : ℝ) ^ (299/1000 : ℝ) := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hprod : (D : ℝ) * (Real.log X) ^ w ≤ (X : ℝ) ^ (349/1000 : ℝ) := calc
    _ ≤ (X : ℝ) ^ (299/1000 : ℝ) * (X : ℝ) ^ (1/20 : ℝ) :=
      mul_le_mul hD hpow (pow_nonneg hL0 _) (Real.rpow_nonneg hx0.le _)
    _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  constructor
  · apply hprod.trans
    calc
      _ ≤ Real.sqrt X := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ ≤ (X : ℝ) / 4 := Real.sqrt_le_iff.mpr ⟨by positivity,
        by nlinarith only [mul_nonneg hx0.le (sub_nonneg.mpr hx)]⟩
  · apply hprod.trans
    calc
      _ ≤ (X : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow hx0.le (by exact_mod_cast (show X ≤ 2*X by omega)) (by norm_num)

private theorem close_major_budget (A k m : ℕ) {L x d q t e C H : ℝ}
    (hL : 1 ≤ L) (hx : 0 ≤ x) (hd : 0 ≤ d) (hq : 0 < q) (ht : 0 < t)
    (_he : 0 ≤ e) (_hC : 0 ≤ C) (hH : 0 ≤ H)
    (hroom : d * L ^ (A + 5*m + 4*k + 10) ≤ x)
    (hbv : e * L ^ (A + (5*m + 3*k + 3)) ≤ 2*C*x)
    (hqt : L ^ (A + 4*k+6) ≤ q) (hxt : L ^ (A + 4*k+6) ≤ x*t) :
    (4096*x*L^(5*m+3*k+3)*(d+e) +
      8*H*x*L^(4*k+3)*((2/t+x/q)*(2*L)+3*d)) * L^A ≤
      (4096*(1+2*C)+72*H) * x^2 := by
  let p := 5*m+3*k+3
  let b := 4*k+3
  have hL0 := zero_le_one.trans hL
  have hdp : d * L^(A+p) ≤ x := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hL (by dsimp [p]; omega : A+p ≤ A+5*m+4*k+10)) hd).trans hroom
  have hdb : d * L^(A+b) ≤ x := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hL (by dsimp [b]; omega : A+b ≤ A+5*m+4*k+10)) hd).trans hroom
  have htroom : L^(A+b+1) / t ≤ x := (div_le_iff₀ ht).mpr
    ((pow_le_pow_right₀ hL (by dsimp [b]; omega : A+b+1 ≤ A+4*k+6)).trans hxt)
  have hqroom : L^(A+b+1) / q ≤ 1 := (div_le_one hq).mpr
    ((pow_le_pow_right₀ hL (by dsimp [b]; omega : A+b+1 ≤ A+4*k+6)).trans hqt)
  have ha : (d+e)*L^(A+p) ≤ (1+2*C)*x := by
    rw [add_mul]
    linarith only [hdp,hbv]
  have hb : ((2/t+x/q)*(2*L)+3*d)*L^(A+b) ≤ 9*x := by
    calc
      _ = 4*(L^(A+b+1)/t) + 2*x*(L^(A+b+1)/q) + 3*(d*L^(A+b)) := by rw [pow_succ]; ring
      _ ≤ 9*x := by linarith only [htroom, mul_le_mul_of_nonneg_left hqroom hx, hdb]
  calc
    _ = (4096*x)*((d+e)*L^(A+p)) + (8*H*x)*(((2/t+x/q)*(2*L)+3*d)*L^(A+b)) := by
      dsimp only [p,b]
      simp only [pow_add]
      ring
    _ ≤ (4096*x)*((1+2*C)*x)+(8*H*x)*(9*x) := by
      exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by ring

/-- Summed prime-progression and singular-series errors on the major arcs,
    including the divisor weight used by the quadratic sieve. -/
theorem typical_major_root_budget (A k m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop, ∀ (Q : ℕ) (T : ℝ),
      1 ≤ Q → 0 < T → (Q : ℝ) ≤ (Real.log X)^m → (X : ℝ)*T ≤ (Real.log X)^m →
      (Real.log X)^(A+4*k+6) ≤ Real.sqrt Q → (Real.log X)^(A+4*k+6) ≤ X*T →
      (∑ r ∈ typicalModuli X k, (r.divisors.card:ℝ)*majorRootMass X r Q T) * (Real.log X)^A ≤
        C*(X:ℝ)^2 := by
  let p := 5*m+3*k+3
  let s := A+p
  let w := A+5*m+4*k+10
  obtain ⟨C, hC, hBV⟩ := maximal_bv_three_eighths s
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hBV
  let H := 1+2*singularTailConstant
  have hH : 0 ≤ H := by dsimp only [H]; positivity [show 0 < singularTailConstant from Real.exp_pos _]
  refine ⟨4096*(1+2*C)+72*H, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N, major_power_rooms w] with X hXN hrooms
  intro Q T hQ hT hQm hXT hQt hTt
  let D := ⌊(X:ℝ)^(299/1000:ℝ)⌋₊
  let R := typicalModuli X k
  let L := Real.log (X:ℝ)
  obtain ⟨hX,hL,hroom,hroomBV⟩ := hrooms
  change (D:ℝ)*L^w ≤ (X:ℝ)/4 at hroom
  change (D:ℝ)*L^w ≤ ((2*X:ℕ):ℝ)^(3/8:ℝ) at hroomBV
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hD₁ : 1 ≤ D := Nat.le_floor <| Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num : (0:ℝ) ≤ 299/1000)
  have hDpos : 0 < (D:ℝ) := by exact_mod_cast hD₁
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hD4 : 4*D ≤ X := by
    have h := le_mul_of_one_le_right hDpos.le (one_le_pow₀ hL : 1 ≤ L^w)
    exact_mod_cast (show 4*(D:ℝ) ≤ X by linarith only [h,hroom])
  have hQR : D*Q ≤ X := by
    have hqm : (Q:ℝ) ≤ L^w := hQm.trans (pow_le_pow_right₀ hL (by dsimp [w]; omega))
    exact_mod_cast (show (D:ℝ)*Q ≤ X by linarith only [mul_le_mul_of_nonneg_left hqm hDpos.le,hroom,hx])
  have hQX : Q ≤ X := (Nat.le_mul_of_pos_left _ hD₁).trans hQR
  have hDbv : D*Q ≤ ⌊((2*X:ℕ):ℝ)^(3/8:ℝ)⌋₊ := by
    apply Nat.le_floor
    have hh := mul_le_mul_of_nonneg_left (hQm.trans (pow_le_pow_right₀ hL
      (by dsimp only [w]; omega : m ≤ w))) hDpos.le
    exact_mod_cast hh.trans hroomBV
  obtain ⟨E, hE, hprefix, hEst⟩ := hN (2*X) (by omega)
  let Et := fun d : ℕ => E d + (Nat.log 2 (2*X):ℝ)*Real.log d
  have hEt (d : ℕ) : 0 ≤ Et d := by
    exact add_nonneg (hE d) (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  have hR : R ⊆ Finset.Icc 1 D := fun _ hr => (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
  have hrow (r : ℕ) (hr : r ∈ R) :
      majorRootMass X r Q T ≤ (X:ℝ)*r.divisors.card*
        (∑ q ∈ Finset.Icc 1 Q, q*majorArcError r X q (r*T) (Et (r*q))) +
        (r.divisors.card:ℝ)^3*(1+2*singularTailConstant)*
          (2/(r*T)+((X/r:ℕ):ℝ)/Real.sqrt Q+3) * (X*(1+Real.log X)^3) := by
    have hr' := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    obtain ⟨hr₁, hrD⟩ := Finset.mem_Icc.mp (hR hr)
    let : NeZero r := ⟨Nat.ne_of_gt hr₁⟩
    have hrx : 4*r ≤ X := (Nat.mul_le_mul_left 4 hrD).trans hD4
    have hrRR : (r:ℝ) ≤ D := by exact_mod_cast hrD
    have hr0 : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
    have hqpos : 0 < (Q:ℝ) := by exact_mod_cast hQ
    have hsep : 2*((r:ℝ)*T) < 1/(Q:ℝ)^2 := by
      apply (lt_div_iff₀ (sq_pos_of_pos hqpos)).mpr
      have hq' := pow_le_pow_left₀ hqpos.le hQm 2
      have he : L^m*(L^m)^2 ≤ L^w := by
        rw [← pow_succ', ← pow_mul]
        exact pow_le_pow_right₀ hL (by dsimp only [w]; omega)
      have hb : 2*(r*T)*(Q:ℝ)^2*(X:ℝ) ≤ X / 2 := calc
        _ = 2*(r:ℝ)*((X:ℝ)*T)*(Q:ℝ)^2 := by ring
        _ ≤ 2*(D:ℝ)*L^m*(L^m)^2 := by gcongr
        _ ≤ 2*((D:ℝ)*L^w) := by nlinarith only [mul_le_mul_of_nonneg_left he hDpos.le]
        _ ≤ (X:ℝ)/2 := by linarith only [hroom]
      by_contra! hbad
      nlinarith only [mul_le_mul_of_nonneg_right hbad hx.le, hb, hx]
    exact majorRootMass_le hr'.1 hr'.2 hrx hQ hQX T hT hsep Et hEt (fun q hq =>
      mangoldt_ap_estimate_of_units (Nat.mul_pos hr₁ (Finset.mem_Icc.mp hq).1) (hE _)
        (fun y hy c hc hcop => hprefix y hy (r*q) c hc hcop))
  have hfinite := major_budget_aggregate R (fun r => majorRootMass X r Q T) E hE hX hL hQ hQm hT hXT
    hR (by omega : D ≤ X) hQR (fun _ hr => (Finset.mem_filter.mp hr).2) hrow
  have hSub : (∑ d ∈ Finset.Icc 1 (D*Q), E d) ≤
      ∑ d ∈ Finset.Icc 1 ⌊((2*X:ℕ):ℝ)^(3/8:ℝ)⌋₊, E d :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hDbv) (fun d _ _ => hE d)
  have hlogcomp : L ≤ Real.log ((2*X:ℕ):ℝ) := Real.log_le_log hx
    (by exact_mod_cast (show X ≤ 2*X by omega))
  have he_non : 0 ≤ ∑ d ∈ Finset.Icc 1 (D*Q), E d := Finset.sum_nonneg fun d _ => hE d
  have hEtotal : (∑ d ∈ Finset.Icc 1 (D*Q), E d) * L^s ≤ 2*C*X := by
    calc
      _ ≤ (∑ d ∈ Finset.Icc 1 ⌊((2*X:ℕ):ℝ)^(3/8:ℝ)⌋₊, E d) * (Real.log ((2*X:ℕ):ℝ))^s :=
        mul_le_mul hSub (pow_le_pow_left₀ hL0.le hlogcomp _) (pow_nonneg hL0.le _) (Finset.sum_nonneg fun d _ => hE d)
      _ ≤ C * ((2*X:ℕ):ℝ) := hEst
      _ = _ := by push_cast; ring
  exact (mul_le_mul_of_nonneg_right hfinite (pow_nonneg hL0.le A)).trans
    (close_major_budget A k m hL hx.le hDpos.le (Real.sqrt_pos_of_pos (by exact_mod_cast hQ)) hT he_non
      hC.le hH (hroom.trans (by linarith)) hEtotal hQt hTt)

end

end

/-- Choose the lower log threshold first, then take any fixed upper log
    cutoff. This matches the order of the parameters in the minor-arc bound. -/
theorem major_mean_for_matching (A k : ℕ) :
    ∃ B : ℕ, ∀ m : ℕ, ∀ᶠ X : ℕ in Filter.atTop, ∀ (Q : ℕ) (T : ℝ),
      (Real.log X)^B ≤ Real.sqrt Q → (Real.log X)^B ≤ X*T →
      (Q : ℝ) ≤ (Real.log X)^m → X*T ≤ (Real.log X)^m →
      (∑ r ∈ typicalModuli X k, (r.divisors.card:ℝ)*majorRootMass X r Q T) ≤
        (X:ℝ)^2/(Real.log X)^A := by
  let B := A+1+4*k+6
  refine ⟨B, fun m => ?_⟩
  obtain ⟨C, _, h⟩ := typical_major_root_budget (A+1) k m
  have hlim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,hlim.eventually_ge_atTop (max 1 C)] with X hX hlarge
  intro Q T hQlo hTlo hQhi hThi
  have hL : 0 < Real.log X := zero_lt_one.trans_le ((le_max_left 1 C).trans hlarge)
  have hC : C ≤ Real.log X := (le_max_right 1 C).trans hlarge
  have hpow := pow_pos hL B
  have hQ : 0 < Q := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, Nat.cast_zero, Real.sqrt_zero] at hQlo
    exact hpow.not_ge hQlo
  have hT : 0 < T := by
    by_contra! hnon
    exact hpow.not_ge (hTlo.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hnon))
  have hbound := hX Q T hQ hT hQhi hThi hQlo hTlo
  rw [pow_succ,← mul_assoc] at hbound
  apply (le_div_iff₀ (pow_pos hL A)).mpr
  apply le_of_mul_le_mul_right (a := Real.log X) _ hL
  exact hbound.trans ((mul_le_mul_of_nonneg_right hC (sq_nonneg (X:ℝ))).trans_eq (mul_comm _ _))

/-! ## Actual remainders on rare squarefree moduli -/

section

section

open ArithmeticFunction
open scoped ArithmeticFunction.zeta
open OAI.Problem337

/-- A harmonic divisor bound with no dyadic loss, from the full hyperbola of
    the Dirichlet convolution powers of zeta. -/
theorem reciprocal_zeta_pow (N k : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (((ζ^k) n : ℕ) : ℝ)/n) ≤ (harmonic N : ℝ)^k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    have ht (n : ℕ) : (((1 : ArithmeticFunction ℕ) n : ℕ) : ℝ)/n = if n=1 then 1 else 0 := by
      by_cases h : n=1 <;> simp [h]
    simp_rw [ht]
    simp
    split <;> norm_num
  | succ k ih =>
    let f := fun n : ℕ => (((ζ^k) n : ℕ) : ℝ)/n
    have hsum : (∑ n ∈ Finset.Icc 1 N, (((ζ^(k+1)) n : ℕ):ℝ)/n) =
        ∑ ab ∈ Vaughan.hyperbola N, f ab.1 * (1/(ab.2:ℝ)) := by
      calc
        _ = ∑ n ∈ Finset.Icc 1 N, ∑ ab ∈ n.divisorsAntidiagonal,
              ((((ζ^k) ab.1:ℕ):ℝ) * (ζ ab.2:ℕ))/n := by
          simp only [pow_succ,ArithmeticFunction.mul_apply,Nat.cast_sum,Nat.cast_mul,Finset.sum_div]
        _ = ∑ ab ∈ Vaughan.hyperbola N, ((((ζ^k) ab.1:ℕ):ℝ) * (ζ ab.2:ℕ))/(↑(ab.1*ab.2:ℕ)) :=
          Vaughan.sum_divisor_fibers N (fun n a b => ((((ζ^k) a:ℕ):ℝ) * (ζ b:ℕ))/(n:ℝ))
        _ = _ := by
          apply Finset.sum_congr rfl
          intro ab hab
          obtain ⟨_, hb, _⟩ := Vaughan.mem_hyperbola.mp hab
          have hb' : ab.2 ≠ 0 := by omega
          simp [f,ArithmeticFunction.zeta_apply_ne hb', div_eq_mul_inv, mul_assoc,mul_comm,mul_left_comm]
    have hsub : Vaughan.hyperbola N ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
      rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb,h⟩ := Vaughan.mem_hyperbola.mp hab
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha,(Nat.le_mul_of_pos_right a hb).trans h⟩,
        Finset.mem_Icc.mpr ⟨hb,(Nat.le_mul_of_pos_left b ha).trans h⟩⟩
    have hh : (∑ b ∈ Finset.Icc 1 N, 1/(b:ℝ)) = (harmonic N:ℝ) := by
      simp [harmonic_eq_sum_Icc,one_div]
    calc
      _ = _ := hsum
      _ ≤ ∑ ab ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, f ab.1 * (1/(ab.2:ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ab _ _ => by dsimp [f]; positivity
      _ = (∑ a ∈ Finset.Icc 1 N, f a) * (harmonic N:ℝ) := by
        rw [←hh,Finset.sum_product,Finset.sum_mul_sum]
      _ ≤ _ := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (DivisorSquareMean.real_harmonic_nonneg _)

theorem rare_squarefree_harmonic_tail (N k : ℕ) (S : Finset ℕ) (T : ℝ)
    (hS : ∀ r ∈ S, r ∈ Finset.Icc 1 N ∧ Squarefree r ∧ T ≤ (r.divisors.card:ℝ)) :
    (∑ r ∈ S, (r.divisors.card:ℝ)^k/r)*T ≤ (1+Real.log N)^(2^(k+1)) := by
  calc
    _ = ∑ r ∈ S, ((r.divisors.card:ℝ)^k/r)*T := Finset.sum_mul ..
    _ ≤ ∑ r ∈ S, (((ζ^(2^(k+1))) r:ℕ):ℝ)/r := by
      apply Finset.sum_le_sum
      intro r hr
      calc
        _ ≤ ((r.divisors.card:ℝ)^k/r)*r.divisors.card := mul_le_mul_of_nonneg_left (hS _ hr).2.2 (by positivity)
        _ = (r.divisors.card:ℝ)^(k+1)/r := by rw [pow_succ]; ring
        _ = _ := by exact_mod_cast congrArg (fun n : ℕ => (n:ℝ)/r) (divisor_power_squarefree (hS _ hr).2.1 (k+1))
    _ ≤ ∑ r ∈ Finset.Icc 1 N, (((ζ^(2^(k+1))) r:ℕ):ℝ)/r := Finset.sum_le_sum_of_subset_of_nonneg
      (fun r hr => (hS _ hr).1) (fun _ _ _ => by positivity)
    _ ≤ _ := (reciprocal_zeta_pow N (2^(k+1))).trans
      (pow_le_pow_left₀ (DivisorSquareMean.real_harmonic_nonneg N) (harmonic_le_one_add_log N) _)

end

section

open scoped Classical

private theorem rare_prime_factors_ordered {a b c e : ℕ} (ha : a.Prime) (hc : c.Prime)
    (he : e.Prime) (h : a*b=c*e) :
    (a=c ∧ b=e) ∨ (a=e ∧ b=c) := by
  have hdiv : a ∣ c*e := h ▸ dvd_mul_right _ _
  rcases ha.dvd_mul.mp hdiv with h₁ | h₂
  · have hh := (Nat.prime_dvd_prime_iff_eq ha hc).mp h₁
    subst c
    exact Or.inl ⟨rfl,Nat.eq_of_mul_eq_mul_left ha.pos h⟩
  · have hh := (Nat.prime_dvd_prime_iff_eq ha he).mp h₂
    subst e
    rw [mul_comm c a] at h
    exact Or.inr ⟨rfl,Nat.eq_of_mul_eq_mul_left ha.pos h⟩

/-- In all rows together a shifted product determines the two prime factors
    up to order. Every product divisible by d therefore appears at most twice. -/
theorem prime_product_multiple_count {X d : ℕ} (I : Finset ℕ) (hI : I ⊆ Finset.Ioc 0 X) (hd : 0 < d) :
    (∑ n ∈ I, (quadraticSieveRow (goldbachPrimePairs n) n d).card) ≤ 2*(X^2/d) := by
  let S := I.sigma (fun n => quadraticSieveRow (goldbachPrimePairs n) n d)
  let C := (Finset.Icc 1 (X^2/d)) ×ˢ (Finset.univ : Finset Bool)
  let code := fun a : Σ _n : ℕ, ℕ =>
    (shiftedProductValue a.1 a.2 / d, decide (a.2 ≤ a.1 - a.2))
  have datum {n p : ℕ} (h : (⟨n,p⟩ : Σ _n : ℕ, ℕ) ∈ S) :
      p.Prime ∧ (n-p).Prime ∧ p ≤ n ∧ n ≤ X ∧ d ∣ shiftedProductValue n p := by
    obtain ⟨hn,hp⟩ := Finset.mem_sigma.mp h
    obtain ⟨hPair,hdiv⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpI, hpP, hqP⟩ := Finset.mem_filter.mp hPair
    exact ⟨hpP,hqP,Nat.le_of_lt_succ (Finset.mem_range.mp hpI), (Finset.mem_Ioc.mp (hI hn)).2,hdiv⟩
  have hcard : S.card ≤ C.card := by
    apply Finset.card_le_card_of_injOn code
    · rintro ⟨n,p⟩ h
      obtain ⟨hp, _, hpn, hnX, hdiv⟩ := datum h
      have hpos : 0 < shiftedProductValue n p := by dsimp [shiftedProductValue]; omega
      have hsize : shiftedProductValue n p ≤ X^2 := calc
        _ ≤ 2*p*(n-p) + (p*p + (n-p)*(n-p)) := by
          dsimp only [shiftedProductValue]
          have h := Nat.mul_le_mul hp.two_le hp.two_le
          omega
        _ = (p+(n-p))^2 := by ring
        _ ≤ _ := by rw [Nat.add_sub_of_le hpn]; exact Nat.pow_le_pow_left hnX 2
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hpos hdiv) hd, Nat.div_le_div_right hsize⟩, Finset.mem_univ _⟩
    · rintro ⟨n,p⟩ ha ⟨u,z⟩ hb he
      obtain ⟨hpa,hqa,hpn,_,haDiv⟩ := datum ha
      obtain ⟨hpb,hqb,hzu,_,hbDiv⟩ := datum hb
      have hquot : shiftedProductValue n p / d = shiftedProductValue u z / d := congrArg Prod.fst he
      have hprod := congrArg (fun k : ℕ => k*d) hquot
      rw [Nat.div_mul_cancel haDiv,Nat.div_mul_cancel hbDiv] at hprod
      have hmul : p*(n-p) = z*(u-z) := by
        simp only [shiftedProductValue,Nat.mul_assoc] at hprod
        omega
      have horder : (p ≤ n-p) ↔ (z ≤ u-z) := by
        have hh := congrArg Prod.snd he
        change decide (p ≤ n-p) = decide (z ≤ u-z) at hh
        simpa only [decide_eq_decide] using hh
      have pair : p=z ∧ n-p=u-z := by
        rcases rare_prime_factors_ordered hpa hpb hqb hmul with eq | ⟨e₁,e₂⟩
        · exact eq
        · by_cases h : p≤n-p
          · have hh := horder.mp h
            omega
          · have hh := mt horder.mpr h
            omega
      have heq : n=u := by omega
      obtain ⟨heq',_⟩ := pair
      subst u
      subst z
      rfl
  rw [← Finset.card_sigma]
  exact hcard.trans_eq (by simp [C, Nat.mul_comm])

private theorem rare_singular_per_class {X n d : ℕ} [NeZero d] (hn : 0 < n) (hnX : n ≤ X)
    (hdX : d ≤ X) (hs : Squarefree d) (ho : ¬2 ∣ d) :
    |(n:ℝ)*finiteSingular X 1 n / quadraticPsi n d| ≤
      ((X:ℝ)/d) * (d.divisors.card:ℝ)^2 * ((1+singularTailConstant)*(n.divisors.card:ℝ)^2) := by
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  have ht : (d:ℝ)/d.totient ≤ d.divisors.card := (div_le_iff₀ hφ).mpr
    (by exact_mod_cast modulus_le_divisor_count_mul_totient (NeZero.pos d))
  have hnorm := major_main_normalization hs ho hdX n
  change ((d:ℝ)/d.totient)^2 * finiteSingular X d n / d = finiteSingular X 1 n / quadraticPsi n d at hnorm
  have hS := (singular_model_bounds hn.ne' (le_rfl : 1 ≤ (1:ℕ)) (hn.trans_le hnX) d).1
  calc
    _ = ((n:ℝ)/d) * ((d:ℝ)/d.totient)^2 * |finiteSingular X d n| := by
      rw [mul_div_assoc,←hnorm]
      simp only [abs_mul,abs_div,abs_of_nonneg (sq_nonneg ((d:ℝ)/d.totient)),abs_of_pos hd,
        abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      ring
    _ ≤ _ := by
      apply mul_le_mul _ hS (abs_nonneg _) (by positivity)
      exact mul_le_mul (div_le_div_of_nonneg_right (by exact_mod_cast hnX) hd.le)
        (pow_le_pow_left₀ (div_nonneg hd.le hφ.le) ht 2) (sq_nonneg _) (by positivity)

/-- No progression estimate enters the per-modulus bound. The divisor count
    depending on the target is summed before extracting the rare moduli. -/
theorem crude_quadratic_remainder_sum {X d : ℕ} [NeZero d] (hdX : d ≤ X)
    (hs : Squarefree d) (ho : ¬ 2 ∣ d) (I : Finset ℕ) (hI : I ⊆ Finset.Ioc 0 X) :
    (∑ n ∈ I, |shiftedRemainder (goldbachPrimePairs n) (goldbachPairWeight n) n
      ((n : ℝ)*finiteSingular X 1 n) d|) ≤
      (X:ℝ)^2/d * (d.divisors.card:ℝ)^3 * ((3+singularTailConstant)*(1+Real.log X)^3) := by
  let S := fun n => quadraticSieveRow (goldbachPrimePairs n) n d
  let a := fun n => ∑ p ∈ S n, goldbachPairWeight n p
  let main := fun n => quadraticDensity n d * ((n:ℝ)*finiteSingular X 1 n)
  let u := (X:ℝ)/d
  let τ := (d.divisors.card:ℝ)
  let C := 1+singularTailConstant
  let L := 1+Real.log X
  have hC : 0 ≤ C := by have hc : 0 < singularTailConstant := Real.exp_pos _; dsimp only [C]; linarith
  have hd₁ : 1 ≤ d.divisors.card := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (NeZero.ne d)⟩
  have hτ : 1 ≤ τ := by dsimp only [τ]; exact_mod_cast hd₁
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg X)
  have hpos (n : ℕ) : 0 ≤ a n := Finset.sum_nonneg fun p _ =>
    mul_nonneg (Real.log_natCast_nonneg p) (Real.log_natCast_nonneg (n-p))
  have hpair :
      (∑ n ∈ I, a n) ≤ 2*((X:ℝ)^2/d)*(Real.log X)^2 := by
    have hcard := prime_product_multiple_count I hI (NeZero.pos d)
    have hcast : (∑ n ∈ I, ((S n).card:ℝ)) ≤ (2:ℝ)*((X^2/d:ℕ):ℝ) := by exact_mod_cast hcard
    have hsum : (∑ n ∈ I, ((S n).card:ℝ)) ≤ 2*((X:ℝ)^2/d) :=
      hcast.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.cast_div_le (α:=ℝ) (m:=X^2) (n:=d))) (by norm_num))
    calc
      _ ≤ ∑ n ∈ I, ((S n).card:ℝ)*(Real.log X)^2 := by
        apply Finset.sum_le_sum
        intro n hn
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpp, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpI,hpP,hqP⟩ := Finset.mem_filter.mp hpp
        have hnX := (Finset.mem_Ioc.mp (hI hn)).2
        have hpX := (Nat.le_of_lt_succ (Finset.mem_range.mp hpI)).trans hnX
        rw [goldbachPairWeight,sq]
        exact mul_le_mul (Real.log_le_log (by exact_mod_cast hpP.pos) (by exact_mod_cast hpX))
          (Real.log_le_log (by exact_mod_cast hqP.pos) (by exact_mod_cast (Nat.sub_le _ _).trans hnX))
          (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
      _ = (∑ n ∈ I, ((S n).card:ℝ))*(Real.log X)^2 := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
  have hmodel (n : ℕ) (hn : n ∈ I) : |main n| ≤ u*τ^3*C*(n.divisors.card:ℝ)^2 := by
    obtain ⟨hnpos,hnX⟩ := Finset.mem_Ioc.mp (hI hn)
    have hrow := rare_singular_per_class hnpos hnX hdX hs ho
    have hc : ((roots d n).card:ℝ) ≤ τ := by dsimp only [τ]; exact_mod_cast card_roots_le_divisors d n hs
    calc
      _ = ((roots d n).card:ℝ)*|(n:ℝ)*finiteSingular X 1 n / quadraticPsi n d| := by
        dsimp only [main]
        rw [quadraticDensity_squarefree n d hs,quadraticRootCount_of_ne_zero]
        rw [show ((roots d n).card:ℝ)/(quadraticPsi n d)*((n:ℝ)*finiteSingular X 1 n) =
            ((roots d n).card:ℝ)*((n:ℝ)*finiteSingular X 1 n/quadraticPsi n d) by ring,
          abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ τ * (u*τ^2*(C*(n.divisors.card:ℝ)^2)) := mul_le_mul hc hrow (abs_nonneg _) (zero_le_one.trans hτ)
      _ = _ := by ring
  have hmean : (∑ n ∈ I, (n.divisors.card:ℝ)^2) ≤ X*L^3 := (Finset.sum_le_sum_of_subset_of_nonneg hI
    (fun n _ _ => sq_nonneg _)).trans (OAI.Problem337.DivisorSquareMean.sum_card_divisors_sq_le_log X)
  have hL' : (Real.log X)^2 ≤ L^3 :=
    (pow_le_pow_left₀ (Real.log_natCast_nonneg X) (by dsimp [L]; linarith) 2).trans (pow_le_pow_right₀ hL (by decide))
  have hτ' : 1 ≤ τ^3 := one_le_pow₀ hτ
  have hm' : 0 ≤ u*τ^3*C := mul_nonneg (mul_nonneg hu (pow_nonneg (zero_le_one.trans hτ) _)) hC
  calc
    _ ≤ ∑ n ∈ I, (a n + |main n|) := Finset.sum_le_sum fun n _ =>
      (abs_sub _ _).trans (add_le_add ((abs_of_nonneg (hpos n)).le) le_rfl)
    _ ≤ 2*((X:ℝ)^2/d)*(Real.log X)^2 + (u*τ^3*C)*(X*L^3) := by
      rw [Finset.sum_add_distrib]
      apply add_le_add hpair
      exact (Finset.sum_le_sum hmodel).trans ((Finset.mul_sum ..).symm.le.trans
        (mul_le_mul_of_nonneg_left hmean hm'))
    _ ≤ 2*((X:ℝ)^2/d)*τ^3*L^3 + (u*τ^3*C)*(X*L^3) := by
      apply add_le_add _ le_rfl
      exact mul_le_mul (le_mul_of_one_le_right (by positivity) hτ') hL' (sq_nonneg _) (by positivity)
    _ = _ := by dsimp only [u,C,L,τ]; ring

end

section

open scoped Classical

/-- The rare moduli' full error is controlled by the fourth divisor moment
    with the reciprocal modulus weight. -/
theorem rare_moduli_finite_bound {X D : ℕ} (hD : D ≤ X) (I S : Finset ℕ)
    (hI : I ⊆ Finset.Ioc 0 X) {T : ℝ} (hT : 0 ≤ T)
    (hS : ∀ d ∈ S, d ∈ distributionModuli D ∧ T ≤ d.divisors.card) :
    (∑ n ∈ I, ∑ d ∈ S, (d.divisors.card : ℝ) *
      |shiftedRemainder (goldbachPrimePairs n) (goldbachPairWeight n) n
        ((n : ℝ)*finiteSingular X 1 n) d|) * T ≤
      (X:ℝ)^2*(3+singularTailConstant)*(1+Real.log X)^35 := by
  let L := 1+Real.log (X : ℝ)
  let C := 3+singularTailConstant
  let M := (X : ℝ)^2*C*L^3
  let E := fun n d : ℕ => shiftedRemainder (goldbachPrimePairs n) (goldbachPairWeight n) n
    ((n : ℝ)*finiteSingular X 1 n) d
  have hC : 0 ≤ C := by
    have h : 0 < singularTailConstant := Real.exp_pos _
    dsimp only [C]
    linarith
  have hL : 0 ≤ L := by dsimp only [L]; linarith only [Real.log_natCast_nonneg X]
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (sq_nonneg _) hC) (pow_nonneg hL _)
  have htrue (d : ℕ) (hd : d ∈ S) :
      d ∈ Finset.Icc 1 X ∧ Squarefree d ∧ ¬ 2 ∣ d ∧ T ≤ d.divisors.card := by
    obtain ⟨hmod,ht⟩ := hS d hd
    obtain ⟨hIcc,hs,ho⟩ := Finset.mem_filter.mp hmod
    exact ⟨Finset.Icc_subset_Icc_right hD hIcc,hs,ho,ht⟩
  have hrow (d : ℕ) (hd : d ∈ S) :
      (∑ n ∈ I, (d.divisors.card : ℝ)*|E n d|) ≤ M*((d.divisors.card : ℝ)^4/d) := by
    obtain ⟨hIcc,hs,ho,_⟩ := htrue d hd
    let : NeZero d := ⟨(show 0 < d from (Finset.mem_Icc.mp hIcc).1).ne'⟩
    rw [← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (crude_quadratic_remainder_sum (Finset.mem_Icc.mp hIcc).2 hs ho I hI)
      (Nat.cast_nonneg d.divisors.card)).trans_eq
    dsimp only [M,C,L]
    ring
  have hh := rare_squarefree_harmonic_tail X 4 S T (fun d hd =>
    ⟨(htrue d hd).1,(htrue d hd).2.1,(htrue d hd).2.2.2⟩)
  change (∑ n ∈ I, ∑ d ∈ S, (d.divisors.card : ℝ)*|E n d|)*T ≤ _
  rw [Finset.sum_comm]
  calc
    _ ≤ (∑ d ∈ S, M*((d.divisors.card:ℝ)^4/d))*T :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum hrow) hT
    _ = M*((∑ d ∈ S, (d.divisors.card:ℝ)^4/d)*T) := by rw [← Finset.mul_sum, mul_assoc]
    _ ≤ M*L^32 := mul_le_mul_of_nonneg_left hh hM
    _ = _ := by
      change (((X:ℝ)^2*C)*L^3)*L^32 = ((X:ℝ)^2*C)*L^35
      rw [mul_assoc,←pow_add]

noncomputable def rareShiftModuli (X k : ℕ) : Finset ℕ :=
  (distributionModuli ⌊(X : ℝ)^(299/1000 : ℝ)⌋₊).filter
    (fun d => (Real.log X)^k < (d.divisors.card : ℝ))

/-- The threshold exponent may be increased without changing the constant.
    This gives the complement of the moduli retained in the circle method. -/
theorem rare_moduli_mean_at_exponent {A k : ℕ} (hk : A+35 ≤ k) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (∑ n ∈ quadraticMeanEndpoints X, ∑ d ∈ rareShiftModuli X k, (d.divisors.card : ℝ) *
        |shiftedRemainder (goldbachPrimePairs n) (goldbachPairWeight n) n
          ((n : ℝ)*finiteSingular X 1 n) d|) * (Real.log X)^A ≤
        ((3+singularTailConstant)*2^35)*(X:ℝ)^2 := by
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [hlog,Filter.eventually_ge_atTop 1] with X hL₁ hX
  let L := Real.log (X : ℝ)
  change 1 ≤ L at hL₁
  have hLp := zero_lt_one.trans_le hL₁
  let C := 3 + singularTailConstant
  let D := ⌊(X : ℝ)^(299/1000 : ℝ)⌋₊
  let I := quadraticMeanEndpoints X
  let S := rareShiftModuli X k
  let E := ∑ n ∈ I, ∑ d ∈ S, (d.divisors.card : ℝ)*|shiftedRemainder (goldbachPrimePairs n)
    (goldbachPairWeight n) n ((n:ℝ)*finiteSingular X 1 n) d|
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun d _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hC : 0 ≤ C := by have h : 0 < singularTailConstant := Real.exp_pos _; dsimp only [C]; linarith
  have hD : D ≤ X := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) _)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX : 1 ≤ (X:ℝ))
        (by norm_num : (299/1000:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hI : I ⊆ Finset.Ioc 0 X := by
    intro n hn
    obtain ⟨hIcc,_⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hIcc
    exact Finset.mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hlo,hhi⟩
  have hS (d : ℕ) (hd : d ∈ S) : d ∈ distributionModuli D ∧ L^k ≤ (d.divisors.card : ℝ) :=
    ⟨(Finset.mem_filter.mp hd).1,(Finset.mem_filter.mp hd).2.le⟩
  have hh := rare_moduli_finite_bound hD I S hI (pow_nonneg hLp.le k) hS
  change E*L^k ≤ (X:ℝ)^2*C*(1+L)^35 at hh
  change E*L^A ≤ (C*2^35)*(X:ℝ)^2
  apply le_of_mul_le_mul_right _ (pow_pos hLp 35)
  calc
    _ = E * L^(A+35) := by rw [pow_add]; ring
    _ ≤ E * L^k := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL₁ hk) hE
    _ ≤ (X:ℝ)^2 * C * (1+L)^35 := hh
    _ ≤ (X:ℝ)^2 * C * (2*L)^35 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (mul_nonneg (sq_nonneg _) hC)
    _ = _ := by rw [mul_pow]; ring

theorem rare_moduli_mean_estimate (A : ℕ) :
    ∃ k : ℕ, ∃ C : ℝ, ∀ᶠ X : ℕ in Filter.atTop,
      (∑ n ∈ quadraticMeanEndpoints X, ∑ d ∈ rareShiftModuli X k, (d.divisors.card : ℝ) *
        |shiftedRemainder (goldbachPrimePairs n) (goldbachPairWeight n) n
          ((n : ℝ)*finiteSingular X 1 n) d|) * (Real.log X)^A ≤ C*(X:ℝ)^2 :=
  ⟨A+35, _, rare_moduli_mean_at_exponent le_rfl⟩

end

end

/-! ## The summed prime-power error -/

section

/-- Total cost of discarding proper prime powers at all squarefree moduli
    below the sieve level, with arbitrary logarithmic savings. -/
theorem prime_power_total_log_saving (A : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, let D := ⌊(X:ℝ)^(299/1000:ℝ)⌋₊
    ∀ (S I : Finset ℕ), S ⊆ distributionModuli D → I ⊆ Finset.Ioc 0 X →
      (∑ r ∈ S, (r.divisors.card:ℝ)*((I.card:ℝ)*(4*Real.sqrt X*(Real.log X)^2))) *
          (Real.log X)^A ≤ (X:ℝ)^2 := by
  have hloglim := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  have hex := (isLittleO_log_rpow_rpow_atTop ((A+3 : ℕ) : ℝ) (by norm_num : (0:ℝ) < 1/6)).def
    (show (0:ℝ)<1/8 by norm_num)
  have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hex
  filter_upwards [hnat,hloglim,Filter.eventually_ge_atTop 1] with X hpow hL hX
  intro D S I hs hi
  let L := Real.log (X:ℝ)
  change 1 ≤ L at hL
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hpos := zero_lt_one.trans_le hx
  have hlog : 0 ≤ L := zero_le_one.trans hL
  have hp : L^(A+3) ≤ 1/8 * (X:ℝ)^(1/6:ℝ) := by
    simpa only [L,Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)] using hpow
  have hD : (D:ℝ) ≤ (X:ℝ)^(1/3:ℝ) := (Nat.floor_le (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (299/1000:ℝ) ≤ 1/3))
  have hDX : (D:ℝ) ≤ X := hD.trans ((Real.rpow_le_rpow_of_exponent_le hx
    (by norm_num : (1/3:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hDlog : Real.log (D:ℝ) ≤ L := by
    rcases Nat.eq_zero_or_pos D with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; exact hlog
    · exact Real.log_le_log (by exact_mod_cast h) hDX
  have hcount : (I.card:ℝ) ≤ X := by
    simpa using (show (I.card:ℝ) ≤ (Finset.Ioc 0 X).card by exact_mod_cast Finset.card_le_card hi)
  have hsub : S ⊆ Finset.Ioc 0 D := fun r hr => by
    have h := Finset.mem_Icc.mp (Finset.mem_filter.mp (hs hr)).1
    exact Finset.mem_Ioc.mpr h
  have hτ : (∑ r ∈ S, (r.divisors.card:ℝ)) ≤ (D:ℝ)*(1+Real.log D) := by
    simpa using squarefree_divisor_moment S D 1 hsub (fun r hr => (Finset.mem_filter.mp (hs hr)).2.1)
  have hd' : (1+Real.log (D:ℝ)) ≤ 2*L := by linarith
  have hsqrt : Real.sqrt X * (X:ℝ)^(1/3:ℝ) * (X:ℝ)^(1/6:ℝ) = X := by
    rw [Real.sqrt_eq_rpow, ←Real.rpow_add hpos, ←Real.rpow_add hpos]
    norm_num
  rw [←Finset.sum_mul]
  change _ * L^A ≤ _
  calc
    _ ≤ ((X:ℝ)^(1/3:ℝ)*(2*L)) * ((X:ℝ)*(4*Real.sqrt X*L^2)) * L^A := by
      have hτ' := hτ.trans (mul_le_mul hD hd' (by have h := Real.log_natCast_nonneg D; linarith) (by positivity))
      gcongr
    _ = 8 * ((X:ℝ)*Real.sqrt X*(X:ℝ)^(1/3:ℝ)) * L^(A+3) := by rw [pow_add]; ring
    _ ≤ 8 * ((X:ℝ)*Real.sqrt X*(X:ℝ)^(1/3:ℝ)) * (1/8*(X:ℝ)^(1/6:ℝ)) := by gcongr
    _ = _ := by linear_combination (X:ℝ) * hsqrt

/-- The compressed frequency is positive or zero uniformly on the dyadic
    target interval for all moduli up to the distribution level. -/
theorem eventual_four_moduli_le_endpoint :
    ∀ᶠ X : ℕ in Filter.atTop, 4 * ⌊(X:ℝ)^(299/1000:ℝ)⌋₊ ≤ X := by
  filter_upwards [Filter.eventually_ge_atTop 16] with X hX
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hd : (⌊(X:ℝ)^(299/1000:ℝ)⌋₊:ℝ) ≤ Real.sqrt X := (Nat.floor_le (by positivity)).trans
    ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (299/1000:ℝ) ≤ 1/2)).trans_eq (Real.sqrt_eq_rpow _).symm)
  have h4 : (4:ℝ) ≤ Real.sqrt X := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg X)).mpr
    (by norm_num; exact_mod_cast hX)
  have h : (4:ℝ)*(⌊(X:ℝ)^(299/1000:ℝ)⌋₊:ℝ) ≤ X := by
    calc
      _ ≤ Real.sqrt X * Real.sqrt X := mul_le_mul h4 hd (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg X)
  exact_mod_cast h

end

/-! ## The actual typical-modulus remainder -/

section

open MeasureTheory
open scoped Classical

private theorem endpoint_set_oo (X : ℕ) :
    quadraticMeanEndpoints X = (Finset.Ioo (X/2) X).filter (fun n => 6 ∣ n) := by
  ext n
  simp only [quadraticMeanEndpoints,Finset.mem_filter,Finset.mem_Ioc,Finset.mem_Ioo]
  omega

private theorem meas_prescribed_major (Q : ℕ) (w : ℝ) : MeasurableSet (prescribedMajorArcs Q w) := by
  have h : prescribedMajorArcs Q w = ⋃ a : {z : ℚ // z.den ≤ Q}, {t : ℝ | |t-(a.val:ℝ)| ≤ w} := by
    ext t
    simp only [prescribedMajorArcs, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨a, ha, hw⟩
      exact ⟨⟨a, ha⟩, hw⟩
    · rintro ⟨⟨a, ha⟩, hw⟩
      exact ⟨a,ha,hw⟩
  rw [h]
  exact MeasurableSet.iUnion fun _ => measurableSet_le (by fun_prop) (by fun_prop)

theorem typical_moduli_eq_matched (X k : ℕ) : typicalModuli X k = typicalSquarefreeShiftModuli X k := by
  ext r
  simp only [typicalModuli,distributionModuli,typicalSquarefreeShiftModuli,Finset.mem_filter]
  have odd : ¬2 ∣ r ↔ Odd r := by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
  rw [odd]
  tauto

theorem single_modulus_shifted_loss {X r : ℕ} [NeZero r] (hX : 0 < X) (hr : 4*r ≤ X)
    (hs : Squarefree r) (ho : ¬ 2 ∣ r) (Q : ℕ) (T : ℝ) :
    (∑ n ∈ quadraticMeanEndpoints X, |shiftedRemainder (goldbachPrimePairs n) (goldbachPairWeight n) n
          ((n:ℝ)*finiteSingular X 1 n) r|) ≤
      (quadraticMeanEndpoints X).card * (4*Real.sqrt X*(Real.log X)^2) + majorRootMass X r Q T +
        pairedCoeffMass r X (prescribedMajorArcs Q (r*T))ᶜ (minorTargetFrequencies X r) (quadraticShiftMatching r) := by
  let I := quadraticMeanEndpoints X
  let w := (r:ℝ)*T
  let W := (prescribedMajorArcs Q w)ᶜ
  let F := fun (a b : ZMod r) (k : ℤ) => ‖fourierCoeffOn zero_lt_one
    (W.indicator (fun t => progressionMangoldtSum r X a t * progressionMangoldtSum r X b t)) k‖
  let E := fun (n : ℕ) (a : ZMod r) => ‖matchedMajorIntegral r X Q (majorIndex r n a) a ((n:ZMod r)-a) w -
    (((n:ℝ)*finiteSingular X 1 n / quadraticPsi n r : ℝ):ℂ)‖
  have hI {n : ℕ} (hn : n ∈ I) : 2*r ≤ n ∧ n < X := by
    obtain ⟨hnI,_,hlt⟩ := Finset.mem_filter.mp hn
    have hend := (Finset.mem_Ioc.mp hnI).1
    exact ⟨by omega, hlt⟩
  have hmaj : (∑ n ∈ I, ∑ a ∈ roots r n, E n a) = majorRootMass X r Q T := by
    rw [majorRootMass,dite_eq_right (NeZero.ne r)]
    dsimp only [I,E,w]
    rw [endpoint_set_oo]
  have hodd : Odd r := Nat.not_even_iff_odd.mp (fun he => ho (even_iff_two_dvd.mp he))
  let c := (minus_two_unit_of_odd hodd).unit
  have hc : (c:ZMod r) = -2 := (minus_two_unit_of_odd hodd).unit_spec
  have hmin : (∑ n ∈ I, ∑ a ∈ roots r n, F a (n-a) (classFrequency n r a (n-a))) ≤
      pairedCoeffMass r X W (minorTargetFrequencies X r) (quadraticShiftMatching r) := by
    rw [pairedCoeffMass,dite_eq_right (NeZero.ne r),quadraticShiftMatching_of_odd hodd]
    apply matched_fibers_frequency_sum c hc I (fun n hn => ⟨(hI hn).1,(hI hn).2.le⟩)
      (minorTargetFrequencies X r) (fun j hj => Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩)
      F (fun _ _ _ => norm_nonneg _)
  calc
    _ ≤ ∑ n ∈ I, ((4*Real.sqrt X*(Real.log X)^2 + ∑ a ∈ roots r n, E n a) +
        ∑ a ∈ roots r n, F a (n-a) (classFrequency n r a (n-a))) := by
      apply Finset.sum_le_sum
      intro n hn
      exact individual_root_remainder hX (hI hn).2 (hI hn).1 hs _ w (meas_prescribed_major Q w)
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hmaj]
      exact add_le_add le_rfl hmin

theorem typical_shifted_loss_bound {X : ℕ} (hX : 0 < X)
    (hD : 4*⌊(X:ℝ)^(299/1000:ℝ)⌋₊ ≤ X) (Q k : ℕ) (T : ℝ) :
    let S := typicalModuli X k
    let I := quadraticMeanEndpoints X
    (∑ n ∈ I, ∑ r ∈ S, (r.divisors.card:ℝ) * |shiftedRemainder (goldbachPrimePairs n) (goldbachPairWeight n) n
        ((n:ℝ)*finiteSingular X 1 n) r|) ≤
      (∑ r ∈ S, (r.divisors.card:ℝ) * ((I.card:ℝ) * (4*Real.sqrt X*(Real.log X)^2))) +
      (∑ r ∈ S, (r.divisors.card:ℝ)*majorRootMass X r Q T) +
      ∑ r ∈ S, (r.divisors.card:ℝ)*pairedCoeffMass r X
        (prescribedMajorArcs Q (r*T))ᶜ (minorTargetFrequencies X r) (quadraticShiftMatching r) := by
  intro S I
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ r ∈ S, (r.divisors.card:ℝ) * ((I.card:ℝ)*(4*Real.sqrt X*(Real.log X)^2) +
      majorRootMass X r Q T + pairedCoeffMass r X (prescribedMajorArcs Q (r*T))ᶜ
        (minorTargetFrequencies X r) (quadraticShiftMatching r)) := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hrr, hs, ho⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hr).1
      obtain ⟨hr₁,hr₂⟩ := Finset.mem_Icc.mp hrr
      let : NeZero r := ⟨by omega⟩
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (single_modulus_shifted_loss hX ((Nat.mul_le_mul_left 4 hr₂).trans hD)
        hs ho Q T) (Nat.cast_nonneg _)
    _ = _ := by simp [mul_add,Finset.sum_add_distrib]

end

/-! ## Summing the actual major, minor and rare contributions -/

section

open scoped Classical

/-- The same two arc parameters are used on the two sides of the circle
    decomposition. The remaining moduli are exactly the complement of the
    divisor threshold selected by the rare-modulus estimate. -/
theorem quadratic_mean_of_major_and_rare
    (hMajor : ∀ A k : ℕ, ∃ B : ℕ, ∀ m : ℕ, ∀ᶠ X : ℕ in Filter.atTop,
      ∀ (Q : ℕ) (T : ℝ), (Real.log X)^B ≤ Real.sqrt Q → (Real.log X)^B ≤ X*T →
      (Q:ℝ) ≤ (Real.log X)^m → X*T ≤ (Real.log X)^m →
      (∑ r ∈ typicalModuli X k, (r.divisors.card:ℝ)*majorRootMass X r Q T) ≤ (X:ℝ)^2/(Real.log X)^A)
    (hRare : ∀ A : ℕ, ∃ k : ℕ, ∃ C : ℝ, ∀ᶠ X : ℕ in Filter.atTop,
      (∑ n ∈ quadraticMeanEndpoints X,
        ∑ r ∈ (distributionModuli ⌊(X:ℝ)^(299/1000:ℝ)⌋₊).filter
          (fun r => (Real.log X)^k < (r.divisors.card:ℝ)),
        (r.divisors.card:ℝ)*|shiftedRemainder (goldbachPrimePairs n) (goldbachPairWeight n) n
          ((n:ℝ)*finiteSingular X 1 n) r|)*(Real.log X)^A ≤ C*(X:ℝ)^2) :
    QuadraticMeanEstimate := by
  intro A
  obtain ⟨k,C,hr⟩ := hRare A
  obtain ⟨B,hm⟩ := hMajor A k
  obtain ⟨m,ha⟩ := matched_minor_sum_and_parameters A B k
  refine ⟨C+3, Filter.eventually_atTop.mp ?_⟩
  have hloglim := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [hr, hm m, ha, prime_power_total_log_saving A, eventual_four_moduli_le_endpoint,
    Filter.eventually_ge_atTop 1,hloglim] with X hrX hmX haX hpX hDX hX hL
  let L := Real.log (X:ℝ)
  let D := ⌊(X:ℝ)^(299/1000:ℝ)⌋₊
  let S := typicalModuli X k
  let I := quadraticMeanEndpoints X
  let R := (distributionModuli D).filter (fun r => L^k < (r.divisors.card:ℝ))
  let E := fun n r : ℕ => (r.divisors.card:ℝ)*|shiftedRemainder (goldbachPrimePairs n) (goldbachPairWeight n) n
    ((n:ℝ)*finiteSingular X 1 n) r|
  let e := allModuliMinorExponent A B k 1
  let Q := majorDenominatorCut k e X
  let T := (minorParameter e X)^2/X
  change 1 ≤ L at hL
  have hpow : 0 < L^A := pow_pos (zero_lt_one.trans_le hL) _
  obtain ⟨hQt,hTt,hQm,hTm,hmi⟩ := haX
  have hmaj := (le_div_iff₀ hpow).mp (hmX Q T hQt hTt hQm hTm)
  rw [← typical_moduli_eq_matched] at hmi
  have hmin := (le_div_iff₀ hpow).mp hmi
  have hS : S ⊆ distributionModuli D := Finset.filter_subset _ _
  have hI : I ⊆ Finset.Ioc 0 X := by
    intro n hn
    have h := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt h.1,h.2⟩
  have hpk := hpX S I hS hI
  have htyp := mul_le_mul_of_nonneg_right (typical_shifted_loss_bound hX hDX Q k T) hpow.le
  rw [add_mul, add_mul] at htyp
  have htyp' : (∑ n ∈ I, ∑ r ∈ S, E n r)*L^A ≤ 3*(X:ℝ)^2 := by
    exact htyp.trans ((add_le_add (add_le_add hpk hmaj) hmin).trans_eq (by ring))
  have split (n : ℕ) : goldbachQuadraticLoss X n = (∑ r ∈ S, E n r) + ∑ r ∈ R, E n r := by
    change (∑ r ∈ distributionModuli D, E n r) = _
    simpa only [S,R,typicalModuli,not_le,L,D] using
      (Finset.sum_filter_add_sum_filter_not (distributionModuli D)
        (fun r => (r.divisors.card:ℝ) ≤ L^k) (E n)).symm
  change (∑ n ∈ I, goldbachQuadraticLoss X n)*L^A ≤ (C+3)*(X:ℝ)^2
  simp_rw [split]
  rw [Finset.sum_add_distrib,add_mul]
  exact (add_le_add htyp' hrX).trans_eq (by ring)

end

/-- The square-divisor estimate is unconditional. These two distribution estimates
   suffice, with their full logarithmic savings. -/
theorem seven_of_mass_and_penalty (hMass : RoughMassEstimate)
    (hPenalty : ∀ A : ℕ, ∃ N : ℕ, ∀ X ≥ N,
      (((Finset.Ioc (X / 2) X).filter (fun n => 6 ∣ n ∧
        3 * ((roughPairs X n).card : ℝ) * Real.log X / 2 <
          ∑ p ∈ roughPairs X n, penalty X (2 * p * (n - p) + 1))).card : ℝ) *
        (Real.log X) ^ A ≤ X / 3) :
    let bad := fun n : ℕ => 6 ∣ n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (2*p*q+1).primeFactorsList.length ≤ 7; ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card : ℝ)*(Real.log (X : ℝ))^A) ≤ (X : ℝ) :=
  Conjectures.Cuts.Cuta66748c31e7dae88603b97c6 hMass hPenalty
    Conjectures.Cuts.Taskfa6ac3f46e1c59c671c0c60c

end Conjectures.Goldbach.ProductShiftSieve

open Conjectures.Goldbach.ProductShiftSieve in
theorem Conjectures.Goldbach.SevenFactorProductShift :
    let bad := fun n : ℕ => 6 ∣ n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (2*p*q+1).primeFactorsList.length ≤ 7; ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card : ℝ)*(Real.log (X : ℝ))^A) ≤ (X : ℝ) :=
  seven_of_quadratic_mean (quadratic_mean_of_major_and_rare major_mean_for_matching
    (fun A => by simpa only [rareShiftModuli] using rare_moduli_mean_estimate A))
