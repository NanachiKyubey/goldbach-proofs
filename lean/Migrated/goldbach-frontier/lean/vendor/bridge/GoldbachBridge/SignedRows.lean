import GoldbachBridge.Detector
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace GoldbachBridge

/-- Once the two congruences have one solution t, their entire intersection
is a single residue class, including for non-reduced starting classes. -/
theorem divisor_row_residue_class {N e d h k t : ℕ} (he : 0 < e)
    (ht : d*t ≡ N [MOD e]) (hht : h ∣ t) :
    (d*k ≡ N [MOD e] ∧ h ∣ k) ↔ k ≡ t [MOD Nat.lcm (e / Nat.gcd e d) h] := by
  have htz : t ≡ 0 [MOD h] := Nat.modEq_zero_iff_dvd.mpr hht
  constructor
  · rintro ⟨hk, hhk⟩
    exact Nat.mod_lcm ((hk.trans ht.symm).cancel_left_div_gcd he)
      ((Nat.modEq_zero_iff_dvd.mpr hhk).trans htz.symm)
  · intro hk
    have hq := hk.of_dvd (Nat.dvd_lcm_left (e/Nat.gcd e d) h)
    have hh := hk.of_dvd (Nat.dvd_lcm_right (e/Nat.gcd e d) h)
    refine ⟨?_, Nat.modEq_zero_iff_dvd.mp (hh.trans htz)⟩
    have hmul := hq.mul_left' (Nat.gcd e d)
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left e d)] at hmul
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_right e d
    have hscaled := hmul.mul_left a
    have hs (x : ℕ) : a * (e.gcd d * x) = d*x := calc
      _ = (e.gcd d * a) * x := by ac_rfl
      _ = _ := congrArg (fun n => n*x) ha.symm
    rw [hs, hs] at hscaled
    exact hscaled.trans ht

/-- Pulling an L2 estimate on residues back across any map with bounded
fibers. In the arithmetic application the map is inversion on reduced
residues sampled along an interval. -/
theorem square_sum_pullback {ι κ : Type*} [DecidableEq κ] (s : Finset ι)
    (t : Finset κ) (f : ι → κ) (w : κ → ℝ) (cap : ℕ)
    (hmem : ∀ i ∈ s, f i ∈ t)
    (hcap : ∀ j ∈ t, (s.filter (fun i => f i = j)).card ≤ cap) :
    (∑ i ∈ s, (w (f i))^2) ≤ (cap : ℝ) * ∑ j ∈ t, (w j)^2 := by
  classical
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, if f i = j then (w j)^2 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [hmem i hi]
    _ = ∑ j ∈ t, ((s.filter (fun i => f i = j)).card : ℝ) * (w j)^2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      simp
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcap j hj) (sq_nonneg _)

/-- The first-moment form used when a varying residue is sampled with bounded
multiplicity. A single mean square controls all sampled rows. -/
theorem absolute_row_sum_of_residue_energy {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (f : ι → κ) (w : κ → ℝ) (cap : ℕ)
    (hmem : ∀ i ∈ s, f i ∈ t)
    (hcap : ∀ j ∈ t, (s.filter (fun i => f i = j)).card ≤ cap) :
    (∑ i ∈ s, |w (f i)|)^2 ≤ (s.card : ℝ) * ((cap : ℝ) * ∑ j ∈ t, (w j)^2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => |w (f i)|)
  have hfirst : (∑ i ∈ s, |w (f i)|)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (w (f i))^2 := by
    simpa using hcs
  exact hfirst.trans (mul_le_mul_of_nonneg_left (square_sum_pullback s t f w cap hmem hcap)
    (Nat.cast_nonneg _))

/-- Exact identity on any finite test interval, for any complementary weight. -/
theorem weighted_signed_identity (s : Finset ℕ) (w v : ℕ → ℝ)
    (hm : ∀ m ∈ s, 1 < m)
    (hcut : ∀ m ∈ s, ∀ d ∈ m.divisors, m/d ≤ d → v d = 1) :
    (∑ m ∈ s, w m * primeWeight m) =
      (∑ m ∈ s, w m * (muReal m ^ 2 * shortDivisorSum m v)) -
      (∑ m ∈ s, w m * (muReal m * shortDivisorSum m v)) +
      ∑ m ∈ s, w m * longPairSum m v := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m h => ?_
  have hp := disjointPrimeDecomposition (hm m h) v (hcut m h)
  have ht := twice_even_short m v
  have hpoint : primeWeight m = muReal m ^ 2 * shortDivisorSum m v -
      muReal m * shortDivisorSum m v + longPairSum m v := by linarith only [hp, ht]
  rw [hpoint]
  ring

/-- A strict one-sided bound on signed arithmetic terms gives actual prime
witnesses for this target. The strict bound is an input. -/
theorem goldbach_of_signed_margin (N : ℕ) (s : Finset ℕ) (v : ℕ → ℝ)
    (hm : ∀ m ∈ s, 1 < m ∧ m ≤ N)
    (hcut : ∀ m ∈ s, ∀ d ∈ m.divisors, m/d ≤ d → v d = 1)
    (hmargin : (∑ m ∈ s, primeWeight (N-m) * (muReal m * shortDivisorSum m v)) <
      (∑ m ∈ s, primeWeight (N-m) * (muReal m ^ 2 * shortDivisorSum m v)) +
      ∑ m ∈ s, primeWeight (N-m) * longPairSum m v) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  classical
  have h := weighted_signed_identity s (fun m => primeWeight (N-m)) v
    (fun m h => (hm m h).1) hcut
  by_contra hno
  have hz : (∑ m ∈ s, primeWeight (N-m) * primeWeight m) = 0 := by
    apply Finset.sum_eq_zero
    intro m hmem
    by_cases hp : m.Prime
    · have hq : ¬(N-m).Prime := fun hq =>
        hno ⟨m, N-m, hp, hq, Nat.add_sub_of_le (hm m hmem).2⟩
      simp [primeWeight, hq]
    · simp [primeWeight, hp]
  linarith only [h, hz, hmargin]

/-- The progression on which Poisson summation is performed in the signed
additive determinant problem. t is an inverse of n modulo m. The inequality
retains exactly the nonnegative solutions, including the boundary v=0. -/
theorem additive_determinant_row {m n t j f : ℕ} (ht : n*t ≡ 1 [MOD m]) :
    (∃ v : ℕ, m*v + n*f = j) ↔ n*f ≤ j ∧ f ≡ j*t [MOD m] := by
  have inv (z : ℕ) : n*t*z ≡ z [MOD m] := by simpa using ht.mul_right z
  constructor
  · rintro ⟨v, hv⟩
    have hle : n*f ≤ j := by omega
    have hc : n*f ≡ j [MOD m] := by
      rw [← hv]
      exact Nat.ModEq.modulus_mul_add.symm
    refine ⟨hle, (inv f).symm.trans ?_⟩
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hc.mul_right t
  · rintro ⟨hle, hf⟩
    have hc : n*f ≡ j [MOD m] := by
      have hm := hf.mul_left n
      have hperm : n*(j*t) = n*t*j := by ac_rfl
      rw [hperm] at hm
      exact hm.trans (inv j)
    obtain ⟨v, hv⟩ := (Nat.modEq_iff_dvd' hle).mp hc
    exact ⟨v, by omega⟩

/-- Exponents after averaging the Poisson frequencies in the determinant
theorem, with k of size N^(1/2) and e of size N^t. The analytic estimate
itself is proved in the accompanying note. -/
theorem determinant_exponent_window (t : ℝ) :
    ((17/20)*(1/2+t) + (1/4)*t - (3/20)*(t-1/2) < 1 ∧
      (7/8)*(1/2+t) + (1/8)*t < 1) ↔ t < 10/19 := by
  constructor
  · rintro ⟨h, _⟩
    linarith
  · intro h
    constructor <;> linarith

theorem determinant_test_exponents :
    (1/2 : ℝ) + (19/20)*(21/40) = 799/800 ∧
    (7/16 : ℝ) + 21/40 = 77/80 ∧
    (1/2 : ℝ) + (19/20)*(17/32) = 1 + 3/640 := by norm_num

/-- Distinct prime divisors from a chosen finite set. -/
def primeMarks (s : Finset ℕ) (n : ℕ) : Finset ℕ := s.filter (fun p => p ∣ n)

theorem primeMarks_mul (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    {p : ℕ} (hp : p ∈ s) (b : ℕ) :
    primeMarks s (p*b) = insert p (primeMarks s b) := by
  ext q
  by_cases hq : q ∈ s
  · simp [primeMarks, hq, (hs q hq).dvd_mul, Nat.prime_dvd_prime_iff_eq (hs q hq) (hs p hp)]
  · have hne : q ≠ p := fun h => hq (h ▸ hp)
    simp [primeMarks, hq, hne]

/-- Factor out one marked prime from the Möbius function without counting a
product multiple times. Its correcting weight depends only on the cofactor. -/
theorem mobius_marked_prime_identity (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n : ℕ) :
    (if (primeMarks s n).Nonempty then muReal n else 0) =
      ∑ p ∈ primeMarks s n, if p.Coprime (n/p) then
        -muReal (n/p) / (1 + ((primeMarks s (n/p)).card : ℝ)) else 0 := by
  classical
  by_cases hne : (primeMarks s n).Nonempty
  · rw [if_pos hne]
    have hc : ((primeMarks s n).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr hne).ne'
    calc
      _ = ∑ _p ∈ primeMarks s n, muReal n / ((primeMarks s n).card : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp
      _ = _ := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hps, hdiv⟩ := Finset.mem_filter.mp hp
        have hprod := Nat.mul_div_cancel' hdiv
        have hp' := hs p hps
        by_cases hco : p.Coprime (n/p)
        · rw [if_pos hco]
          have hm : muReal n = -muReal (n/p) := by
            have hmul : muReal (p*(n/p)) = muReal p * muReal (n/p) := by
              simp [muReal, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hco]
            rw [hprod] at hmul
            simpa [muReal, ArithmeticFunction.moebius_apply_prime hp'] using hmul
          have hnot : p ∉ primeMarks s (n/p) := fun hh =>
            hp'.coprime_iff_not_dvd.mp hco (Finset.mem_filter.mp hh).2
          have hmark := primeMarks_mul s hs hps (n/p)
          rw [hprod] at hmark
          rw [hm, hmark, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one, add_comm]
        · have hns : ¬Squarefree n := by
            intro hn
            exact hco (Nat.squarefree_mul_iff.mp (show Squarefree (p*(n/p)) by
              simpa only [hprod] using hn)).1
          simp [hco, muReal, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [he]

end GoldbachBridge
