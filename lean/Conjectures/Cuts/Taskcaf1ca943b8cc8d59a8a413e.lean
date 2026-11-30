import Mathlib
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Cuts.Taskedf57c34465900af937f8755

open Finset
open FrequencyPerturbation

namespace Conjectures.Goldbach.DenominatorArcs

noncomputable section

def fourier (c : ℕ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  ∑ m ∈ range n, c m * E ((m : ℝ) * x)

def energy (c : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑ m ∈ range n, ‖c m‖ ^ 2

def fractions (Q : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 Q).sigma fun q => (range q).filter fun a => a.Coprime q

def center (p : Σ _ : ℕ, ℕ) : ℝ := (p.2 : ℝ) / p.1

/-- An upper bound for the energy anywhere in the arc, calculated at its center. -/
def certificate (c : ℕ → ℂ) (n : ℕ) (h x : ℝ) : ℝ :=
  2 * ‖fourier c n x‖ ^ 2 + 2 * (2 * Real.pi * h) ^ 2 * (n : ℝ) *
    ∑ k ∈ range (n - 1), ‖fourier c (k + 1) x‖ ^ 2

theorem certificate_nonneg (c : ℕ → ℂ) (n : ℕ) (h x : ℝ) :
    0 ≤ certificate c n h x := by unfold certificate; positivity

theorem whole_arc_le_certificate (c : ℕ → ℂ) (n : ℕ) (x e h : ℝ)
    (he : |e| ≤ h) : ‖fourier c n (x + e)‖ ^ 2 ≤ certificate c n h x := by
  let f := fun j : ℕ => c j * E ((j : ℝ) * x)
  let g := fun j : ℕ => E ((j : ℝ) * e)
  let u := fun k : ℕ => ‖fourier c (k + 1) x‖
  let d := 2 * Real.pi * h
  have hd : 0 ≤ d := mul_nonneg (by positivity) ((abs_nonneg _).trans he)
  have shift : fourier c n (x + e) = ∑ j ∈ range n, f j * g j := by
    unfold fourier
    apply sum_congr rfl
    intro j _
    simp only [f, g, mul_add, E_add, mul_assoc]
  have abel : (∑ j ∈ range n, f j * g j) =
      fourier c n x * g (n - 1) -
      ∑ k ∈ range (n - 1), fourier c (k + 1) x * (g (k + 1) - g k) :=
    sum_range_by_parts' f g n
  have tail : ‖∑ k ∈ range (n - 1), fourier c (k + 1) x * (g (k + 1) - g k)‖ ≤
      (∑ k ∈ range (n - 1), u k) * d := by
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro k _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((E_step k e).trans (mul_le_mul_of_nonneg_left he (by positivity))) (norm_nonneg _)
  have bound : ‖fourier c n (x + e)‖ ≤
      ‖fourier c n x‖ + (∑ k ∈ range (n - 1), u k) * d := by
    rw [shift, abel]
    refine (norm_sub_le _ _).trans (add_le_add ?_ tail)
    simp [g, E_norm]
  have cs : (∑ k ∈ range (n - 1), u k) ^ 2 ≤
      (n : ℝ) * ∑ k ∈ range (n - 1), u k ^ 2 := by
    apply (sq_sum_le_card_mul_sum_sq (s := range (n - 1)) (f := u)).trans
    rw [card_range]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (by positivity)
  have sqbound := pow_le_pow_left₀ (norm_nonneg _) bound 2
  have t := mul_le_mul_of_nonneg_right cs (sq_nonneg d)
  change _ ≤ 2 * ‖fourier c n x‖ ^ 2 + 2 * d ^ 2 * (n : ℝ) * _
  nlinarith only [sqbound, t, sq_nonneg (‖fourier c n x‖ - (∑ k ∈ range (n - 1), u k) * d)]

theorem center_large_sieve (c : ℕ → ℂ) (n Q : ℕ) :
    (∑ p ∈ fractions Q, ‖fourier c n (center p)‖ ^ 2) ≤
      (Real.pi * (n : ℝ) + (Q : ℝ) ^ 2) * energy c n := by
  unfold fractions
  rw [sum_sigma]
  simpa only [fourier, center, energy, E, Nat.zero_add, Nat.Ico_zero_eq_range] using
    Conjectures.Goldbach.AnalyticLargeSieve 0 n Q c

theorem certificate_mass (c : ℕ → ℂ) (n Q : ℕ) (h : ℝ) :
    (∑ p ∈ fractions Q, certificate c n h (center p)) ≤
      2 * (1 + (2 * Real.pi * h * (n : ℝ)) ^ 2) *
        (Real.pi * (n : ℝ) + (Q : ℝ) ^ 2) * energy c n := by
  let A := (Real.pi * (n : ℝ) + (Q : ℝ) ^ 2) * energy c n
  have hA : 0 ≤ A := by dsimp [A, energy]; positivity
  have hpref (k : ℕ) (hk : k ≤ n) :
      (∑ p ∈ fractions Q, ‖fourier c k (center p)‖ ^ 2) ≤ A := by
    apply (center_large_sieve c k Q).trans
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    have henergy : energy c k ≤ energy c n :=
      sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _ => sq_nonneg _)
    dsimp only [A]
    exact mul_le_mul (by gcongr) henergy (by dsimp [energy]; positivity) (by positivity)
  have hall : (∑ p ∈ fractions Q, ∑ k ∈ range (n - 1), ‖fourier c (k + 1) (center p)‖ ^ 2)
      ≤ (n : ℝ) * A := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _k ∈ range (n - 1), A := sum_le_sum fun k hk => hpref (k + 1) (by
        have := mem_range.mp hk
        omega)
      _ = ((n - 1 : ℕ) : ℝ) * A := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hA
  simp only [certificate, sum_add_distrib, ← mul_sum]
  calc
    _ ≤ 2 * A + 2 * (2 * Real.pi * h) ^ 2 * (n : ℝ) * ((n : ℝ) * A) := by
      have first := mul_le_mul_of_nonneg_left (hpref n le_rfl) (by norm_num : (0 : ℝ) ≤ 2)
      have rest := mul_le_mul_of_nonneg_left hall (by positivity : (0 : ℝ) ≤ 2 * (2 * Real.pi * h) ^ 2 * (n : ℝ))
      linarith only [first, rest]
    _ = _ := by dsimp [A]; ring

/-- The exceptional pairs are selected using only the unperturbed rational center. -/
def exceptionalPairs (c : ℕ → ℂ) (n Q : ℕ) (h L : ℝ) : Finset (Σ _ : ℕ, ℕ) := by
  classical exact (fractions Q).filter fun p => L ^ 2 ≤ certificate c n h (center p)

def exceptionalModuli (c : ℕ → ℂ) (n Q : ℕ) (h L : ℝ) : Finset ℕ :=
  (exceptionalPairs c n Q h L).image Sigma.fst

theorem exceptional_count (c : ℕ → ℂ) (n Q : ℕ) (h L : ℝ) :
    ((exceptionalModuli c n Q h L).card : ℝ) * L ^ 2 ≤
      2 * (1 + (2 * Real.pi * h * (n : ℝ)) ^ 2) *
        (Real.pi * (n : ℝ) + (Q : ℝ) ^ 2) * energy c n := by
  classical
  let P := exceptionalPairs c n Q h L
  have hc : (exceptionalModuli c n Q h L).card ≤ P.card := card_image_le
  calc
    _ ≤ (P.card : ℝ) * L ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
    _ = ∑ _p ∈ P, L ^ 2 := by simp
    _ ≤ ∑ p ∈ P, certificate c n h (center p) := by
      apply sum_le_sum
      intro p hp
      exact (mem_filter.mp hp).2
    _ ≤ ∑ p ∈ fractions Q, certificate c n h (center p) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => certificate_nonneg ..)
    _ ≤ _ := certificate_mass ..

theorem off_exceptional (c : ℕ → ℂ) (n Q q a : ℕ) (h L e : ℝ)
    (hq : q ∈ Icc 1 Q) (ha : a < q) (hc : a.Coprime q)
    (hgood : q ∉ exceptionalModuli c n Q h L) (he : |e| ≤ h) (hL : 0 ≤ L) :
    ‖fourier c n ((a : ℝ) / q + e)‖ < L := by
  classical
  let p : Σ _ : ℕ, ℕ := ⟨q, a⟩
  have hp : p ∈ fractions Q := mem_sigma.mpr ⟨hq, mem_filter.mpr ⟨mem_range.mpr ha, hc⟩⟩
  have hsmall : certificate c n h (center p) < L ^ 2 := by
    by_contra! hlarge
    exact hgood (mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, hlarge⟩, rfl⟩)
  have hs := (whole_arc_le_certificate c n (center p) e h he).trans_lt hsmall
  change ‖fourier c n ((a : ℝ) / q + e)‖ ^ 2 < L ^ 2 at hs
  nlinarith only [hs, hL, norm_nonneg (fourier c n ((a : ℝ) / q + e))]

def mangoldt (m : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt m : ℝ)

def primeWeight (m : ℕ) : ℂ := if m.Prime then mangoldt m else 0

theorem mangoldt_energy (n : ℕ) (hn : 1 ≤ n) :
    energy mangoldt n ≤ (Real.log 4 + 4) * n * Real.log n := by
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  calc
    _ ≤ ∑ m ∈ range n, (ArithmeticFunction.vonMangoldt m : ℝ) * Real.log n := by
      apply sum_le_sum
      intro m hm
      have hm' : m < n := mem_range.mp hm
      have hm0 := ArithmeticFunction.vonMangoldt_nonneg (n := m)
      have hup : ArithmeticFunction.vonMangoldt m ≤ Real.log (n : ℝ) := by
        by_cases h : m = 0
        · simpa [h] using hlog
        exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
          (by exact_mod_cast Nat.pos_of_ne_zero h) (by exact_mod_cast hm'.le))
      simpa only [mangoldt, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm0, sq] using
        mul_le_mul_of_nonneg_left hup hm0
    _ = (∑ m ∈ range n, (ArithmeticFunction.vonMangoldt m : ℝ)) * Real.log n := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Chebyshev.sum_range_vonMangoldt_le n) hlog

theorem prime_energy_le (n : ℕ) : energy primeWeight n ≤ energy mangoldt n := by
  apply sum_le_sum
  intro m _
  by_cases h : m.Prime
  · simp [primeWeight, h]
  · simp [primeWeight, h]

/-- A determinant-one neighbor whose denominator lies in a prescribed interval of length q. -/
theorem neighbor_above (q : ℕ) (a : ℤ) (hq : 0 < q) (hc : a.natAbs.Coprime q)
    (R : ℝ) (hR : 0 < R) :
    ∃ (r : ℕ) (b : ℤ), R ≤ r ∧ (r : ℝ) < R + q ∧
      (q : ℤ) * b - a * (r : ℤ) = 1 ∧ b.natAbs.Coprime r := by
  have hz : IsCoprime a (q : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc)
  obtain ⟨u, v, huv⟩ := hz
  let k : ℤ := ⌈(R + (u : ℝ)) / q⌉
  let z : ℤ := (q : ℤ) * k - u
  let b : ℤ := v + a * k
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hzcast : (z : ℝ) = (q : ℝ) * (k : ℝ) - (u : ℝ) := by simp [z]
  have lo := (div_le_iff₀ hqr).mp (Int.le_ceil ((R + (u : ℝ)) / q))
  change R + (u : ℝ) ≤ (k : ℝ) * q at lo
  have hi := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((R + (u : ℝ)) / q)) hqr
  change (k : ℝ) * q < ((R + (u : ℝ)) / q + 1) * q at hi
  rw [add_mul, div_mul_cancel₀ _ hqr.ne', one_mul] at hi
  have hzlo : R ≤ (z : ℝ) := by rw [hzcast]; linarith
  have hzhi : (z : ℝ) < R + q := by rw [hzcast]; linarith
  have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast hR.le.trans hzlo
  let r := z.toNat
  have hrc : (r : ℤ) = z := Int.toNat_of_nonneg hz0
  have hrr : (r : ℝ) = (z : ℝ) := by exact_mod_cast hrc
  have hdet : (q : ℤ) * b - a * (r : ℤ) = 1 := by
    rw [hrc]
    dsimp [b, z]
    linear_combination huv
  refine ⟨r, b, hrr ▸ hzlo, hrr ▸ hzhi, hdet, ?_⟩
  have hcop : IsCoprime b (r : ℤ) := ⟨(q : ℤ), -a, by linear_combination hdet⟩
  simpa using Int.isCoprime_iff_nat_coprime.mp hcop

private theorem recenter_positive (n q : ℕ) (a : ℤ) (x : ℝ) (hq : 0 < q)
    (hn : 0 < n) (hc : a.natAbs.Coprime q) (hq2 : q ^ 2 ≤ n)
    (hx : (a : ℝ) / q < x) (hwidth : x - (a : ℝ) / q ≤ 1 / ((q : ℝ) * Real.sqrt n)) :
    let e := x - (a : ℝ) / q
    let B := (q : ℝ) * n * e
    ∃ (r : ℕ) (b : ℤ), 0 < r ∧ b.natAbs.Coprime r ∧
      |x - (b : ℝ) / r| ≤ 1 / (n : ℝ) ∧ B ≤ 2 * r ∧ B * r ≤ 2 * n := by
  intro e B
  let R := 1 / ((q : ℝ) * e)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have he : 0 < e := sub_pos.mpr hx
  have hR : 0 < R := by dsimp [R]; positivity
  have hes : e * ((q : ℝ) * Real.sqrt n) ≤ 1 :=
    (le_div_iff₀ (mul_pos hqr (Real.sqrt_pos.mpr hnr))).mp hwidth
  have hroot : Real.sqrt (n : ℝ) ≤ R := by
    apply (le_div_iff₀ (mul_pos hqr he)).mpr
    linarith only [hes]
  have hqroot : (q : ℝ) ≤ Real.sqrt n := (Real.le_sqrt hqr.le hnr.le).mpr (by exact_mod_cast hq2)
  obtain ⟨r, b, hr, hrhi, hdet, hcop⟩ := neighbor_above q a hq hc R hR
  have hrpos : (0 : ℝ) < r := hR.trans_le hr
  have hrnat : 0 < r := by exact_mod_cast hrpos
  have hdet' : (q : ℝ) * (b : ℝ) - (a : ℝ) * (r : ℝ) = 1 := by exact_mod_cast hdet
  have hre : R * ((q : ℝ) * e) = 1 := by dsimp [R]; field_simp
  have hident : x - (b : ℝ) / r = ((r : ℝ) - R) / ((q : ℝ) * r * R) := by
    have hx' : x = e + (a : ℝ) / q := by dsimp [e]; ring
    rw [hx']
    field_simp [hqr.ne', hrpos.ne', hR.ne']
    linear_combination (r : ℝ) * hre - R * hdet'
  have hNr : (n : ℝ) ≤ R * (r : ℝ) := by
    calc
      (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt n := (Real.mul_self_sqrt hnr.le).symm
      _ ≤ _ := mul_le_mul hroot (hroot.trans hr) (Real.sqrt_nonneg _) hR.le
  have hB : B * R = n := by dsimp only [B]; linear_combination (n : ℝ) * hre
  have hBpos : 0 < B := by dsimp [B]; positivity
  refine ⟨r, b, hrnat, hcop, ?_, ?_, ?_⟩
  · rw [hident, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hr) (by positivity))]
    calc
      _ ≤ (q : ℝ) / ((q : ℝ) * r * R) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      _ = 1 / (R * (r : ℝ)) := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le hnr hNr
  · have hBr : B ≤ (r : ℝ) := (le_of_mul_le_mul_right (by rw [hB, mul_comm (r : ℝ) R]; exact hNr) hR)
    linarith
  · have hr2 : (r : ℝ) ≤ 2 * R := by linarith [hqroot.trans hroot]
    calc
      _ ≤ B * (2 * R) := mul_le_mul_of_nonneg_left hr2 hBpos.le
      _ = 2 * n := by linear_combination 2 * hB

/-- Every admissible real phase has a reduced center within one inverse length,
with both rational budgets comparable to the reciprocal of the original B. -/
theorem recenter (n q : ℕ) (a : ℤ) (x : ℝ) (hn : 0 < n) (hq : 0 < q)
    (hq2 : q ^ 2 ≤ n) (hc : a.natAbs.Coprime q)
    (hwidth : |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt n)) :
    let B := max (q : ℝ) ((q : ℝ) * n * |x - (a : ℝ) / q|)
    ∃ (r : ℕ) (b : ℤ), 0 < r ∧ b.natAbs.Coprime r ∧
      |x - (b : ℝ) / r| ≤ 1 / (n : ℝ) ∧ B ≤ 2 * r ∧ B * r ≤ 2 * n := by
  intro B
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases hshort : |x - (a : ℝ) / q| ≤ 1 / (n : ℝ)
  · have ht := (le_div_iff₀ hnr).mp hshort
    have hB : B = q := max_eq_left (by nlinarith only [mul_le_mul_of_nonneg_left ht hqr.le])
    rw [hB]
    refine ⟨q, a, hq, hc, hshort, by linarith, ?_⟩
    have hs : (q : ℝ) ^ 2 ≤ n := by exact_mod_cast hq2
    nlinarith
  have hlong : 1 < (n : ℝ) * |x - (a : ℝ) / q| := by
    have := (div_lt_iff₀ hnr).mp (lt_of_not_ge hshort)
    linarith
  have hB : B = (q : ℝ) * n * |x - (a : ℝ) / q| := max_eq_right (by
    nlinarith only [mul_le_mul_of_nonneg_left hlong.le hqr.le])
  rw [hB]
  rcases lt_trichotomy ((a : ℝ) / q) x with hpos | heq | hneg
  · rw [abs_of_pos (sub_pos.mpr hpos)] at hwidth ⊢
    exact recenter_positive n q a x hq hn hc hq2 hpos hwidth
  · exfalso
    rw [heq, sub_self, abs_zero, mul_zero] at hlong
    linarith
  · have hnabs : |-x - ((-a : ℤ) : ℝ) / q| = |x - (a : ℝ) / q| := by
      rw [Int.cast_neg, neg_div, show -x - -((a : ℝ) / q) = -(x - (a : ℝ) / q) by ring, abs_neg]
    have hnpos : ((-a : ℤ) : ℝ) / q < -x := by
      rw [Int.cast_neg, neg_div]
      exact neg_lt_neg hneg
    have hw' : -x - ((-a : ℤ) : ℝ) / q ≤ 1 / ((q : ℝ) * Real.sqrt n) :=
      (le_abs_self _).trans (hnabs.trans_le hwidth)
    obtain ⟨r, b, hr, hbc, he, hlo, hhi⟩ :=
      recenter_positive n q (-a) (-x) hq hn (by simpa using hc) hq2 hnpos hw'
    refine ⟨r, -b, hr, by simpa using hbc, ?_, ?_, ?_⟩
    · have hs : |x - ((-b : ℤ) : ℝ) / r| = |-x - (b : ℝ) / r| := by
        rw [Int.cast_neg, neg_div]
        rw [← abs_neg (-x - (b : ℝ) / r)]
        congr 1
        ring
      rwa [hs]
    · rwa [← hnabs, abs_of_pos (sub_pos.mpr hnpos)]
    · rwa [← hnabs, abs_of_pos (sub_pos.mpr hnpos)]

def profile (c : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℝ :=
  ‖fourier c n t‖ ^ 2 + (∑ k ∈ range (n - 1), ‖fourier c (k + 1) t‖ ^ 2) / n

theorem profile_controls (c : ℕ → ℂ) (n : ℕ) (hn : 0 < n) (t x : ℝ)
    (h : |x - t| ≤ 1 / (n : ℝ)) :
    ‖fourier c n x‖ ^ 2 ≤ (2 + 8 * Real.pi ^ 2) * profile c n t := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have first := whole_arc_le_certificate c n t (x - t) (1 / (n : ℝ)) h
  rw [add_sub_cancel] at first
  refine first.trans ?_
  let V := (∑ k ∈ range (n - 1), ‖fourier c (k + 1) t‖ ^ 2) / (n : ℝ)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have heq : certificate c n (1 / (n : ℝ)) t = 2 * ‖fourier c n t‖ ^ 2 + 8 * Real.pi ^ 2 * V := by
    unfold certificate V
    field_simp
    ring
  rw [heq]
  change _ ≤ (2 + 8 * Real.pi ^ 2) * (‖fourier c n t‖ ^ 2 + V)
  nlinarith only [hV, mul_nonneg (sq_nonneg Real.pi) (sq_nonneg ‖fourier c n t‖)]

theorem profile_mass (c : ℕ → ℂ) (n Q : ℕ) (hn : 0 < n) :
    (∑ p ∈ fractions Q, profile c n (center p)) ≤
      2 * (Real.pi * (n : ℝ) + (Q : ℝ) ^ 2) * energy c n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  let h : ℝ := 1 / (2 * Real.pi * n)
  have hh : 2 * Real.pi * h = 1 / (n : ℝ) := by dsimp [h]; field_simp
  have hc (t : ℝ) : certificate c n h t = 2 * profile c n t := by
    unfold certificate profile
    rw [hh]
    field_simp
  have hm := certificate_mass c n Q h
  simp_rw [hc] at hm
  rw [← mul_sum, hh, one_div_mul_cancel hnr.ne'] at hm
  linarith

theorem prime_fourier_form (n : ℕ) (t : ℝ) :
    fourier primeWeight n t =
      ∑ m ∈ (range n).filter Nat.Prime, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
  unfold fourier
  rw [sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases hm : m.Prime <;> simp [primeWeight, mangoldt, E, hm, mul_assoc]

/-- In each dyadic denominator interval the bound counts reduced fractions,
so it also bounds the number of moduli with even one exceptional numerator. -/
theorem dyadic_profile_exceptions (n Q : ℕ) (hn : 0 < n) (hQ : 0 < Q)
    (K : ℝ) (hK : 0 ≤ K) (P : Finset (Σ _ : ℕ, ℕ)) (hP : P ⊆ fractions (2 * Q))
    (hbad : ∀ p ∈ P, Q ≤ p.1 ∧ K * max ((n : ℝ) ^ 2 / p.1) ((n : ℝ) * p.1) ≤
      profile primeWeight n (center p)) :
    (P.card : ℝ) * K ≤ 24 * (Real.log 4 + 4) * Q * Real.log n := by
  let D := (n : ℝ) ^ 2 + n * (Q : ℝ) ^ 2
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hD : 0 < D := by dsimp [D]; positivity
  have point (p) (hp : p ∈ P) : K * D ≤ 3 * (Q : ℝ) * profile primeWeight n (center p) := by
    obtain ⟨hl, he⟩ := hbad p hp
    have hu := (mem_Icc.mp (mem_sigma.mp (hP hp)).1).2
    let w := max ((n : ℝ) ^ 2 / p.1) ((n : ℝ) * p.1)
    have hp0 : (0 : ℝ) < p.1 := by exact_mod_cast hQ.trans_le hl
    have hl' : (Q : ℝ) ≤ p.1 := by exact_mod_cast hl
    have hu' : (p.1 : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hu
    have hw : (n : ℝ) * p.1 ≤ w := le_max_right _ _
    have hw0 : 0 ≤ w := (mul_nonneg hnr.le hp0.le).trans hw
    have h1 : (n : ℝ) ^ 2 ≤ w * (2 * (Q : ℝ)) :=
      ((div_le_iff₀ hp0).mp (le_max_left _ _)).trans (mul_le_mul_of_nonneg_left hu' hw0)
    have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hl' hnr.le).trans hw) hQr.le
    have hdw : D ≤ 3 * Q * w := by dsimp [D]; nlinarith only [h1, h2]
    calc
      K * D ≤ K * (3 * Q * w) := mul_le_mul_of_nonneg_left hdw hK
      _ = 3 * Q * (K * w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hc : 0 ≤ Real.log 4 + 4 := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith
  have hm : (∑ p ∈ P, profile primeWeight n (center p)) ≤
      2 * (Real.pi * n + ((2 * Q : ℕ) : ℝ) ^ 2) * ((Real.log 4 + 4) * n * Real.log n) := by
    calc
      _ ≤ ∑ p ∈ fractions (2 * Q), profile primeWeight n (center p) :=
        sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => by unfold profile; positivity)
      _ ≤ _ := (profile_mass primeWeight n (2 * Q) hn).trans
        (mul_le_mul_of_nonneg_left ((prime_energy_le n).trans (mangoldt_energy n hn)) (by positivity))
  have hpi : (Real.pi * n + ((2 * Q : ℕ) : ℝ) ^ 2) * n ≤ 4 * D := by
    dsimp [D]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right Real.pi_le_four (sq_nonneg (n : ℝ))]
  apply le_of_mul_le_mul_right (a := D) _ hD
  calc
    (P.card : ℝ) * K * D = ∑ _p ∈ P, K * D := by simp; ring
    _ ≤ ∑ p ∈ P, 3 * (Q : ℝ) * profile primeWeight n (center p) := sum_le_sum point
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3 * (Q : ℝ))
    _ = (6 * Q * (Real.log 4 + 4) * Real.log n) * ((Real.pi * n + ((2 * Q : ℕ) : ℝ) ^ 2) * n) := by ring
    _ ≤ (6 * Q * (Real.log 4 + 4) * Real.log n) * (4 * D) :=
      mul_le_mul_of_nonneg_left hpi (by positivity)
    _ = _ := by ring

end

end Conjectures.Goldbach.DenominatorArcs

open Conjectures.Goldbach.DenominatorArcs

theorem Conjectures.Cuts.Taskcaf1ca943b8cc8d59a8a413e : (have x1 : (ℕ → ℂ) → ℕ → ℝ → ℂ := fun (x1 : ℕ → ℂ) (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range x2, x1 x4 * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x4 * x3) * Complex.I); ∀ (x2 x3 : ℕ),   (2 : ℕ) ≤ x2 →     (0 : ℕ) < x3 →       x3 ^ (2 : ℕ) ≤ x2 →         ∀ (x7 : ℤ) (x8 : ℝ),           x7.natAbs.Coprime x3 →             |x8 - ↑x7 / ↑x3| ≤ (1 : ℝ) / (↑x3 * √↑x2) →               have x11 : ℝ := Max.max (↑x3) (↑x3 * ↑x2 * |x8 - ↑x7 / ↑x3|);               ∃ (x12 : ℕ) (x13 : ℤ),                 (0 : ℕ) < x12 ∧                   x13.natAbs.Coprime x12 ∧                     |x8 - ↑x13 / ↑x12| ≤ (1 : ℝ) / ↑x2 ∧                       x11 ≤ (2 : ℝ) * ↑x12 ∧                         x11 * ↑x12 ≤ (2 : ℝ) * ↑x2 ∧                           ∀ (x14 : ℕ → ℂ),                             have x15 : ℝ := ↑x13 / ↑x12;                             ‖x1 x14 x2 x8‖ ^ (2 : ℕ) ≤ ((2 : ℝ) + (8 : ℝ) * Real.pi ^ (2 : ℕ)) * (‖x1 x14 x2 x15‖ ^ (2 : ℕ) + (∑ x16 ∈ Finset.range (x2 - (1 : ℕ)), ‖x1 x14 (x16 + (1 : ℕ)) x15‖ ^ (2 : ℕ)) / ↑x2)) := by
  intro F n q hn hq hq2 a x hc hwidth B
  have hn0 : 0 < n := by omega
  obtain ⟨r, b, hr, hbc, hd, hlo, hprod⟩ := recenter n q a x hn0 hq hq2 hc hwidth
  refine ⟨r, b, hr, hbc, hd, hlo, hprod, ?_⟩
  intro c t
  have form (m : ℕ) (y : ℝ) : F c m y = Conjectures.Goldbach.DenominatorArcs.fourier c m y := by
    dsimp only [F, Conjectures.Goldbach.DenominatorArcs.fourier, FrequencyPerturbation.E]
    simp only [mul_assoc]
  simpa only [form, t, profile] using profile_controls c n hn0 ((b : ℝ) / r) x hd
