import Mathlib
import Conjectures.Goldbach.RoughFifthMass

/-!
The rough-fifth candidate count with its singular factor: for every large even `N`,

  `(hits N).card * (log N)^2 ≥ c * N * ∏_{p | N, p > 2} (1 + 1/(p-2))`.

The lower sieve of `Conjectures.Goldbach.RoughFifthMass` (accepted lemma
L-goldbach-rough-fifth-mass) already sieves the reflected sequence `N - p` only by the primes
`q` with `q^5 ≤ N` and `q ∤ N`, with the local density `1/(q-1)`; so its density
`sieveDensity N` carries the factor `∏_{q | N, q^5 ≤ N} (q-1)/(q-2)`.  The only work left is to
keep that factor instead of dropping it: the density over *all* odd primes `q` with `q^5 ≤ N`
is `≥ c / log N` (Mertens, the same computation as `sieveDensity_invlog_lower`), and the
primes `q | N` with `q^5 > N` are at most four, each contributing a factor `≤ 2`.

Adapted from `Conjectures/Goldbach/RoughFifthMass.lean` (the final assembly
`roughFifth_of_fixed_sieve` and `target_of_rosser_main`), used directly rather than copied.
-/

namespace Conjectures.Cuts.Task5c514d8d7d64531c61763ac6_aux

open Finset Filter Real
open scoped BigOperators
open GoldbachRoughFifth
open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens

/-- The odd sieving primes at `N`, whether or not they divide `N`. -/
def oddSievePrimes (N : ℕ) : Finset ℕ :=
  (range (N + 1)).filter fun q => q.Prime ∧ q ^ 5 ≤ N ∧ 2 < q

/-- The density of the reflected sieve when no prime dividing `N` is spared. -/
noncomputable def fullDensity (N : ℕ) : ℝ :=
  ∏ q ∈ oddSievePrimes N, (1 - 1 / ((q : ℝ) - 1))

/-- The singular factor of the statement. -/
noncomputable def sing (N : ℕ) : ℝ :=
  ∏ q ∈ N.primeFactors with (2 : ℕ) < q, ((1 : ℝ) + (1 : ℝ) / ((↑q : ℝ) - (2 : ℝ)))

private lemma sing_one_le (N : ℕ) : 1 ≤ sing N := by
  unfold sing
  refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
    (fun a b ha hb => by nlinarith) (by norm_num) ?_
  intro q hq
  have h2 := (mem_filter.mp hq).2
  have hqR : (2 : ℝ) < q := by exact_mod_cast h2
  have hpos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hnn : (0 : ℝ) ≤ 1 / ((q : ℝ) - 2) := by positivity
  linarith

private lemma sing_nonneg (N : ℕ) : 0 ≤ sing N := (sing_one_le N).trans' (by norm_num)

private lemma const_pow_lt_prod {s : Finset ℕ} (hs : s.Nonempty) {N : ℕ} (hN : 0 < N)
    {g : ℕ → ℕ} (h : ∀ i ∈ s, N < g i) : N ^ s.card < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs (Finset.not_nonempty_empty)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    rcases Finset.eq_empty_or_nonempty s with hse | hsne
    · subst hse
      simpa using h a (Finset.mem_insert_self _ _)
    · have hlt : N ^ s.card < ∏ i ∈ s, g i :=
        ih hsne (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have hfa : N < g a := h a (Finset.mem_insert_self _ _)
      calc
        N ^ s.card * N < N ^ s.card * g a := Nat.mul_lt_mul_of_pos_left hfa (pow_pos hN _)
        _ = g a * N ^ s.card := Nat.mul_comm _ _
        _ ≤ g a * ∏ i ∈ s, g i := Nat.mul_le_mul_left _ hlt.le

private lemma prod_le_const {s : Finset ℕ} {g : ℕ → ℝ} (c : ℝ)
    (hpos : ∀ q ∈ s, 0 < g q) (hle : ∀ q ∈ s, g q ≤ c) :
    ∏ q ∈ s, g q ≤ c ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hpos' : ∀ q ∈ s, 0 < g q := fun q hq => hpos q (Finset.mem_insert_of_mem hq)
    have hle' : ∀ q ∈ s, g q ≤ c := fun q hq => hle q (Finset.mem_insert_of_mem hq)
    have hca : g a ≤ c := hle a (Finset.mem_insert_self a s)
    have hga : 0 < g a := hpos a (Finset.mem_insert_self a s)
    have hc : 0 ≤ c := hga.le.trans hca
    have hprod : 0 ≤ ∏ q ∈ s, g q := (Finset.prod_pos hpos').le
    calc
      g a * ∏ q ∈ s, g q ≤ c * c ^ s.card := mul_le_mul hca (ih hpos' hle') hprod hc
      _ = c ^ (s.card + 1) := by rw [pow_succ, mul_comm]

/-- The logarithmic lower bound `log (1 - 1/(q-1)) ≥ -1/q - 10/q²` for `q ≥ 3`.
Copied from the private `local_log_lower` of `Conjectures.Goldbach.RoughFifthMass`. -/
private lemma local_log_lower {q : ℕ} (hq : 3 ≤ q) :
    -(1 / (q : ℝ)) - 10 * (1 / (q : ℝ) ^ 2) ≤ Real.log (1 - 1 / ((q : ℝ) - 1)) := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : 0 < (q : ℝ) - 1 := by linarith
  have h := (abs_le.mp (abs_log_one_sub_add_le
    (one_div_pos.mpr hpos)
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ q - 1)))).1
  have hdiff : 1 / ((q : ℝ) - 1) - 1 / (q : ℝ) ≤ 2 / (q : ℝ) ^ 2 := by
    field_simp
    nlinarith
  have hs : 1 / ((q : ℝ) - 1) ≤ 2 / (q : ℝ) := by
    rw [div_le_div_iff₀ hpos (by linarith)]
    linarith
  have hs2 := pow_le_pow_left₀ (one_div_nonneg.mpr hpos.le) hs 2
  ring_nf at hs2 hdiff h ⊢
  linarith

/-- The density over all odd primes `q` with `q^5 ≤ N` is at least a constant over `log N`.
Adapted from `sieveDensity_invlog_lower` of `Conjectures.Goldbach.RoughFifthMass`. -/
theorem fullDensity_invlog_lower : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 6 ≤ N →
    c / Real.log (N : ℝ) ≤ fullDensity N := by
  obtain ⟨C, hC, hM⟩ := mertensSecond
  let D := mertensSecondConstant + C / Real.log 2 + 10 * (∑' k : ℕ, 1 / (k : ℝ) ^ 2)
  refine ⟨Real.exp (-D), Real.exp_pos _, ?_⟩
  intro N hN
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hrange (q : ℕ) (hq : q ∈ oddSievePrimes N) : 3 ≤ q := by
    obtain ⟨_, _, _, h2⟩ := mem_filter.mp hq
    omega
  have hsubset : oddSievePrimes N ⊆ primesUpTo N := by
    intro q hq
    obtain ⟨hr, hp, _, _⟩ := mem_filter.mp hq
    exact mem_primesUpTo.mpr ⟨hp, Nat.le_of_lt_succ (mem_range.mp hr)⟩
  have hpos (q : ℕ) (hq : q ∈ oddSievePrimes N) : 0 < 1 - 1 / ((q : ℝ) - 1) := by
    have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hrange q hq
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hprod : 0 < fullDensity N := Finset.prod_pos hpos
  have hlog : Real.log (fullDensity N) =
      ∑ q ∈ oddSievePrimes N, Real.log (1 - 1 / ((q : ℝ) - 1)) :=
    Real.log_prod (fun q hq => (hpos q hq).ne')
  have hsum := Finset.sum_le_sum (fun q (hq : q ∈ oddSievePrimes N) => local_log_lower (hrange q hq))
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← hlog] at hsum
  have hsmall : (∑ q ∈ oddSievePrimes N, 1 / (q : ℝ)) ≤ primeReciprocalSum N :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
  have h2sum : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsq := h2sum.sum_le_tsum (oddSievePrimes N) (fun _ _ => by positivity)
  have hM' := (abs_le.mp (hM (N : ℝ) hNR)).2
  simp only [Nat.floor_natCast] at hM'
  have hdiv : C / Real.log (N : ℝ) ≤ C / Real.log 2 := div_le_div_of_nonneg_left hC.le
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hNR)
  have hb : -D - Real.log (Real.log (N : ℝ)) ≤ Real.log (fullDensity N) := by
    dsimp [D]
    linarith
  have h := Real.exp_le_exp.mpr hb
  rwa [Real.exp_sub, Real.exp_log hL, Real.exp_log hprod] at h

/-- `sieveDensity N` is `fullDensity N` times the local factors of the primes dividing `N`. -/
theorem sieveDensity_sing_lower : ∃ b : ℝ, 0 < b ∧ ∀ N : ℕ, 6 ≤ N → Even N →
    b * sing N / Real.log (N : ℝ) ≤ sieveDensity N := by
  obtain ⟨c, hc, hfull⟩ := fullDensity_invlog_lower
  refine ⟨c / 16, by positivity, ?_⟩
  intro N hN he
  classical
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  let A := N.primeFactors.filter (fun q => 2 < q)
  let B := A.filter (fun q => q ^ 5 ≤ N)
  have hBsub : B ⊆ A := Finset.filter_subset _ _
  have hge3 {q : ℕ} (hq : q ∈ A) : 3 ≤ q := by
    have := (mem_filter.mp hq).2
    omega
  have hfactor {q : ℕ} (hq : q ∈ A) :
      ((1 : ℝ) + 1 / ((q : ℝ) - 2)) = ((q : ℝ) - 1) / ((q : ℝ) - 2) := by
    have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hge3 hq
    have h2 : (q : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  have hgp {q : ℕ} (hq : q ∈ A) : 0 < ((q : ℝ) - 1) / ((q : ℝ) - 2) := by
    have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hge3 hq
    have h1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
    positivity
  have hN0 : N ≠ 0 := by omega
  have hmemA {q : ℕ} : q ∈ A ↔ q.Prime ∧ q ∣ N ∧ 2 < q := by
    simp only [A, mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hd, _⟩, h2⟩
      exact ⟨hp, hd, h2⟩
    · rintro ⟨hp, hd, h2⟩
      exact ⟨⟨hp, hd, hN0⟩, h2⟩
  have hmemB {q : ℕ} : q ∈ B ↔ q.Prime ∧ q ∣ N ∧ 2 < q ∧ q ^ 5 ≤ N := by
    simp only [B, mem_filter, hmemA]
    constructor
    · rintro ⟨⟨hp, hd, h2⟩, h5⟩
      exact ⟨hp, hd, h2, h5⟩
    · rintro ⟨hp, hd, h2, h5⟩
      exact ⟨⟨hp, hd, h2⟩, h5⟩
  have hunion : oddSievePrimes N = sievingPrimes N ∪ B := by
    ext q
    simp only [oddSievePrimes, sievingPrimes, mem_filter, mem_range, mem_union, hmemB]
    constructor
    · rintro ⟨hlt, hp, h5, h2⟩
      by_cases hd : q ∣ N
      · right; exact ⟨hp, hd, h2, h5⟩
      · left; exact ⟨hlt, hp, h5, hd⟩
    · rintro (⟨hlt, hp, h5, hd⟩ | ⟨hp, hd, h2, h5⟩)
      · refine ⟨hlt, hp, h5, ?_⟩
        have hne : q ≠ 2 := fun e => hd (e ▸ even_iff_two_dvd.mp he)
        have := hp.two_le
        omega
      · refine ⟨?_, hp, h5, h2⟩
        have hle : q ≤ N := Nat.le_of_dvd (by omega) hd
        omega
  have hdisj : Disjoint (sievingPrimes N) B := by
    rw [Finset.disjoint_left]
    intro q hq hqB
    have hnd : ¬ q ∣ N := (mem_filter.mp hq).2.2.2
    exact hnd (hmemB.mp hqB).2.1
  have hfull_eq : fullDensity N = sieveDensity N * ∏ q ∈ B, (1 - 1 / ((q : ℝ) - 1)) := by
    unfold fullDensity sieveDensity
    rw [hunion, Finset.prod_union hdisj]
  have hinv : ∏ q ∈ B, (1 - 1 / ((q : ℝ) - 1)) =
      (∏ q ∈ B, ((q : ℝ) - 1) / ((q : ℝ) - 2))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hge3 (hBsub hq)
    have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (q : ℝ) - 2 ≠ 0 := by linarith
    rw [inv_div]
    field_simp
    ring
  have hGpos : 0 < ∏ q ∈ B, ((q : ℝ) - 1) / ((q : ℝ) - 2) :=
    Finset.prod_pos fun q hq => hgp (hBsub hq)
  have hkey : sieveDensity N = fullDensity N * ∏ q ∈ B, ((q : ℝ) - 1) / ((q : ℝ) - 2) := by
    have h := hfull_eq
    rw [hinv] at h
    have h2 := congrArg (fun t : ℝ => t * ∏ q ∈ B, ((q : ℝ) - 1) / ((q : ℝ) - 2)) h
    rw [mul_assoc, inv_mul_cancel₀ hGpos.ne', mul_one] at h2
    exact h2.symm
  have hsing : sing N = (∏ q ∈ B, ((q : ℝ) - 1) / ((q : ℝ) - 2)) *
      ∏ q ∈ A \ B, ((q : ℝ) - 1) / ((q : ℝ) - 2) := by
    have hAeq : B ∪ (A \ B) = A := Finset.union_sdiff_of_subset hBsub
    have hd2 : Disjoint B (A \ B) := disjoint_sdiff_self_right
    calc
      sing N = ∏ q ∈ A, ((1 : ℝ) + 1 / ((q : ℝ) - 2)) := rfl
      _ = ∏ q ∈ A, ((q : ℝ) - 1) / ((q : ℝ) - 2) :=
        Finset.prod_congr rfl fun q hq => hfactor hq
      _ = ∏ q ∈ B ∪ (A \ B), ((q : ℝ) - 1) / ((q : ℝ) - 2) := by rw [hAeq]
      _ = _ := Finset.prod_union hd2
  have hPpos : 0 < ∏ q ∈ A \ B, ((q : ℝ) - 1) / ((q : ℝ) - 2) :=
    Finset.prod_pos fun q hq => hgp ((Finset.sdiff_subset) hq)
  have hcard : (A \ B).card ≤ 4 := by
    by_cases h0 : (A \ B).card = 0
    · omega
    have hne : (A \ B).Nonempty := Finset.card_ne_zero.mp h0
    have hdvd : ∏ q ∈ A \ B, q ∣ N :=
      (Finset.prod_dvd_prod_of_subset (A \ B) N.primeFactors (fun q => q)
        ((Finset.sdiff_subset).trans (Finset.filter_subset _ _))).trans
        (Nat.prod_primeFactors_dvd N)
    have h5 : ∀ q ∈ A \ B, N < q ^ 5 := by
      intro q hq
      have hqA : q ∈ A := (Finset.sdiff_subset) hq
      have hqB : q ∉ B := (Finset.mem_sdiff.mp hq).2
      by_contra! hle
      exact hqB (mem_filter.mpr ⟨hqA, hle⟩)
    have hgt : N ^ (A \ B).card < ∏ q ∈ A \ B, q ^ 5 :=
      const_pow_lt_prod hne (by omega : 0 < N) h5
    have hle : ∏ q ∈ A \ B, q ^ 5 ≤ N ^ 5 := by
      rw [Finset.prod_pow]
      exact Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hdvd) 5
    have hlt : N ^ (A \ B).card < N ^ 5 := lt_of_lt_of_le hgt hle
    by_contra hcard'
    push_neg at hcard'
    exact (not_lt_of_ge (pow_le_pow_right₀ (by omega : (1 : ℕ) ≤ N) hcard')) hlt
  have hle16 : ∏ q ∈ A \ B, ((q : ℝ) - 1) / ((q : ℝ) - 2) ≤ 16 := by
    calc
      ∏ q ∈ A \ B, ((q : ℝ) - 1) / ((q : ℝ) - 2) ≤ (2 : ℝ) ^ (A \ B).card :=
        prod_le_const 2 (fun q hq => hgp ((Finset.sdiff_subset) hq)) (fun q hq => by
          have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hge3 ((Finset.sdiff_subset) hq)
          have h2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
          rw [div_le_iff₀ h2]
          linarith)
      _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hcard
      _ = 16 := by norm_num
  have hfull_nonneg : 0 ≤ fullDensity N := (hfull N hN).trans' (by positivity)
  have hmain : fullDensity N * sing N / 16 ≤ sieveDensity N := by
    calc
      fullDensity N * sing N / 16
          = (fullDensity N * ∏ q ∈ B, ((q : ℝ) - 1) / ((q : ℝ) - 2)) *
              (∏ q ∈ A \ B, ((q : ℝ) - 1) / ((q : ℝ) - 2)) / 16 := by
            rw [hsing]; ring
      _ ≤ (fullDensity N * ∏ q ∈ B, ((q : ℝ) - 1) / ((q : ℝ) - 2)) * 16 / 16 := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle16 ?_) (by norm_num)
            exact mul_nonneg hfull_nonneg hGpos.le
      _ = fullDensity N * ∏ q ∈ B, ((q : ℝ) - 1) / ((q : ℝ) - 2) := by ring
      _ = sieveDensity N := hkey.symm
  calc
    c / 16 * sing N / Real.log (N : ℝ)
        = (c / Real.log (N : ℝ)) * (sing N / 16) := by ring
    _ ≤ fullDensity N * (sing N / 16) :=
        mul_le_mul_of_nonneg_right (hfull N hN) (div_nonneg (sing_nonneg N) (by norm_num))
    _ = fullDensity N * sing N / 16 := by ring
    _ ≤ sieveDensity N := hmain

/-- The weighted sifted count is at most the number of hits times `log N`.
Copied from the private `centralSieve_siftedSum_le_count` of
`Conjectures.Goldbach.RoughFifthMass`. -/
private theorem siftedSum_le_count (N : ℕ) (hN : 6 ≤ N) (he : Even N) :
    (centralSieve N he).siftedSum ≤ ((hits N).card : ℝ) * Real.log N := by
  rw [centralSieve_siftedSum N hN he]
  calc
    _ ≤ ∑ _p ∈ hits N, Real.log N := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hr, hprime, _⟩ := mem_filter.mp hp
      exact Real.log_le_log (by exact_mod_cast hprime.pos)
        (by exact_mod_cast (mem_range.mp hr).le)
    _ = _ := by simp

/-- The rough-fifth candidate count with the singular factor. -/
theorem weighted_rough :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      c * (N : ℝ) * sing N ≤ ((hits N).card : ℝ) * Real.log (N : ℝ) ^ 2 := by
  obtain ⟨K, hK, hlocal⟩ := short_interval_product_input
  obtain ⟨k, hk, D₀, hmain⟩ := RoughFifthSieve.fixedLowerDensity hK
  obtain ⟨E, hE, hdist⟩ := roughFifth_central_prime_distribution 2 (by norm_num)
  obtain ⟨b, hb, hden⟩ := sieveDensity_sing_lower
  have hloglarge : ∀ᶠ N : ℕ in atTop, 16 * E / (k * b) ≤ Real.log (N : ℝ) := by
    simpa only [Function.comp_apply] using
      (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (16 * E / (k * b))
  have hev : ∀ᶠ N : ℕ in atTop, Even N →
      k * b / 8 * (N : ℝ) * sing N ≤ ((hits N).card : ℝ) * Real.log (N : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop (32 : ℕ),
      RoughFifthGeometry.tendsto_level.eventually (eventually_ge_atTop D₀),
      RoughFifthGeometry.eventually_fifth_factor_cutoffs, hdist, hloglarge]
      with N hN hD hcuts hB hlog
    intro he
    have h6 : 6 ≤ N := by omega
    have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlen : (N : ℝ) / 4 ≤ (centralSieve N he).totalMass :=
      central_prefix_length_ge_quarter N (by omega)
    have htot : 0 ≤ (centralSieve N he).totalMass := (by positivity : 0 ≤ (N : ℝ) / 4).trans hlen
    have hdenN := hden N h6 he
    have hmass : k * ((N : ℝ) / 4) * (b * sing N / Real.log (N : ℝ)) ≤
        k * (centralSieve N he).totalMass * sieveDensity N := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hlen hk.le) hdenN ?_ ?_
      · exact div_nonneg (mul_nonneg hb.le (sing_nonneg N)) hl.le
      · exact mul_nonneg hk.le htot
    let D := RoughFifthGeometry.level N
    let z := ⌈(D : ℝ) ^ (1 / (11 / 5 : ℝ))⌉₊
    have hcut (p : ℕ) (hp : p ∈ (GoldbachRoughFifth.primorial N).primeFactors) : p < z ∧ p < D := by
      rw [GoldbachRoughFifth.primorial_factors] at hp
      exact hcuts p (mem_filter.mp hp).2.2.1
    have hz : 2 ≤ z := (hcuts 2 (by norm_num; omega)).1.le
    obtain ⟨hprod, htab⟩ := local_sieve_table N he D z (fun p hp => (hcut p hp).1)
    have lower := hmain D hD (centralSieve N he) (hlocal N he) hz
    have hfin := finite_lower_for_central N h6 he D (fun p hp => (hcut p hp).2)
      (by rw [htab, ← hprod]; exact lower)
    have hcutD : (D : ℝ) ≤ (N : ℝ) ^ (9 / 20 : ℝ) := Nat.floor_le (by positivity)
    have herr := hB D (GoldbachRoughFifth.primorial N) hcutD (GoldbachRoughFifth.primorial_coprime N).symm
    dsimp only at herr
    rw [Real.rpow_two] at herr
    have hremSum :
        (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ GoldbachRoughFifth.primorial N), |(centralSieve N he).rem d|) ≤
          E * N / (Real.log N) ^ 2 := by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) herr
      intro d hd
      rw [centralSieve_rem_bv h6 he d]
    have hchain : k * ((N : ℝ) / 4) * (b * sing N / Real.log (N : ℝ)) -
        E * N / (Real.log N) ^ 2 ≤ ((hits N).card : ℝ) * Real.log N :=
      (sub_le_sub hmass hremSum).trans (hfin.trans (siftedSum_le_count N h6 he))
    have hlog' : 16 * E ≤ Real.log (N : ℝ) * (k * b) :=
      (div_le_iff₀ (mul_pos hk hb)).mp hlog
    have hE' : E / Real.log (N : ℝ) ≤ k * b / 16 * sing N := by
      have h1 : E / Real.log (N : ℝ) ≤ k * b / 16 := by
        rw [div_le_iff₀ hl]
        linarith
      calc
        E / Real.log (N : ℝ) ≤ k * b / 16 := h1
        _ ≤ k * b / 16 * sing N := by
          have hnn : 0 ≤ k * b / 16 := by positivity
          nlinarith [sing_one_le N]
    have hmul : (k * ((N : ℝ) / 4) * (b * sing N / Real.log (N : ℝ)) -
        E * N / (Real.log N) ^ 2) * Real.log (N : ℝ) ≤
        ((hits N).card : ℝ) * Real.log (N : ℝ) ^ 2 := by
      calc
        _ ≤ ((hits N).card : ℝ) * Real.log (N : ℝ) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right hchain hl.le
        _ = _ := by ring
    have hrew : (k * ((N : ℝ) / 4) * (b * sing N / Real.log (N : ℝ)) -
        E * N / (Real.log N) ^ 2) * Real.log (N : ℝ) =
        k * b / 4 * (N : ℝ) * sing N - (E / Real.log (N : ℝ)) * (N : ℝ) := by
      have hl0 : Real.log (N : ℝ) ≠ 0 := hl.ne'
      field_simp
    rw [hrew] at hmul
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have herr2 : (E / Real.log (N : ℝ)) * (N : ℝ) ≤ k * b / 8 * (N : ℝ) * sing N := by
      calc
        (E / Real.log (N : ℝ)) * (N : ℝ) ≤ (k * b / 16 * sing N) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hE' hN0
        _ = (k * b / 16) * (sing N * (N : ℝ)) := by ring
        _ ≤ (k * b / 8) * (sing N * (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sing_nonneg N) hN0)
          have hnn : 0 ≤ k * b := mul_nonneg hk.le hb.le
          linarith
        _ = k * b / 8 * (N : ℝ) * sing N := by ring
    have hid : k * b / 4 * (N : ℝ) * sing N =
        2 * (k * b / 8 * (N : ℝ) * sing N) := by ring
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  exact ⟨k * b / 8, by positivity, N₀, fun N hN he => hN₀ N hN he⟩

end Conjectures.Cuts.Task5c514d8d7d64531c61763ac6_aux

theorem Conjectures.Cuts.Task5c514d8d7d64531c61763ac6 :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range x1 | Nat.Prime x2 ∧ x1 < (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 < (2 : ℕ) * x1 ∧ (1 : ℕ) < x1 - x2 ∧ x1 < (x1 - x2).minFac ^ (5 : ℕ)}; have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∏ x3 ∈ x2.primeFactors with (2 : ℕ) < x3, ((1 : ℝ) + (1 : ℝ) / ((↑x3 : ℝ) - (2 : ℝ))); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, Even x5 → x3 * (↑x5 : ℝ) * x2 x5 ≤ (↑(x1 x5).card : ℝ) * Real.log (↑x5 : ℝ) ^ (2 : ℕ) := by
  obtain ⟨c, hc, N₀, h⟩ := Conjectures.Cuts.Task5c514d8d7d64531c61763ac6_aux.weighted_rough
  refine ⟨c, hc, N₀, ?_⟩
  intro N hN he
  exact h N hN he
