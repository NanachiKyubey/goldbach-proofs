import Goldbach.DualFamilyAux1
import Goldbach.DualFamilyAux2
import Goldbach.MajorArcGRH

/-!
# Goldbach.DualFamily: Goldbach as `-1 ∈ P/P`, and a polylogarithmic exceptional set modulo `N`

Fix `N ≥ 3`, put `G = (ℤ/N)ˣ` and let `P ⊆ G` be the residue classes of the primes `p < N` with
`gcd(p, N) = 1` (distinct primes below `N` are distinct elements of `G`).  Let
`P/P = {p q⁻¹ : p, q ∈ P} ⊆ G`.

* `Goldbach.DualFamily.ratioSet N` is `P/P`; `mem_ratioSet_iff` unfolds it to the literal statement
  "`c ∈ P/P` iff `c q = p` in `ℤ/N` for primes `p, q < N` coprime to `N`".
* `goldbach_iff_neg_one_mem_or_double` (no hypothesis): for `N ≥ 3`, `N` is a sum of two primes iff
  `-1 ∈ P/P` or `N = 2p`.
* `dual_family_exceptional` (hypothesis `DirichletLZerosOnLine`): `#(G ∖ P/P) ≤ C (log N)^5` for
  every `N ≥ 3`.  Proof: Parseval over the Dirichlet characters mod `N`
  (`Goldbach.DualFamilyAux1`) with the uniform bound `|S_χ| ≪ √N log² N` for `χ ≠ 1`, which comes from
  `GoldbachBridge.GRHTransfer.vonMangoldt_character_bound` through
  `Goldbach.charSumBound_of_GRH`, and the prime-power removal of `Goldbach.DualFamilyAux2`.

The unit group `(ZMod N)ˣ` is a `Fintype` only for `NeZero N`, so `[NeZero N]` is an instance
argument of the definitions and theorems (automatic for numerals and for `n + 1`; for a variable
`N` with `3 ≤ N` use `haveI : NeZero N := ⟨by omega⟩`).
-/

namespace Goldbach.DualFamily

open Finset

/-! ## The set `P/P` -/

/-- `P ⊆ (ℤ/N)ˣ`: the unit classes whose least non-negative representative is prime.  These are
exactly the classes of the primes `p < N` with `gcd(p, N) = 1` (`mem_primeUnits_iff`). -/
def primeUnits (N : ℕ) [NeZero N] : Finset (ZMod N)ˣ :=
  Finset.univ.filter (fun x => ((x : ZMod N).val).Prime)

/-- `P/P = {p q⁻¹ : p, q ∈ P} ⊆ (ℤ/N)ˣ`. -/
def ratioSet (N : ℕ) [NeZero N] : Finset (ZMod N)ˣ :=
  (primeUnits N ×ˢ primeUnits N).image (fun pq => pq.1 * pq.2⁻¹)

lemma mem_primeUnits_iff (N : ℕ) [NeZero N] (x : (ZMod N)ˣ) :
    x ∈ primeUnits N ↔ ∃ p : ℕ, p.Prime ∧ p < N ∧ p.Coprime N ∧ (x : ZMod N) = p := by
  unfold primeUnits
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, hp⟩
    exact ⟨(x : ZMod N).val, hp, ZMod.val_lt _, ZMod.val_coe_unit_coprime x,
      (ZMod.natCast_zmod_val _).symm⟩
  · rintro ⟨p, hp, hpN, _, hx⟩
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hx, ZMod.val_natCast_of_lt hpN]
    exact hp

/-- `c ∈ P/P` iff `c q = p` in `ℤ/N` for two primes `p, q < N` coprime to `N`. -/
lemma mem_ratioSet_iff (N : ℕ) [NeZero N] (c : (ZMod N)ˣ) :
    c ∈ ratioSet N ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < N ∧ q < N ∧ p.Coprime N ∧
      q.Coprime N ∧ (c : ZMod N) * q = p := by
  unfold ratioSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨u, v⟩, huv, hc⟩
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    obtain ⟨p, hp, hpl, hpc, hup⟩ := (mem_primeUnits_iff N u).mp hu
    obtain ⟨q, hq, hql, hqc, hvq⟩ := (mem_primeUnits_iff N v).mp hv
    refine ⟨p, q, hp, hq, hpl, hql, hpc, hqc, ?_⟩
    have hc' : u * v⁻¹ = c := hc
    rw [← hc', ← hup, ← hvq, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  · rintro ⟨p, q, hp, hq, hpl, hql, hpc, hqc, hmul⟩
    refine ⟨(ZMod.unitOfCoprime p hpc, ZMod.unitOfCoprime q hqc),
      Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (mem_primeUnits_iff N _).mpr ⟨p, hp, hpl, hpc, ZMod.coe_unitOfCoprime p hpc⟩
    · exact (mem_primeUnits_iff N _).mpr ⟨q, hq, hql, hqc, ZMod.coe_unitOfCoprime q hqc⟩
    · show ZMod.unitOfCoprime p hpc * (ZMod.unitOfCoprime q hqc)⁻¹ = c
      rw [mul_inv_eq_iff_eq_mul]
      apply Units.ext
      rw [Units.val_mul, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
      exact hmul.symm

/-! ## (E): the exact reformulation, no hypothesis -/

/-- **Goldbach as a membership statement.**  For `N ≥ 3`: `N` is a sum of two primes iff
`-1 ∈ P/P` (in `(ℤ/N)ˣ`) or `N = 2p` with `p` prime.

If `p + q = N` and `gcd(p, N) > 1` then `p ∣ N`, so `p ∣ q`, so `p = q` and `N = 2p`; otherwise
`p ≡ -q` is the relation `-1 = p q⁻¹`.  Conversely `p ≡ -q` with `2 ≤ p + q < 2N` forces
`p + q = N`.  The proof does not use `3 ≤ N`: the equivalence holds for every `N` with
`NeZero N`; the hypothesis is kept (as `_hN`) for the stated interface. -/
theorem goldbach_iff_neg_one_mem_or_double (N : ℕ) [NeZero N] (_hN : 3 ≤ N) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) ↔
      ((-1 : (ZMod N)ˣ) ∈ ratioSet N ∨ ∃ p : ℕ, p.Prime ∧ N = 2 * p) := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq⟩
    by_cases hpN : p ∣ N
    · right
      have h1 : p ∣ p + q := by rw [hpq]; exact hpN
      have h2 : p ∣ q := (Nat.dvd_add_right (dvd_refl p)).mp h1
      have h3 : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
      exact ⟨p, hp, by omega⟩
    by_cases hqN : q ∣ N
    · right
      have h1 : q ∣ p + q := by rw [hpq]; exact hqN
      have h2 : q ∣ p := (Nat.dvd_add_left (dvd_refl q)).mp h1
      have h3 : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp h2
      exact ⟨q, hq, by omega⟩
    left
    have hpc : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpN
    have hqc : q.Coprime N := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqN
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hpl : p < N := by omega
    have hql : q < N := by omega
    refine (mem_ratioSet_iff N (-1)).mpr ⟨p, q, hp, hq, hpl, hql, hpc, hqc, ?_⟩
    have hsum : (p : ZMod N) + (q : ZMod N) = 0 := by
      have h : ((p + q : ℕ) : ZMod N) = 0 := by rw [hpq]; exact ZMod.natCast_self N
      simpa using h
    rw [Units.val_neg, Units.val_one, neg_one_mul]
    exact (eq_neg_of_add_eq_zero_left hsum).symm
  · rintro (h | ⟨p, hp, hNp⟩)
    · obtain ⟨p, q, hp, hq, hpl, hql, -, -, hmul⟩ := (mem_ratioSet_iff N (-1)).mp h
      rw [Units.val_neg, Units.val_one, neg_one_mul] at hmul
      have hsum : ((p + q : ℕ) : ZMod N) = 0 := by
        push_cast
        rw [← hmul]
        ring
      have hdvd : N ∣ p + q := (ZMod.natCast_eq_zero_iff (p + q) N).mp hsum
      obtain ⟨k, hk⟩ := hdvd
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      have hk1 : k = 1 := by
        rcases k with _ | _ | k
        · omega
        · rfl
        · nlinarith [Nat.zero_le (N * k)]
      subst hk1
      exact ⟨p, q, hp, hq, by omega⟩
    · exact ⟨p, p, hp, hp, by omega⟩

/-! ## (T): the exceptional set -/

/-- The autocorrelation `W(c) = ∑_{x ∈ G} ν(x) ν(c x)` of `ν = log p` on `P` vanishes off `P/P`. -/
lemma corr_nuF_eq_zero (N : ℕ) [NeZero N] (c : (ZMod N)ˣ) (hc : c ∉ ratioSet N) :
    corr (nuF N) (c : ZMod N) = 0 := by
  unfold corr
  refine Finset.sum_eq_zero fun y _ => ?_
  by_contra hne
  have h1 : nuF N (y : ZMod N) ≠ 0 := left_ne_zero_of_mul hne
  have h2 : nuF N ((c : ZMod N) * (y : ZMod N)) ≠ 0 := right_ne_zero_of_mul hne
  have hy : y ∈ primeUnits N := by
    unfold primeUnits
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hp
    exact h1 (by simp [nuF, hp])
  have hcy : c * y ∈ primeUnits N := by
    unfold primeUnits
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hp
    rw [Units.val_mul] at hp
    exact h2 (by simp [nuF, hp])
  apply hc
  refine Finset.mem_image.mpr ⟨(c * y, y), Finset.mem_product.mpr ⟨hcy, hy⟩, ?_⟩
  show c * y * y⁻¹ = c
  rw [mul_inv_cancel_right]

lemma one_le_log_nat (N : ℕ) (hN : 3 ≤ N) : (1 : ℝ) ≤ Real.log N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le hN0]
  have := Real.exp_one_lt_d9
  linarith

/-- The mean of `ν`: once `E + 1 ≤ N/4`, `3N/4 ≤ S ≤ 5N/4` for `S = ∑_{x ∈ G} ν(x)`, because
`S = N − 1 + O(√N log² N)` (the principal character, under the Riemann hypothesis). -/
lemma sumNu_between {K : ℝ} (hK0 : 0 ≤ K) (hK : CharSumBound K) (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (hsmall : (9 * K + 2) * Real.sqrt N * Real.log N ^ 2 + 1 ≤ (N : ℝ) / 4) :
    3 * (N : ℝ) / 4 ≤ ∑ y : (ZMod N)ˣ, nuF N (y : ZMod N) ∧
      ∑ y : (ZMod N)ˣ, nuF N (y : ZMod N) ≤ 5 * (N : ℝ) / 4 := by
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hSabs := sumNu_sub_le hK0 hK hN
  rw [hcast] at hSabs
  have h1 := (abs_le.mp hSabs).1
  have h2 := (abs_le.mp hSabs).2
  constructor <;> linarith

/-- The mean `m = S²/φ(N)` of the autocorrelation `W` is at least `N/2` (for large `N`). -/
lemma mean_ge_half {K : ℝ} (hK0 : 0 ≤ K) (hK : CharSumBound K) (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (hsmall : (9 * K + 2) * Real.sqrt N * Real.log N ^ 2 + 1 ≤ (N : ℝ) / 4) :
    (N : ℝ) / 2 ≤ (∑ y : (ZMod N)ˣ, nuF N (y : ZMod N)) ^ 2 / (N.totient : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hS3, -⟩ := sumNu_between hK0 hK N hN hsmall
  have hφ : (0 : ℝ) < (N.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hφN : (N.totient : ℝ) ≤ N := by exact_mod_cast Nat.totient_le N
  rw [le_div_iff₀ hφ]
  have e1 : (N : ℝ) / 2 * (N.totient : ℝ) ≤ (N : ℝ) / 2 * N :=
    mul_le_mul_of_nonneg_left hφN (by positivity)
  have e2 : (3 * (N : ℝ) / 4) ^ 2 ≤
      (∑ y : (ZMod N)ˣ, nuF N (y : ZMod N)) ^ 2 := pow_le_pow_left₀ (by positivity) hS3 2
  nlinarith [sq_nonneg (N : ℝ)]

/-- The large-`N` case: from `|S_χ| ≤ E` (`χ ≠ 1`), `|S_1 − (N − 1)| ≤ E` and `E + 1 ≤ N/4`,
`#(G ∖ P/P) ≤ 5 (9K+2)² (log N)^5`. -/
lemma large_bound {K : ℝ} (hK0 : 0 ≤ K) (hK : CharSumBound K) (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (hsmall : (9 * K + 2) * Real.sqrt N * Real.log N ^ 2 + 1 ≤ (N : ℝ) / 4) :
    ((Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card : ℝ) ≤
      5 * (9 * K + 2) ^ 2 * Real.log N ^ 5 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog1 := one_le_log_nat N hN
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (9 * K + 2) * Real.sqrt N * Real.log N ^ 2 := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hS4 := (sumNu_between hK0 hK N hN hsmall).2
  have hm := mean_ge_half hK0 hK N hN hsmall
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ y : (ZMod N)ˣ, nuF N (y : ZMod N) := ⟨_, rfl⟩
  rw [← hS] at hS4 hm
  have hA : ∀ χ : DirichletCharacter ℂ N, χ ≠ 1 →
      ‖gcoef (fun a => (nuF N a : ℂ)) χ‖ ^ 2 ≤ E ^ 2 := fun χ hχ => by
    rw [hE]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_gcoef_nuF_le hK0 hK hN χ hχ) 2
  have hcount := card_mul_sq_le (nuF N) (E ^ 2) (by positivity) hA
    (Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N))
    (fun c hc => corr_nuF_eq_zero N c (Finset.mem_filter.mp hc).2)
  rw [← hS] at hcount
  have hsq := sum_nuF_sq_le (N := N)
  rw [← hS] at hsq
  have hE2 : E ^ 2 = (9 * K + 2) ^ 2 * N * Real.log N ^ 4 := by
    rw [hE, mul_pow, mul_pow, Real.sq_sqrt hN0.le]
    ring
  have h1 : ((Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card : ℝ) *
      ((N : ℝ) / 2) ^ 2 ≤ E ^ 2 * (Real.log N * (5 * N / 4)) := by
    calc ((Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card : ℝ) *
          ((N : ℝ) / 2) ^ 2
        ≤ ((Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card : ℝ) *
            (S ^ 2 / (N.totient : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) (Nat.cast_nonneg _)
      _ ≤ E ^ 2 * ∑ y : (ZMod N)ˣ, nuF N (y : ZMod N) ^ 2 := hcount
      _ ≤ E ^ 2 * (Real.log N * S) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ E ^ 2 * (Real.log N * (5 * N / 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS4 (by linarith))
            (by positivity)
  have h2 : ((Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card : ℝ) *
      ((N : ℝ) ^ 2 / 4) ≤
      (5 * (9 * K + 2) ^ 2 * Real.log N ^ 5) * ((N : ℝ) ^ 2 / 4) := by
    calc ((Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card : ℝ) *
          ((N : ℝ) ^ 2 / 4)
        = ((Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card : ℝ) *
            ((N : ℝ) / 2) ^ 2 := by ring
      _ ≤ E ^ 2 * (Real.log N * (5 * N / 4)) := h1
      _ = (5 * (9 * K + 2) ^ 2 * Real.log N ^ 5) * ((N : ℝ) ^ 2 / 4) := by
          rw [hE2]; ring
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- **Theorem 1.1 (dual family), under the Riemann hypothesis for Dirichlet `L`-functions.**
There is `C > 0` such that for every `N ≥ 3` all but `C (log N)^5` units mod `N` are ratios
`p q⁻¹` of two primes `p, q < N` coprime to `N`.  (One may take
`C = 5 (9K+2)² + N₀ + 1`, where `K` is the constant of the uniform character-sum bound
`Goldbach.CharSumBound K` and `N₀ = ⌈(512 (9K+2) + 8)⁴⌉`.) -/
theorem dual_family_exceptional (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N →
      ((Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card : ℝ) ≤
        C * (Real.log N) ^ 5 := by
  obtain ⟨K, hK0, hK⟩ := charSumBound_of_GRH H
  obtain ⟨N₀, hN₀⟩ := exists_N0 (9 * K + 2) (by positivity)
  refine ⟨5 * (9 * K + 2) ^ 2 + N₀ + 1, by positivity, ?_⟩
  intro N _ hN
  have hlog1 := one_le_log_nat N hN
  have hlog5 : (1 : ℝ) ≤ Real.log N ^ 5 := one_le_pow₀ hlog1
  by_cases hbig : N₀ ≤ N
  · have h := large_bound hK0.le hK N hN (hN₀ N hbig)
    calc _ ≤ 5 * (9 * K + 2) ^ 2 * Real.log N ^ 5 := h
      _ ≤ (5 * (9 * K + 2) ^ 2 + N₀ + 1) * Real.log N ^ 5 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
          linarith
  · have hcard : ((Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card : ℝ) ≤
        (N₀ : ℝ) := by
      have h1 : (Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card ≤ N := by
        calc _ ≤ (Finset.univ : Finset (ZMod N)ˣ).card := Finset.card_filter_le _ _
          _ = N.totient := by rw [Finset.card_univ, ZMod.card_units_eq_totient]
          _ ≤ N := Nat.totient_le N
      have h2 : N ≤ N₀ := (not_le.mp hbig).le
      exact_mod_cast h1.trans h2
    calc _ ≤ (N₀ : ℝ) := hcard
      _ ≤ (N₀ : ℝ) * Real.log N ^ 5 := by
          have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
          nlinarith
      _ ≤ (5 * (9 * K + 2) ^ 2 + N₀ + 1) * Real.log N ^ 5 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (0 : ℝ) ≤ 5 * (9 * K + 2) ^ 2 := by positivity
          linarith

end Goldbach.DualFamily
