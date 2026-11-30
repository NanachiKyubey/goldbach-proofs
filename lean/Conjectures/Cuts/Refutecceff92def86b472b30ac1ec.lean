import Mathlib
import Conjectures.Goldbach.BinaryShiftOrderTail

open Finset


open Finset

namespace Aux

noncomputable def yroot (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊

noncomputable def baseSet (n : ℕ) : Finset ℕ :=
  {x ∈ Finset.Icc ((n + 2) / 3) (2 * n / 3) |
    x.Coprime n ∧ yroot n < (x * (n - x)).minFac ∧
    x.primeFactorsList.length = 2 ∧ (n - x).primeFactorsList.length = 2}

noncomputable def matchSet (n : ℕ) : Finset ℕ :=
  {x ∈ Finset.Icc ((n + 2) / 3) (2 * n / 3) |
    x.Coprime n ∧ yroot n < (x * (n - x)).minFac ∧
    x.primeFactorsList.length = 2 ∧ (n - x).primeFactorsList.length = 2 ∧
    x.minFac ≤ 2 * (n - x).minFac ∧ (n - x).minFac ≤ 2 * x.minFac}

lemma matchSet_subset_baseSet (n : ℕ) : matchSet n ⊆ baseSet n := by
  intro x hx
  simp only [matchSet, baseSet, mem_filter, mem_Icc] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩

/-- A number with exactly two prime factors (with multiplicity) is a product of two primes. -/
lemma semiprime_decomp {a : ℕ} (h : a.primeFactorsList.length = 2) :
    ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ a = p * q := by
  have ha : a ≠ 0 := by
    intro h0; rw [h0, Nat.primeFactorsList_zero] at h; simp at h
  obtain ⟨p, q, hpq⟩ : ∃ p q, a.primeFactorsList = [p, q] := by
    cases hL : a.primeFactorsList with
    | nil => rw [hL] at h; simp at h
    | cons p t =>
      cases t with
      | nil => rw [hL] at h; simp at h
      | cons q t' =>
        cases t' with
        | nil => exact ⟨p, q, rfl⟩
        | cons r t'' => rw [hL] at h; simp at h
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
  have hq : Nat.Prime q := Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
  have hprod : a = p * q := by
    have := Nat.prod_primeFactorsList ha
    rw [hpq] at this
    simpa using this.symm
  refine ⟨min p q, max p q, ?_, ?_, le_trans (min_le_left p q) (le_max_left p q), ?_⟩
  · rcases le_total p q with h | h
    · simpa [min_eq_left h] using hp
    · simpa [min_eq_right h] using hq
  · rcases le_total p q with h | h
    · simpa [max_eq_right h] using hq
    · simpa [max_eq_left h] using hp
  · rcases le_total p q with h | h
    · simpa [min_eq_left h, max_eq_right h] using hprod
    · simpa [min_eq_right h, max_eq_left h, mul_comm] using hprod

/-- The product of two primes has exactly two prime factors. -/
lemma length_primeFactorsList_mul {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (p * q).primeFactorsList.length = 2 := by
  have h := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
  rw [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] at h
  have := h.length_eq
  simpa using this

/-- Least prime factor of a product of two primes. -/
lemma minFac_mul_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≤ q) :
    (p * q).minFac = p := by
  have hne : p * q ≠ 1 := by
    have : 2 ≤ p * q := by
      have := Nat.Prime.two_le hp; have := Nat.Prime.two_le hq; nlinarith
    omega
  have hpr : Nat.Prime (p * q).minFac := Nat.minFac_prime hne
  have hdvd : (p * q).minFac ∣ p * q := Nat.minFac_dvd _
  have hle : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd (Nat.Prime.two_le hp) (dvd_mul_right p q)
  have hge : p ≤ (p * q).minFac := by
    rcases (Nat.Prime.dvd_mul hpr).mp hdvd with h1 | h1
    · have : (p * q).minFac = p := (Nat.prime_dvd_prime_iff_eq hpr hp).mp h1
      omega
    · have : (p * q).minFac = q := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h1
      omega
  omega

/-- If every prime factor of `n` exceeds `k`, so does `minFac n`. -/
lemma minFac_gt_of_primes_gt {n k : ℕ} (hn : n ≠ 0) (hn1 : n ≠ 1)
    (h : ∀ t, Nat.Prime t → t ∣ n → k < t) : k < n.minFac := by
  exact h n.minFac (Nat.minFac_prime hn1) (Nat.minFac_dvd n)

/-- A prime dividing a product of four primes is one of them. -/
lemma prime_dvd_mul4 {t p q r s : ℕ} (ht : Nat.Prime t) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hs : Nat.Prime s) (hd : t ∣ p * q * r * s) :
    t = p ∨ t = q ∨ t = r ∨ t = s := by
  rcases (Nat.Prime.dvd_mul ht).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul ht).mp h with h1 | h1
    · rcases (Nat.Prime.dvd_mul ht).mp h1 with h2 | h2
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq ht hp).mp h2)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq ht hq).mp h2))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq ht hr).mp h1)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq ht hs).mp h)))

end Aux


namespace Aux
noncomputable def zroot (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
end Aux


open Finset


namespace PrimeFacts

open Real Filter
open scoped Topology

/-! ### Counting primes in an interval -/

lemma card_Icc_one_filter_prime (m : ℕ) :
    ((Finset.Icc 1 m).filter Nat.Prime).card = Nat.primeCounting m := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]

lemma card_dyadic_real (m : ℕ) (hm : 1 ≤ m) :
    (((Finset.Icc (m + 1) (2 * m)).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting (2 * m) : ℝ) - (Nat.primeCounting m : ℝ) := by
  have hunion : (Finset.Icc 1 (2 * m)).filter Nat.Prime =
      ((Finset.Icc 1 m).filter Nat.Prime) ∪ ((Finset.Icc (m + 1) (2 * m)).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hpr⟩
      rcases le_or_gt p m with h | h
      · exact Or.inl ⟨⟨hp1, h⟩, hpr⟩
      · exact Or.inr ⟨⟨h, hp2⟩, hpr⟩
    · rintro (⟨⟨hp1, hp2⟩, hpr⟩ | ⟨⟨hp1, hp2⟩, hpr⟩)
      · exact ⟨⟨hp1, by omega⟩, hpr⟩
      · exact ⟨⟨by omega, hp2⟩, hpr⟩
  have hdisj : Disjoint ((Finset.Icc 1 m).filter Nat.Prime)
      ((Finset.Icc (m + 1) (2 * m)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).1
    have h2 := (Finset.mem_filter.mp hp2).1
    rw [Finset.mem_Icc] at h1 h2
    omega
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj] at hc
  rw [card_Icc_one_filter_prime m, card_Icc_one_filter_prime (2 * m)] at hc
  have h1 : (((Finset.Icc 1 m).filter Nat.Prime).card : ℝ) = (Nat.primeCounting m : ℝ) := by
    exact_mod_cast card_Icc_one_filter_prime m
  have hc' : (Nat.primeCounting (2 * m) : ℝ) = (Nat.primeCounting m : ℝ) +
      (((Finset.Icc (m + 1) (2 * m)).filter Nat.Prime).card : ℝ) := by exact_mod_cast hc
  linarith

lemma primeCounting_le_self (m : ℕ) : (Nat.primeCounting m : ℝ) ≤ (m : ℝ) := by
  have h : Nat.primeCounting m = ((Finset.Icc 1 m).filter Nat.Prime).card :=
    (card_Icc_one_filter_prime m).symm
  rw [h]
  have hle : ((Finset.Icc 1 m).filter Nat.Prime).card ≤ (Finset.Icc 1 m).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [Nat.card_Icc] at hle
  exact_mod_cast hle

/-! ### The prime number theorem, in the form we need -/

lemma pnt_ratio :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp Nat.isEquivalent_primeCounting
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact div_ne_zero (by linarith)
    (Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith))

lemma pnt_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      (1 - ε) * x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 + ε) * x / Real.log x := by
  have h := pnt_ratio
  have h1 : ∀ᶠ x : ℝ in atTop,
      1 - ε < (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) :=
    (tendsto_order.1 h).1 (1 - ε) (by linarith)
  have h2 : ∀ᶠ x : ℝ in atTop,
      (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) < 1 + ε :=
    (tendsto_order.1 h).2 (1 + ε) (by linarith)
  filter_upwards [h1, h2, eventually_gt_atTop (1 : ℝ)] with x hx1 hx2 hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hpos : 0 < x / Real.log x := div_pos (by linarith) hlog
  constructor
  · have := (lt_div_iff₀ hpos).mp hx1
    rw [← mul_div_assoc] at this
    exact this.le
  · have := (div_lt_iff₀ hpos).mp hx2
    rw [← mul_div_assoc] at this
    exact this.le

/-! ### The two counting statements -/

theorem pi_upper :
    ∃ C > 0, ∀ m : ℕ, 2 ≤ m →
      (((Finset.Icc 1 m).filter Nat.Prime).card : ℝ) ≤ C * (m : ℝ) / Real.log (m : ℝ) := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (pnt_bounds (ε := 1) (by norm_num))
  refine ⟨2 + Real.log (max M 2), ?_, fun m hm => ?_⟩
  · have hM' : (2 : ℝ) ≤ max M 2 := le_max_right M 2
    have : 0 < Real.log (max M 2) := Real.log_pos (by linarith)
    linarith
  · rw [card_Icc_one_filter_prime]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlogpos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hC : (2 : ℝ) ≤ 2 + Real.log (max M 2) := by
      have : 0 ≤ Real.log (max M 2) := Real.log_nonneg (by linarith [le_max_right M 2])
      linarith
    by_cases hmm : M ≤ (m : ℝ)
    · have hx := (hM (m : ℝ) hmm).2
      rw [Nat.floor_natCast] at hx
      have h1 : (2 : ℝ) * (m : ℝ) ≤ (2 + Real.log (max M 2)) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hC (by linarith)
      have h2 : (2 : ℝ) * (m : ℝ) / Real.log (m : ℝ) ≤
          (2 + Real.log (max M 2)) * (m : ℝ) / Real.log (m : ℝ) :=
        div_le_div_of_nonneg_right h1 hlogpos.le
      linarith
    · have hmM : (m : ℝ) ≤ M := le_of_lt (not_le.mp hmm)
      have hlog : Real.log (m : ℝ) ≤ Real.log (max M 2) :=
        Real.log_le_log (by linarith) (le_trans hmM (le_max_left M 2))
      have hcard := primeCounting_le_self m
      have hkey : (m : ℝ) ≤ (2 + Real.log (max M 2)) * (m : ℝ) / Real.log (m : ℝ) := by
        rw [le_div_iff₀ hlogpos]
        nlinarith
      linarith

theorem pi_dyadic_lower :
    ∃ c > 0, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      c * (m : ℝ) / Real.log (m : ℝ) ≤ (((Finset.Icc (m + 1) (2 * m)).filter Nat.Prime).card : ℝ) := by
  have hlog : ∀ᶠ x : ℝ in atTop, Real.log 2 ≤ (1 / 10 : ℝ) * Real.log x := by
    have h := tendsto_atTop.1 Real.tendsto_log_atTop (10 * Real.log 2)
    filter_upwards [h] with x hx
    linarith
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((pnt_bounds (ε := 1 / 10) (by norm_num)).and hlog)
  refine ⟨1 / 2, by norm_num, ⌈max M 2⌉₊, fun m hm => ?_⟩
  have hM2 : max M 2 ≤ (m : ℝ) := le_trans (Nat.le_ceil (max M 2)) (by exact_mod_cast hm)
  have hMm : M ≤ (m : ℝ) := le_trans (le_max_left M 2) hM2
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := le_trans (le_max_right M 2) hM2
  have hmn : 2 ≤ m := by exact_mod_cast hm2
  have hm2m : (m : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * m)
  obtain ⟨hb, hl⟩ := hM (m : ℝ) hMm
  obtain ⟨hb2, -⟩ := hM ((2 * m : ℕ) : ℝ) (le_trans hMm hm2m)
  rw [Nat.floor_natCast] at hb hb2
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  have hlogpos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hlog2pos : 0 < Real.log ((2 * m : ℕ) : ℝ) := Real.log_pos (by rw [hcast]; linarith)
  have hlog2 : Real.log ((2 * m : ℕ) : ℝ) ≤ (11 / 10 : ℝ) * Real.log (m : ℝ) := by
    have h1 : Real.log ((2 * m : ℕ) : ℝ) = Real.log 2 + Real.log (m : ℝ) := by
      rw [hcast, Real.log_mul (by norm_num) (by linarith : (m : ℝ) ≠ 0)]
    linarith
  have hxdiv : (0 : ℝ) ≤ (m : ℝ) / Real.log (m : ℝ) := div_nonneg (by linarith) hlogpos.le
  rw [card_dyadic_real m (by omega)]
  have hA : (9 / 10 : ℝ) * ((2 * m : ℕ) : ℝ) / Real.log ((2 * m : ℕ) : ℝ) ≤
      (Nat.primeCounting (2 * m) : ℝ) := by
    have h := hb2.1
    have : (1 - 1 / 10 : ℝ) = 9 / 10 := by norm_num
    linarith
  have hB : (Nat.primeCounting m : ℝ) ≤ (11 / 10 : ℝ) * ((m : ℝ) / Real.log (m : ℝ)) := by
    have h := hb.2
    have h1 : (1 + 1 / 10 : ℝ) = 11 / 10 := by norm_num
    have h2 : (1 + 1 / 10 : ℝ) * (m : ℝ) / Real.log (m : ℝ) =
        (11 / 10 : ℝ) * ((m : ℝ) / Real.log (m : ℝ)) := by ring
    linarith
  have hA' : (18 / 11 : ℝ) * ((m : ℝ) / Real.log (m : ℝ)) ≤
      (Nat.primeCounting (2 * m) : ℝ) := by
    calc (18 / 11 : ℝ) * ((m : ℝ) / Real.log (m : ℝ))
        = (9 / 10 : ℝ) * ((2 * m : ℕ) : ℝ) / ((11 / 10 : ℝ) * Real.log (m : ℝ)) := by
          rw [hcast]; ring
      _ ≤ (9 / 10 : ℝ) * ((2 * m : ℕ) : ℝ) / Real.log ((2 * m : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlog2pos hlog2
      _ ≤ _ := hA
  have hkey : (1 / 2 : ℝ) * ((m : ℝ) / Real.log (m : ℝ)) +
      (11 / 10 : ℝ) * ((m : ℝ) / Real.log (m : ℝ)) ≤
      (18 / 11 : ℝ) * ((m : ℝ) / Real.log (m : ℝ)) := by
    have h1 : (1 / 2 : ℝ) + 11 / 10 ≤ 18 / 11 := by norm_num
    calc (1 / 2 : ℝ) * ((m : ℝ) / Real.log (m : ℝ)) +
          (11 / 10 : ℝ) * ((m : ℝ) / Real.log (m : ℝ))
        = (1 / 2 + 11 / 10 : ℝ) * ((m : ℝ) / Real.log (m : ℝ)) := by ring
      _ ≤ (18 / 11 : ℝ) * ((m : ℝ) / Real.log (m : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 hxdiv
  have hfinal : (1 / 2 : ℝ) * ((m : ℝ) / Real.log (m : ℝ)) ≤
      (Nat.primeCounting (2 * m) : ℝ) - (Nat.primeCounting m : ℝ) := by
    linarith
  have hconcl : (1 / 2 : ℝ) * (m : ℝ) / Real.log (m : ℝ) =
      (1 / 2 : ℝ) * ((m : ℝ) / Real.log (m : ℝ)) := by ring
  rw [hconcl]
  exact hfinal

/-! ### Real-variable helpers -/

lemma log_ge_one_sub_inv {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith

lemma log_one_add_ge {t : ℝ} (ht : -1 < t) : t / (1 + t) ≤ Real.log (1 + t) := by
  have hpos : (0 : ℝ) < 1 + t := by linarith
  have h := log_ge_one_sub_inv hpos
  have hinv : 1 - (1 + t)⁻¹ = t / (1 + t) := by
    field_simp [hpos.ne']
    ring
  linarith

lemma le_of_log_le {x y : ℝ} (_hx : 0 < x) (hy : 0 < y) (h : Real.log x ≤ Real.log y) : x ≤ y := by
  by_contra hlt
  exact not_le.mpr (Real.log_lt_log hy (not_le.mp hlt)) h

lemma rpow_ge_of_log {x c p : ℝ} (hx : 0 < x) (hc : 0 < c)
    (h : Real.log c ≤ p * Real.log x) : c ≤ x ^ p := by
  refine le_of_log_le hc (Real.rpow_pos_of_pos hx p) ?_
  rw [Real.log_rpow hx]
  exact h

lemma log_log_sub_ge {x y r : ℝ} (hy : 0 < y) (hr : 0 < r) (h : r * y ≤ x) :
    Real.log r ≤ Real.log x - Real.log y := by
  have h1 : Real.log (r * y) ≤ Real.log x := Real.log_le_log (mul_pos hr hy) h
  rw [Real.log_mul hr.ne' hy.ne'] at h1
  linarith

lemma log_log_sub_le {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (h : x ≤ r * y) :
    Real.log x - Real.log y ≤ Real.log r := by
  have h1 : Real.log x ≤ Real.log (r * y) := Real.log_le_log hx h
  rw [Real.log_mul hr.ne' hy.ne'] at h1
  linarith

lemma log_two_pow (k : ℕ) : Real.log ((2 : ℝ) ^ k) = (k : ℝ) * Real.log 2 := by
  rw [Real.log_pow]

lemma log_four : Real.log 4 = 2 * Real.log 2 := by
  have h := log_two_pow 2
  norm_num at h
  exact h

lemma log_eight : Real.log 8 = 3 * Real.log 2 := by
  have h := log_two_pow 3
  norm_num at h
  exact h

lemma cast_div_ge {n k : ℕ} (hk : 0 < k) : (n : ℝ) / k - 1 ≤ ((n / k : ℕ) : ℝ) := by
  have h : n < (n / k + 1) * k := by
    calc n = n / k * k + n % k := (Nat.div_add_mod' n k).symm
      _ < n / k * k + k := Nat.add_lt_add_left (Nat.mod_lt n hk) _
      _ = (n / k + 1) * k := by ring
  have hcast : (n : ℝ) < (((n / k + 1 : ℕ) : ℝ)) * (k : ℝ) := by exact_mod_cast h
  have hk' : (0 : ℝ) < (k : ℝ) := by positivity
  have hstep : (n : ℝ) < (((n / k : ℕ) : ℝ) + 1) * (k : ℝ) := by
    push_cast at hcast
    linarith
  have hdiv : (n : ℝ) / k < ((n / k : ℕ) : ℝ) + 1 := (div_lt_iff₀ hk').mpr hstep
  linarith

lemma log_floor_rpow_ge {r : ℝ} {n : ℕ} (hn : 0 < n) (ht : (2 : ℝ) ≤ (n : ℝ) ^ r) :
    r * Real.log (n : ℝ) - 1 ≤ Real.log ((⌊(n : ℝ) ^ r⌋₊ : ℕ) : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have htpos : (0 : ℝ) < (n : ℝ) ^ r := by linarith
  have hfloor : (n : ℝ) ^ r - 1 ≤ ((⌊(n : ℝ) ^ r⌋₊ : ℕ) : ℝ) := by
    have h := Nat.lt_floor_add_one ((n : ℝ) ^ r)
    linarith
  have hsub : (0 : ℝ) < (n : ℝ) ^ r - 1 := by linarith
  have h1 : Real.log ((n : ℝ) ^ r - 1) ≤ Real.log ((⌊(n : ℝ) ^ r⌋₊ : ℕ) : ℝ) :=
    Real.log_le_log hsub hfloor
  have hinv2 : ((n : ℝ) ^ r)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) ht
  have hhalf : ((n : ℝ) ^ r)⁻¹ ≤ 1 / 2 := by
    have hh := hinv2
    norm_num at hh
    exact hh
  have hpos' : (0 : ℝ) < 1 - ((n : ℝ) ^ r)⁻¹ := by linarith
  have hfactor : (n : ℝ) ^ r - 1 = (n : ℝ) ^ r * (1 - ((n : ℝ) ^ r)⁻¹) := by
    field_simp [htpos.ne']
  have h2 : Real.log ((n : ℝ) ^ r - 1) =
      r * Real.log (n : ℝ) + Real.log (1 - ((n : ℝ) ^ r)⁻¹) := by
    rw [hfactor, Real.log_mul htpos.ne' hpos'.ne', Real.log_rpow hnpos]
  have h3 : -1 ≤ Real.log (1 - ((n : ℝ) ^ r)⁻¹) := by
    have h4 := log_ge_one_sub_inv hpos'
    have h5 : (1 - ((n : ℝ) ^ r)⁻¹)⁻¹ ≤ 2 := by
      calc (1 - ((n : ℝ) ^ r)⁻¹)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2)
              (by linarith : (1 / 2 : ℝ) ≤ 1 - ((n : ℝ) ^ r)⁻¹)
        _ = 2 := by norm_num
    linarith
  linarith

lemma log_floor_rpow_le {r : ℝ} {n : ℕ} (hn : 0 < n) (ht : (1 : ℝ) ≤ (n : ℝ) ^ r) :
    Real.log ((⌊(n : ℝ) ^ r⌋₊ : ℕ) : ℝ) ≤ r * Real.log (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hfloor : ((⌊(n : ℝ) ^ r⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) ^ r := Nat.floor_le (by positivity)
  have hpos : (0 : ℝ) < ((⌊(n : ℝ) ^ r⌋₊ : ℕ) : ℝ) := by
    have h1 : 1 ≤ ⌊(n : ℝ) ^ r⌋₊ := Nat.le_floor ht
    exact_mod_cast (by omega : 0 < ⌊(n : ℝ) ^ r⌋₊)
  have h1 : Real.log ((⌊(n : ℝ) ^ r⌋₊ : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ r) :=
    Real.log_le_log hpos hfloor
  rwa [Real.log_rpow hnpos] at h1

lemma log_floor_rpow_half_ge {r : ℝ} {n : ℕ} (hn : 0 < n) (ht : (8 : ℝ) ≤ (n : ℝ) ^ r) :
    r * Real.log (n : ℝ) - Real.log 8 ≤ Real.log ((⌊(n : ℝ) ^ r⌋₊ / 2 : ℕ) : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have htpos : (0 : ℝ) < (n : ℝ) ^ r := by linarith
  have hfloor : (n : ℝ) ^ r - 1 ≤ ((⌊(n : ℝ) ^ r⌋₊ : ℕ) : ℝ) := by
    have h := Nat.lt_floor_add_one ((n : ℝ) ^ r)
    linarith
  have hdiv : ((⌊(n : ℝ) ^ r⌋₊ : ℕ) : ℝ) / 2 - 1 ≤ ((⌊(n : ℝ) ^ r⌋₊ / 2 : ℕ) : ℝ) :=
    cast_div_ge (by norm_num)
  have hlow : (n : ℝ) ^ r / 8 ≤ ((⌊(n : ℝ) ^ r⌋₊ / 2 : ℕ) : ℝ) := by linarith
  have hpos : (0 : ℝ) < (n : ℝ) ^ r / 8 := by linarith
  have h1 : Real.log ((n : ℝ) ^ r / 8) ≤ Real.log ((⌊(n : ℝ) ^ r⌋₊ / 2 : ℕ) : ℝ) :=
    Real.log_le_log hpos hlow
  have h2 : Real.log ((n : ℝ) ^ r / 8) = r * Real.log (n : ℝ) - Real.log 8 := by
    rw [Real.log_div htpos.ne' (by norm_num), Real.log_rpow hnpos]
  linarith

lemma log_nat_sqrt_ge {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) / 2 - Real.log 2 ≤ Real.log ((Nat.sqrt n : ℕ) : ℝ) := by
  have hs : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hlt : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hle : (Nat.sqrt n + 1) ^ 2 ≤ (2 * Nat.sqrt n) ^ 2 :=
    Nat.pow_le_pow_left (by omega : Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n) 2
  have h1 : n < (2 * Nat.sqrt n) ^ 2 := lt_of_lt_of_le hlt hle
  have h1r : (n : ℝ) < ((2 * Nat.sqrt n : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
  have hposn : (0 : ℝ) < (n : ℝ) := by positivity
  have h2 : Real.log (n : ℝ) < Real.log (((2 * Nat.sqrt n : ℕ) : ℝ) ^ 2) :=
    Real.log_lt_log hposn h1r
  rw [Real.log_pow] at h2
  have hcast : ((2 * Nat.sqrt n : ℕ) : ℝ) = 2 * (Nat.sqrt n : ℝ) := by push_cast; ring
  rw [hcast, Real.log_mul (by norm_num) (by positivity : (Nat.sqrt n : ℝ) ≠ 0)] at h2
  norm_num at h2
  linarith

lemma log_nat_sqrt_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((Nat.sqrt n : ℕ) : ℝ) ≤ Real.log (n : ℝ) / 2 := by
  have hs : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hsq : (Nat.sqrt n) ^ 2 ≤ n := Nat.sqrt_le' n
  have hsqr : ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hsq
  have hs' : (0 : ℝ) < (Nat.sqrt n : ℝ) := by positivity
  have h1 : Real.log (((Nat.sqrt n : ℕ) : ℝ) ^ 2) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hsqr
  rw [Real.log_pow] at h1
  norm_num at h1
  linarith

/-! ### Mertens over an interval of primes -/

open ErdosStraus.PrimeEstimates.Mertens

lemma sum_Icc_filter_prime_eq {a b : ℕ} (hab : a ≤ b) :
    (∑ p ∈ (Finset.Icc (a + 1) b).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      primeReciprocalSum b - primeReciprocalSum a := by
  have hunion : primesUpTo b = primesUpTo a ∪ ((Finset.Icc (a + 1) b).filter Nat.Prime) := by
    ext p
    constructor
    · intro hp
      have hp' := mem_primesUpTo.mp hp
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      rcases le_or_gt p a with h | h
      · exact Or.inl (mem_primesUpTo.mpr ⟨hp'.1, h⟩)
      · exact Or.inr ⟨⟨h, hp'.2⟩, hp'.1⟩
    · intro hp
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at hp
      rcases hp with hp | hp
      · have hp' := mem_primesUpTo.mp hp
        exact mem_primesUpTo.mpr ⟨hp'.1, le_trans hp'.2 hab⟩
      · exact mem_primesUpTo.mpr ⟨hp.2, hp.1.2⟩
  have hdisj : Disjoint (primesUpTo a) ((Finset.Icc (a + 1) b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (mem_primesUpTo.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).1
    rw [Finset.mem_Icc] at h2
    omega
  have hsum : (∑ p ∈ primesUpTo a ∪ ((Finset.Icc (a + 1) b).filter Nat.Prime),
        (1 : ℝ) / (p : ℝ)) =
      (∑ p ∈ primesUpTo a, (1 : ℝ) / (p : ℝ)) +
      (∑ p ∈ (Finset.Icc (a + 1) b).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) :=
    Finset.sum_union hdisj
  rw [← hunion] at hsum
  unfold primeReciprocalSum
  linarith

lemma abs_sum_Icc_sub (C : ℝ) (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤ C / Real.log x)
    {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |(∑ p ∈ (Finset.Icc (a + 1) b).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)))| ≤
      2 * C / Real.log (a : ℝ) := by
  have ha' : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb' : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (le_trans ha hab)
  have h1 := hM (a : ℝ) ha'
  have h2 := hM (b : ℝ) hb'
  rw [Nat.floor_natCast] at h1 h2
  have hlog_a : 0 < Real.log (a : ℝ) := Real.log_pos (by linarith)
  have hlog_ab : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hab)
  have h3 : C / Real.log (b : ℝ) ≤ C / Real.log (a : ℝ) :=
    div_le_div_of_nonneg_left (le_of_lt hC) hlog_a hlog_ab
  rw [sum_Icc_filter_prime_eq hab]
  have hkey : primeReciprocalSum b - primeReciprocalSum a -
      (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) =
      (primeReciprocalSum b - (Real.log (Real.log (b : ℝ)) + mertensSecondConstant)) -
      (primeReciprocalSum a - (Real.log (Real.log (a : ℝ)) + mertensSecondConstant)) := by ring
  rw [hkey]
  calc |(primeReciprocalSum b - (Real.log (Real.log (b : ℝ)) + mertensSecondConstant)) -
        (primeReciprocalSum a - (Real.log (Real.log (a : ℝ)) + mertensSecondConstant))|
      ≤ |primeReciprocalSum b - (Real.log (Real.log (b : ℝ)) + mertensSecondConstant)| +
        |primeReciprocalSum a - (Real.log (Real.log (a : ℝ)) + mertensSecondConstant)| :=
        abs_sub _ _
    _ ≤ C / Real.log (b : ℝ) + C / Real.log (a : ℝ) := add_le_add h2 h1
    _ ≤ 2 * C / Real.log (a : ℝ) := by
        calc C / Real.log (b : ℝ) + C / Real.log (a : ℝ)
            ≤ C / Real.log (a : ℝ) + C / Real.log (a : ℝ) := add_le_add_left h3 _
          _ = 2 * C / Real.log (a : ℝ) := by ring

lemma log_half_ge {N : ℕ} (hN : 4 ≤ N) :
    Real.log (N : ℝ) - 2 * Real.log 2 ≤ Real.log ((N / 2 : ℕ) : ℝ) := by
  have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hMge : (N : ℝ) / 4 ≤ ((N / 2 : ℕ) : ℝ) := by
    have h1 := cast_div_ge (n := N) (k := 2) (by norm_num)
    linarith
  have h2 : Real.log ((N : ℝ) / 4) = Real.log (N : ℝ) - Real.log 4 := by
    rw [Real.log_div hNpos.ne' (by norm_num)]
  have h3 : Real.log ((N : ℝ) / 4) ≤ Real.log ((N / 2 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) hMge
  rw [log_four] at h2
  linarith

/-! ### The three reciprocal-sum statements -/

theorem sum_recip_upper :
    ∃ K > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ p ∈ (Finset.Icc (Aux.yroot N + 1) (Nat.sqrt (4 * N))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ≤ K := by
  obtain ⟨C, hC, hM⟩ := mertensSecond
  have hlog : ∀ᶠ N : ℕ in atTop,
      max (6 * (2 + Real.log 2)) (6 * C + 3) ≤ Real.log (N : ℝ) := by
    have h := tendsto_atTop.1 Real.tendsto_log_atTop (max (6 * (2 + Real.log 2)) (6 * C + 3))
    exact tendsto_natCast_atTop_atTop.eventually h
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlog.and (eventually_ge_atTop 4))
  refine ⟨2, by norm_num, N₀, fun N hN => ?_⟩
  obtain ⟨hlogN, hN4⟩ := hN₀ N hN
  have hB1 : 6 * (2 + Real.log 2) ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlogN
  have hB2 : 6 * C + 3 ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hlogN
  have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have ht : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    refine rpow_ge_of_log hNpos (by norm_num) ?_
    linarith
  have hya : 2 ≤ Aux.yroot N := Nat.le_floor ht
  have hLa : (1 / 3 : ℝ) * Real.log (N : ℝ) - 1 ≤ Real.log ((Aux.yroot N : ℕ) : ℝ) :=
    log_floor_rpow_ge (n := N) (r := 1 / 3) (by omega) ht
  have hLa' : Real.log ((Aux.yroot N : ℕ) : ℝ) ≤ (1 / 3 : ℝ) * Real.log (N : ℝ) :=
    log_floor_rpow_le (n := N) (r := 1 / 3) (by omega) (by linarith)
  have h4N : ((4 * N : ℕ) : ℝ) = 4 * (N : ℝ) := by push_cast; ring
  have hLb : Real.log ((4 * N : ℕ) : ℝ) / 2 - Real.log 2 ≤
      Real.log ((Nat.sqrt (4 * N) : ℕ) : ℝ) := log_nat_sqrt_ge (by omega)
  have hLb' : Real.log ((Nat.sqrt (4 * N) : ℕ) : ℝ) ≤
      Real.log ((4 * N : ℕ) : ℝ) / 2 := log_nat_sqrt_le (by omega)
  have hlog4N : Real.log ((4 * N : ℕ) : ℝ) = 2 * Real.log 2 + Real.log (N : ℝ) := by
    rw [h4N, Real.log_mul (by norm_num) hNpos.ne', log_four]
  have hLa2 : 2 * C ≤ Real.log ((Aux.yroot N : ℕ) : ℝ) := by linarith
  have hlogapos : 0 < Real.log ((Aux.yroot N : ℕ) : ℝ) := by linarith
  have hlogbpos : 0 < Real.log ((Nat.sqrt (4 * N) : ℕ) : ℝ) := by linarith
  have hlogb_le : Real.log ((Nat.sqrt (4 * N) : ℕ) : ℝ) ≤
      2 * Real.log ((Aux.yroot N : ℕ) : ℝ) := by linarith
  have hs4 : 1 ≤ Nat.sqrt (4 * N) := Nat.le_sqrt.mpr (by omega)
  have hapos : (0 : ℝ) < (Aux.yroot N : ℝ) := by
    exact_mod_cast (by omega : 0 < Aux.yroot N)
  have hbpos : (0 : ℝ) < (Nat.sqrt (4 * N) : ℝ) := by
    exact_mod_cast (by omega : 0 < Nat.sqrt (4 * N))
  have hab : Aux.yroot N ≤ Nat.sqrt (4 * N) := by
    have h1 : Real.log ((Aux.yroot N : ℕ) : ℝ) ≤
        Real.log ((Nat.sqrt (4 * N) : ℕ) : ℝ) := by linarith
    exact_mod_cast le_of_log_le hapos hbpos h1
  have hmain := abs_sum_Icc_sub C hC hM hya hab
  have hD : Real.log (Real.log ((Nat.sqrt (4 * N) : ℕ) : ℝ)) -
      Real.log (Real.log ((Aux.yroot N : ℕ) : ℝ)) ≤ 1 := by
    have h1 := log_log_sub_le hlogbpos hlogapos (by norm_num : (0 : ℝ) < 2) hlogb_le
    have h2 : Real.log 2 ≤ 1 := by
      have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hE : 2 * C / Real.log ((Aux.yroot N : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hlogapos]
    linarith
  have hS : (∑ p ∈ (Finset.Icc (Aux.yroot N + 1) (Nat.sqrt (4 * N))).filter Nat.Prime,
      (1 : ℝ) / (p : ℝ)) ≤
      (Real.log (Real.log ((Nat.sqrt (4 * N) : ℕ) : ℝ)) -
        Real.log (Real.log ((Aux.yroot N : ℕ) : ℝ))) +
      2 * C / Real.log ((Aux.yroot N : ℕ) : ℝ) := by
    have h := abs_le.mp hmain
    linarith
  linarith

theorem sum_recip_lower_small :
    ∃ κ > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      κ ≤ ∑ p ∈ (Finset.Icc (Aux.yroot (2 * N) + 1) (Aux.zroot (N / 2) / 2)).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) := by
  obtain ⟨C, hC, hM⟩ := mertensSecond
  have hlog : ∀ᶠ N : ℕ in atTop,
      max (251 * Real.log 2) (120 * C + 3) ≤ Real.log (N : ℝ) := by
    have h := tendsto_atTop.1 Real.tendsto_log_atTop (max (251 * Real.log 2) (120 * C + 3))
    exact tendsto_natCast_atTop_atTop.eventually h
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlog.and (eventually_ge_atTop 4))
  refine ⟨1 / 20, by norm_num, N₀, fun N hN => ?_⟩
  obtain ⟨hlogN, hN4⟩ := hN₀ N hN
  have hB1 : 251 * Real.log 2 ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlogN
  have hB2 : 120 * C + 3 ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hlogN
  have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM : Real.log (N : ℝ) - 2 * Real.log 2 ≤ Real.log ((N / 2 : ℕ) : ℝ) :=
    log_half_ge hN4
  have hMpos : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < N / 2)
  have h2Ncast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  have hlog2N : Real.log ((2 * N : ℕ) : ℝ) = Real.log 2 + Real.log (N : ℝ) := by
    rw [h2Ncast, Real.log_mul (by norm_num) hNpos.ne']
  have ht2 : (2 : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
    refine rpow_ge_of_log (by rw [h2Ncast]; linarith) (by norm_num) ?_
    rw [hlog2N]
    linarith
  have hya : 2 ≤ Aux.yroot (2 * N) := Nat.le_floor ht2
  have hUa : Real.log ((Aux.yroot (2 * N) : ℕ) : ℝ) ≤
      (1 / 3 : ℝ) * Real.log ((2 * N : ℕ) : ℝ) :=
    log_floor_rpow_le (n := 2 * N) (r := 1 / 3) (by omega) (by linarith)
  have hLa : (1 / 3 : ℝ) * Real.log ((2 * N : ℕ) : ℝ) - 1 ≤
      Real.log ((Aux.yroot (2 * N) : ℕ) : ℝ) :=
    log_floor_rpow_ge (n := 2 * N) (r := 1 / 3) (by omega) ht2
  have ht8 : (8 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) ^ (2 / 5 : ℝ) := by
    refine rpow_ge_of_log hMpos (by norm_num) ?_
    rw [log_eight]
    linarith
  have hz8 : 8 ≤ Aux.zroot (N / 2) := Nat.le_floor ht8
  have hLb : (2 / 5 : ℝ) * Real.log ((N / 2 : ℕ) : ℝ) - Real.log 8 ≤
      Real.log ((Aux.zroot (N / 2) / 2 : ℕ) : ℝ) :=
    log_floor_rpow_half_ge (n := N / 2) (r := 2 / 5) (by omega) ht8
  have hlogb_lb : (2 / 5 : ℝ) * Real.log (N : ℝ) - 19 / 5 * Real.log 2 ≤
      Real.log ((Aux.zroot (N / 2) / 2 : ℕ) : ℝ) := by
    rw [log_eight] at hLb
    linarith
  have hlogbpos : 0 < Real.log ((Aux.zroot (N / 2) / 2 : ℕ) : ℝ) := by linarith
  have hbpos : (0 : ℝ) < ((Aux.zroot (N / 2) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Aux.zroot (N / 2) / 2)
  have hapos : (0 : ℝ) < ((Aux.yroot (2 * N) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Aux.yroot (2 * N))
  have hLa40 : 40 * C ≤ Real.log ((Aux.yroot (2 * N) : ℕ) : ℝ) := by
    rw [hlog2N] at hLa
    linarith
  have hlogapos : 0 < Real.log ((Aux.yroot (2 * N) : ℕ) : ℝ) := by linarith
  have hratio : (23 / 20 : ℝ) * Real.log ((Aux.yroot (2 * N) : ℕ) : ℝ) ≤
      Real.log ((Aux.zroot (N / 2) / 2 : ℕ) : ℝ) := by
    have h1 : (23 / 20 : ℝ) * Real.log ((Aux.yroot (2 * N) : ℕ) : ℝ) ≤
        (23 / 20 : ℝ) * ((1 / 3 : ℝ) * (Real.log 2 + Real.log (N : ℝ))) := by
      have h2 : Real.log ((Aux.yroot (2 * N) : ℕ) : ℝ) ≤
          (1 / 3 : ℝ) * (Real.log 2 + Real.log (N : ℝ)) := by
        rw [← hlog2N]
        exact hUa
      exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    linarith
  have hab : Aux.yroot (2 * N) ≤ Aux.zroot (N / 2) / 2 := by
    have h1 : Real.log ((Aux.yroot (2 * N) : ℕ) : ℝ) ≤
        Real.log ((Aux.zroot (N / 2) / 2 : ℕ) : ℝ) := by linarith
    exact_mod_cast le_of_log_le hapos hbpos h1
  have hmain := abs_sum_Icc_sub C hC hM hya hab
  have hlog23 : (1 / 10 : ℝ) ≤ Real.log (23 / 20) := by
    have h := log_one_add_ge (t := 3 / 20) (by norm_num)
    have h1 : (3 / 20 : ℝ) / (1 + 3 / 20) = 3 / 23 := by norm_num
    have h2 : (1 : ℝ) + 3 / 20 = 23 / 20 := by norm_num
    linarith
  have hD : (1 / 10 : ℝ) ≤
      Real.log (Real.log ((Aux.zroot (N / 2) / 2 : ℕ) : ℝ)) -
      Real.log (Real.log ((Aux.yroot (2 * N) : ℕ) : ℝ)) := by
    have h := log_log_sub_ge hlogapos (by norm_num : (0 : ℝ) < 23 / 20) hratio
    linarith
  have hE : 2 * C / Real.log ((Aux.yroot (2 * N) : ℕ) : ℝ) ≤ 1 / 20 := by
    rw [div_le_iff₀ hlogapos]
    linarith
  have hS : (1 / 20 : ℝ) ≤
      ∑ p ∈ (Finset.Icc (Aux.yroot (2 * N) + 1) (Aux.zroot (N / 2) / 2)).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) := by
    have h := abs_le.mp hmain
    linarith
  exact hS

theorem sum_recip_lower_large :
    ∃ κ > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      κ ≤ ∑ p ∈ (Finset.Icc (2 * Aux.zroot (N / 2)) (Nat.sqrt (N / 2))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) := by
  obtain ⟨C, hC, hM⟩ := mertensSecond
  have hlog : ∀ᶠ N : ℕ in atTop,
      max (112 * Real.log 2) (100 * C + 5 / 2) ≤ Real.log (N : ℝ) := by
    have h := tendsto_atTop.1 Real.tendsto_log_atTop (max (112 * Real.log 2) (100 * C + 5 / 2))
    exact tendsto_natCast_atTop_atTop.eventually h
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlog.and (eventually_ge_atTop 4))
  refine ⟨1 / 20, by norm_num, N₀, fun N hN => ?_⟩
  obtain ⟨hlogN, hN4⟩ := hN₀ N hN
  have hB1 : 112 * Real.log 2 ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlogN
  have hB2 : 100 * C + 5 / 2 ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hlogN
  have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM : Real.log (N : ℝ) - 2 * Real.log 2 ≤ Real.log ((N / 2 : ℕ) : ℝ) :=
    log_half_ge hN4
  have hMpos : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < N / 2)
  have ht2 : (2 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) ^ (2 / 5 : ℝ) := by
    refine rpow_ge_of_log hMpos (by norm_num) ?_
    linarith
  have hz2 : 2 ≤ Aux.zroot (N / 2) := Nat.le_floor ht2
  have hLz : (2 / 5 : ℝ) * Real.log ((N / 2 : ℕ) : ℝ) - 1 ≤
      Real.log ((Aux.zroot (N / 2) : ℕ) : ℝ) :=
    log_floor_rpow_ge (n := N / 2) (r := 2 / 5) (by omega) ht2
  have hUz : Real.log ((Aux.zroot (N / 2) : ℕ) : ℝ) ≤
      (2 / 5 : ℝ) * Real.log ((N / 2 : ℕ) : ℝ) :=
    log_floor_rpow_le (n := N / 2) (r := 2 / 5) (by omega) (by linarith)
  have hzpos : (0 : ℝ) < ((Aux.zroot (N / 2) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Aux.zroot (N / 2))
  have hacast : ((2 * Aux.zroot (N / 2) : ℕ) : ℝ) = 2 * ((Aux.zroot (N / 2) : ℕ) : ℝ) := by
    push_cast; ring
  have hlog_a : Real.log ((2 * Aux.zroot (N / 2) : ℕ) : ℝ) =
      Real.log 2 + Real.log ((Aux.zroot (N / 2) : ℕ) : ℝ) := by
    rw [hacast, Real.log_mul (by norm_num) hzpos.ne']
  have hUa : Real.log ((2 * Aux.zroot (N / 2) : ℕ) : ℝ) ≤
      Real.log 2 + (2 / 5 : ℝ) * Real.log ((N / 2 : ℕ) : ℝ) := by
    rw [hlog_a]
    linarith
  have hLa : Real.log 2 + (2 / 5 : ℝ) * Real.log ((N / 2 : ℕ) : ℝ) - 1 ≤
      Real.log ((2 * Aux.zroot (N / 2) : ℕ) : ℝ) := by
    rw [hlog_a]
    linarith
  have ha2 : 2 ≤ 2 * Aux.zroot (N / 2) := by omega
  have hLb : Real.log ((N / 2 : ℕ) : ℝ) / 2 - Real.log 2 ≤
      Real.log ((Nat.sqrt (N / 2) : ℕ) : ℝ) := log_nat_sqrt_ge (by omega)
  have hsM : 1 ≤ Nat.sqrt (N / 2) := Nat.le_sqrt.mpr (by omega)
  have hbpos : (0 : ℝ) < ((Nat.sqrt (N / 2) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Nat.sqrt (N / 2))
  have hapos : (0 : ℝ) < ((2 * Aux.zroot (N / 2) : ℕ) : ℝ) := by
    rw [hacast]; linarith
  have hLa40 : 40 * C ≤ Real.log ((2 * Aux.zroot (N / 2) : ℕ) : ℝ) := by linarith
  have hlogapos : 0 < Real.log ((2 * Aux.zroot (N / 2) : ℕ) : ℝ) := by linarith
  have hlogbpos : 0 < Real.log ((Nat.sqrt (N / 2) : ℕ) : ℝ) := by linarith
  have hratio : (6 / 5 : ℝ) * Real.log ((2 * Aux.zroot (N / 2) : ℕ) : ℝ) ≤
      Real.log ((Nat.sqrt (N / 2) : ℕ) : ℝ) := by
    have h1 : (6 / 5 : ℝ) * Real.log ((2 * Aux.zroot (N / 2) : ℕ) : ℝ) ≤
        (6 / 5 : ℝ) * (Real.log 2 + (2 / 5 : ℝ) * Real.log ((N / 2 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hUa (by norm_num)
    linarith
  have hab : 2 * Aux.zroot (N / 2) ≤ Nat.sqrt (N / 2) := by
    have h1 : Real.log ((2 * Aux.zroot (N / 2) : ℕ) : ℝ) ≤
        Real.log ((Nat.sqrt (N / 2) : ℕ) : ℝ) := by linarith
    exact_mod_cast le_of_log_le hapos hbpos h1
  have hmain := abs_sum_Icc_sub C hC hM ha2 hab
  have hlog65 : (1 / 10 : ℝ) ≤ Real.log (6 / 5) := by
    have h := log_one_add_ge (t := 1 / 5) (by norm_num)
    have h1 : (1 / 5 : ℝ) / (1 + 1 / 5) = 1 / 6 := by norm_num
    have h2 : (1 : ℝ) + 1 / 5 = 6 / 5 := by norm_num
    linarith
  have hD : (1 / 10 : ℝ) ≤
      Real.log (Real.log ((Nat.sqrt (N / 2) : ℕ) : ℝ)) -
      Real.log (Real.log ((2 * Aux.zroot (N / 2) : ℕ) : ℝ)) := by
    have h := log_log_sub_ge hlogapos (by norm_num : (0 : ℝ) < 6 / 5) hratio
    linarith
  have hE : 2 * C / Real.log ((2 * Aux.zroot (N / 2) : ℕ) : ℝ) ≤ 1 / 20 := by
    rw [div_le_iff₀ hlogapos]
    linarith
  have hS : (1 / 20 : ℝ) ≤
      ∑ p ∈ (Finset.Icc (2 * Aux.zroot (N / 2) + 1) (Nat.sqrt (N / 2))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) := by
    have h := abs_le.mp hmain
    linarith
  have hsub : (Finset.Icc (2 * Aux.zroot (N / 2) + 1) (Nat.sqrt (N / 2))).filter Nat.Prime ⊆
      (Finset.Icc (2 * Aux.zroot (N / 2)) (Nat.sqrt (N / 2))).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨?_, hp.2⟩
    rw [Finset.mem_Icc] at hp ⊢
    omega
  have hmono : (∑ p ∈ (Finset.Icc (2 * Aux.zroot (N / 2) + 1) (Nat.sqrt (N / 2))).filter Nat.Prime,
      (1 : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ (Finset.Icc (2 * Aux.zroot (N / 2)) (Nat.sqrt (N / 2))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro p _ _
    positivity
  linarith

end PrimeFacts


open Finset



namespace ModL

lemma yroot_mono {n m : ℕ} (h : n ≤ m) : Aux.yroot n ≤ Aux.yroot m := by
  unfold Aux.yroot
  exact Nat.floor_mono (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num))

lemma yroot_le (n : ℕ) : (Aux.yroot n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
  Nat.floor_le (by positivity)

lemma zroot_le (n : ℕ) : (Aux.zroot n : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) :=
  Nat.floor_le (by positivity)

lemma zroot_gt (n : ℕ) : (n : ℝ) ^ (2 / 5 : ℝ) - 1 < (Aux.zroot n : ℝ) := by
  unfold Aux.zroot
  have h := Nat.lt_floor_add_one ((n : ℝ) ^ (2 / 5 : ℝ))
  linarith

lemma rpow_inv (a e : ℝ) (ha : 0 ≤ a) (he : e ≠ 0) : (a ^ e) ^ (1 / e) = a := by
  rw [← Real.rpow_mul ha]
  have h : e * (1 / e) = 1 := by field_simp
  rw [h, Real.rpow_one]

lemma rpow_inv2 (a : ℝ) (ha : 0 ≤ a) : (a ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = a := by
  have h : (1 / 2 : ℝ) = 1 / ((2 : ℕ) : ℝ) := by norm_num
  rw [h, ← Real.rpow_natCast]
  exact rpow_inv a ((2 : ℕ) : ℝ) ha (by norm_num)

lemma rpow_inv3 (a : ℝ) (ha : 0 ≤ a) : (a ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = a := by
  have h : (1 / 3 : ℝ) = 1 / ((3 : ℕ) : ℝ) := by norm_num
  rw [h, ← Real.rpow_natCast]
  exact rpow_inv a ((3 : ℕ) : ℝ) ha (by norm_num)

lemma rpow_inv10 (a : ℝ) (ha : 0 ≤ a) : (a ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = a := by
  have h : (1 / 10 : ℝ) = 1 / ((10 : ℕ) : ℝ) := by norm_num
  rw [h, ← Real.rpow_natCast]
  exact rpow_inv a ((10 : ℕ) : ℝ) ha (by norm_num)

lemma rpow_inv15 (a : ℝ) (ha : 0 ≤ a) : (a ^ (15 : ℕ)) ^ (1 / 15 : ℝ) = a := by
  have h : (1 / 15 : ℝ) = 1 / ((15 : ℕ) : ℝ) := by norm_num
  rw [h, ← Real.rpow_natCast]
  exact rpow_inv a ((15 : ℕ) : ℝ) ha (by norm_num)

lemma sqrt_mul_le (X : ℕ) : Nat.sqrt X * Nat.sqrt X ≤ X := by
  simpa [Nat.pow_two] using Nat.sqrt_le' X

lemma sqrt_gt (n : ℕ) : (n : ℝ) ^ (1 / 2 : ℝ) - 1 < (Nat.sqrt n : ℝ) := by
  have h : (n : ℝ) < (((Nat.sqrt n : ℕ) : ℝ) + 1) * (((Nat.sqrt n : ℕ) : ℝ) + 1) := by
    have := Nat.lt_succ_sqrt n
    exact_mod_cast this
  have h2 : (n : ℝ) ^ (1 / 2 : ℝ) <
      ((((Nat.sqrt n : ℕ) : ℝ) + 1) * (((Nat.sqrt n : ℕ) : ℝ) + 1)) ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow (by positivity) h (by norm_num)
  rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
  have h3 : ((2 : ℕ) : ℝ) * (1 / 2) = 1 := by norm_num
  rw [h3, Real.rpow_one] at h2
  linarith

lemma key_real {x : ℝ} (hx : (4 : ℝ) ^ (15 : ℕ) ≤ x) :
    2 * x ^ (1 / 3 : ℝ) + 1 ≤ x ^ (2 / 5 : ℝ) ∧ 2 * x ^ (2 / 5 : ℝ) + 1 ≤ x ^ (1 / 2 : ℝ) := by
  have hx0 : 0 < x := by positivity
  have h15 : (4 : ℝ) ≤ x ^ (1 / 15 : ℝ) := by
    have h1 : ((4 : ℝ) ^ (15 : ℕ)) ^ (1 / 15 : ℝ) ≤ x ^ (1 / 15 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hx (by norm_num)
    rw [rpow_inv15 4 (by norm_num)] at h1
    exact h1
  have h10x : (4 : ℝ) ^ (10 : ℕ) ≤ x := by
    have h : (4 : ℝ) ^ (10 : ℕ) ≤ (4 : ℝ) ^ (15 : ℕ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by norm_num : 10 ≤ 15)
    linarith
  have h10 : (4 : ℝ) ≤ x ^ (1 / 10 : ℝ) := by
    have h1 : ((4 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) ≤ x ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h10x (by norm_num)
    rw [rpow_inv10 4 (by norm_num)] at h1
    exact h1
  have h13 : 1 ≤ x ^ (1 / 3 : ℝ) := by
    have h1 : (1 : ℝ) ^ (1 / 3 : ℝ) ≤ x ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    simpa using h1
  have h25 : 1 ≤ x ^ (2 / 5 : ℝ) := by
    have h1 : (1 : ℝ) ^ (2 / 5 : ℝ) ≤ x ^ (2 / 5 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    simpa using h1
  have hm1 : x ^ (2 / 5 : ℝ) = x ^ (1 / 3 : ℝ) * x ^ (1 / 15 : ℝ) := by
    rw [← Real.rpow_add hx0]
    norm_num
  have hm2 : x ^ (1 / 2 : ℝ) = x ^ (2 / 5 : ℝ) * x ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hx0]
    norm_num
  constructor <;> nlinarith

lemma bounds {X : ℕ} (hX : 2 ^ 30 ≤ X) :
    1 ≤ Aux.zroot X ∧ 2 * Aux.zroot X ≤ Nat.sqrt X ∧
      Aux.yroot (4 * X) < Aux.zroot X ∧ 2 ≤ Aux.yroot (4 * X) := by
  have hxr : ((4 : ℝ) ^ (15 : ℕ)) ≤ (X : ℝ) := by
    rw [show (4 : ℝ) ^ (15 : ℕ) = (2 : ℝ) ^ (30 : ℕ) by norm_num]
    exact_mod_cast hX
  obtain ⟨h1, h2⟩ := key_real hxr
  have hzle : (Aux.zroot X : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) := zroot_le X
  have hzgt : (X : ℝ) ^ (2 / 5 : ℝ) - 1 < (Aux.zroot X : ℝ) := zroot_gt X
  have h13 : 1 ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    have := Real.rpow_le_rpow (by norm_num) hX1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    simpa using this
  have hZ1 : 1 ≤ Aux.zroot X := by
    have : (3 : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) := by linarith
    have : (2 : ℝ) < (Aux.zroot X : ℝ) := by linarith
    have : 2 < Aux.zroot X := by exact_mod_cast this
    omega
  have hZ2 : 2 * Aux.zroot X ≤ Nat.sqrt X := by
    have hsq : (X : ℝ) ^ (1 / 2 : ℝ) - 1 < (Nat.sqrt X : ℝ) := sqrt_gt X
    have : 2 * (Aux.zroot X : ℝ) ≤ (Nat.sqrt X : ℝ) := by linarith
    exact_mod_cast this
  have hy : (Aux.yroot (4 * X) : ℝ) ≤ ((4 * X : ℕ) : ℝ) ^ (1 / 3 : ℝ) := yroot_le (4 * X)
  have h4X : ((4 * X : ℕ) : ℝ) = 4 * (X : ℝ) := by push_cast; ring
  have hcube : ((4 * X : ℕ) : ℝ) ^ (1 / 3 : ℝ) = (4 : ℝ) ^ (1 / 3 : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) := by
    rw [h4X, Real.mul_rpow (by norm_num) (by positivity)]
  have h4c : (4 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
    have h : (4 : ℝ) ^ (1 / 3 : ℝ) ≤ ((2 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by norm_num : (4 : ℝ) ≤ 2 ^ (3 : ℕ)) (by norm_num)
    rw [rpow_inv3 2 (by norm_num)] at h
    exact h
  have hYlt : Aux.yroot (4 * X) < Aux.zroot X := by
    have : (Aux.yroot (4 * X) : ℝ) < (Aux.zroot X : ℝ) := by
      rw [hcube] at hy
      nlinarith
    exact_mod_cast this
  have hY2 : 2 ≤ Aux.yroot (4 * X) := by
    unfold Aux.yroot
    refine Nat.le_floor ?_
    have h : ((2 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) ≤ ((4 * X : ℕ) : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (by omega : (8 : ℕ) ≤ 4 * X)) (by norm_num)
    rw [rpow_inv3 2 (by norm_num)] at h
    exact h
  exact ⟨hZ1, hZ2, hYlt, hY2⟩

noncomputable def P1 (N X : ℕ) : Finset ℕ :=
  (Finset.Icc (Aux.yroot (2 * N) + 1) (Aux.zroot X / 2)).filter Nat.Prime

noncomputable def P2 (N X : ℕ) : Finset ℕ :=
  (Finset.Icc (2 * Aux.zroot X) (Nat.sqrt X)).filter Nat.Prime

noncomputable def Q (X p : ℕ) : Finset ℕ :=
  (Finset.Icc (X / p + 1) (2 * X / p)).filter Nat.Prime

noncomputable def A1 (N X : ℕ) : Finset ℕ :=
  (P1 N X).biUnion (fun p => (Q X p).image (fun q => p * q))

noncomputable def A2 (N X : ℕ) : Finset ℕ :=
  (P2 N X).biUnion (fun r => (Q X r).image (fun s => r * s))

lemma mem_P1_iff {N X p : ℕ} :
    p ∈ P1 N X ↔ (Aux.yroot (2 * N) + 1 ≤ p ∧ p ≤ Aux.zroot X / 2) ∧ Nat.Prime p := by
  simp only [P1, mem_filter, mem_Icc]

lemma mem_P2_iff {N X r : ℕ} :
    r ∈ P2 N X ↔ (2 * Aux.zroot X ≤ r ∧ r ≤ Nat.sqrt X) ∧ Nat.Prime r := by
  simp only [P2, mem_filter, mem_Icc]

lemma mem_Q_iff {X p q : ℕ} :
    q ∈ Q X p ↔ (X / p + 1 ≤ q ∧ q ≤ 2 * X / p) ∧ Nat.Prime q := by
  simp only [Q, mem_filter, mem_Icc]

lemma prod_inj {p q r s : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hs : Nat.Prime s) (hpq : p < q) (hrs : r < s) (h : p * q = r * s) : p = r := by
  have hd : p ∣ r * s := by rw [← h]; exact dvd_mul_right p q
  rcases (Nat.Prime.dvd_mul hp).mp hd with h1 | h1
  · exact (Nat.prime_dvd_prime_iff_eq hp hr).mp h1
  · have h2 : p = s := (Nat.prime_dvd_prime_iff_eq hp hs).mp h1
    have h3 : q = r := Nat.mul_left_cancel hs.pos (by
      calc s * q = p * q := by rw [h2]
        _ = r * s := h
        _ = s * r := mul_comm r s)
    omega

lemma copr_of_primes {p q r s : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hs : Nat.Prime s) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) :
    Nat.Coprime (p * q) (r * s) := by
  rw [← Nat.isCoprime_iff_coprime]
  push_cast
  have h1 : IsCoprime (p : ℤ) (r : ℤ) := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hr).mpr hpr)
  have h2 : IsCoprime (p : ℤ) (s : ℤ) := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hs).mpr hps)
  have h3 : IsCoprime (q : ℤ) (r : ℤ) := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq hr).mpr hqr)
  have h4 : IsCoprime (q : ℤ) (s : ℤ) := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq hs).mpr hqs)
  exact (h1.mul_right h2).mul_left (h3.mul_right h4)

lemma le_div_of_le_sqrt {X p : ℕ} (hp : 0 < p) (h : p ≤ Nat.sqrt X) : p ≤ X / p := by
  rw [Nat.le_div_iff_mul_le hp]
  calc p * p ≤ Nat.sqrt X * Nat.sqrt X := Nat.mul_le_mul h h
    _ ≤ X := sqrt_mul_le X

lemma lt_of_mem_Q {X p q : ℕ} (hp : 0 < p) (h : p ≤ Nat.sqrt X) (hq : q ∈ Q X p) : p < q := by
  have h1 : p ≤ X / p := le_div_of_le_sqrt hp h
  have h2 : X / p + 1 ≤ q := (mem_Q_iff.mp hq).1.1
  omega

lemma card_Q_ge {c : ℝ} {M₀ X p : ℕ} (hc : 0 < c)
    (hcard : ∀ m : ℕ, M₀ ≤ m → c * (m : ℝ) / Real.log (m : ℝ) ≤
      (((Finset.Icc (m + 1) (2 * m)).filter Nat.Prime).card : ℝ))
    (hp : 0 < p) (hM : M₀ ^ 2 ≤ X) (h4 : 4 ≤ X) (hpX : p ≤ Nat.sqrt X) :
    c / 2 * ((X : ℝ) / (p : ℝ)) / Real.log (X : ℝ) ≤ (((Q X p).card : ℝ)) := by
  have hM' : M₀ ≤ X / p := by
    rw [Nat.le_div_iff_mul_le hp]
    calc M₀ * p ≤ Nat.sqrt X * Nat.sqrt X := Nat.mul_le_mul (Nat.le_sqrt'.mpr hM) hpX
      _ ≤ X := sqrt_mul_le X
  have h2m : 2 ≤ X / p := by
    rw [Nat.le_div_iff_mul_le hp]
    calc 2 * p ≤ Nat.sqrt X * Nat.sqrt X := Nat.mul_le_mul (Nat.le_sqrt'.mpr (by omega)) hpX
      _ ≤ X := sqrt_mul_le X
  have hsub : (Finset.Icc (X / p + 1) (2 * (X / p))).filter Nat.Prime ⊆ Q X p := by
    intro q hq
    rw [mem_Q_iff]
    simp only [mem_filter, mem_Icc] at hq
    refine ⟨⟨hq.1.1, ?_⟩, hq.2⟩
    have h1 : 2 * (X / p) * p ≤ 2 * X := by
      calc 2 * (X / p) * p = 2 * (p * (X / p)) := by ring
        _ ≤ 2 * X := Nat.mul_le_mul (le_refl 2) (Nat.mul_div_le X p)
    have h2 : 2 * (X / p) ≤ 2 * X / p := (Nat.le_div_iff_mul_le hp).mpr h1
    omega
  have hcard1 : (((Finset.Icc (X / p + 1) (2 * (X / p))).filter Nat.Prime).card : ℝ) ≤
      ((Q X p).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hcard2 := hcard (X / p) hM'
  have hm2 : (2 : ℝ) ≤ ((X / p : ℕ) : ℝ) := by exact_mod_cast h2m
  have hmX : X / p ≤ X := Nat.div_le_self X p
  have hlogm : 0 < Real.log ((X / p : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hmlog : Real.log ((X / p : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hmX)
  have hXlt : X < 2 * (p * (X / p)) := by
    have h1 : X < p * (X / p) + p := by
      have := Nat.div_add_mod X p
      have := Nat.mod_lt X hp
      omega
    have h2 : p ≤ p * (X / p) := by
      have : p * 1 ≤ p * (X / p) := Nat.mul_le_mul (le_refl p) (by omega : 1 ≤ X / p)
      simpa using this
    omega
  have hXltR : (X : ℝ) < 2 * ((p : ℝ) * ((X / p : ℕ) : ℝ)) := by exact_mod_cast hXlt
  have hmlo : (X : ℝ) / (2 * (p : ℝ)) ≤ ((X / p : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hmain : c / 2 * ((X : ℝ) / (p : ℝ)) / Real.log (X : ℝ) ≤
      c * ((X / p : ℕ) : ℝ) / Real.log ((X / p : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hlogX hlogm]
    have ha : c / 2 * ((X : ℝ) / (p : ℝ)) ≤ c * ((X / p : ℕ) : ℝ) := by
      have h1 : c / 2 * ((X : ℝ) / (p : ℝ)) = c * ((X : ℝ) / (2 * (p : ℝ))) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hmlo hc.le
    have hb : c / 2 * ((X : ℝ) / (p : ℝ)) * Real.log ((X / p : ℕ) : ℝ) ≤
        c * ((X / p : ℕ) : ℝ) * Real.log ((X / p : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right ha hlogm.le
    have hc' : c * ((X / p : ℕ) : ℝ) * Real.log ((X / p : ℕ) : ℝ) ≤
        c * ((X / p : ℕ) : ℝ) * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_left hmlog (by positivity)
    linarith
  linarith

lemma card_A1_ge {c κ : ℝ} {M₀ N X : ℕ} (hc : 0 < c) (hκ : 0 < κ)
    (hcard : ∀ m : ℕ, M₀ ≤ m → c * (m : ℝ) / Real.log (m : ℝ) ≤
      (((Finset.Icc (m + 1) (2 * m)).filter Nat.Prime).card : ℝ))
    (hsum : κ ≤ ∑ p ∈ P1 N X, (1 : ℝ) / (p : ℝ))
    (hM : M₀ ^ 2 ≤ X) (h4 : 4 ≤ X)
    (hZ : 1 ≤ Aux.zroot X) (hZ2 : 2 * Aux.zroot X ≤ Nat.sqrt X) :
    c / 2 * (X : ℝ) / Real.log (X : ℝ) * κ ≤ ((A1 N X).card : ℝ) := by
  have hdisj : (↑(P1 N X) : Set ℕ).PairwiseDisjoint (fun p => (Q X p).image (fun q => p * q)) := by
    intro p hp r hr hpr
    have hpM : p ∈ P1 N X := Finset.mem_coe.mp hp
    have hrM : r ∈ P1 N X := Finset.mem_coe.mp hr
    change Disjoint ((Q X p).image (fun q => p * q)) ((Q X r).image (fun q => r * q))
    rw [Finset.disjoint_left]
    intro a ha har
    simp only [mem_image] at ha har
    obtain ⟨q, hq, haeq⟩ := ha
    obtain ⟨s, hs, haeq2⟩ := har
    have hpP : Nat.Prime p := (mem_P1_iff.mp hpM).2
    have hrP : Nat.Prime r := (mem_P1_iff.mp hrM).2
    have hqP : Nat.Prime q := (mem_Q_iff.mp hq).2
    have hsP : Nat.Prime s := (mem_Q_iff.mp hs).2
    have hpX : p < Nat.sqrt X := by
      have : p ≤ Aux.zroot X := le_trans (mem_P1_iff.mp hpM).1.2 (Nat.div_le_self _ _)
      omega
    have hrX : r < Nat.sqrt X := by
      have : r ≤ Aux.zroot X := le_trans (mem_P1_iff.mp hrM).1.2 (Nat.div_le_self _ _)
      omega
    have hpq : p < q := lt_of_mem_Q hpP.pos (le_of_lt hpX) hq
    have hrs : r < s := lt_of_mem_Q hrP.pos (le_of_lt hrX) hs
    exact hpr (prod_inj hpP hqP hrP hsP hpq hrs (haeq.trans haeq2.symm))
  have hcardA : (A1 N X).card = ∑ p ∈ P1 N X, (Q X p).card := by
    unfold A1
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hpP : Nat.Prime p := (mem_P1_iff.mp hp).2
    exact Finset.card_image_of_injective _ (fun a b h => Nat.mul_left_cancel hpP.pos h)
  rw [hcardA]
  push_cast
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hcoef : 0 ≤ c / 2 * (X : ℝ) / Real.log (X : ℝ) := div_nonneg (by positivity) hlogX.le
  have hsum2 : c / 2 * (X : ℝ) / Real.log (X : ℝ) * κ ≤
      ∑ p ∈ P1 N X, c / 2 * (X : ℝ) / Real.log (X : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum hcoef
  refine le_trans hsum2 (Finset.sum_le_sum (fun p hp => ?_))
  have hpP : Nat.Prime p := (mem_P1_iff.mp hp).2
  have hpX : p < Nat.sqrt X := by
    have : p ≤ Aux.zroot X := le_trans (mem_P1_iff.mp hp).1.2 (Nat.div_le_self _ _)
    omega
  have hQ := card_Q_ge hc hcard hpP.pos hM h4 (le_of_lt hpX)
  have heq : c / 2 * (X : ℝ) / Real.log (X : ℝ) * ((1 : ℝ) / (p : ℝ)) =
      c / 2 * ((X : ℝ) / (p : ℝ)) / Real.log (X : ℝ) := by ring
  linarith

lemma card_A2_ge {c κ : ℝ} {M₀ N X : ℕ} (hc : 0 < c) (hκ : 0 < κ)
    (hcard : ∀ m : ℕ, M₀ ≤ m → c * (m : ℝ) / Real.log (m : ℝ) ≤
      (((Finset.Icc (m + 1) (2 * m)).filter Nat.Prime).card : ℝ))
    (hsum : κ ≤ ∑ p ∈ P2 N X, (1 : ℝ) / (p : ℝ))
    (hM : M₀ ^ 2 ≤ X) (h4 : 4 ≤ X) :
    c / 2 * (X : ℝ) / Real.log (X : ℝ) * κ ≤ ((A2 N X).card : ℝ) := by
  have hdisj : (↑(P2 N X) : Set ℕ).PairwiseDisjoint (fun r => (Q X r).image (fun s => r * s)) := by
    intro r hr r2 hr2 hne
    have hrM : r ∈ P2 N X := Finset.mem_coe.mp hr
    have hr2M : r2 ∈ P2 N X := Finset.mem_coe.mp hr2
    change Disjoint ((Q X r).image (fun s => r * s)) ((Q X r2).image (fun s => r2 * s))
    rw [Finset.disjoint_left]
    intro a ha har
    simp only [mem_image] at ha har
    obtain ⟨s, hs, haeq⟩ := ha
    obtain ⟨s2, hs2, haeq2⟩ := har
    have hrP : Nat.Prime r := (mem_P2_iff.mp hrM).2
    have hr2P : Nat.Prime r2 := (mem_P2_iff.mp hr2M).2
    have hsP : Nat.Prime s := (mem_Q_iff.mp hs).2
    have hs2P : Nat.Prime s2 := (mem_Q_iff.mp hs2).2
    have hrs : r < s := lt_of_mem_Q hrP.pos (mem_P2_iff.mp hrM).1.2 hs
    have hrs2 : r2 < s2 := lt_of_mem_Q hr2P.pos (mem_P2_iff.mp hr2M).1.2 hs2
    exact hne (prod_inj hrP hsP hr2P hs2P hrs hrs2 (haeq.trans haeq2.symm))
  have hcardA : (A2 N X).card = ∑ r ∈ P2 N X, (Q X r).card := by
    unfold A2
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hrP : Nat.Prime r := (mem_P2_iff.mp hr).2
    exact Finset.card_image_of_injective _ (fun a b h => Nat.mul_left_cancel hrP.pos h)
  rw [hcardA]
  push_cast
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hcoef : 0 ≤ c / 2 * (X : ℝ) / Real.log (X : ℝ) := div_nonneg (by positivity) hlogX.le
  have hsum2 : c / 2 * (X : ℝ) / Real.log (X : ℝ) * κ ≤
      ∑ r ∈ P2 N X, c / 2 * (X : ℝ) / Real.log (X : ℝ) * ((1 : ℝ) / (r : ℝ)) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum hcoef
  refine le_trans hsum2 (Finset.sum_le_sum (fun r hr => ?_))
  have hrP : Nat.Prime r := (mem_P2_iff.mp hr).2
  have hQ := card_Q_ge hc hcard hrP.pos hM h4 (mem_P2_iff.mp hr).1.2
  have heq : c / 2 * (X : ℝ) / Real.log (X : ℝ) * ((1 : ℝ) / (r : ℝ)) =
      c / 2 * ((X : ℝ) / (r : ℝ)) / Real.log (X : ℝ) := by ring
  linarith

lemma mem_sigma_pair {N X p q r s : ℕ} (hNX : N = 2 * X)
    (hZ : 1 ≤ Aux.zroot X) (hZ2 : 2 * Aux.zroot X ≤ Nat.sqrt X)
    (hY : Aux.yroot (2 * N) < Aux.zroot X) (hY2 : 2 ≤ Aux.yroot (2 * N))
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (hs : Nat.Prime s)
    (hpY : Aux.yroot (2 * N) < p) (hpZ : p ≤ Aux.zroot X / 2)
    (hqQ : q ∈ Q X p) (hrZ : 2 * Aux.zroot X ≤ r) (hrS : r ≤ Nat.sqrt X)
    (hsQ : s ∈ Q X r) :
    p * q + r * s ∈ (Finset.Icc N (2 * N)).filter Even ∧
      p * q ∈ Aux.baseSet (p * q + r * s) := by
  have hq1 : X / p + 1 ≤ q := (mem_Q_iff.mp hqQ).1.1
  have hq2 : q ≤ 2 * X / p := (mem_Q_iff.mp hqQ).1.2
  have hs1 : X / r + 1 ≤ s := (mem_Q_iff.mp hsQ).1.1
  have hs2 : s ≤ 2 * X / r := (mem_Q_iff.mp hsQ).1.2
  have hpZ' : p ≤ Aux.zroot X := le_trans hpZ (Nat.div_le_self _ _)
  have hpX : p < Nat.sqrt X := by omega
  have hqX : Nat.sqrt X < q := by
    by_contra h
    have h' : q ≤ Nat.sqrt X := Nat.le_of_not_gt h
    have h2 : X / p < Nat.sqrt X := by omega
    have h3 : X < Nat.sqrt X * p := (Nat.div_lt_iff_lt_mul hp.pos).mp h2
    have h4 : Nat.sqrt X * p ≤ X := le_trans (Nat.mul_le_mul le_rfl (le_of_lt hpX)) (sqrt_mul_le X)
    omega
  have hsX : Nat.sqrt X < s := by
    have h1 : Nat.sqrt X ≤ X / r := (Nat.le_div_iff_mul_le hr.pos).mpr
      (le_trans (Nat.mul_le_mul le_rfl hrS) (sqrt_mul_le X))
    omega
  have hpq : p < q := lt_trans hpX hqX
  have hrs : r < s := lt_of_le_of_lt hrS hsX
  have hps : p < s := lt_trans hpX hsX
  have hpr : p < r := by omega
  have hsq : s < q := by
    have h2p : 2 * p ≤ r := by omega
    have h1 : (2 * X / r) * p ≤ X := by
      have ha : 2 * ((2 * X / r) * p) ≤ (2 * X / r) * r := by
        calc 2 * ((2 * X / r) * p) = (2 * X / r) * (2 * p) := by ring
          _ ≤ (2 * X / r) * r := Nat.mul_le_mul (le_refl _) h2p
      have hb : (2 * X / r) * r ≤ 2 * X := by
        calc (2 * X / r) * r = r * (2 * X / r) := mul_comm _ _
          _ ≤ 2 * X := Nat.mul_div_le (2 * X) r
      omega
    have h2 : 2 * X / r ≤ X / p := (Nat.le_div_iff_mul_le hp.pos).mpr h1
    omega
  have hpq_lo : X + 1 ≤ p * q := by
    have h1 := Nat.div_add_mod X p
    have h2 := Nat.mod_lt X hp.pos
    have h3 : p * (X / p + 1) ≤ p * q := Nat.mul_le_mul (le_refl p) hq1
    have h4 : p * (X / p + 1) = p * (X / p) + p := by ring
    omega
  have hpq_hi : p * q ≤ 2 * X :=
    le_trans (Nat.mul_le_mul (le_refl p) hq2) (Nat.mul_div_le (2 * X) p)
  have hrs_lo : X + 1 ≤ r * s := by
    have h1 := Nat.div_add_mod X r
    have h2 := Nat.mod_lt X hr.pos
    have h3 : r * (X / r + 1) ≤ r * s := Nat.mul_le_mul (le_refl r) hs1
    have h4 : r * (X / r + 1) = r * (X / r) + r := by ring
    omega
  have hrs_hi : r * s ≤ 2 * X :=
    le_trans (Nat.mul_le_mul (le_refl r) hs2) (Nat.mul_div_le (2 * X) r)
  have hrng : N ≤ p * q + r * s ∧ p * q + r * s ≤ 2 * N := by omega
  have hodd : ∀ t, Nat.Prime t → Aux.yroot (2 * N) < t → Odd t := by
    intro t ht hYt
    exact ht.odd_of_ne_two (by omega)
  have hYq : Aux.yroot (2 * N) < q := by omega
  have hYr : Aux.yroot (2 * N) < r := by omega
  have hYs : Aux.yroot (2 * N) < s := by omega
  have hEven : Even (p * q + r * s) :=
    ((hodd p hp hpY).mul (hodd q hq hYq)).add_odd ((hodd r hr hYr).mul (hodd s hs hYs))
  have hcop : Nat.Coprime (p * q) (r * s) :=
    copr_of_primes hp hq hr hs (ne_of_lt hpr) (ne_of_lt hps)
      (ne_of_gt (lt_of_le_of_lt hrS hqX)) (ne_of_gt hsq)
  have hYle : Aux.yroot (p * q + r * s) ≤ Aux.yroot (2 * N) := yroot_mono (by omega)
  have hmin : Aux.yroot (p * q + r * s) < ((p * q) * (r * s)).minFac := by
    refine Aux.minFac_gt_of_primes_gt ?_ ?_ ?_
    · exact mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) (mul_ne_zero hr.ne_zero hs.ne_zero)
    · have h4a : 4 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
      have h4b : 4 ≤ r * s := by nlinarith [hr.two_le, hs.two_le]
      have h16 : 16 ≤ (p * q) * (r * s) := by nlinarith
      omega
    · intro t ht hdiv
      have hdiv2 : t ∣ p * q * r * s := by
        have heq : p * q * r * s = (p * q) * (r * s) := by ring
        rwa [heq]
      rcases Aux.prime_dvd_mul4 ht hp hq hr hs hdiv2 with h1 | h2 | h3 | h4
      · rw [h1]; exact lt_of_le_of_lt hYle hpY
      · rw [h2]; exact lt_of_le_of_lt hYle hYq
      · rw [h3]; exact lt_of_le_of_lt hYle hYr
      · rw [h4]; exact lt_of_le_of_lt hYle hYs
  refine ⟨?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hrng.1, hrng.2⟩, hEven⟩
  · simp only [Aux.baseSet, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · exact (Nat.coprime_self_add_right).mpr hcop
    · have heq : p * q + r * s - p * q = r * s := by omega
      rw [heq]
      exact hmin
    · exact Aux.length_primeFactorsList_mul hp hq
    · have heq : p * q + r * s - p * q = r * s := by omega
      rw [heq]
      exact Aux.length_primeFactorsList_mul hr hs

theorem lower_bound
    (hc : ∃ c > 0, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      c * (m : ℝ) / Real.log (m : ℝ) ≤ (((Finset.Icc (m + 1) (2 * m)).filter Nat.Prime).card : ℝ))
    (hκ1 : ∃ κ > 0, ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      κ ≤ ∑ p ∈ (Finset.Icc (Aux.yroot (2 * N) + 1) (Aux.zroot (N / 2) / 2)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
    (hκ2 : ∃ κ > 0, ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      κ ≤ ∑ p ∈ (Finset.Icc (2 * Aux.zroot (N / 2)) (Nat.sqrt (N / 2))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) :
    ∃ c' > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      c' * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 ≤
        ∑ n ∈ (Finset.Icc N (2 * N)).filter Even, ((Aux.baseSet n).card : ℝ) := by
  obtain ⟨c, hc, M₀, hcard⟩ := hc
  obtain ⟨κ₁, hκ1, N₁, hsum1⟩ := hκ1
  obtain ⟨κ₂, hκ2, N₂, hsum2⟩ := hκ2
  refine ⟨c ^ 2 * (min κ₁ κ₂) ^ 2 / 16, by positivity, 2 * max (2 ^ 31) (max (M₀ ^ 2) (max N₁ N₂)), ?_⟩
  intro N hN hEven
  have hN2 : N = 2 * (N / 2) := by obtain ⟨k, hk⟩ := hEven; omega
  have hX30 : 2 ^ 30 ≤ N / 2 := by omega
  have hM : M₀ ^ 2 ≤ N / 2 := by omega
  have h4 : 4 ≤ N / 2 := by omega
  have hN1 : N₁ ≤ N := by omega
  have hN2' : N₂ ≤ N := by omega
  obtain ⟨hb1, hb2, hb3, hb4⟩ := bounds hX30
  have hYeq : Aux.yroot (2 * N) = Aux.yroot (4 * (N / 2)) := by
    rw [show 2 * N = 4 * (N / 2) by omega]
  have hY : Aux.yroot (2 * N) < Aux.zroot (N / 2) := by rw [hYeq]; exact hb3
  have hY2 : 2 ≤ Aux.yroot (2 * N) := by rw [hYeq]; exact hb4
  have hA1 := card_A1_ge hc hκ1 hcard (hsum1 N hN1) hM h4 hb1 hb2
  have hA2 := card_A2_ge (N := N) hc hκ2 hcard (hsum2 N hN2') hM h4
  let F : ℕ × ℕ → Σ _ : ℕ, ℕ := fun ab => ⟨ab.1 + ab.2, ab.1⟩
  have hFinj : Function.Injective F := by
    rintro ⟨a, b⟩ ⟨a2, b2⟩ h
    have h1 : a + b = a2 + b2 := by
      have := congrArg Sigma.fst h
      simpa [F] using this
    have h2 : a = a2 := by
      have := congrArg Sigma.snd h
      simpa [F] using this
    have h3 : b = b2 := by omega
    subst h2
    subst h3
    rfl
  have hFmap : ∀ ab ∈ A1 N (N / 2) ×ˢ A2 N (N / 2),
      F ab ∈ ((Finset.Icc N (2 * N)).filter Even).sigma (fun n => Aux.baseSet n) := by
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨p, hpP, ha2⟩ := mem_biUnion.mp ha
    obtain ⟨q, hqQ, haeq⟩ := mem_image.mp ha2
    obtain ⟨r, hrP, hbb⟩ := mem_biUnion.mp hb
    obtain ⟨s, hsQ, hbeq⟩ := mem_image.mp hbb
    subst haeq
    subst hbeq
    have hpP2 : Nat.Prime p := (mem_P1_iff.mp hpP).2
    have hrP2 : Nat.Prime r := (mem_P2_iff.mp hrP).2
    have hqP2 : Nat.Prime q := (mem_Q_iff.mp hqQ).2
    have hsP2 : Nat.Prime s := (mem_Q_iff.mp hsQ).2
    have hpI := (mem_P1_iff.mp hpP).1
    have hrI := (mem_P2_iff.mp hrP).1
    have hmem := mem_sigma_pair hN2 hb1 hb2 hY hY2 hpP2 hqP2 hrP2 hsP2 hpI.1 hpI.2 hqQ
      hrI.1 hrI.2 hsQ
    simp only [F]
    exact mem_sigma.mpr ⟨hmem.1, hmem.2⟩
  have hcardle : ((A1 N (N / 2) ×ˢ A2 N (N / 2)).card : ℝ) ≤
      ((((Finset.Icc N (2 * N)).filter Even).sigma (fun n => Aux.baseSet n)).card : ℝ) := by
    have h1 : (A1 N (N / 2) ×ˢ A2 N (N / 2)).card =
        (Finset.image F (A1 N (N / 2) ×ˢ A2 N (N / 2))).card :=
      (Finset.card_image_of_injective _ hFinj).symm
    have h2 : Finset.image F (A1 N (N / 2) ×ˢ A2 N (N / 2)) ⊆
        ((Finset.Icc N (2 * N)).filter Even).sigma (fun n => Aux.baseSet n) :=
      Finset.image_subset_iff.mpr hFmap
    have h3 : (A1 N (N / 2) ×ˢ A2 N (N / 2)).card ≤
        (((Finset.Icc N (2 * N)).filter Even).sigma (fun n => Aux.baseSet n)).card := by
      calc (A1 N (N / 2) ×ˢ A2 N (N / 2)).card
          = (Finset.image F (A1 N (N / 2) ×ˢ A2 N (N / 2))).card := h1
        _ ≤ _ := Finset.card_le_card h2
    exact_mod_cast h3
  have hfinal : ((A1 N (N / 2)).card : ℝ) * ((A2 N (N / 2)).card : ℝ) ≤
      ∑ n ∈ (Finset.Icc N (2 * N)).filter Even, ((Aux.baseSet n).card : ℝ) := by
    have h3 : ((A1 N (N / 2) ×ˢ A2 N (N / 2)).card : ℝ) =
        ((A1 N (N / 2)).card : ℝ) * ((A2 N (N / 2)).card : ℝ) := by
      rw [Finset.card_product]; push_cast; ring
    have h4' : ((((Finset.Icc N (2 * N)).filter Even).sigma (fun n => Aux.baseSet n)).card : ℝ) =
        ∑ n ∈ (Finset.Icc N (2 * N)).filter Even, ((Aux.baseSet n).card : ℝ) := by
      rw [Finset.card_sigma]; push_cast; rfl
    linarith
  have hlogX : 0 < Real.log ((N / 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N / 2))
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogle : Real.log ((N / 2 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : N / 2 ≤ N))
  have hXc : ((N / 2 : ℕ) : ℝ) = (N : ℝ) / 2 := by
    have h : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hN2
    linarith
  have hkey : (min κ₁ κ₂) ^ 2 * (Real.log ((N / 2 : ℕ) : ℝ)) ^ 2 ≤
      (Real.log (N : ℝ)) ^ 2 * (κ₁ * κ₂) := by
    have h1 : (min κ₁ κ₂) ^ 2 ≤ κ₁ * κ₂ := by
      have h1a : (min κ₁ κ₂) ^ 2 ≤ min κ₁ κ₂ * κ₂ := by
        have := min_le_right κ₁ κ₂
        have : 0 ≤ min κ₁ κ₂ := le_min hκ1.le hκ2.le
        nlinarith
      have h1b : min κ₁ κ₂ * κ₂ ≤ κ₁ * κ₂ :=
        mul_le_mul_of_nonneg_right (min_le_left κ₁ κ₂) hκ2.le
      linarith
    have h2 : (Real.log ((N / 2 : ℕ) : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    calc (min κ₁ κ₂) ^ 2 * (Real.log ((N / 2 : ℕ) : ℝ)) ^ 2
        = (Real.log ((N / 2 : ℕ) : ℝ)) ^ 2 * (min κ₁ κ₂) ^ 2 := by ring
      _ ≤ (Real.log (N : ℝ)) ^ 2 * (κ₁ * κ₂) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
  have hdiv : (min κ₁ κ₂) ^ 2 / (Real.log (N : ℝ)) ^ 2 ≤
      κ₁ * κ₂ / (Real.log ((N / 2 : ℕ) : ℝ)) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hlogN) (sq_pos_of_pos hlogX)]
    nlinarith
  have hcoef : 0 ≤ c / 2 * ((N / 2 : ℕ) : ℝ) / Real.log ((N / 2 : ℕ) : ℝ) :=
    div_nonneg (by positivity) hlogX.le
  have hprod : c / 2 * ((N / 2 : ℕ) : ℝ) / Real.log ((N / 2 : ℕ) : ℝ) * κ₁ *
      (c / 2 * ((N / 2 : ℕ) : ℝ) / Real.log ((N / 2 : ℕ) : ℝ) * κ₂) ≤
      ((A1 N (N / 2)).card : ℝ) * ((A2 N (N / 2)).card : ℝ) :=
    mul_le_mul hA1 hA2 (mul_nonneg hcoef hκ2.le) (Nat.cast_nonneg _)
  have hfin : c ^ 2 * (min κ₁ κ₂) ^ 2 / 16 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 ≤
      c / 2 * ((N / 2 : ℕ) : ℝ) / Real.log ((N / 2 : ℕ) : ℝ) * κ₁ *
      (c / 2 * ((N / 2 : ℕ) : ℝ) / Real.log ((N / 2 : ℕ) : ℝ) * κ₂) := by
    have hpos : 0 ≤ c ^ 2 * (N : ℝ) ^ 2 / 16 := by positivity
    calc c ^ 2 * (min κ₁ κ₂) ^ 2 / 16 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2
        = c ^ 2 * (N : ℝ) ^ 2 / 16 * ((min κ₁ κ₂) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ c ^ 2 * (N : ℝ) ^ 2 / 16 * (κ₁ * κ₂ / (Real.log ((N / 2 : ℕ) : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv hpos
      _ = c / 2 * ((N / 2 : ℕ) : ℝ) / Real.log ((N / 2 : ℕ) : ℝ) * κ₁ *
          (c / 2 * ((N / 2 : ℕ) : ℝ) / Real.log ((N / 2 : ℕ) : ℝ) * κ₂) := by
          rw [hXc]; ring
  linarith

end ModL


open Finset


namespace ModU

open Finset

def piF (m : ℕ) : ℕ := ((Finset.Icc 1 m).filter Nat.Prime).card

noncomputable def Sp (N : ℕ) : Finset ℕ :=
  (Finset.Icc (Aux.yroot N + 1) (Nat.sqrt (4 * N))).filter Nat.Prime

noncomputable def T (N : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Sp N).sigma (fun p => (Sp N).filter (fun q => q ≤ 2 * p ∧ p ≤ 2 * q))

noncomputable def S (N : ℕ) : Finset ℕ :=
  (Finset.Icc 0 (2 * N)).filter (fun a => a.primeFactorsList.length = 2 ∧ Aux.yroot N < a.minFac)

noncomputable def Mt (N : ℕ) : Finset (ℕ × ℕ) :=
  (S N ×ˢ S N).filter (fun ab => ab.1.minFac ≤ 2 * ab.2.minFac ∧ ab.2.minFac ≤ 2 * ab.1.minFac)

noncomputable def Q4 (N : ℕ) : Finset (Σ _ : (Σ _ : ℕ, ℕ), ℕ × ℕ) :=
  (T N).sigma (fun pr =>
    ((Finset.Icc 1 ((4 * N) / pr.1)).filter Nat.Prime) ×ˢ
    ((Finset.Icc 1 ((4 * N) / pr.2)).filter Nat.Prime))

lemma piF_mono : Monotone piF := by
  intro a b hab
  unfold piF
  refine Finset.card_le_card (fun x hx => ?_)
  rw [Finset.mem_filter, Finset.mem_Icc] at hx
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hx.1.1, le_trans hx.1.2 hab⟩, hx.2⟩

lemma yroot_mono : Monotone Aux.yroot := by
  intro a b hab
  unfold Aux.yroot
  apply Nat.floor_mono
  exact Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast hab) (by norm_num)

lemma yroot_add_one_gt (N : ℕ) : (N : ℝ) ^ (1 / 3 : ℝ) < (Aux.yroot N : ℝ) + 1 :=
  Nat.lt_floor_add_one _

lemma card_matchSet_le_Mt (N : ℕ) :
    (∑ n ∈ Finset.Icc N (2 * N), (Aux.matchSet n).card) ≤ (Mt N).card := by
  classical
  have hmem : ∀ n x, x ∈ Aux.matchSet n → (n + 2) / 3 ≤ x ∧ x ≤ 2 * n / 3 ∧
      x.primeFactorsList.length = 2 ∧ (n - x).primeFactorsList.length = 2 ∧
      Aux.yroot n < (x * (n - x)).minFac ∧
      x.minFac ≤ 2 * (n - x).minFac ∧ (n - x).minFac ≤ 2 * x.minFac := by
    intro n x hx
    simp only [Aux.matchSet, Finset.mem_filter, Finset.mem_Icc] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.1, hx.2.2.2.2.2.1, hx.2.2.2.2.2.2⟩
  let Sig : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc N (2 * N)).sigma (fun n => Aux.matchSet n)
  have hcard : (∑ n ∈ Finset.Icc N (2 * N), (Aux.matchSet n).card) = Sig.card :=
    (Finset.card_sigma _ _).symm
  rw [hcard]
  refine Finset.card_le_card_of_injOn (fun z : Σ _ : ℕ, ℕ => (z.2, z.1 - z.2)) ?_ ?_
  · intro z hz
    obtain ⟨n, x⟩ := z
    have hn : n ∈ Finset.Icc N (2 * N) := (Finset.mem_sigma.mp hz).1
    have hx : x ∈ Aux.matchSet n := (Finset.mem_sigma.mp hz).2
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    obtain ⟨hxlo, hxhi, hlenx, hlenb, hrough, hm1, hm2⟩ := hmem n x hx
    have hx1 : x ≠ 1 := by
      intro h; rw [h, Nat.primeFactorsList_one] at hlenx; simp at hlenx
    have hb1 : n - x ≠ 1 := by
      intro h; rw [h, Nat.primeFactorsList_one] at hlenb; simp at hlenb
    have hYmono : Aux.yroot N ≤ Aux.yroot n := yroot_mono hn1
    have hYa : Aux.yroot N < x.minFac := by
      have h2 : (x * (n - x)).minFac ≤ x.minFac :=
        Nat.minFac_le_of_dvd (Nat.Prime.two_le (Nat.minFac_prime hx1))
          (dvd_trans (Nat.minFac_dvd x) (dvd_mul_right x (n - x)))
      omega
    have hYb : Aux.yroot N < (n - x).minFac := by
      have h2 : (x * (n - x)).minFac ≤ (n - x).minFac :=
        Nat.minFac_le_of_dvd (Nat.Prime.two_le (Nat.minFac_prime hb1))
          (dvd_trans (Nat.minFac_dvd (n - x)) (dvd_mul_left (n - x) x))
      omega
    change (x, n - x) ∈ Mt N
    refine Finset.mem_filter.mpr ⟨?_, hm1, hm2⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · change x ∈ S N
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlenx, hYa⟩
    · change n - x ∈ S N
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlenb, hYb⟩
  · rintro ⟨n, x⟩ hz ⟨n', x'⟩ hz' h
    have hx : x ∈ Aux.matchSet n := (Finset.mem_sigma.mp hz).2
    have hx' : x' ∈ Aux.matchSet n' := (Finset.mem_sigma.mp hz').2
    obtain ⟨_, hxhi, _, _, _, _, _⟩ := hmem n x hx
    obtain ⟨_, hxhi', _, _, _, _, _⟩ := hmem n' x' hx'
    have h1 : x = x' := congrArg Prod.fst h
    have h2 : n - x = n' - x' := congrArg Prod.snd h
    have hn_eq : n = n' := by omega
    subst hn_eq
    have hx_eq : x = x' := h1
    subst hx_eq
    rfl

lemma Mt_card_le (N : ℕ) :
    (Mt N).card ≤ ∑ pr ∈ T N, piF ((4 * N) / pr.1) * piF ((4 * N) / pr.2) := by
  classical
  have hA : (Mt N).card ≤ (Q4 N).card := by
    refine Finset.card_le_card_of_injOn
      (fun ab : ℕ × ℕ =>
        (⟨⟨ab.1.minFac, ab.2.minFac⟩, (ab.1 / ab.1.minFac, ab.2 / ab.2.minFac)⟩ :
          Σ _ : (Σ _ : ℕ, ℕ), ℕ × ℕ)) ?_ ?_
    · rintro ⟨a, b⟩ hab
      have hab' : (a, b) ∈ Mt N := hab
      have hab'' : (a, b) ∈ S N ×ˢ S N := (Finset.mem_filter.mp hab').1
      have hm1 : a.minFac ≤ 2 * b.minFac := (Finset.mem_filter.mp hab').2.1
      have hm2 : b.minFac ≤ 2 * a.minFac := (Finset.mem_filter.mp hab').2.2
      have ha : a ∈ S N := (Finset.mem_product.mp hab'').1
      have hb : b ∈ S N := (Finset.mem_product.mp hab'').2
      obtain ⟨ha', hlen_a, hrough_a⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb', hlen_b, hrough_b⟩ := Finset.mem_filter.mp hb
      obtain ⟨_, haN⟩ := Finset.mem_Icc.mp ha'
      obtain ⟨_, hbN⟩ := Finset.mem_Icc.mp hb'
      have ha1 : a ≠ 1 := by
        intro h; rw [h, Nat.primeFactorsList_one] at hlen_a; simp at hlen_a
      have hb1 : b ≠ 1 := by
        intro h; rw [h, Nat.primeFactorsList_one] at hlen_b; simp at hlen_b
      obtain ⟨p₀, q₀, hp₀, hq₀, hpq₀, haeq⟩ := Aux.semiprime_decomp hlen_a
      obtain ⟨r₀, s₀, hr₀, hs₀, hrs₀, hbeq⟩ := Aux.semiprime_decomp hlen_b
      have hpa : a.minFac = p₀ := by rw [haeq]; exact Aux.minFac_mul_primes hp₀ hq₀ hpq₀
      have hpb : b.minFac = r₀ := by rw [hbeq]; exact Aux.minFac_mul_primes hr₀ hs₀ hrs₀
      have hqa : a / a.minFac = q₀ := by
        rw [hpa, haeq]
        exact Nat.eq_of_mul_eq_mul_left hp₀.pos (Nat.mul_div_cancel' (dvd_mul_right p₀ q₀))
      have hqb : b / b.minFac = s₀ := by
        rw [hpb, hbeq]
        exact Nat.eq_of_mul_eq_mul_left hr₀.pos (Nat.mul_div_cancel' (dvd_mul_right r₀ s₀))
      have hpa2 : a.minFac * a.minFac ≤ 4 * N := by
        rw [hpa]
        calc p₀ * p₀ ≤ p₀ * q₀ := Nat.mul_le_mul_left p₀ hpq₀
          _ = a := haeq.symm
          _ ≤ 4 * N := by omega
      have hpb2 : b.minFac * b.minFac ≤ 4 * N := by
        rw [hpb]
        calc r₀ * r₀ ≤ r₀ * s₀ := Nat.mul_le_mul_left r₀ hrs₀
          _ = b := hbeq.symm
          _ ≤ 4 * N := by omega
      have hSp_a : a.minFac ∈ Sp N := by
        refine Finset.mem_filter.mpr ⟨?_, Nat.minFac_prime ha1⟩
        exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_sqrt.mpr hpa2⟩
      have hSp_b : b.minFac ∈ Sp N := by
        refine Finset.mem_filter.mpr ⟨?_, Nat.minFac_prime hb1⟩
        exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_sqrt.mpr hpb2⟩
      have hqapos : Nat.Prime (a / a.minFac) := by rw [hqa]; exact hq₀
      have hqbpos : Nat.Prime (b / b.minFac) := by rw [hqb]; exact hs₀
      have hqabound : a / a.minFac ≤ (4 * N) / a.minFac := by
        refine (Nat.le_div_iff_mul_le (Nat.Prime.pos (Nat.minFac_prime ha1))).mpr ?_
        have h := Nat.div_mul_le_self a a.minFac
        omega
      have hqbbound : b / b.minFac ≤ (4 * N) / b.minFac := by
        refine (Nat.le_div_iff_mul_le (Nat.Prime.pos (Nat.minFac_prime hb1))).mpr ?_
        have h := Nat.div_mul_le_self b b.minFac
        omega
      have hTmem : (⟨a.minFac, b.minFac⟩ : Σ _ : ℕ, ℕ) ∈ T N := by
        refine Finset.mem_sigma.mpr ⟨hSp_a, ?_⟩
        exact Finset.mem_filter.mpr ⟨hSp_b, hm2, hm1⟩
      change (⟨⟨a.minFac, b.minFac⟩, (a / a.minFac, b / b.minFac)⟩ :
        Σ _ : (Σ _ : ℕ, ℕ), ℕ × ℕ) ∈ Q4 N
      refine Finset.mem_sigma.mpr ⟨hTmem, ?_⟩
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · change a / a.minFac ∈ (Finset.Icc 1 ((4 * N) / a.minFac)).filter Nat.Prime
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, hqabound⟩, hqapos⟩
      · change b / b.minFac ∈ (Finset.Icc 1 ((4 * N) / b.minFac)).filter Nat.Prime
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, hqbbound⟩, hqbpos⟩
    · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
      have h1 : a.minFac = a'.minFac := congrArg (fun t => t.1.1) h
      have h2 : b.minFac = b'.minFac := congrArg (fun t => t.1.2) h
      have h3 : a / a.minFac = a' / a'.minFac := congrArg (fun t => t.2.1) h
      have h4 : b / b.minFac = b' / b'.minFac := congrArg (fun t => t.2.2) h
      have haeq : a = a' := by
        calc a = a.minFac * (a / a.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd a)).symm
          _ = a.minFac * (a' / a'.minFac) := by rw [h3]
          _ = a'.minFac * (a' / a'.minFac) := by rw [h1]
          _ = a' := Nat.mul_div_cancel' (Nat.minFac_dvd a')
      have hbeq : b = b' := by
        calc b = b.minFac * (b / b.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd b)).symm
          _ = b.minFac * (b' / b'.minFac) := by rw [h4]
          _ = b'.minFac * (b' / b'.minFac) := by rw [h2]
          _ = b' := Nat.mul_div_cancel' (Nat.minFac_dvd b')
      subst haeq
      subst hbeq
      rfl
  have hB : (Q4 N).card = ∑ pr ∈ T N, piF ((4 * N) / pr.1) * piF ((4 * N) / pr.2) := by
    simp only [Q4, Finset.card_sigma, Finset.card_product, piF]
  exact le_trans hA (le_of_eq hB)

lemma Mt_card_le_sum (N : ℕ) :
    (Mt N).card ≤ ∑ p ∈ Sp N, piF ((4 * N) / p) * piF (2 * p) * piF ((8 * N) / p) := by
  classical
  calc (Mt N).card ≤ ∑ pr ∈ T N, piF ((4 * N) / pr.1) * piF ((4 * N) / pr.2) := Mt_card_le N
    _ ≤ ∑ pr ∈ T N, piF ((4 * N) / pr.1) * piF ((8 * N) / pr.1) := by
        refine Finset.sum_le_sum fun pr hpr => ?_
        rw [T, Finset.mem_sigma] at hpr
        have hp : 0 < pr.1 := Nat.Prime.pos ((Finset.mem_filter.mp hpr.1).2)
        have hq2 : pr.1 ≤ 2 * pr.2 := (Finset.mem_filter.mp hpr.2).2.2
        have hdiv : (4 * N) / pr.2 ≤ (8 * N) / pr.1 := by
          refine (Nat.le_div_iff_mul_le hp).mpr ?_
          calc (4 * N) / pr.2 * pr.1 ≤ (4 * N) / pr.2 * (2 * pr.2) := Nat.mul_le_mul_left _ hq2
            _ = 2 * ((4 * N) / pr.2 * pr.2) := by ring
            _ ≤ 2 * (4 * N) := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self (4 * N) pr.2)
            _ = 8 * N := by ring
        exact Nat.mul_le_mul_left _ (piF_mono hdiv)
    _ ≤ ∑ p ∈ Sp N, piF ((4 * N) / p) * piF (2 * p) * piF ((8 * N) / p) := by
        have hrew : (∑ pr ∈ T N, piF ((4 * N) / pr.1) * piF ((8 * N) / pr.1)) =
            ∑ p ∈ Sp N, ∑ q ∈ (Sp N).filter (fun q => q ≤ 2 * p ∧ p ≤ 2 * q),
              (piF ((4 * N) / p) * piF ((8 * N) / p)) := by
          rw [T, Finset.sum_sigma]
        rw [hrew]
        refine Finset.sum_le_sum fun p hp => ?_
        have hsub : (Sp N).filter (fun q => q ≤ 2 * p ∧ p ≤ 2 * q) ⊆
            (Finset.Icc 1 (2 * p)).filter Nat.Prime := by
          intro q hq
          rw [Finset.mem_filter] at hq
          rw [Sp, Finset.mem_filter, Finset.mem_Icc] at hq
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, hq.2.1⟩, hq.1.2⟩
        have hcard : ((Sp N).filter (fun q => q ≤ 2 * p ∧ p ≤ 2 * q)).card ≤ piF (2 * p) :=
          Finset.card_le_card hsub
        calc ∑ q ∈ (Sp N).filter (fun q => q ≤ 2 * p ∧ p ≤ 2 * q),
              (piF ((4 * N) / p) * piF ((8 * N) / p))
            = ((Sp N).filter (fun q => q ≤ 2 * p ∧ p ≤ 2 * q)).card *
                (piF ((4 * N) / p) * piF ((8 * N) / p)) := by
              simp [Finset.sum_const]
          _ ≤ piF (2 * p) * (piF ((4 * N) / p) * piF ((8 * N) / p)) :=
              Nat.mul_le_mul_right _ hcard
          _ = piF ((4 * N) / p) * piF (2 * p) * piF ((8 * N) / p) := by ring

theorem upper_bound
    (hC : ∃ C > 0, ∀ m : ℕ, 2 ≤ m →
      (((Finset.Icc 1 m).filter Nat.Prime).card : ℝ) ≤ C * (m : ℝ) / Real.log (m : ℝ))
    (hK : ∃ K > 0, ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      (∑ p ∈ (Finset.Icc (Aux.yroot N + 1) (Nat.sqrt (4 * N))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ K) :
    ∃ C' > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ n ∈ Finset.Icc N (2 * N), ((Aux.matchSet n).card : ℝ)) ≤
        C' * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3 := by
  obtain ⟨C, hC0, hCb⟩ := hC
  obtain ⟨K, hK0, N₁, hKb⟩ := hK
  refine ⟨1728 * C ^ 3 * K, by positivity, max N₁ 2, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left N₁ 2) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right N₁ 2) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hstep1 : (∑ n ∈ Finset.Icc N (2 * N), ((Aux.matchSet n).card : ℝ)) ≤ ((Mt N).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast card_matchSet_le_Mt N
  have hstep2 : ((Mt N).card : ℝ) ≤
      ∑ p ∈ Sp N, ((piF ((4 * N) / p) * piF (2 * p) * piF ((8 * N) / p) : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast Mt_card_le_sum N
  have hterm : ∀ p ∈ Sp N, ((piF ((4 * N) / p) * piF (2 * p) * piF ((8 * N) / p) : ℕ) : ℝ) ≤
      1728 * C ^ 3 * (N : ℝ) ^ 2 / ((p : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
    intro p hp
    rw [Sp, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨hpY, hpsqrt⟩, hpprime⟩ := hp
    have hppos : 0 < p := Nat.Prime.pos hpprime
    have hp2 : p * p ≤ 4 * N := Nat.le_sqrt.mp hpsqrt
    have hm1 : p ≤ (4 * N) / p := (Nat.le_div_iff_mul_le hppos).mpr hp2
    have hm3 : p ≤ (8 * N) / p :=
      le_trans hm1 (Nat.div_le_div_right (by omega : 4 * N ≤ 8 * N))
    have hm2 : p ≤ 2 * p := by omega
    have hY : (N : ℝ) ^ (1 / 3 : ℝ) < (Aux.yroot N : ℝ) + 1 := yroot_add_one_gt N
    have hlog_of : ∀ m : ℕ, p ≤ m → (1 / 3 : ℝ) * Real.log (N : ℝ) ≤ Real.log (m : ℝ) := by
      intro m hm
      have hpm : (Aux.yroot N : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast (by omega : Aux.yroot N + 1 ≤ m)
      have h1 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (m : ℝ) := by linarith
      have h2 : (0 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hNpos _
      calc (1 / 3 : ℝ) * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ (1 / 3 : ℝ)) :=
            (Real.log_rpow (x := (N : ℝ)) hNpos (1 / 3)).symm
        _ ≤ Real.log (m : ℝ) := Real.log_le_log h2 h1
    have hstep : ∀ m : ℕ, p ≤ m →
        (piF m : ℝ) ≤ (3 * C / Real.log (N : ℝ)) * (m : ℝ) := by
      intro m hm
      have hm2' : 2 ≤ m := le_trans (Nat.Prime.two_le hpprime) hm
      have h := hCb m hm2'
      have hlg := hlog_of m hm
      calc (piF m : ℝ) ≤ C * (m : ℝ) / Real.log (m : ℝ) := h
        _ ≤ C * (m : ℝ) / ((1 / 3 : ℝ) * Real.log (N : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlg
        _ = (3 * C / Real.log (N : ℝ)) * (m : ℝ) := by ring
    have hcast : ((piF ((4 * N) / p) * piF (2 * p) * piF ((8 * N) / p) : ℕ) : ℝ) =
        (piF ((4 * N) / p) : ℝ) * (piF (2 * p) : ℝ) * (piF ((8 * N) / p) : ℝ) := by
      push_cast; ring
    have hu1 : ((4 * N) / p : ℕ) ≤ (4 * (N : ℝ)) / (p : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (4 * N) p
    have hu3 : ((8 * N) / p : ℕ) ≤ (8 * (N : ℝ)) / (p : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (8 * N) p
    have hu2 : ((2 * p : ℕ) : ℝ) = 2 * (p : ℝ) := by push_cast; ring
    have hAA : 0 ≤ 3 * C / Real.log (N : ℝ) := by positivity
    calc ((piF ((4 * N) / p) * piF (2 * p) * piF ((8 * N) / p) : ℕ) : ℝ)
        = (piF ((4 * N) / p) : ℝ) * (piF (2 * p) : ℝ) * (piF ((8 * N) / p) : ℝ) := hcast
      _ ≤ (3 * C / Real.log (N : ℝ)) * ((4 * (N : ℝ)) / (p : ℝ)) *
          ((3 * C / Real.log (N : ℝ)) * (2 * (p : ℝ))) *
          ((3 * C / Real.log (N : ℝ)) * ((8 * (N : ℝ)) / (p : ℝ))) := by
          refine mul_le_mul (mul_le_mul ?_ ?_ (by positivity) (by positivity)) ?_ (by positivity)
            (by positivity)
          · exact le_trans (hstep _ hm1) (mul_le_mul_of_nonneg_left hu1 hAA)
          · exact le_trans (hstep _ hm2) (mul_le_mul_of_nonneg_left (le_of_eq hu2) hAA)
          · exact le_trans (hstep _ hm3) (mul_le_mul_of_nonneg_left hu3 hAA)
      _ = 1728 * C ^ 3 * (N : ℝ) ^ 2 / ((p : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
          have hp0 : (p : ℝ) ≠ 0 := by positivity
          have hL0 : Real.log (N : ℝ) ≠ 0 := hlogN.ne'
          field_simp; ring
  have hsum : (∑ p ∈ Sp N, ((piF ((4 * N) / p) * piF (2 * p) * piF ((8 * N) / p) : ℕ) : ℝ)) ≤
      ∑ p ∈ Sp N, 1728 * C ^ 3 * (N : ℝ) ^ 2 / ((p : ℝ) * (Real.log (N : ℝ)) ^ 3) :=
    Finset.sum_le_sum (fun p hp => hterm p hp)
  have hfac : (∑ p ∈ Sp N, 1728 * C ^ 3 * (N : ℝ) ^ 2 / ((p : ℝ) * (Real.log (N : ℝ)) ^ 3)) =
      (1728 * C ^ 3 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3) *
        ∑ p ∈ Sp N, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp0 : (p : ℝ) ≠ 0 := by
      have h : 0 < p := Nat.Prime.pos ((Finset.mem_filter.mp hp).2)
      positivity
    have hL0 : Real.log (N : ℝ) ≠ 0 := hlogN.ne'
    field_simp
  have hKb' : (∑ p ∈ Sp N, (1 : ℝ) / (p : ℝ)) ≤ K := hKb N hN1
  calc (∑ n ∈ Finset.Icc N (2 * N), ((Aux.matchSet n).card : ℝ))
      ≤ ((Mt N).card : ℝ) := hstep1
    _ ≤ ∑ p ∈ Sp N, ((piF ((4 * N) / p) * piF (2 * p) * piF ((8 * N) / p) : ℕ) : ℝ) := hstep2
    _ ≤ ∑ p ∈ Sp N, 1728 * C ^ 3 * (N : ℝ) ^ 2 / ((p : ℝ) * (Real.log (N : ℝ)) ^ 3) := hsum
    _ = (1728 * C ^ 3 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3) *
        ∑ p ∈ Sp N, (1 : ℝ) / (p : ℝ) := hfac
    _ ≤ (1728 * C ^ 3 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3) * K :=
        mul_le_mul_of_nonneg_left hKb' (by positivity)
    _ = 1728 * C ^ 3 * K * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3 := by ring

end ModU


open Finset


namespace Asm

theorem not_cut
    (lower : ∃ c' > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      c' * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 ≤
        ∑ n ∈ (Finset.Icc N (2 * N)).filter Even, ((Aux.baseSet n).card : ℝ))
    (upper : ∃ C' > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ n ∈ Finset.Icc N (2 * N), ((Aux.matchSet n).card : ℝ)) ≤
        C' * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3) :
    ¬ ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, Even x3 →
      (↑{x6 ∈ Finset.Icc ((x3 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x3 / (3 : ℕ)) |
        x6.Coprime x3 ∧ ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (x6 * (x3 - x6)).minFac ∧
        x6.primeFactorsList.length = (2 : ℕ) ∧ (x3 - x6).primeFactorsList.length = (2 : ℕ) ∧
        x6.minFac ≤ (2 : ℕ) * (x3 - x6).minFac ∧ (x3 - x6).minFac ≤ (2 : ℕ) * x6.minFac}.card : ℝ) ≥
        x1 * (↑{x6 ∈ Finset.Icc ((x3 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x3 / (3 : ℕ)) |
        x6.Coprime x3 ∧ ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (x6 * (x3 - x6)).minFac ∧
        x6.primeFactorsList.length = (2 : ℕ) ∧ (x3 - x6).primeFactorsList.length = (2 : ℕ)}.card : ℝ) := by
  rintro ⟨x1, hx1, x2, h⟩
  obtain ⟨c', hc', NL, hL⟩ := lower
  obtain ⟨C', hC', NU, hU⟩ := upper
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N0, hEv⟩ := Filter.eventually_atTop.mp
    (hlog.eventually_gt_atTop (C' / (c' * x1) + 1))
  set M := max (max x2 NL) (max NU N0) + 1 with hM
  set N := 2 * M with hN
  have hNeven : Even N := ⟨M, by omega⟩
  have hNx2 : x2 ≤ N := by
    have : x2 ≤ M := by omega
    omega
  have hNL : NL ≤ N := by
    have : NL ≤ M := by omega
    omega
  have hNU : NU ≤ N := by
    have : NU ≤ M := by omega
    omega
  have hN0le : N0 ≤ N := by
    have : N0 ≤ M := by omega
    omega
  have hlogN : C' / (c' * x1) < Real.log (N : ℝ) := by
    have := hEv N hN0le
    linarith
  have hN2 : (2 : ℕ) ≤ N := by omega
  have hlogpos : (0 : ℝ) < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set E := (Finset.Icc N (2 * N)).filter Even with hE
  have hstep1 : x1 * (∑ n ∈ E, ((Aux.baseSet n).card : ℝ)) ≤
      ∑ n ∈ E, ((Aux.matchSet n).card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun n hn => ?_)
    rw [hE, Finset.mem_filter, Finset.mem_Icc] at hn
    have hn' := h n (by omega) hn.2
    have hset : ({x6 ∈ Finset.Icc ((n + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * n / (3 : ℕ)) |
        x6.Coprime n ∧ ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (x6 * (n - x6)).minFac ∧
        x6.primeFactorsList.length = (2 : ℕ) ∧ (n - x6).primeFactorsList.length = (2 : ℕ) ∧
        x6.minFac ≤ (2 : ℕ) * (n - x6).minFac ∧ (n - x6).minFac ≤ (2 : ℕ) * x6.minFac} :
        Finset ℕ) = Aux.matchSet n := rfl
    have hset2 : ({x6 ∈ Finset.Icc ((n + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * n / (3 : ℕ)) |
        x6.Coprime n ∧ ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (x6 * (n - x6)).minFac ∧
        x6.primeFactorsList.length = (2 : ℕ) ∧ (n - x6).primeFactorsList.length = (2 : ℕ)} :
        Finset ℕ) = Aux.baseSet n := rfl
    rw [hset, hset2] at hn'
    exact hn'
  have hstep2 : (∑ n ∈ E, ((Aux.matchSet n).card : ℝ)) ≤
      ∑ n ∈ Finset.Icc N (2 * N), ((Aux.matchSet n).card : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => ?_)
    · rw [hE]; exact Finset.filter_subset _ _
    · exact Nat.cast_nonneg _
  have hstep3 : (∑ n ∈ Finset.Icc N (2 * N), ((Aux.matchSet n).card : ℝ)) ≤
      C' * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3 := hU N hNU
  have hstep4 : c' * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 ≤
      ∑ n ∈ E, ((Aux.baseSet n).card : ℝ) := hL N hNL hNeven
  have hmain : x1 * (c' * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) ≤
      C' * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3 := by
    have : x1 * (c' * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) ≤
        x1 * (∑ n ∈ E, ((Aux.baseSet n).card : ℝ)) := by
      refine mul_le_mul_of_nonneg_left hstep4 hx1.le
    linarith [hstep1, hstep2, hstep3]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h5 : C' < x1 * c' * Real.log (N : ℝ) := by
    have h4 : C' / (c' * x1) < Real.log (N : ℝ) := hlogN
    have hcx : c' * x1 ≠ 0 := by positivity
    have : (c' * x1) * (C' / (c' * x1)) < (c' * x1) * Real.log (N : ℝ) :=
      mul_lt_mul_of_pos_left h4 (by positivity)
    rw [mul_div_cancel₀ _ hcx] at this
    linarith [mul_comm x1 c']
  have hcontra : x1 * c' * Real.log (N : ℝ) ≤ C' := by
    have hpos : (0 : ℝ) < (Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hmain hpos.le
    have hL' : x1 * (c' * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) *
        ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ 2) = x1 * c' * Real.log (N : ℝ) := by
      field_simp [hlogpos.ne', hNpos.ne']
    have hR' : C' * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3 *
        ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ 2) = C' := by
      field_simp [hlogpos.ne', hNpos.ne']
    linarith [hmul, hL', hR']
  linarith [hcontra, h5]

end Asm

namespace Asm

theorem not_task :     ¬ ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, Even x3 →
      (↑{x6 ∈ Finset.Icc ((x3 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x3 / (3 : ℕ)) |
        x6.Coprime x3 ∧ ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (x6 * (x3 - x6)).minFac ∧
        x6.primeFactorsList.length = (2 : ℕ) ∧ (x3 - x6).primeFactorsList.length = (2 : ℕ) ∧
        x6.minFac ≤ (2 : ℕ) * (x3 - x6).minFac ∧ (x3 - x6).minFac ≤ (2 : ℕ) * x6.minFac}.card : ℝ) ≥
        x1 * (↑{x6 ∈ Finset.Icc ((x3 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x3 / (3 : ℕ)) |
        x6.Coprime x3 ∧ ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (x6 * (x3 - x6)).minFac ∧
        x6.primeFactorsList.length = (2 : ℕ) ∧ (x3 - x6).primeFactorsList.length = (2 : ℕ)}.card : ℝ) := by
  exact not_cut
    (ModL.lower_bound PrimeFacts.pi_dyadic_lower PrimeFacts.sum_recip_lower_small
      PrimeFacts.sum_recip_lower_large)
    (ModU.upper_bound PrimeFacts.pi_upper PrimeFacts.sum_recip_upper)

end Asm

open Aux PrimeFacts ModL ModU Asm in
theorem Conjectures.Cuts.Refutecceff92def86b472b30ac1ec : ¬ (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, Even x3 → (↑{x6 ∈ Finset.Icc ((x3 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x3 / (3 : ℕ)) | x6.Coprime x3 ∧ ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (x6 * (x3 - x6)).minFac ∧ x6.primeFactorsList.length = (2 : ℕ) ∧ (x3 - x6).primeFactorsList.length = (2 : ℕ) ∧ x6.minFac ≤ (2 : ℕ) * (x3 - x6).minFac ∧ (x3 - x6).minFac ≤ (2 : ℕ) * x6.minFac}.card : ℝ) ≥ x1 * (↑{x6 ∈ Finset.Icc ((x3 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x3 / (3 : ℕ)) | x6.Coprime x3 ∧ ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (x6 * (x3 - x6)).minFac ∧ x6.primeFactorsList.length = (2 : ℕ) ∧ (x3 - x6).primeFactorsList.length = (2 : ℕ)}.card : ℝ)) := by
  first
  | exact Asm.not_task
  | exact Asm.not_cut
  | exact ModU.upper_bound
  | exact ModU.Mt_card_le_sum
  | exact ModU.Mt_card_le
  | exact ModU.card_matchSet_le_Mt
  | exact ModU.yroot_add_one_gt
  | exact ModU.yroot_mono
  | exact ModU.piF_mono
  | exact ModL.lower_bound
  | exact ModL.mem_sigma_pair
  | exact ModL.card_A2_ge
