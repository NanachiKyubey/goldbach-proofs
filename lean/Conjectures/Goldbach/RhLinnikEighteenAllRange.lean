import Mathlib
import Conjectures.Goldbach.RhShortIntervalLarge
import Conjectures.Goldbach.BinaryShiftThirteen

/-!
# An explicit all-range Linnik–Goldbach theorem under the Riemann hypothesis

Let `B = 4·10^18` be the published endpoint of the computational verification of the
binary Goldbach conjecture, and assume that every even `n` with `4 ≤ n ≤ B` is a sum
of two primes.  Then

* every even `N` with `28 ≤ N ≤ (2^13 − 2)·2^61 + B` is a sum of two primes and
  exactly twelve positive powers of two (`linnik_twelve_bridge`);
* every even `N` with `40 ≤ N ≤ (2^19 − 2)·2^61 + B` is a sum of two primes and
  exactly eighteen positive powers of two (`linnik_eighteen_bridge`);
* assuming the Riemann hypothesis, every even `N` with `28 ≤ N ≤ ⌊exp 65⌋`
  (about `1.7·10^28`) is a sum of two primes and at most eighteen positive powers
  of two (`rh_linnik_eighteen`).

The first two statements are the binary bridge: the dyadic shift `M·2^61` is chosen
inside `[N − B, N − 4]`, its binary weight is at most `m − 1` when `M ≤ 2^m − 2`,
and `2^k = 2^(k−1) + 2^(k−1)` pads the weight up to exactly `m − 1`.  The third
statement combines the bridge with the verified short-interval theorem
`Conjectures.Goldbach.RhShortIntervalLarge`: under RH every interval
`(x, x + 123 (log x)^2]` contains a sum of two odd primes, so for `N` beyond the
bridge the difference `N − (p + q)` is even and below `2^19`, hence has binary
weight at most eighteen.
-/

open scoped BigOperators

namespace Conjectures.Goldbach
namespace RhLinnikAllRange

open Finset

/-! ### Binary expansions -/

lemma sum_range_pow_two (m : ℕ) : ∑ i ∈ Finset.range m, 2 ^ i = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

/-- Every natural number below `2^m` is a sum of distinct powers of two with
exponents below `m`. -/
lemma binary_finset (m : ℕ) : ∀ M : ℕ, M < 2 ^ m →
    ∃ S : Finset ℕ, (∀ i ∈ S, i < m) ∧ M = ∑ i ∈ S, 2 ^ i := by
  induction m with
  | zero =>
    intro M hM
    have hM0 : M = 0 := by
      have h1 : M < 1 := by simpa using hM
      omega
    exact ⟨∅, by simp, by simp [hM0]⟩
  | succ m ih =>
    intro M hM
    by_cases h : M < 2 ^ m
    · obtain ⟨S, hS, hsum⟩ := ih M h
      exact ⟨S, fun i hi => Nat.lt_succ_of_lt (hS i hi), hsum⟩
    · have hge : 2 ^ m ≤ M := by omega
      have hlt : M - 2 ^ m < 2 ^ m := by
        have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        omega
      obtain ⟨S, hS, hsum⟩ := ih (M - 2 ^ m) hlt
      have hnm : m ∉ S := fun hmem => Nat.lt_irrefl m (hS m hmem)
      refine ⟨insert m S, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with hEq | hiS
        · rw [hEq]; exact Nat.lt_succ_self m
        · exact Nat.lt_succ_of_lt (hS i hiS)
      · rw [Finset.sum_insert hnm, ← hsum]
        omega

/-- A finset sum reindexed along the canonical enumeration of the finset. -/
lemma finset_sum_eq_fin_sum (S : Finset ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ S, f i = ∑ j : Fin S.card, f ((S.equivFin.symm j : ↥S) : ℕ) := by
  rw [← Finset.sum_coe_sort S f]
  exact (Equiv.sum_comp S.equivFin.symm (fun i : ↥S => f (i : ℕ))).symm

/-! ### Padding a sum of powers of two -/

/-- Splitting the last term `2^k` with `k ≥ 2` into `2^(k−1) + 2^(k−1)` raises the
number of terms by one. -/
lemma pow_split_last {n : ℕ} (a : Fin (n + 1) → ℕ) (hpos : ∀ i, 1 ≤ a i)
    (h : 2 ≤ a (Fin.last n)) :
    ∃ b : Fin (n + 2) → ℕ, (∀ i, 1 ≤ b i) ∧ (∑ i, 2 ^ (b i) = ∑ i, 2 ^ (a i)) ∧
      b (Fin.last (n + 1)) = a (Fin.last n) - 1 := by
  let inner : Fin (n + 1) → ℕ := Fin.lastCases (a (Fin.last n) - 1) (fun i : Fin n => a i.castSucc)
  let b : Fin (n + 2) → ℕ := Fin.lastCases (a (Fin.last n) - 1) inner
  have hinner : ∀ j : Fin (n + 1), 1 ≤ inner j := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · dsimp [inner]; rw [Fin.lastCases_last]; omega
    · intro i; dsimp [inner]; rw [Fin.lastCases_castSucc]; exact hpos i.castSucc
  have hb : ∀ j : Fin (n + 2), 1 ≤ b j := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · dsimp [b]; rw [Fin.lastCases_last]; omega
    · intro i; dsimp [b]; rw [Fin.lastCases_castSucc]; exact hinner i
  refine ⟨b, hb, ?_, ?_⟩
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun i : Fin (n + 1) => 2 ^ (a i))]
    have h1 : ∑ i : Fin (n + 1), 2 ^ (b i.castSucc) = ∑ i : Fin (n + 1), 2 ^ (inner i) :=
      Finset.sum_congr rfl fun i _ => by dsimp [b]; rw [Fin.lastCases_castSucc]
    rw [h1]
    rw [Fin.sum_univ_castSucc (f := fun i : Fin (n + 1) => 2 ^ (inner i))]
    have h2 : ∑ i : Fin n, 2 ^ (inner i.castSucc) = ∑ i : Fin n, 2 ^ (a i.castSucc) :=
      Finset.sum_congr rfl fun i _ => by dsimp [inner]; rw [Fin.lastCases_castSucc]
    rw [h2]
    have h3 : 2 ^ (b (Fin.last (n + 1))) = 2 ^ (a (Fin.last n) - 1) := by
      dsimp [b]; rw [Fin.lastCases_last]
    have h4 : 2 ^ (inner (Fin.last n)) = 2 ^ (a (Fin.last n) - 1) := by
      dsimp [inner]; rw [Fin.lastCases_last]
    rw [h3, h4]
    have h5 : 2 ^ (a (Fin.last n)) = 2 ^ (a (Fin.last n) - 1) * 2 := by
      calc 2 ^ (a (Fin.last n)) = 2 ^ ((a (Fin.last n) - 1) + 1) := by
            congr 1; omega
        _ = 2 ^ (a (Fin.last n) - 1) * 2 := Nat.pow_succ _ _
    rw [h5]
    ring
  · dsimp [b]; rw [Fin.lastCases_last]

/-- If the last exponent is at least `t + 1`, the sum can be written with `t` more
terms, all exponents staying positive. -/
lemma pad_powers {D : ℕ} : ∀ (t n : ℕ) (a : Fin (n + 1) → ℕ), D = ∑ i, 2 ^ (a i) →
    (∀ i, 1 ≤ a i) → t + 1 ≤ a (Fin.last n) →
    ∃ b : Fin (n + 1 + t) → ℕ, D = ∑ i, 2 ^ (b i) ∧ ∀ i, 1 ≤ b i := by
  intro t
  induction t with
  | zero =>
    intro n a hD hpos _
    exact ⟨a, hD, hpos⟩
  | succ t ih =>
    intro n a hD hpos hlast
    have hk : 2 ≤ a (Fin.last n) := by omega
    obtain ⟨b₁, hb₁pos, hb₁sum, hb₁last⟩ := pow_split_last a hpos hk
    have hlast₁ : t + 1 ≤ b₁ (Fin.last (n + 1)) := by
      rw [hb₁last]; omega
    obtain ⟨b, hb, hbpos⟩ := ih (n + 1) b₁ (hD.trans hb₁sum.symm) hb₁pos hlast₁
    have hEq : n + 1 + (t + 1) = n + 1 + 1 + t := by omega
    rw [hEq]
    exact ⟨b, hb, hbpos⟩

/-! ### The binary bridge -/

/-- Binary bridge.  If every even number in `[4, B]` is a sum of two primes, then
every even `N` in `[2m + 2, (2^m − 2)·2^61 + B]` is a sum of two primes and exactly
`m − 1` positive powers of two. -/
theorem linnik_binary_bridge (B m : ℕ) (hB : 2 ^ 61 + 4 ≤ B) (hm : 2 ≤ m) (hm61 : m ≤ 61)
    (hG : ∀ n : ℕ, 4 ≤ n → n ≤ B → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q)
    (N : ℕ) (hNlo : 2 * m + 2 ≤ N) (hNeven : Even N)
    (hNhi : N ≤ (2 ^ m - 2) * 2 ^ 61 + B) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin (m - 1) → ℕ, N = p + q + ∑ i, 2 ^ (a i + 1) := by
  by_cases hN : N ≤ B
  · have hsub : N - 2 * (m - 1) = N - 2 * m + 2 := by omega
    have hEv : Even (N - 2 * (m - 1)) := by
      rw [Nat.even_iff]
      have hN2 : N % 2 = 0 := Nat.even_iff.mp hNeven
      omega
    obtain ⟨p, q, hp, hq, hpq⟩ := hG (N - 2 * (m - 1)) (by omega) (by omega) hEv
    refine ⟨p, q, hp, hq, fun _ => 0, ?_⟩
    have hsum : ∑ _i : Fin (m - 1), 2 ^ ((0 : ℕ) + 1) = 2 * (m - 1) := by
      simp
      omega
    rw [hsum]
    omega
  · set K := 2 ^ 61
    have h61 : 0 < K := by positivity
    have hK1 : 1 ≤ K := by omega
    have hB' : K + 4 ≤ B := hB
    have hK2 : 2 ∣ K := by
      dsimp [K]
      exact ⟨2 ^ 60, by rw [Nat.pow_succ]⟩
    set M := (N - B + K - 1) / K
    have hMge : N - B ≤ M * K := by
      have hdm := Nat.div_add_mod (N - B + K - 1) K
      have hmod := Nat.mod_lt (N - B + K - 1) h61
      omega
    have hMlt : M * K < N - B + K := by
      have hdm := Nat.div_mul_le_self (N - B + K - 1) K
      omega
    have hMle : M ≤ 2 ^ m - 2 := by
      have h1 : N - B + K - 1 < (2 ^ m - 1) * K := by
        have h2 : N - B ≤ (2 ^ m - 2) * K := by
          have h2' := Nat.sub_le_sub_right hNhi B
          rwa [Nat.add_sub_cancel_right] at h2'
        have h3 : (2 ^ m - 1) * K = (2 ^ m - 2) * K + K := by
          rw [show 2 ^ m - 1 = (2 ^ m - 2) + 1 by omega, Nat.add_mul, one_mul]
        omega
      have h4 : M < 2 ^ m - 1 := (Nat.div_lt_iff_lt_mul h61).mpr h1
      omega
    have hMpos : 1 ≤ M := by
      have h5 : 1 ≤ N - B := by omega
      have h6 : 1 ≤ M * K := by omega
      omega
    have hMleN : M * K ≤ N := by omega
    have hReven : Even (N - M * K) := by
      rw [Nat.even_iff]
      have hN2 : N % 2 = 0 := Nat.even_iff.mp hNeven
      have hM2 : (M * K) % 2 = 0 := Nat.mod_eq_zero_of_dvd (hK2.mul_left M)
      omega
    obtain ⟨p, q, hp, hq, hpq⟩ := hG (N - M * K) (by omega) (by omega) hReven
    have hMlt' : M < 2 ^ m := by omega
    obtain ⟨S, hS, hsumS⟩ := binary_finset m M hMlt'
    have hSne : S ≠ Finset.range m := by
      intro hEq
      have hM1 : M = 2 ^ m - 1 := by
        have h8 : M = ∑ i ∈ Finset.range m, 2 ^ i := by rw [← hEq]; exact hsumS
        rw [h8, sum_range_pow_two]
      omega
    have hScard : S.card ≤ m - 1 := by
      have hsub : S ⊆ Finset.range m := fun i hi => Finset.mem_range.mpr (hS i hi)
      have hss : S ⊂ Finset.range m := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hSne⟩
      have hlt := Finset.card_lt_card hss
      rw [Finset.card_range] at hlt
      omega
    have hSpos : 1 ≤ S.card := by
      rcases Finset.eq_empty_or_nonempty S with hE | hNe
      · have h9 : M = 0 := by rw [hsumS, hE]; simp
        omega
      · exact Finset.one_le_card.mpr hNe
    set n := S.card - 1
    have hcard : S.card = n + 1 := by omega
    set e : ↥S ≃ Fin (n + 1) := S.equivFin.trans (finCongr hcard)
    set a₀ : Fin (n + 1) → ℕ := fun j => ((e.symm j : ↥S) : ℕ) + 61
    have ha₀pos : ∀ j, 1 ≤ a₀ j := fun j => by dsimp [a₀]; omega
    have hD : M * K = ∑ j : Fin (n + 1), 2 ^ (a₀ j) := by
      have h1 : M * K = ∑ i ∈ S, 2 ^ (i + 61) := by
        rw [hsumS, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [K]
        exact (pow_add 2 i 61).symm
      rw [h1, ← Finset.sum_coe_sort S (fun i : ℕ => 2 ^ (i + 61))]
      have h2 := Equiv.sum_comp e.symm (fun i : ↥S => 2 ^ ((i : ℕ) + 61))
      rw [← h2]
    have hlast : (m - 1 - S.card) + 1 ≤ a₀ (Fin.last n) := by
      have h10 : 61 ≤ a₀ (Fin.last n) := by dsimp [a₀]; omega
      omega
    obtain ⟨b, hb, hbpos⟩ := pad_powers (m - 1 - S.card) n a₀ hD ha₀pos hlast
    have hEq : n + 1 + (m - 1 - S.card) = m - 1 := by omega
    have hb' : M * K = ∑ i : Fin (m - 1), 2 ^ (b (finCongr hEq.symm i)) := by
      rw [hb]
      exact (Equiv.sum_comp (finCongr hEq.symm)
        (fun j : Fin (n + 1 + (m - 1 - S.card)) => 2 ^ (b j))).symm
    refine ⟨p, q, hp, hq, fun i => b (finCongr hEq.symm i) - 1, ?_⟩
    have hbsum : ∑ i : Fin (m - 1), 2 ^ ((b (finCongr hEq.symm i) - 1) + 1)
        = ∑ i : Fin (m - 1), 2 ^ (b (finCongr hEq.symm i)) :=
      Finset.sum_congr rfl fun i _ => by rw [Nat.sub_add_cancel (hbpos _)]
    rw [hbsum, ← hb']
    omega

/-- The bridge as a family: for every `K` with `1 ≤ K ≤ 60`, every even `N` in
`[2K + 4, (2^(K+1) − 2)·2^61 + B]` is a sum of two primes and exactly `K` positive
powers of two. -/
theorem linnik_bridge_family (B : ℕ) (hB : 2 ^ 61 + 4 ≤ B)
    (hG : ∀ n : ℕ, 4 ≤ n → n ≤ B → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q)
    (K : ℕ) (hK1 : 1 ≤ K) (hK60 : K ≤ 60) :
    ∀ N : ℕ, 2 * K + 4 ≤ N → Even N → N ≤ (2 ^ (K + 1) - 2) * 2 ^ 61 + B →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin K → ℕ, N = p + q + ∑ i, 2 ^ (a i + 1) := by
  intro N hNlo hNeven hNhi
  have h := linnik_binary_bridge B (K + 1) hB (by omega) (by omega) hG N (by omega) hNeven
    (by simpa [Nat.add_sub_cancel] using hNhi)
  simpa [Nat.add_sub_cancel] using h

/-- Twelve powers of two suffice on `[28, (2^13 − 2)·2^61 + 4·10^18]`. -/
theorem linnik_twelve_bridge
    (hG : ∀ n : ℕ, 4 ≤ n → n ≤ 4000000000000000000 → Even n →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q)
    (N : ℕ) (hNlo : 28 ≤ N) (hNeven : Even N)
    (hNhi : N ≤ (2 ^ 13 - 2) * 2 ^ 61 + 4000000000000000000) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i, 2 ^ (a i + 1) := by
  have h := linnik_binary_bridge 4000000000000000000 13 (by norm_num) (by norm_num) (by norm_num)
    hG N (by omega) hNeven hNhi
  simpa using h

/-- Eighteen powers of two suffice on `[40, (2^19 − 2)·2^61 + 4·10^18]`. -/
theorem linnik_eighteen_bridge
    (hG : ∀ n : ℕ, 4 ≤ n → n ≤ 4000000000000000000 → Even n →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q)
    (N : ℕ) (hNlo : 40 ≤ N) (hNeven : Even N)
    (hNhi : N ≤ (2 ^ 19 - 2) * 2 ^ 61 + 4000000000000000000) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 18 → ℕ, N = p + q + ∑ i, 2 ^ (a i + 1) := by
  have h := linnik_binary_bridge 4000000000000000000 19 (by norm_num) (by norm_num) (by norm_num)
    hG N (by omega) hNeven hNhi
  simpa using h

/-! ### The all-range theorem under RH -/

/-- Under the Riemann hypothesis and the published verification up to `4·10^18`,
every even `N` with `28 ≤ N ≤ ⌊exp 65⌋` is a sum of two primes and at most eighteen
positive powers of two. -/
theorem rh_linnik_eighteen
    (hRH : RiemannHypothesis)
    (hG : ∀ n : ℕ, 4 ≤ n → n ≤ 4000000000000000000 → Even n →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q)
    (N : ℕ) (hNlo : 28 ≤ N) (hNeven : Even N) (hNhi : N ≤ ⌊Real.exp 65⌋₊) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      ∃ s : ℕ, s ≤ 18 ∧ ∃ a : Fin s → ℕ, (∀ i, 1 ≤ a i) ∧ N = p + q + ∑ i, 2 ^ (a i) := by
  by_cases hN : N ≤ (2 ^ 19 - 2) * 2 ^ 61 + 4000000000000000000
  · by_cases hN12 : N ≤ (2 ^ 13 - 2) * 2 ^ 61 + 4000000000000000000
    · obtain ⟨p, q, hp, hq, a, ha⟩ := linnik_twelve_bridge hG N hNlo hNeven hN12
      exact ⟨p, q, hp, hq, 12, by omega, fun i => a i + 1,
        fun _ => Nat.succ_le_succ (Nat.zero_le _), by rw [ha]⟩
    · have hN40 : 40 ≤ N :=
        (by norm_num : 40 ≤ (2 ^ 13 - 2) * 2 ^ 61 + 4000000000000000000).trans
          (Nat.lt_of_not_ge hN12).le
      obtain ⟨p, q, hp, hq, a, ha⟩ := linnik_eighteen_bridge hG N hN40 hNeven hN
      exact ⟨p, q, hp, hq, 18, by omega, fun i => a i + 1,
        fun _ => Nat.succ_le_succ (Nat.zero_le _), by rw [ha]⟩
  · have hNbig : (2 ^ 19 - 2) * 2 ^ 61 + 4000000000000000000 < N := Nat.lt_of_not_ge hN
    set x : ℝ := (N : ℝ) - 519675
    have hx : 1100000000000000000 ≤ x := by
      have h1 : (1100000000000000000 : ℝ) + 519675 ≤
          (((2 ^ 19 - 2) * 2 ^ 61 + 4000000000000000000 : ℕ) : ℝ) := by norm_num
      have h2 : ((2 ^ 19 - 2) * 2 ^ 61 + 4000000000000000000 : ℕ) < N := hNbig
      have h3 : (((2 ^ 19 - 2) * 2 ^ 61 + 4000000000000000000 : ℕ) : ℝ) < (N : ℝ) := by
        exact_mod_cast h2
      dsimp [x]; linarith
    obtain ⟨p, q, hp, hq, hop, hoq, hxl, hxu⟩ := RhShortIntervalLarge hRH x hx
    have hxpos : 0 < x := by linarith
    have hNreal : (N : ℝ) ≤ Real.exp 65 := by
      have h1 : (N : ℝ) ≤ (⌊Real.exp 65⌋₊ : ℝ) := by exact_mod_cast hNhi
      have h2 : (⌊Real.exp 65⌋₊ : ℝ) ≤ Real.exp 65 := Nat.floor_le (Real.exp_nonneg 65)
      linarith
    have hlogN : Real.log (N : ℝ) ≤ 65 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have h4 := Real.log_le_log hNpos hNreal
      rwa [Real.log_exp] at h4
    have hlogx : Real.log x ≤ 65 := by
      have h5 : Real.log x ≤ Real.log (N : ℝ) := Real.log_le_log hxpos (by dsimp [x]; linarith)
      linarith
    have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have h123 : 123 * (Real.log x) ^ 2 ≤ 519675 := by
      have hsq : (Real.log x) ^ 2 ≤ 65 ^ 2 := by
        have h6 := pow_le_pow_left₀ hlogx0 hlogx 2
        linarith [h6]
      linarith
    have hMle : p + q ≤ N := by
      have h7 : ((p + q : ℕ) : ℝ) ≤ x + 123 * (Real.log x) ^ 2 := hxu
      have h8 : ((p + q : ℕ) : ℝ) ≤ (N : ℝ) := by dsimp [x] at h7; linarith
      exact_mod_cast h8
    have hDlt : N - (p + q) < 2 ^ 19 := by
      have h9 : (N - (p + q) : ℕ) < 519675 := by
        have h10 : ((N - (p + q : ℕ) : ℕ) : ℝ) < 519675 := by
          have h11 : ((N - (p + q : ℕ) : ℕ) : ℝ) = (N : ℝ) - ((p + q : ℕ) : ℝ) := by
            rw [Nat.cast_sub hMle]
          linarith [hxl]
        exact_mod_cast h10
      omega
    have hDeven : Even (N - (p + q)) := by
      rw [Nat.even_iff]
      have hN2 : N % 2 = 0 := Nat.even_iff.mp hNeven
      have hM2 : (p + q) % 2 = 0 := by
        have h12 : p % 2 = 1 := Nat.odd_iff.mp hop
        have h13 : q % 2 = 1 := Nat.odd_iff.mp hoq
        omega
      omega
    obtain ⟨S, hS, hsumS⟩ := binary_finset 19 (N - (p + q)) hDlt
    have h0 : (0 : ℕ) ∉ S := by
      intro hmem
      have hsplit : N - (p + q) = 2 ^ 0 + ∑ i ∈ S.erase 0, 2 ^ i := by
        have hS' : S = insert 0 (S.erase 0) := (Finset.insert_erase hmem).symm
        have hsum' : ∑ i ∈ S, 2 ^ i = 2 ^ 0 + ∑ i ∈ S.erase 0, 2 ^ i := by
          conv_lhs => rw [hS']
          rw [Finset.sum_insert (Finset.notMem_erase 0 S)]
        exact hsumS.trans hsum'
      have heven : Even (∑ i ∈ S.erase 0, 2 ^ i) := by
        refine ⟨∑ i ∈ S.erase 0, 2 ^ (i - 1), ?_⟩
        rw [← two_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi1 : 1 ≤ i := by
          have hne : i ≠ 0 := Finset.ne_of_mem_erase hi
          omega
        have h15 : i = (i - 1) + 1 := by omega
        conv_lhs => rw [h15]
        rw [Nat.pow_succ, Nat.mul_comm]
      have hodd : Odd (N - (p + q)) := by
        rw [hsplit]
        rcases heven with ⟨k, hk⟩
        rw [hk]
        exact ⟨k, by omega⟩
      exact Nat.not_even_iff_odd.mpr hodd hDeven
    have hScard : S.card ≤ 18 := by
      have hsub : S ⊆ (Finset.range 19).erase 0 := by
        intro i hi
        have hi19 : i < 19 := hS i hi
        have hi0 : i ≠ 0 := by
          intro hEq
          apply h0
          rwa [hEq] at hi
        exact Finset.mem_erase.mpr ⟨hi0, Finset.mem_range.mpr hi19⟩
      have h16 := Finset.card_le_card hsub
      simpa using h16
    refine ⟨p, q, hp, hq, S.card, hScard, fun j => ((S.equivFin.symm j : ↥S) : ℕ), ?_, ?_⟩
    · intro j
      have hmem : ((S.equivFin.symm j : ↥S) : ℕ) ∈ S := (S.equivFin.symm j).prop
      have hne : ((S.equivFin.symm j : ↥S) : ℕ) ≠ 0 := by
        intro hEq
        apply h0
        rwa [hEq] at hmem
      exact Nat.one_le_iff_ne_zero.mpr hne
    · have hfin : N - (p + q) = ∑ j : Fin S.card, 2 ^ ((S.equivFin.symm j : ↥S) : ℕ) := by
        rw [hsumS, finset_sum_eq_fin_sum S (fun i => 2 ^ i)]
      have hgoal : N = p + q + ∑ j : Fin S.card, 2 ^ ((S.equivFin.symm j : ↥S) : ℕ) := by omega
      exact hgoal

/-- Under RH and the published verification up to `4·10^18`, every even `N ≥ 28`
outside a finite interval is a sum of two primes and at most eighteen positive
powers of two: the explicit range `[28, ⌊exp 65⌋]` is covered by
`rh_linnik_eighteen`, and from the threshold of the verified thirteen-power
theorem `Conjectures.Goldbach.BinaryShiftThirteen` on, the unconditional result
applies. -/
theorem rh_linnik_eighteen_eventually
    (hRH : RiemannHypothesis)
    (hG : ∀ n : ℕ, 4 ≤ n → n ≤ 4000000000000000000 → Even n →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) :
    ∃ N₁ : ℕ, ∀ N : ℕ, 28 ≤ N → Even N → (N ≤ ⌊Real.exp 65⌋₊ ∨ N₁ ≤ N) →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
        ∃ s : ℕ, s ≤ 18 ∧ ∃ a : Fin s → ℕ, (∀ i, 1 ≤ a i) ∧ N = p + q + ∑ i, 2 ^ (a i) := by
  obtain ⟨N₀, hB⟩ := BinaryShiftThirteen
  refine ⟨N₀, ?_⟩
  intro N hN heven hcases
  rcases hcases with hle | hge
  · exact rh_linnik_eighteen hRH hG N hN heven hle
  · obtain ⟨p, q, e, hp, hq, hsum⟩ := hB N hge heven
    refine ⟨p, q, hp, hq, 13, by norm_num, fun i => e i + 1,
      fun _ => Nat.succ_le_succ (Nat.zero_le _), ?_⟩
    rw [hsum]

end RhLinnikAllRange
end Conjectures.Goldbach
