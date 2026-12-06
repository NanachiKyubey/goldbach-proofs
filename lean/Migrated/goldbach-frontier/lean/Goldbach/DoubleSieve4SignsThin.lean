import Goldbach.DoubleSieve4SignsR

/-! # Double sieve 4, module M2s: the minorant against the overshoot weight

Cells relative to `n` versus cells relative to `X` (thin bands) and the comparison
`W⁻(n) ≤ R(n)` on a squarefree product of five primes (Lemma P1) and of two primes
 (Lemma P1′). -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace Ds4Signs

open SieveRangeMean (phi_eq_one_iff)

lemma cell_le_641 {n p : ℕ} (hn : 1 < n) (hp : 0 < p) (hpn : p ≤ n) : ds4Cell n p ≤ 641 := by
  unfold ds4Cell
  apply Nat.floor_le_of_le
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hle : Real.log (p : ℝ) ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hpn)
  rw [div_le_iff₀ hlogn]
  push_cast
  nlinarith

lemma cellX_le_cell {X n p : ℕ} (hn : 1 < n) (hnx : (n : ℝ) ≤ x X) (hp : 0 < p) :
    ds4CellX X (p : ℝ) ≤ ds4Cell n p := by
  unfold ds4CellX ds4Cell
  apply Nat.floor_le_floor
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlognx : Real.log (n : ℝ) ≤ Real.log (x X) := Real.log_le_log (by linarith) hnx
  have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  exact div_le_div_of_nonneg_left (by positivity) hlogn hlognx

/-- A prime of `n ∈ (x/4, x]` whose cell relative to `x` differs from its cell relative to `n`
lies in a thin band. -/
lemma thin_of_ne {X n p : ℕ} (hn1 : 1 < n) (hnx : (n : ℝ) ≤ x X) (hn4 : x X / 4 < n)
    (hp : p.Prime) (hpn : p ≤ n) (hne : ds4CellX X (p : ℝ) ≠ ds4Cell n p) :
    ds4Thin X (p : ℝ) := by
  have hn1r : (1 : ℝ) < n := by exact_mod_cast hn1
  have hx1 : 1 < x X := hn1r.trans_le hnx
  have hx0 : 0 < x X := zero_lt_one.trans hx1
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1r
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  set c := ds4CellX X (p : ℝ) with hc
  have hlt : c < ds4Cell n p := lt_of_le_of_ne (cellX_le_cell hn1 hnx hp.pos) hne
  have hc336 : c + 1 ≤ 641 := (Nat.succ_le_of_lt hlt).trans (cell_le_641 hn1 hp.pos hpn)
  have hval : ((c : ℝ) + 1) ≤ 641 * Real.log p / Real.log n := by
    have h1 : c + 1 ≤ ds4Cell n p := hlt
    have h2 := (Nat.le_floor_iff (by positivity)).mp h1
    push_cast at h2
    exact h2
  have hlog : ((c : ℝ) + 1) * Real.log n ≤ 641 * Real.log p := by
    rw [le_div_iff₀ hlogn] at hval
    linarith
  have hq4 : Real.log (x X / 4) < Real.log (n : ℝ) :=
    Real.log_lt_log (by positivity) hn4
  rw [Real.log_div hx0.ne' (by norm_num)] at hq4
  have hlog4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hc1 : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  have hc336r : ((c : ℝ) + 1) ≤ 641 := by exact_mod_cast hc336
  unfold ds4Thin
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 _) (by positivity),
    Real.log_rpow hx0, Real.log_mul (by norm_num) hp0.ne']
  have h1 : ((c : ℝ) + 1) * (Real.log (x X) - Real.log 4) ≤ ((c : ℝ) + 1) * Real.log n :=
    mul_le_mul_of_nonneg_left hq4.le hc1.le
  have h2 : ((c : ℝ) + 1) * Real.log 4 ≤ 641 * Real.log 4 :=
    mul_le_mul_of_nonneg_right hc336r hlog4
  have h3 : ((c : ℝ) + 1) / 641 * Real.log (x X) ≤ Real.log p + Real.log 4 := by
    have : ((c : ℝ) + 1) * Real.log (x X) ≤ 641 * Real.log p + 641 * Real.log 4 := by
      nlinarith
    calc ((c : ℝ) + 1) / 641 * Real.log (x X) = (((c : ℝ) + 1) * Real.log (x X)) / 641 := by ring
      _ ≤ (641 * Real.log p + 641 * Real.log 4) / 641 := by
          apply div_le_div_of_nonneg_right this (by norm_num)
      _ = Real.log p + Real.log 4 := by ring
  linarith

/-! ### The cells of `n` as a list -/

lemma cellList_length (n : ℕ) : (cellList n).length = n.primeFactors.card := by
  simp [cellList, primeList_length]

lemma cellList_sorted {n : ℕ} (hn : 1 < n) : (cellList n).Pairwise (· ≤ ·) := by
  unfold cellList
  rw [List.pairwise_map]
  exact (primeList_pairwise n).imp_of_mem fun ha _ hab =>
    cell_mono n (Nat.prime_of_mem_primeFactors (mem_primeList.mp ha)).pos hab hn

lemma cellList_sum (n : ℕ) : (cellList n).sum = ∑ p ∈ n.primeFactors, ds4Cell n p := by
  unfold cellList
  exact sum_primeList n (ds4Cell n)

/-- On a squarefree product of `k ≥ 2` primes the overshoot numerator at the cells of `n` is the
positive part of `ds4Poly`. -/
lemma ds4RNum_cellList (τ : DSTable) {n k : ℕ} (hn : 1 < n) (hk2 : 2 ≤ k)
    (hk : n.primeFactors.card = k)
    (hsq : ∀ p ∈ n.primeFactors, n.factorization p = 1) :
    ds4RNum τ k (cellList n) = max (ds4Poly τ false (labels n)) 0 := by
  have hs := cell_sums hn (by omega)
  have hone : ∑ p ∈ n.primeFactors, ds4Cell n p * n.factorization p =
      ∑ p ∈ n.primeFactors, ds4Cell n p :=
    sum_congr rfl fun p hp => by rw [hsq p hp, mul_one]
  have hone' : ∑ p ∈ n.primeFactors, n.factorization p = k := by
    rw [sum_congr rfl hsq, sum_const, smul_eq_mul, hk, mul_one]
  rw [hone, hone'] at hs
  have hlab : (cellList n).map (fun c => (c, 1)) = labels n := by
    unfold cellList labels label
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    simp only [Function.comp_apply]
    rw [hsq p (mem_primeList.mp hp)]
  unfold ds4RNum
  dsimp only
  rw [(cellList_sorted hn).insertionSort_eq]
  rw [if_pos ⟨by rw [cellList_length, hk], by rw [cellList_sum]; exact hs.1,
    by rw [cellList_sum]; show 641 < _ + k; omega⟩, hlab]

lemma sublists_sum_le {τ : DSTable} (hτ : ds4TableOK τ) {n k : ℕ} (hk : n.primeFactors.card = k) :
    ((primeList n).sublists.map (elig τ n)).sum ≤ 500000000 * (2 ^ k - 1) := by
  have h := (abs_le.mp (elig_sum_abs_le hτ n)).2
  rw [primeList_length, hk] at h
  exact h

/-- The trapezoid is `1` on the minorant's support `(X/4, X/2]`. -/
lemma rw_eq_one_of_mem {X n : ℕ} (hX : 16 ≤ X) (hn : n ∈ dsIv false X) : dsRw X n = 1 := by
  have hnq := iv_gt hn
  have hn2 : (n : ℝ) ≤ x X / 2 := by
    have h := (mem_Ioc.mp hn).2
    simp only [dsHi, Bool.false_eq_true, if_false] at h
    have : n * 2 ≤ X := by omega
    have hr : (n : ℝ) * 2 ≤ X := by exact_mod_cast this
    unfold x
    linarith
  exact dsRw_eq_one (by omega) hnq.le hn2

lemma squarefree_of_fact_one {n : ℕ} (hn0 : n ≠ 0)
    (hsq : ∀ p ∈ n.primeFactors, n.factorization p = 1) : Squarefree n := by
  rw [Nat.squarefree_iff_factorization_le_one hn0]
  intro p
  by_cases hp : p ∈ n.primeFactors
  · rw [hsq p hp]
  · have : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    omega

lemma primeList_perm_of_sqfree {n : ℕ} (hn0 : n ≠ 0) (hsqf : Squarefree n) :
    (primeList n).Perm n.primeFactorsList := by
  have hnd : n.primeFactorsList.Nodup := (Nat.squarefree_iff_nodup_primeFactorsList hn0).mp hsqf
  refine (List.perm_of_nodup_nodup_toFinset_eq (primeList_nodup n) hnd ?_)
  rw [primeList_toFinset]
  rfl

lemma pfl_length_eq {n k : ℕ} (hn0 : n ≠ 0) (hsqf : Squarefree n) (hk : n.primeFactors.card = k) :
    n.primeFactorsList.length = k := by
  have hnd : n.primeFactorsList.Nodup := (Nat.squarefree_iff_nodup_primeFactorsList hn0).mp hsqf
  have := List.toFinset_card_of_nodup hnd
  rw [← hk]
  exact this.symm

/-- The core comparison on a squarefree product of `k` primes, `2 ≤ k ≤ 5`, of the minorant's
support: `A + 10⁸ ≤ 10⁸ ψ(p₁, …, p_k)`, where `A` is the eligible numerator sum of `n`. Off the thin
bands the cells relative to `X` and to `n` agree and `ψ` is the positive part of `ds4Poly`; a thin
prime has charge `256 ≥ 1 + 5·31`. -/
lemma over_core {τ : DSTable} (hτ : ds4TableOK τ) {X n k : ℕ} (hX : 16 ≤ X)
    (hn : n ∈ dsIv false X) (hk2 : 2 ≤ k) (hk5 : k ≤ 5) (hk : n.primeFactors.card = k)
    (hsq : ∀ p ∈ n.primeFactors, n.factorization p = 1) :
    ((((primeList n).sublists.map (elig τ n)).sum : ℤ) : ℝ) + 100000000 ≤
      100000000 * ds4Psi τ X k ((primeList n).map (Nat.cast : ℕ → ℝ)) := by
  have hn1 : 1 < n := iv_pos (by omega) hn
  have hnx := iv_le hn
  have hnq := iv_gt hn
  set ts₀ : List ℝ := (primeList n).map (Nat.cast : ℕ → ℝ) with hts₀
  set A : ℤ := ((primeList n).sublists.map (elig τ n)).sum with hAdef
  have hA : A ≤ 500000000 * (2 ^ k - 1) := sublists_sum_le hτ hk
  have hA' : (A : ℝ) ≤ 500000000 * (2 ^ k - 1) := by exact_mod_cast hA
  have h2k : (2 : ℝ) ^ k ≤ 32 := by
    calc (2 : ℝ) ^ k ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hk5
      _ = 32 := by norm_num
  by_cases hthin : ∃ p ∈ n.primeFactors, ds4Thin X (p : ℝ)
  · -- some prime is thin: the charge `256` per thin prime dominates
    obtain ⟨p, hp, hpt⟩ := hthin
    have hcnt : 1 ≤ ts₀.countP (fun t => decide (ds4Thin X t)) := by
      apply List.countP_pos_iff.mpr
      exact ⟨(p : ℝ), List.mem_map.mpr ⟨p, mem_primeList.mpr hp, rfl⟩, by simpa using hpt⟩
    have hcnt' : (1 : ℝ) ≤ (ts₀.countP (fun t => decide (ds4Thin X t)) : ℝ) := by
      exact_mod_cast hcnt
    have hnum : (0 : ℝ) ≤ (ds4RNum τ k (ts₀.map (ds4CellX X)) : ℝ) := by
      exact_mod_cast ds4RNum_nonneg τ k _
    unfold ds4Psi ds4RMax
    nlinarith
  · -- no prime is thin: the cells relative to `x` and to `n` agree
    push Not at hthin
    have hcells : ts₀.map (ds4CellX X) = cellList n := by
      rw [hts₀, List.map_map]
      unfold cellList
      refine List.map_congr_left fun p hp => ?_
      have hp' := mem_primeList.mp hp
      by_contra hne
      exact hthin p hp' (thin_of_ne hn1 hnx hnq (Nat.prime_of_mem_primeFactors hp')
        (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp')) hne)
    have hcnt : ts₀.countP (fun t => decide (ds4Thin X t)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro t ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      simpa using hthin p (mem_primeList.mp hp)
    have hpoly := poly_ge_minus τ hn1
    have hrn := ds4RNum_cellList τ hn1 hk2 hk hsq
    unfold ds4Psi
    rw [hcells, hcnt, hrn]
    have hmax : (ds4Poly τ false (labels n) : ℝ) ≤
        ((max (ds4Poly τ false (labels n)) 0 : ℤ) : ℝ) := by
      exact_mod_cast le_max_left _ _
    have hpoly' : (A : ℝ) + 100000000 ≤ (ds4Poly τ false (labels n) : ℝ) := by
      exact_mod_cast hpoly
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rw [mul_div_cancel₀ _ (by norm_num : (100000000 : ℝ) ≠ 0)]
    linarith

/-- On a squarefree product of five rough primes `ds4Ord5 = 120 ψ`. -/
lemma ds4Ord5_value {τ : DSTable} {X n : ℕ} (hn0 : n ≠ 0) (hrough : srPhi (sr2Z X ds4Theta) n = 1)
    (hsqf : Squarefree n) (h5 : n.primeFactors.card = 5) :
    ds4Ord5 τ X n = 120 * ds4Psi τ X 5 ((primeList n).map (Nat.cast : ℕ → ℝ)) := by
  have hpl := primeList_perm_of_sqfree hn0 hsqf
  rw [ds4Ord5_eq]
  have hterm : ∀ t ∈ tupleSet n,
      (if sr2Z X ds4Theta ≤ min t.1 (min t.2.1 (min t.2.2.1 (min t.2.2.2.1 t.2.2.2.2))) then
        ds4Psi τ X 5 [(t.1 : ℝ), (t.2.1 : ℝ), (t.2.2.1 : ℝ), (t.2.2.2.1 : ℝ), (t.2.2.2.2 : ℝ)]
       else 0) = ds4Psi τ X 5 ((primeList n).map (Nat.cast : ℕ → ℝ)) := by
    intro t ht
    obtain ⟨hmem, -⟩ := mem_tupleSet.mp ht
    have hz : sr2Z X ds4Theta ≤ min t.1 (min t.2.1 (min t.2.2.1 (min t.2.2.2.1 t.2.2.2.2))) := by
      simp only [le_min_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply rough_prime_ge hrough <;> apply hmem <;>
        simp [tupList]
    rw [if_pos hz]
    apply ds4Psi_perm
    have h1 : (tupList t).Perm (primeList n) := (tupList_perm ht).trans hpl.symm
    exact h1.map (Nat.cast : ℕ → ℝ)
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, card_tupleSet_eq hn0 hsqf h5]
  norm_num

/-- On a squarefree product of two rough primes `ds4Ord2 = 2 ψ`. -/
lemma ds4Ord2_value {τ : DSTable} {X n : ℕ} (hn0 : n ≠ 0) (hrough : srPhi (sr2Z X ds4Theta) n = 1)
    (hsqf : Squarefree n) (h2 : n.primeFactors.card = 2) :
    ds4Ord2 τ X n = 2 * ds4Psi τ X 2 ((primeList n).map (Nat.cast : ℕ → ℝ)) := by
  have hpl := primeList_perm_of_sqfree hn0 hsqf
  rw [ds4Ord2_eq]
  have hterm : ∀ t ∈ pairSet n,
      (if sr2Z X ds4Theta ≤ min t.1 t.2 then ds4Psi τ X 2 [(t.1 : ℝ), (t.2 : ℝ)] else 0) =
        ds4Psi τ X 2 ((primeList n).map (Nat.cast : ℕ → ℝ)) := by
    intro t ht
    obtain ⟨hmem, -⟩ := mem_pairSet.mp ht
    have hz : sr2Z X ds4Theta ≤ min t.1 t.2 := by
      simp only [le_min_iff]
      refine ⟨?_, ?_⟩ <;> apply rough_prime_ge hrough <;> apply hmem <;> simp [pairList]
    rw [if_pos hz]
    apply ds4Psi_perm
    have h1 : (pairList t).Perm (primeList n) := (pairList_perm ht).trans hpl.symm
    exact h1.map (Nat.cast : ℕ → ℝ)
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, card_pairSet_eq hn0 hsqf h2]
  norm_num

/-- `R = ℓ ψ` on a squarefree product of five rough primes of the minorant's support. -/
lemma ds4R_eq_five {τ : DSTable} {X n : ℕ} (hX : 16 ≤ X) (hn : n ∈ dsIv false X)
    (hrough : srPhi (sr2Z X ds4Theta) n = 1) (h5 : n.primeFactors.card = 5)
    (hsq : ∀ p ∈ n.primeFactors, n.factorization p = 1) :
    ds4R τ X n = Real.log (x X) * ds4Psi τ X 5 ((primeList n).map (Nat.cast : ℕ → ℝ)) := by
  have hn0 : n ≠ 0 := by have := iv_pos (by omega) hn; omega
  have hsqf := squarefree_of_fact_one hn0 hsq
  have hl5 := pfl_length_eq hn0 hsqf h5
  have h0 : ds4Ord2 τ X n = 0 := ds4Ord2_eq_zero X (by omega)
  unfold ds4R ds4R2 ds4R5
  rw [h0, rw_eq_one_of_mem hX hn, ds4Ord5_value hn0 hrough hsqf h5]
  ring

/-- `R = ℓ ψ` on a product of two distinct rough primes of the minorant's support (the two
orderings, each of weight `1/2`; `ds4Ord5 = 0`). -/
lemma ds4R_eq_two {τ : DSTable} {X n : ℕ} (hX : 16 ≤ X) (hn : n ∈ dsIv false X)
    (hrough : srPhi (sr2Z X ds4Theta) n = 1) (h2 : n.primeFactors.card = 2)
    (hsq : ∀ p ∈ n.primeFactors, n.factorization p = 1) :
    ds4R τ X n = Real.log (x X) * ds4Psi τ X 2 ((primeList n).map (Nat.cast : ℕ → ℝ)) := by
  have hn0 : n ≠ 0 := by have := iv_pos (by omega) hn; omega
  have hsqf := squarefree_of_fact_one hn0 hsq
  have hl2 := pfl_length_eq hn0 hsqf h2
  have h0 : ds4Ord5 τ X n = 0 := ds4Ord5_eq_zero X (by omega)
  unfold ds4R ds4R2 ds4R5
  rw [h0, rw_eq_one_of_mem hX hn, ds4Ord2_value hn0 hrough hsqf h2]
  ring

/-- The minorant against the overshoot weight on a squarefree product of five primes:
`ℓ (A + 10⁸) ≤ 10⁸ R(n)`, where `A` is the eligible numerator sum of `n` (Lemma P1). -/
lemma five_prime_le {τ : DSTable} (hτ : ds4TableOK τ) {X n : ℕ} (hX : 16 ≤ X)
    (hn : n ∈ dsIv false X) (hrough : srPhi (sr2Z X ds4Theta) n = 1)
    (h5 : n.primeFactors.card = 5) (hsq : ∀ p ∈ n.primeFactors, n.factorization p = 1) :
    ((((primeList n).sublists.map (elig τ n)).sum + 100000000 : ℤ) : ℝ) * Real.log (x X) ≤
      100000000 * ds4R τ X n := by
  have hcore := over_core hτ hX hn (by norm_num) (by norm_num) h5 hsq
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  rw [ds4R_eq_five hX hn hrough h5 hsq]
  simp only [Int.cast_add, Int.cast_ofNat]
  calc _ ≤ (100000000 * ds4Psi τ X 5 ((primeList n).map (Nat.cast : ℕ → ℝ))) * Real.log (x X) :=
        mul_le_mul_of_nonneg_right hcore hlog
    _ = _ := by ring

/-- Lemma P1′: the minorant against the overshoot weight on a product of two distinct
primes, `ℓ (A + 10⁸) ≤ 10⁸ R(n)`; here `R(n) = ℓ ψ(p, q)` (two orderings of weight `1/2`). -/
lemma two_prime_le {τ : DSTable} (hτ : ds4TableOK τ) {X n : ℕ} (hX : 16 ≤ X)
    (hn : n ∈ dsIv false X) (hrough : srPhi (sr2Z X ds4Theta) n = 1)
    (h2 : n.primeFactors.card = 2) (hsq : ∀ p ∈ n.primeFactors, n.factorization p = 1) :
    ((((primeList n).sublists.map (elig τ n)).sum + 100000000 : ℤ) : ℝ) * Real.log (x X) ≤
      100000000 * ds4R τ X n := by
  have hcore := over_core hτ hX hn (by norm_num) (by norm_num) h2 hsq
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  rw [ds4R_eq_two hX hn hrough h2 hsq]
  simp only [Int.cast_add, Int.cast_ofNat]
  calc _ ≤ (100000000 * ds4Psi τ X 2 ((primeList n).map (Nat.cast : ℕ → ℝ))) * Real.log (x X) :=
        mul_le_mul_of_nonneg_right hcore hlog
    _ = _ := by ring

end Ds4Signs

end
end Goldbach
