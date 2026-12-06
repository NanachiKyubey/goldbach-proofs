import Goldbach.DoubleSieveSignsR

/-! # Double sieve, module M1: the minorant against the overshoot weight

Cells relative to `n` versus cells relative to `X` (thin bands) and the comparison
`W⁻(n) ≤ R'(n)` on a squarefree product of five primes (PLAN Lemma P1). -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace DsM1

open SieveRangeMean (phi_eq_one_iff)

lemma cell_le_300 {n p : ℕ} (hn : 1 < n) (hp : 0 < p) (hpn : p ≤ n) : dsCell n p ≤ 300 := by
  unfold dsCell
  apply Nat.floor_le_of_le
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hle : Real.log (p : ℝ) ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hpn)
  rw [div_le_iff₀ hlogn]
  push_cast
  nlinarith

lemma cellX_le_cell {X n p : ℕ} (hn : 1 < n) (hnx : (n : ℝ) ≤ x X) (hp : 0 < p) :
    dsCellX X (p : ℝ) ≤ dsCell n p := by
  unfold dsCellX dsCell
  apply Nat.floor_le_floor
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlognx : Real.log (n : ℝ) ≤ Real.log (x X) := Real.log_le_log (by linarith) hnx
  have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  exact div_le_div_of_nonneg_left (by positivity) hlogn hlognx

/-- A prime of `n ∈ (x/4, x]` whose cell relative to `x` differs from its cell relative to `n`
lies in a thin band. -/
lemma thin_of_ne {X n p : ℕ} (hn1 : 1 < n) (hnx : (n : ℝ) ≤ x X) (hn4 : x X / 4 < n)
    (hp : p.Prime) (hpn : p ≤ n) (hne : dsCellX X (p : ℝ) ≠ dsCell n p) :
    dsThin X (p : ℝ) := by
  have hn1r : (1 : ℝ) < n := by exact_mod_cast hn1
  have hx1 : 1 < x X := hn1r.trans_le hnx
  have hx0 : 0 < x X := zero_lt_one.trans hx1
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1r
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  set c := dsCellX X (p : ℝ) with hc
  have hlt : c < dsCell n p := lt_of_le_of_ne (cellX_le_cell hn1 hnx hp.pos) hne
  have hc300 : c + 1 ≤ 300 := (Nat.succ_le_of_lt hlt).trans (cell_le_300 hn1 hp.pos hpn)
  have hval : ((c : ℝ) + 1) ≤ 300 * Real.log p / Real.log n := by
    have h1 : c + 1 ≤ dsCell n p := hlt
    have h2 := (Nat.le_floor_iff (by positivity)).mp h1
    push_cast at h2
    exact h2
  have hlog : ((c : ℝ) + 1) * Real.log n ≤ 300 * Real.log p := by
    rw [le_div_iff₀ hlogn] at hval
    linarith
  have hq4 : Real.log (x X / 4) < Real.log (n : ℝ) :=
    Real.log_lt_log (by positivity) hn4
  rw [Real.log_div hx0.ne' (by norm_num)] at hq4
  have hlog4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hc1 : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  have hc300r : ((c : ℝ) + 1) ≤ 300 := by exact_mod_cast hc300
  unfold dsThin
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 _) (by positivity),
    Real.log_rpow hx0, Real.log_mul (by norm_num) hp0.ne']
  have h1 : ((c : ℝ) + 1) * (Real.log (x X) - Real.log 4) ≤ ((c : ℝ) + 1) * Real.log n :=
    mul_le_mul_of_nonneg_left hq4.le hc1.le
  have h2 : ((c : ℝ) + 1) * Real.log 4 ≤ 300 * Real.log 4 :=
    mul_le_mul_of_nonneg_right hc300r hlog4
  have h3 : ((c : ℝ) + 1) / 300 * Real.log (x X) ≤ Real.log p + Real.log 4 := by
    have : ((c : ℝ) + 1) * Real.log (x X) ≤ 300 * Real.log p + 300 * Real.log 4 := by
      nlinarith
    calc ((c : ℝ) + 1) / 300 * Real.log (x X) = (((c : ℝ) + 1) * Real.log (x X)) / 300 := by ring
      _ ≤ (300 * Real.log p + 300 * Real.log 4) / 300 := by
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

lemma cellList_sum (n : ℕ) : (cellList n).sum = ∑ p ∈ n.primeFactors, dsCell n p := by
  unfold cellList
  exact sum_primeList n (dsCell n)

/-- On a squarefree product of five primes the overshoot numerator at the cells of `n` is the
positive part of `dsPoly`. -/
lemma dsRNum_cellList (τ : DSTable) {n : ℕ} (hn : 1 < n) (h5 : n.primeFactors.card = 5)
    (hsq : ∀ p ∈ n.primeFactors, n.factorization p = 1) :
    dsRNum τ (cellList n) = max (dsPoly τ false (labels n)) 0 := by
  have hs := cell_sums hn (by omega)
  have hone : ∑ p ∈ n.primeFactors, dsCell n p * n.factorization p =
      ∑ p ∈ n.primeFactors, dsCell n p :=
    sum_congr rfl fun p hp => by rw [hsq p hp, mul_one]
  have hone' : ∑ p ∈ n.primeFactors, n.factorization p = 5 := by
    rw [sum_congr rfl hsq, sum_const, smul_eq_mul, h5]
  rw [hone, hone'] at hs
  have hlab : (cellList n).map (fun c => (c, 1)) = labels n := by
    unfold cellList labels label
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    simp only [Function.comp_apply]
    rw [hsq p (mem_primeList.mp hp)]
  unfold dsRNum
  dsimp only
  rw [(cellList_sorted hn).insertionSort_eq]
  rw [if_pos ⟨by rw [cellList_length, h5], by rw [cellList_sum]; exact hs.1,
    by rw [cellList_sum]; show 300 < _ + 5; omega⟩, hlab]

lemma sublists_sum_le_five {τ : DSTable} (hτ : dsTableOK τ) {n : ℕ} (h5 : n.primeFactors.card = 5) :
    ((primeList n).sublists.map (elig τ n)).sum ≤ 40000 * 31 := by
  have h := (abs_le.mp (elig_sum_abs_le hτ n)).2
  rw [primeList_length, h5] at h
  norm_num at h
  linarith

/-- The minorant against the overshoot weight on a squarefree product of five primes:
`ℓ (A + 10⁴) ≤ 10⁴ R'(n)`, where `A` is the eligible numerator sum of `n`. -/
lemma five_prime_le {τ : DSTable} (hτ : dsTableOK τ) {X n : ℕ} (hX : 16 ≤ X)
    (hn : n ∈ dsIv false X) (hrough : srPhi (sr2Z X dsTheta) n = 1)
    (h5 : n.primeFactors.card = 5) (hsq : ∀ p ∈ n.primeFactors, n.factorization p = 1) :
    ((((primeList n).sublists.map (elig τ n)).sum + 10000 : ℤ) : ℝ) * Real.log (x X) ≤
      10000 * dsR τ X n := by
  have hn1 : 1 < n := iv_pos (by omega) hn
  have hn0 : n ≠ 0 := by omega
  have hnx := iv_le hn
  have hnq := iv_gt hn
  have hn2 : (n : ℝ) ≤ x X / 2 := by
    have h := (mem_Ioc.mp hn).2
    simp only [dsHi, Bool.false_eq_true, if_false] at h
    have : n * 2 ≤ X := by omega
    have hr : (n : ℝ) * 2 ≤ X := by exact_mod_cast this
    unfold x
    linarith
  have hw : dsRw X n = 1 := dsRw_eq_one (by omega) hnq.le hn2
  have hsqf : Squarefree n := by
    rw [Nat.squarefree_iff_factorization_le_one hn0]
    intro p
    by_cases hp : p ∈ n.primeFactors
    · rw [hsq p hp]
    · have : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      omega
  have hnd : n.primeFactorsList.Nodup := (Nat.squarefree_iff_nodup_primeFactorsList hn0).mp hsqf
  have hpl : (primeList n).Perm n.primeFactorsList := by
    refine (List.perm_of_nodup_nodup_toFinset_eq (primeList_nodup n) hnd ?_)
    rw [primeList_toFinset]
    rfl
  -- the value of `dsOrd`
  set ts₀ : List ℝ := (primeList n).map (Nat.cast : ℕ → ℝ) with hts₀
  have hord : dsOrd τ X n = 120 * dsPsi τ X ts₀ := by
    rw [dsOrd_eq]
    have hterm : ∀ t ∈ tupleSet n,
        (if sr2Z X dsTheta ≤ min t.1 (min t.2.1 (min t.2.2.1 (min t.2.2.2.1 t.2.2.2.2))) then
          dsPsi τ X [(t.1 : ℝ), (t.2.1 : ℝ), (t.2.2.1 : ℝ), (t.2.2.2.1 : ℝ), (t.2.2.2.2 : ℝ)]
         else 0) = dsPsi τ X ts₀ := by
      intro t ht
      obtain ⟨hmem, -⟩ := mem_tupleSet.mp ht
      have hz : sr2Z X dsTheta ≤ min t.1 (min t.2.1 (min t.2.2.1 (min t.2.2.2.1 t.2.2.2.2))) := by
        simp only [le_min_iff]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply rough_prime_ge hrough <;> apply hmem <;>
          simp [tupList]
      rw [if_pos hz]
      apply dsPsi_perm
      have h1 : (tupList t).Perm (primeList n) := (tupList_perm ht).trans hpl.symm
      exact h1.map (Nat.cast : ℕ → ℝ)
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, card_tupleSet_eq hn0 hsqf h5]
    norm_num
  have hR : dsR τ X n = Real.log (x X) * dsPsi τ X ts₀ := by
    unfold dsR
    rw [hw, hord]
    ring
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  rw [hR]
  set A : ℤ := ((primeList n).sublists.map (elig τ n)).sum with hAdef
  suffices hmain : (A : ℝ) + 10000 ≤ 10000 * dsPsi τ X ts₀ by
    push_cast
    nlinarith
  have hA : A ≤ 40000 * 31 := sublists_sum_le_five hτ h5
  have hA' : (A : ℝ) ≤ 40000 * 31 := by exact_mod_cast hA
  by_cases hthin : ∃ p ∈ n.primeFactors, dsThin X (p : ℝ)
  · -- some prime is thin: the charge `128` per thin prime dominates
    obtain ⟨p, hp, hpt⟩ := hthin
    have hcnt : 1 ≤ ts₀.countP (fun t => decide (dsThin X t)) := by
      apply List.countP_pos_iff.mpr
      exact ⟨(p : ℝ), List.mem_map.mpr ⟨p, mem_primeList.mpr hp, rfl⟩, by simpa using hpt⟩
    have hcnt' : (1 : ℝ) ≤ (ts₀.countP (fun t => decide (dsThin X t)) : ℝ) := by
      exact_mod_cast hcnt
    have hnum : (0 : ℝ) ≤ (dsRNum τ (ts₀.map (dsCellX X)) : ℝ) := by
      exact_mod_cast dsRNum_nonneg τ _
    unfold dsPsi dsRMax
    nlinarith
  · -- no prime is thin: the cells relative to `x` and to `n` agree
    push Not at hthin
    have hcells : ts₀.map (dsCellX X) = cellList n := by
      rw [hts₀, List.map_map]
      unfold cellList
      refine List.map_congr_left fun p hp => ?_
      have hp' := mem_primeList.mp hp
      by_contra hne
      exact hthin p hp' (thin_of_ne hn1 hnx hnq (Nat.prime_of_mem_primeFactors hp')
        (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp')) hne)
    have hcnt : ts₀.countP (fun t => decide (dsThin X t)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro t ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      simpa using hthin p (mem_primeList.mp hp)
    have hpoly := poly_ge_minus τ hn1
    have hrn := dsRNum_cellList τ hn1 h5 hsq
    unfold dsPsi
    rw [hcells, hcnt, hrn]
    have hmax : (dsPoly τ false (labels n) : ℝ) ≤ ((max (dsPoly τ false (labels n)) 0 : ℤ) : ℝ) := by
      exact_mod_cast le_max_left _ _
    have hpoly' : (A : ℝ) + 10000 ≤ (dsPoly τ false (labels n) : ℝ) := by exact_mod_cast hpoly
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rw [mul_div_cancel₀ _ (by norm_num : (10000 : ℝ) ≠ 0)]
    linarith

end DsM1

end
end Goldbach
