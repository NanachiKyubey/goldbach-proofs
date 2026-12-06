import Goldbach.DoubleSieve5MeanAuxTensor
import Goldbach.DoubleSieve5MeanAuxTupleScore
import Goldbach.DoubleSieve5PiecesSquareful

/-! The exact physical tuple weights and the error of squarefree deletion. -/

namespace Goldbach.DS5Mean

open Finset MeasureTheory DS5Plan DS5Pieces DS5Profile
open SieveRange2Mean (primeExponent primeExponent_lt_iff primeExponent_le_iff le_primeExponent_iff)
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical

noncomputable section

def undeletedDegree (g : Layout) (τ : Table) (cover : Bool) (X k n : ℕ) : ℝ :=
  Real.log (x X) * (∑ p ∈ orderedTuples (roughPrimes X (sr2Z (Y X) g.cutoff)) k n,
    markedScore g τ cover (fun i => Real.log ((p i).val : ℝ) / Real.log (n : ℝ))) / k.factorial

def compositeCore (g : Layout) (τ : Table) (cover : Bool) : DSWeight :=
  fun X n => if 1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ srPhi (sr2Z (Y X) g.cutoff) n = 1 then
    Real.log (x X) * markedScore g τ cover (relativePrimeVector n) else 0

private theorem roughPrimes_prime {X Z p : ℕ} (hp : p ∈ roughPrimes X Z) : p.Prime := (mem_filter.mp hp).2

private theorem roughPrimes_lower {X Z p : ℕ} (hp : p ∈ roughPrimes X Z) : Z ≤ p :=
  (mem_Icc.mp (mem_filter.mp hp).1).1

private theorem exp_rpow_nat {X n : ℕ} (hX : 1 < X) (hn : 0 < n) :
    x X ^ primeExponent X n = (n : ℝ) := by
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX
  rw [primeExponent, Real.rpow_def_of_pos (zero_lt_one.trans hx), mul_comm,
    div_mul_cancel₀ _ (Real.log_pos hx).ne', Real.exp_log (Nat.cast_pos.mpr hn)]

/-- The reciprocal factors cancel against the full product, so the atomic product
integral counts each tuple with the original `log X` multiplier. -/
theorem prime_window_atomic {g : Layout} (τ : Table) (cover : Bool) {X a b : ℕ} (hX : 3 ≤ X) (ha : 1 ≤ a)
    (hab : a ≤ b) (k : ℕ) :
    (∫ y, windowIntegrand (movingCutoff g X) (primeExponent X a) (primeExponent X b)
      (markedScore g τ cover) (fun s => Real.log (x X) * x X ^ s) y
      ∂Measure.pi (fun _ : Fin k => reciprocalPrimeMeasure X (sr2Z (Y X) g.cutoff))) / (k.factorial : ℝ) =
        ∑ n ∈ Ioc a b, undeletedDegree g τ cover X k n := by
  let Z := sr2Z (Y X) g.cutoff
  let P := roughPrimes X Z
  let ℓ := Real.log (x X)
  let pval (p : Fin k → P) (i : Fin k) : ℕ := (p i).val
  let prod (p : Fin k → P) := ∏ i, pval p i
  let f (p : Fin k → P) : ℝ :=
    ℓ * markedScore g τ cover (fun i => Real.log (pval p i : ℝ) / Real.log (prod p : ℝ))
  have hx : 1 < x X := Nat.one_lt_cast.mpr (by omega)
  have hℓ := Real.log_pos hx
  have hZ₀ : 0 < Z := by
    have h := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by unfold Y; omega : 0 < Y X)) g.cutoff).trans_le
      (Nat.le_ceil (x (Y X) ^ g.cutoff))
    exact Nat.cast_pos.mp h
  have hterm (p : Fin k → P) :
      (∏ i, ((pval p i : ℝ)⁻¹)) *
        windowIntegrand (movingCutoff g X) (primeExponent X a) (primeExponent X b) (markedScore g τ cover)
          (fun s => ℓ * x X ^ s) (fun i => primeExponent X (pval p i)) =
      if prod p ∈ Ioc a b then f p else 0 := by
    have hprime (i : Fin k) : (pval p i).Prime := roughPrimes_prime (p i).property
    have hprod : 0 < prod p := prod_pos fun i _ => (hprime i).pos
    have hCut (i : Fin k) : movingCutoff g X ≤ primeExponent X (pval p i) := by
      change primeExponent X Z ≤ primeExponent X (pval p i)
      exact (le_primeExponent_iff hx (hprime i).pos).mpr
        (by rw [exp_rpow_nat (by omega : 1 < X) hZ₀]; exact Nat.cast_le.mpr (roughPrimes_lower (p i).property))
    have hTot : (∑ i, primeExponent X (pval p i)) = primeExponent X (prod p) := by
      unfold primeExponent prod
      rw [Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (hprime i).ne_zero), sum_div]
    have ha₀ : 0 < a := by omega
    have hlow := primeExponent_lt_iff (v := primeExponent X a) hx hprod
    rw [exp_rpow_nat (by omega : 1 < X) ha₀, Nat.cast_lt] at hlow
    have hbds : (∑ i, primeExponent X (pval p i)) ∈ Set.Ioc (primeExponent X a) (primeExponent X b) ↔
        prod p ∈ Ioc a b := by
      rw [hTot, Set.mem_Ioc, mem_Ioc, hlow]
      have hhi := primeExponent_le_iff (v := primeExponent X b) hx hprod
      rw [exp_rpow_nat (by omega : 1 < X) (ha₀.trans_le hab), Nat.cast_le] at hhi
      rw [hhi]
    unfold windowIntegrand
    by_cases hn : prod p ∈ Ioc a b
    · rw [if_pos ⟨hCut, hbds.mpr hn⟩, if_pos hn]
      have hn₁ := lt_of_le_of_lt ha (mem_Ioc.mp hn).1
      have hln := Real.log_pos (show 1 < (prod p : ℝ) from Nat.one_lt_cast.mpr hn₁)
      change (∏ i, (pval p i : ℝ)⁻¹) * ((ℓ * x X ^ (∑ i, primeExponent X (pval p i))) *
        markedScore g τ cover (fun i => primeExponent X (pval p i) / ∑ j, primeExponent X (pval p j))) = f p
      have hrel : (fun i => primeExponent X (pval p i) / ∑ j, primeExponent X (pval p j)) =
          fun i => Real.log (pval p i : ℝ) / Real.log (prod p : ℝ) := by
        funext i
        rw [hTot]
        unfold primeExponent
        field_simp [hℓ.ne', hln.ne']
      rw [hrel, hTot, exp_rpow_nat (by omega : 1 < X) hprod, prod_inv_distrib]
      have hnm : (∏ i, (pval p i : ℝ)) = (prod p : ℝ) := by simp [prod]
      rw [hnm]
      dsimp only [f]
      field_simp [Nat.cast_ne_zero.mpr hprod.ne']
    · rw [if_neg (fun h => hn (hbds.mp h.2)), if_neg hn, mul_zero]
  rw [prime_product_integral]
  change (∑ p : Fin k → P, (∏ i, ((pval p i : ℝ)⁻¹)) *
    windowIntegrand (movingCutoff g X) (primeExponent X a) (primeExponent X b) (markedScore g τ cover)
      (fun s => ℓ * x X ^ s) (fun i => primeExponent X (pval p i))) / (k.factorial : ℝ) = _
  simp_rw [hterm]
  rw [← sum_filter, ← sum_fiberwise_eq_sum_filter (s := (univ : Finset (Fin k → P)))
    (t := Ioc a b) prod f, sum_div]
  refine sum_congr rfl fun n hn => ?_
  unfold undeletedDegree
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have h : prod p = n := (mem_filter.mp hp).2
  dsimp only [f]
  rw [h]

private theorem undeletedDegree_bound {g : Layout} {τ : Table} (hτ : TableOK τ) (cover : Bool)
    (X : ℕ) {k : ℕ} (hk : k ≤ 7) (n : ℕ) :
    |undeletedDegree g τ cover X k n| ≤ (129 * 10 ^ 5) * L X := by
  let P := roughPrimes X (sr2Z (Y X) g.cutoff)
  let S := orderedTuples P k n
  let f (p : Fin k → P) := markedScore g τ cover (fun i => Real.log ((p i).val : ℝ) / Real.log (n : ℝ))
  let B : ℝ := 129 * 10 ^ 5
  have hcount : (S.card : ℝ) ≤ k.factorial := by
    exact_mod_cast orderedTuples_card_le (fun _ hp => roughPrimes_prime hp) k n
  have hf : |∑ p ∈ S, f p| ≤ B * (k.factorial : ℝ) := by
    calc _ ≤ ∑ p ∈ S, |f p| := abs_sum_le_sum_abs _ _
         _ ≤ ∑ _p ∈ S, B := sum_le_sum fun p _ => markedScore_bound hk g hτ cover _
         _ = B * S.card := by simp [nsmul_eq_mul, mul_comm]
         _ ≤ _ := mul_le_mul_of_nonneg_left hcount (by positivity)
  have hℓ : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have hL : Real.log (x X) ≤ L X := by
    by_cases hX : 1 ≤ X
    · exact SieveRangeGap.log_X_le_L hX
    · have h0 : X = 0 := by omega
      subst X
      norm_num [L, x]
  unfold undeletedDegree
  rw [abs_div, abs_mul, abs_of_nonneg hℓ, abs_of_nonneg (by positivity : 0 ≤ (k.factorial : ℝ))]
  calc _ ≤ Real.log (x X) * (B * (k.factorial : ℝ)) / k.factorial :=
         div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf hℓ) (by positivity)
       _ = B * Real.log (x X) := by field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)

private theorem tuple_rough {g : Layout} {X k n : ℕ}
    {p : Fin k → roughPrimes X (sr2Z (Y X) g.cutoff)}
    (hp : p ∈ orderedTuples _ k n) (hn : 0 < n) :
    srPhi (sr2Z (Y X) g.cutoff) n = 1 := by
  have hperm := tuple_perm (fun _ hp => roughPrimes_prime hp) hp
  refine phi_eq_one_iff.mpr ⟨hn, fun q hq => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hperm.mem_iff.mpr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq))
  exact roughPrimes_lower (p i).property

/-- The squarefree ordered sums through degree seven recover the frozen
composite score on each output. -/
theorem compositeCore_eq_degrees {g : Layout} (ht : 1 / 8 < g.cutoff) (τ : Table) (cover : Bool)
    {X n : ℕ} (hX : 3 ≤ X) (hn : 1 < n) (hnY : n ≤ Y X) :
    compositeCore g τ cover X n =
      ∑ j ∈ Icc 1 6, if Squarefree n then undeletedDegree g τ cover X (j + 1) n else 0 := by
  let Z := sr2Z (Y X) g.cutoff
  let P := roughPrimes X Z
  let j₀ := n.primeFactorsList.length - 1
  have hvanish (k : ℕ) (hk : k ≠ n.primeFactorsList.length ∨ srPhi Z n ≠ 1) :
      undeletedDegree g τ cover X k n = 0 := by
    have hempty : orderedTuples P k n = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      intro h
      obtain ⟨p, hp⟩ := h
      have hlen := (tuple_perm (fun _ hp => roughPrimes_prime hp) hp).length_eq
      rw [List.length_ofFn] at hlen
      exact hk.elim (fun h => h hlen) (fun h => h (tuple_rough hp (by omega)))
    simp [undeletedDegree, P, Z] at hempty ⊢
    simp [hempty]
  by_cases hs : Squarefree n
  · simp only [if_pos hs]
    by_cases hp : n.Prime
    · have hlen : n.primeFactorsList.length = 1 := by simp [Nat.primeFactorsList_prime hp]
      rw [compositeCore, if_neg (fun h => h.2.1 hp)]
      exact Eq.symm (sum_eq_zero fun j hj => hvanish _ (.inl (by
        have := (mem_Icc.mp hj).1
        rw [hlen]
        omega)))
    · by_cases hr : srPhi Z n = 1
      · have hlo := primeFactorsList_length_ge_two_of_not_prime hn hp
        have hhi := rough_length_le_seven hX (by omega : 0 < n) hnY ht hr
        have hj₀ : j₀ ∈ Icc 1 6 := mem_Icc.mpr ⟨by dsimp [j₀]; omega, by dsimp [j₀]; omega⟩
        have hlen : n.primeFactorsList.length = j₀ + 1 := by dsimp [j₀]; omega
        rw [compositeCore, if_pos ⟨hn, hp, hs, hr⟩, sum_eq_single_of_mem j₀ hj₀]
        · have hc := orderedTuples_card_eq (k := j₀ + 1) (fun _ hq => roughPrimes_prime hq) hs hlen (P := P)
            (fun q hq => mem_filter.mpr ⟨mem_Icc.mpr ⟨
              (phi_eq_one_iff.mp hr).2 _ (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq),
              (Nat.le_of_mem_primeFactorsList hq).trans hnY⟩, Nat.prime_of_mem_primeFactorsList hq⟩)
          have hscore (p : Fin (j₀ + 1) → P) (h : p ∈ orderedTuples P (j₀ + 1) n) :=
            tuple_markedScore (fun _ hq => roughPrimes_prime hq) h hs g τ cover
          unfold undeletedDegree
          change Real.log (x X) * markedScore g τ cover (relativePrimeVector n) =
            Real.log (x X) * (∑ p ∈ orderedTuples P (j₀ + 1) n,
              markedScore g τ cover (fun i => Real.log ((p i).val : ℝ) / Real.log (n : ℝ))) / _
          rw [sum_congr rfl hscore, sum_const, nsmul_eq_mul, hc]
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne']
        · intro j _ hj
          exact hvanish _ (.inl (by omega))
      · rw [compositeCore, if_neg (fun h => hr h.2.2.2)]
        exact (sum_eq_zero fun j _ => hvanish _ (.inr hr)).symm
  · simp [compositeCore, hs]

/-- Removing repeated prime tuples costs the same squareful-set budget used in the variance. -/
theorem undeletedDegree_squarefree_error {g : Layout} (ht : 0 ≤ g.cutoff) {τ : Table} (hτ : TableOK τ)
    (cover : Bool) {X k a b : ℕ} (hX : 3 ≤ X) (hk : k ≤ 7) (hb : b ≤ Y X) :
    |(∑ n ∈ Ioc a b, undeletedDegree g τ cover X k n) -
      ∑ n ∈ Ioc a b, if Squarefree n then undeletedDegree g τ cover X k n else 0| ≤
      4 * (129 * 10 ^ 5) * L X * x X ^ (1 - g.cutoff) := by
  let Z := sr2Z (Y X) g.cutoff
  let S := (Icc 1 (Y X)).filter (squareful X g.cutoff)
  let T := (Ioc a b).filter fun n => ¬ Squarefree n ∧ undeletedDegree g τ cover X k n ≠ 0
  let B : ℝ := (129 * 10 ^ 5) * L X
  have hsub : T ⊆ S := by
    intro n hn
    obtain ⟨hnI, hns, hne⟩ := mem_filter.mp hn
    have hn₀ : 0 < n := by have := (mem_Ioc.mp hnI).1; omega
    have hTuples : (orderedTuples (roughPrimes X Z) k n).Nonempty := by
      by_contra h
      apply hne
      unfold undeletedDegree
      change Real.log (x X) * (∑ p ∈ orderedTuples (roughPrimes X Z) k n,
        markedScore g τ cover (fun i => Real.log ((p i).val : ℝ) / Real.log (n : ℝ))) / _ = 0
      simp [not_nonempty_iff_eq_empty.mp h]
    obtain ⟨p, hp⟩ := hTuples
    have hr := (phi_eq_one_iff.mp (tuple_rough hp hn₀)).2
    obtain ⟨q, hq, hqd⟩ : ∃ q : ℕ, q.Prime ∧ q * q ∣ n := by
      by_contra! h
      exact hns (Nat.squarefree_iff_prime_squarefree.mpr h)
    have hqn : q ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, dvd_trans (dvd_mul_right q q) hqd, hn₀.ne'⟩
    have hZ : x X ^ g.cutoff ≤ (q : ℝ) := by
      have hxY : x X ≤ x (Y X) := Nat.cast_le.mpr (by unfold Y; omega)
      exact (Real.rpow_le_rpow (Nat.cast_nonneg X) hxY ht).trans
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (hr q hqn)))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn₀, (mem_Ioc.mp hnI).2.trans hb⟩,
      q, hqn, hZ, by simpa [pow_two] using hqd⟩
  have hsum : (∑ n ∈ Ioc a b, undeletedDegree g τ cover X k n) -
      (∑ n ∈ Ioc a b, if Squarefree n then undeletedDegree g τ cover X k n else 0) =
      ∑ n ∈ T, undeletedDegree g τ cover X k n := by
    rw [← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hsf : Squarefree n <;> by_cases he : undeletedDegree g τ cover X k n = 0 <;> simp [hsf, he]
  rw [hsum]
  calc _ ≤ ∑ n ∈ T, |undeletedDegree g τ cover X k n| := abs_sum_le_sum_abs _ _
       _ ≤ ∑ _n ∈ T, B := sum_le_sum fun n _ => undeletedDegree_bound hτ cover X hk n
       _ = B * T.card := by simp [nsmul_eq_mul, mul_comm]
       _ ≤ B * S.card := mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hsub)
         (mul_nonneg (by norm_num) ((PowerSavingGap.one_le_L X).trans' zero_le_one))
       _ ≤ B * (4 * x X ^ (1 - g.cutoff)) := mul_le_mul_of_nonneg_left (squareful_card_le hX _)
         (mul_nonneg (by norm_num) ((PowerSavingGap.one_le_L X).trans' zero_le_one))
       _ = _ := by dsimp [B]; ring

end

end Goldbach.DS5Mean
