import Goldbach.DoubleSieve6VarianceWhole
import Goldbach.DoubleSieve6GapGuard
import Goldbach.DoubleSieve6ProfilesLabels
import Goldbach.DoubleSieve5MeanAuxDiscrete
import Batteries.Tactic.OpenPrivate

/-! A finite whole factor from the prime atom and every labelled box.
On squarefree outputs the factorial cancels exactly. -/

namespace Goldbach.DS6

open Finset DS5Plan DS5Mean DS5Pieces DS5Profile
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical

noncomputable section

open private fineTuples fineTuples_perm from Goldbach.DoubleSieve6VarianceFine
open private roughPrimes_prime roughPrimes_lower from Goldbach.DoubleSieve5MeanAuxDiscrete

/-- The scores of a whole factor are the prime coefficient and the coefficients
of the sorted cells in each composite degree. -/
structure BoxLabels (J : ℕ) where
  prime : ℝ
  composite : ∀ k, FineCell J k → ℝ
  prime_nonneg : 0 ≤ prime
  composite_nonneg : ∀ k j, 0 ≤ composite k j

def BoxLabels.degreeCoeff {J : ℕ} (b : BoxLabels J) {k : ℕ} (j : FineCell J k) : ℝ :=
  b.composite k (sortedCell j) / (k.factorial : ℝ)

def BoxLabels.typeScore {J : ℕ} (b : BoxLabels J) : RoughType → ℝ
  | .prime => b.prime
  | .composite k u => b.composite k (fineCellOf J u)

def BoxLabels.arithmeticScore {J : ℕ} (b : BoxLabels J) (X n : ℕ) : ℝ :=
  if n.Prime then b.prime else b.composite _ (arithmeticCell J X n)

def BoxLabels.weight {J : ℕ} (b : BoxLabels J) (s : Slot) (t : ℝ) : DSWeight :=
  fun X n => roughRamp s t X n * b.arithmeticScore X n

def BoxLabels.boxed {J : ℕ} (g : Grid) (f : RoughType → ℝ) (hf : ∀ u, 0 ≤ f u) : BoxLabels J where
  prime := f .prime
  composite k := cellScore g f
  prime_nonneg := hf _
  composite_nonneg _ j := by
    rw [cellScore]
    split_ifs
    · exact hf _
    · rfl

def BoxLabels.boundary (J : ℕ) (g : Grid) : BoxLabels J where
  prime := 0
  composite k j := if cellMarked g j then 1 else 0
  prime_nonneg := le_rfl
  composite_nonneg _ _ := by split_ifs <;> norm_num

theorem BoxLabels.boxed_typeScore {J : ℕ} (g : Grid) (f : RoughType → ℝ) (hf : ∀ u, 0 ≤ f u) :
    (BoxLabels.boxed (J := J) g f hf).typeScore = boxedScore g J f := by
  funext u
  cases u <;> rfl

theorem BoxLabels.boundary_typeScore (J : ℕ) (g : Grid) :
    (BoxLabels.boundary J g).typeScore = boundaryScore g J := by
  funext u
  cases u <;> rfl

private theorem tuple_exponent_bounds {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {X k n : ℕ} (hX : 1 < X) (hn : n ≤ X) {p : Fin k → P}
    (hp : p ∈ orderedTuples P k n) (i : Fin k) :
    0 ≤ Real.log ((p i).val : ℝ) / Real.log (x X) ∧
      Real.log ((p i).val : ℝ) / Real.log (x X) ≤ 1 := by
  have hℓ := Real.log_pos (Nat.one_lt_cast.mpr hX : 1 < x X)
  have hPn : (p i).val ∈ n.primeFactorsList :=
    (tuple_perm hP hp).mem_iff.mp (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact ⟨div_nonneg (Real.log_natCast_nonneg _) hℓ.le, (div_le_one hℓ).mpr
    (Real.log_le_log (Nat.cast_pos.mpr (hP _ (p i).property).pos)
      (Nat.cast_le.mpr ((Nat.le_of_mem_primeFactorsList hPn).trans hn)))⟩

private theorem fineAtom_eq_filter {g : Layout} {J k X n : ℕ} (hJ : 0 < J) (hX : 1 < X) (hn : n ≤ X)
    (j : FineCell J k) :
    fineAtom g X n j =
      ((orderedTuples (roughPrimes X (sr2Z (Y X) g.cutoff)) k n).filter (fun p =>
        fineCellOf J (fun i => Real.log ((p i).val : ℝ) / Real.log (x X)) = j)).card := by
  let Z := sr2Z (Y X) g.cutoff
  let P := roughPrimes X Z
  let f (p : Fin k → P) := fineCellOf J (fun i => Real.log ((p i).val : ℝ) / Real.log (x X))
  let T := (orderedTuples P k n).filter (fun p => f p = j)
  change (fineTuples g X n j).card = T.card
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := roughPrimes_prime hp
  let F (p : Fin k → Fin (Y X + 1)) (hp : p ∈ fineTuples g X n j) (i : Fin k) : P :=
    ⟨(p i).val, mem_filter.mpr ⟨mem_Icc.mpr ⟨((mem_filter.mp hp).2.2 i).2.1, by have := (p i).isLt; omega⟩,
      ((mem_filter.mp hp).2.2 i).1⟩⟩
  apply card_bij F
  · intro p hp
    have hp' : F p hp ∈ orderedTuples P k n := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩
    refine mem_filter.mpr ⟨hp', fineCell_eq_of_mem hJ (tuple_exponent_bounds hP hX hn hp') ?_⟩
    exact fun i => ((mem_filter.mp hp).2.2 i).2.2
  · intro p _ q _ he
    exact funext fun i => Fin.ext (congrArg Subtype.val (congrFun he i))
  · intro q hq
    obtain ⟨hq, hf⟩ := mem_filter.mp hq
    let p (i : Fin k) : Fin (Y X + 1) :=
      ⟨(q i).val, ((mem_Icc.mp (mem_filter.mp (q i).property).1).2).trans_lt (Nat.lt_succ_self _)⟩
    refine ⟨p, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2, ?_⟩, rfl⟩
    intro i
    refine ⟨hP _ (q i).property, roughPrimes_lower (q i).property, ?_⟩
    obtain ⟨hl, hu⟩ := fineCellOf_bounds hJ (fun a => Real.log ((q a).val : ℝ) / Real.log (x X)) i
      (tuple_exponent_bounds hP hX hn hq i)
    change f q = j at hf
    change fineLo J (f q i) ≤ _ at hl
    change _ < fineHi J (f q i) at hu
    rw [hf] at hl hu
    exact ⟨hl, hu⟩

private theorem sorted_tuple_cell {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {J X n : ℕ} {p : Fin n.primeFactorsList.length → P}
    (hp : p ∈ orderedTuples P n.primeFactorsList.length n) :
    sortedCell (fineCellOf J (fun i => Real.log ((p i).val : ℝ) / Real.log (x X))) =
      arithmeticCell J X n := by
  let a (i : PrimeLabel n) := (p i).val
  let σ := Tuple.sort a
  have hsort : Monotone (a ∘ σ) := Tuple.monotone_sort a
  have hlist : List.ofFn (a ∘ σ) = n.primeFactorsList :=
    ((σ.ofFn_comp_perm a).trans (tuple_perm hP hp)).eq_of_sortedLE hsort.sortedLE_ofFn
      (Nat.primeFactorsList_sorted n)
  have he (i : PrimeLabel n) : (a ∘ σ) i = labelPrime n i := by
    have hcanon : List.ofFn n.primeFactorsList.get = n.primeFactorsList := by rw [List.ofFn_get]
    exact congrFun (List.ofFn_injective (hlist.trans hcanon.symm)) i
  let u (i : PrimeLabel n) := Real.log (a i : ℝ) / Real.log (x X)
  have hu : Monotone (u ∘ σ) := by
    intro i j hij
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr (hP _ (p (σ i)).property).pos)
        (Nat.cast_le.mpr (hsort hij))) (Real.log_natCast_nonneg X)
  have hEq : fineCellOf J (u ∘ σ) = arithmeticCell J X n := by
    congr 1
    funext i
    exact congrArg (fun q : ℕ => Real.log (q : ℝ) / Real.log (x X)) (he i)
  rw [show (fun i => _) = u from rfl, ← sortedCell_perm (fineCellOf J u) σ,
    ← fineCellOf_perm, sortedCell_eq_of_monotone (fineCellOf_mono hu), hEq]

private theorem degree_atoms {J : ℕ} (b : BoxLabels J) {g : Layout} {k X n : ℕ}
    (hJ : 0 < J) (hX : 1 < X) (hn₁ : 1 < n) (hn : n ≤ X) (hSF : Squarefree n) :
    (∑ j : FineCell J k, b.degreeCoeff j * (fineAtom g X n j : ℝ)) =
      if k = n.primeFactorsList.length ∧ srPhi (sr2Z (Y X) g.cutoff) n = 1 then
        b.composite _ (arithmeticCell J X n) else 0 := by
  let Z := sr2Z (Y X) g.cutoff
  let P := roughPrimes X Z
  let T := orderedTuples P k n
  let f (p : Fin k → P) := fineCellOf J (fun i => Real.log ((p i).val : ℝ) / Real.log (x X))
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := roughPrimes_prime hp
  have hF (j : FineCell J k) :
      b.degreeCoeff j * (fineAtom g X n j : ℝ) =
        ∑ p ∈ T, if f p = j then b.degreeCoeff j else 0 := by
    rw [fineAtom_eq_filter hJ hX hn, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [hF]
  rw [sum_comm]
  have hInner (p : Fin k → P) :
      (∑ j : FineCell J k, if f p = j then b.degreeCoeff j else 0) = b.degreeCoeff (f p) := by
    rw [sum_eq_single_of_mem (f p) (mem_univ _)]
    · rw [if_pos rfl]
    · intro j _ hj
      rw [if_neg hj.symm]
  rw [sum_congr rfl (fun p _ => hInner p)]
  by_cases ht : k = n.primeFactorsList.length ∧ srPhi Z n = 1
  · rw [if_pos ht]
    have hc := orderedTuples_card_eq hP hSF ht.1.symm (fun p hp => mem_filter.mpr
      ⟨mem_Icc.mpr ⟨(phi_eq_one_iff.mp ht.2).2 _ (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp),
        (Nat.le_of_mem_primeFactorsList hp).trans (hn.trans (by unfold Y; omega))⟩,
        Nat.prime_of_mem_primeFactorsList hp⟩)
    have he (p : Fin k → P) (hp : p ∈ T) :
        b.degreeCoeff (f p) = b.composite _ (arithmeticCell J X n) / (k.factorial : ℝ) := by
      dsimp [BoxLabels.degreeCoeff, T, f] at hp ⊢
      obtain ⟨hk, _⟩ := ht
      subst k
      rw [sorted_tuple_cell hP hp]
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul, hc]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne']
  · rw [if_neg ht]
    apply sum_eq_zero
    intro p hp
    have hperm := tuple_perm hP hp
    exfalso
    refine ht ⟨List.length_ofFn.symm.trans hperm.length_eq, phi_eq_one_iff.mpr ⟨by omega, ?_⟩⟩
    intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp
      (hperm.mem_iff.mpr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq))
    exact roughPrimes_lower (p i).property

/-- The exact atomic identity on both slots, with the DS5 squarefree deletion
and the half-open prime boxes. -/
theorem BoxLabels.weight_eq_sum {J : ℕ} (b : BoxLabels J) {g : Layout} (hJ : 0 < J)
    (ht : 1 / 8 < g.cutoff) (s : Slot) {X : ℕ} (hX : 16 ≤ X) (n : ℕ) :
    b.weight s g.cutoff X n = b.prime * primeWeight s g.cutoff X n +
      ∑ k ∈ Icc 1 6, ∑ j : FineCell J (k + 1), b.degreeCoeff j * fineWeight s g j X n := by
  by_cases hw : commonCutoff s X n = 0
  · simp [BoxLabels.weight, roughRamp, rampedWeight, primeWeight, fineWeight, fineRawWeight, hw]
  have hS := cutoff_support s (by omega) hw
  obtain ⟨hlo, hn⟩ := support_bounds s hS
  have hXr : (16 : ℝ) ≤ x X := Nat.cast_le.mpr hX
  have hn₁ : 1 < n := by exact_mod_cast (show (1 : ℝ) < n by linarith)
  by_cases hSF : Squarefree n
  · have he (k : ℕ) :
        (∑ j : FineCell J k, b.degreeCoeff j * fineWeight s g j X n) =
          (Real.log (x X) * commonCutoff s X n) *
            (if k = n.primeFactorsList.length ∧ srPhi (sr2Z (Y X) g.cutoff) n = 1 then
              b.composite _ (arithmeticCell J X n) else 0) := by
      rw [← degree_atoms b hJ (by omega) hn₁ hn hSF, mul_sum]
      exact sum_congr rfl fun j _ => by simp only [fineWeight, if_pos hSF, fineRawWeight]; ring
    simp_rw [he]
    rw [← mul_sum]
    have hpR (hp : n.Prime) : srPhi (sr2Z (Y X) g.cutoff) n = 1 ↔ sr2Z (Y X) g.cutoff ≤ n := by
      rw [phi_eq_one_iff]
      simp [Nat.Prime.primeFactors hp, hp.pos]
    by_cases hp : n.Prime
    · have hLen : n.primeFactorsList.length = 1 := by simp [Nat.primeFactorsList_prime hp]
      have hZero : (∑ k ∈ Icc (1 : ℕ) 6,
          if k + 1 = n.primeFactorsList.length ∧ srPhi (sr2Z (Y X) g.cutoff) n = 1 then
            b.composite _ (arithmeticCell J X n) else 0) = 0 := by
        apply sum_eq_zero
        intro k hk
        rw [if_neg (fun h => by have := h.1; have := (mem_Icc.mp hk).1; omega)]
      rw [hZero]
      by_cases hcut : sr2Z (Y X) g.cutoff ≤ n <;>
        simp [BoxLabels.weight, BoxLabels.arithmeticScore, roughRamp, rampedWeight, sharpScore,
          primeWeight, sharpPrime, hS, hn₁, hSF, hp, hpR hp, hcut] <;> ring
    · by_cases hr : srPhi (sr2Z (Y X) g.cutoff) n = 1
      · let k := n.primeFactorsList.length - 1
        have hlen := primeFactorsList_length_ge_two_of_not_prime hn₁ hp
        have htop := rough_length_le_seven (by omega : 3 ≤ X) (by omega : 0 < n)
          (hn.trans (by unfold Y; omega)) ht hr
        have hk : k ∈ Icc 1 6 := mem_Icc.mpr ⟨by dsimp [k]; omega, by dsimp [k]; omega⟩
        have hEq : k + 1 = n.primeFactorsList.length := by dsimp [k]; omega
        rw [sum_eq_single_of_mem k hk]
        · simp [BoxLabels.weight, BoxLabels.arithmeticScore, roughRamp, rampedWeight, sharpScore,
            primeWeight, sharpPrime, hS, hn₁, hSF, hp, hr, hEq]
        · intro i _ hi
          rw [if_neg (fun h => hi (by omega))]
      · simp [BoxLabels.weight, BoxLabels.arithmeticScore, roughRamp, rampedWeight, sharpScore,
          primeWeight, sharpPrime, hS, hn₁, hSF, hp, hr]
  · have hp : ¬ n.Prime := fun h => hSF h.squarefree
    simp [BoxLabels.weight, roughRamp, rampedWeight, sharpScore, primeWeight, sharpPrime, fineWeight, hp, hSF]

end

end Goldbach.DS6
