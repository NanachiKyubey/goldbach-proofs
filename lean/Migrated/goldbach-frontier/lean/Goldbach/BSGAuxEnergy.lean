import Goldbach.Defs4

/-! # Difference fibers and popular differences -/

namespace Goldbach.BSG

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Ordered pairs in `S` with difference `d`. -/
def differenceFiber (S : Finset G) (d : G) : Finset (G × G) :=
  (S ×ˢ S).filter (fun p => p.1 - p.2 = d)

private theorem sum_differenceFiber_card (S D : Finset G) :
    (∑ d ∈ D, ((differenceFiber S d).card : ℝ)) =
      (((S ×ˢ S).filter (fun p => p.1 - p.2 ∈ D)).card : ℝ) := by
  unfold differenceFiber
  exact_mod_cast sum_card_fiberwise_eq_card_filter (S ×ˢ S) D (fun p => p.1 - p.2)

/-- A lower bound for each of the fibers over `D` bounds the size of `D`. -/
theorem card_mul_le_of_differenceFiber (S D : Finset G) {m q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ d ∈ D, m ≤ q * ((differenceFiber S d).card : ℝ)) :
    m * (D.card : ℝ) ≤ q * (S.card : ℝ) ^ 2 := by
  have hsum : (∑ d ∈ D, ((differenceFiber S d).card : ℝ)) ≤ (S.card : ℝ) ^ 2 := by
    rw [sum_differenceFiber_card, pow_two]
    exact_mod_cast (card_filter_le (S ×ˢ S) (fun p => p.1 - p.2 ∈ D)).trans_eq (card_product _ _)
  calc
    _ = ∑ _ ∈ D, m := by simp [nsmul_eq_mul, mul_comm]
    _ ≤ ∑ d ∈ D, q * ((differenceFiber S d).card : ℝ) := sum_le_sum hf
    _ = q * (∑ d ∈ D, ((differenceFiber S d).card : ℝ)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hq

/-- Translating both endpoints by a vertex gives one ordered pair in a difference fiber. -/
theorem card_le_differenceFiber (U S : Finset G) (x y : G)
    (hU : ∀ z ∈ U, x - z ∈ S ∧ y - z ∈ S) : U.card ≤ (differenceFiber S (x - y)).card := by
  refine card_le_card_of_injOn (fun z => (x - z, y - z)) ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨mem_product.mpr (hU z hz), sub_sub_sub_cancel_right x y z⟩
  · intro z _ z' _ h
    exact sub_right_inj.mp (congrArg Prod.fst h)

private theorem differenceFiber_card_le (A : Finset G) (d : G) :
    (differenceFiber A d).card ≤ A.card := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · intro p hp q hq hpq
    apply Prod.ext hpq
    apply sub_right_inj.mp
    calc
      p.1 - p.2 = d := (mem_filter.mp hp).2
      _ = q.1 - q.2 := (mem_filter.mp hq).2.symm
      _ = p.1 - q.2 := by rw [hpq]

/-- Additive energy also counts pairs of equal differences. -/
private theorem addEnergy_eq_sum_difference_sq (A : Finset G) :
    A.addEnergy A = ∑ d ∈ A - A, (differenceFiber A d).card ^ 2 := by
  let Q := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun p => p.1.1 - p.1.2 = p.2.1 - p.2.2)
  have hQ : A.addEnergy A = Q.card := by
    unfold Finset.addEnergy
    refine card_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)) ?_
    intro p
    simp [Q, mem_filter, mem_product, Equiv.prodCongr_apply, Prod.swap,
      sub_eq_sub_iff_add_eq_add, and_assoc, and_left_comm, add_comm]
  have hmap : (Q : Set ((G × G) × (G × G))).MapsTo (fun p => p.1.1 - p.1.2) (A - A : Finset G) := by
    intro p hp
    have hp' := mem_product.mp (mem_product.mp (mem_filter.mp hp).1).1
    exact sub_mem_sub hp'.1 hp'.2
  rw [hQ, card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl fun d _ => ?_
  rw [sq, ← card_product]
  congr 1
  ext p
  simp only [Q, differenceFiber, mem_filter, mem_product]
  grind

/-- The energy hypothesis gives a small label set for a dense relation on `A`. -/
theorem existsPopularDifferences (A : Finset G) (K : ℝ) (hA : A.Nonempty) (hK : 0 < K)
    (henergy : (A.card : ℝ) ^ 3 ≤ K * (A.addEnergy A : ℝ)) :
    ∃ S : Finset G, (S.card : ℝ) ≤ (2 * K) * (A.card : ℝ) ∧
      (A.card : ℝ) ^ 2 ≤ (2 * K) * (((A ×ˢ A).filter (fun p => p.1 - p.2 ∈ S)).card : ℝ) := by
  let n : ℝ := A.card
  let L := 2 * K
  let r (d : G) : ℝ := (differenceFiber A d).card
  let S := (A - A).filter (fun d => n ≤ L * r d)
  let edges := (A ×ˢ A).filter (fun p => p.1 - p.2 ∈ S)
  have hn : 0 < n := Nat.cast_pos.mpr hA.card_pos
  have hL : 0 ≤ L := by unfold L; positivity
  have hS : (S.card : ℝ) ≤ L * n := by
    apply le_of_mul_le_mul_left ?_ hn
    calc
      n * (S.card : ℝ) ≤ L * n ^ 2 :=
        card_mul_le_of_differenceFiber A S hL (fun _ hd => (mem_filter.mp hd).2)
      _ = n * (L * n) := by ring
  have henergySum : (A.addEnergy A : ℝ) = ∑ d ∈ A - A, r d ^ 2 := by
    simp only [addEnergy_eq_sum_difference_sq, Nat.cast_sum, Nat.cast_pow, r]
  have hsum : (∑ d ∈ A - A, r d) = n ^ 2 := by
    change (∑ d ∈ A - A, ((differenceFiber A d).card : ℝ)) = _
    rw [sum_differenceFiber_card, filter_eq_self.mpr, card_product, Nat.cast_mul, pow_two]
    intro p hp
    exact sub_mem_sub (mem_product.mp hp).1 (mem_product.mp hp).2
  have hcount : (∑ d ∈ A - A, if d ∈ S then r d else 0) = (edges.card : ℝ) := by
    have hSA : S ⊆ A - A := filter_subset _ _
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hSA]
    exact sum_differenceFiber_card A S
  have hpoint (d : G) (hd : d ∈ A - A) :
      L * r d ^ 2 ≤ L * n * (if d ∈ S then r d else 0) + n * r d := by
    have hr : 0 ≤ r d := by unfold r; positivity
    by_cases h : d ∈ S
    · rw [if_pos h]
      have hrn : r d ≤ n := Nat.cast_le.mpr (differenceFiber_card_le A d)
      calc
        L * r d ^ 2 = L * r d * r d := by ring
        _ ≤ L * n * r d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrn hL) hr
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hn.le hr)
    · rw [if_neg h, mul_zero, zero_add]
      have hrn : L * r d ≤ n := by
        apply le_of_not_ge
        intro hd'
        exact h (mem_filter.mpr ⟨hd, hd'⟩)
      calc
        L * r d ^ 2 = L * r d * r d := by ring
        _ ≤ n * r d := mul_le_mul_of_nonneg_right hrn hr
  have hupper : L * (A.addEnergy A : ℝ) ≤ L * n * (edges.card : ℝ) + n * n ^ 2 := by
    calc
      _ = ∑ d ∈ A - A, L * r d ^ 2 := by rw [henergySum, mul_sum]
      _ ≤ ∑ d ∈ A - A, (L * n * (if d ∈ S then r d else 0) + n * r d) := sum_le_sum hpoint
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hcount, hsum]
  have hlower : 2 * n ^ 3 ≤ L * (A.addEnergy A : ℝ) := by
    change n ^ 3 ≤ K * (A.addEnergy A : ℝ) at henergy
    unfold L
    linarith only [henergy]
  have hdense : n ^ 2 ≤ L * (edges.card : ℝ) := by
    apply le_of_mul_le_mul_left ?_ hn
    linarith only [hlower.trans hupper]
  exact ⟨S, hS, hdense⟩

end Goldbach.BSG
