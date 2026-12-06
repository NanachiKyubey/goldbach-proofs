import Goldbach.SquareShiftAuxDivisors

/-! The additive energy of the first `S` positive squares. -/

namespace Goldbach.SquareShift

open Finset
open scoped Classical

/-- The indices `s ^ 2` with `1 ≤ s ≤ S`. -/
def squareIndices (S : ℕ) : Finset ℕ := (Icc 1 S).image (· ^ 2)

@[simp] theorem card_squareIndices (S : ℕ) : (squareIndices S).card = S := by
  rw [squareIndices, card_image_of_injective _ (Nat.pow_left_injective (by decide)), Nat.card_Icc]
  omega

theorem mem_squareIndices {S j : ℕ} : j ∈ squareIndices S ↔ ∃ s, 1 ≤ s ∧ s ≤ S ∧ s ^ 2 = j := by
  simp only [squareIndices, mem_image, mem_Icc, and_assoc]

theorem le_sq_of_mem_squareIndices {S j : ℕ} (hj : j ∈ squareIndices S) : j ≤ S ^ 2 := by
  obtain ⟨s, _, hs, rfl⟩ := mem_squareIndices.mp hj
  exact Nat.pow_le_pow_left hs _

private def difference (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

private def differenceFiber (A : Finset ℕ) (d : ℤ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p => difference p = d)

private theorem addEnergy_eq_sum_sq_difference (A : Finset ℕ) (D : Finset ℤ)
    (hD : Set.MapsTo difference (↑(A ×ˢ A)) ↑D) :
    addEnergy A A = ∑ d ∈ D, (differenceFiber A d).card ^ 2 := by
  let Q := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun p => difference p.1 = difference p.2)
  have hQ : addEnergy A A = Q.card := by
    unfold addEnergy
    refine card_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)) ?_
    rintro ⟨⟨a, b⟩, c, d⟩
    change ((a, b), c, d) ∈ _ ↔ ((a, b), d, c) ∈ Q
    have hright : ((a, b), d, c) ∈ Q ↔
        ((a, b), d, c) ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) ∧ difference (a, b) = difference (d, c) :=
      mem_filter
    rw [hright]
    simp only [mem_filter, mem_product, difference]
    have hiff : (a + c = b + d) ↔ (a : ℤ) - b = (d : ℤ) - c := by omega
    rw [hiff]
    tauto
  have hmap : Set.MapsTo (fun p : (ℕ × ℕ) × (ℕ × ℕ) => difference p.1) ↑Q ↑D := by
    intro p hp
    exact hD (mem_product.mp (mem_filter.mp hp).1).1
  rw [hQ, card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl fun d _ => ?_
  rw [sq, ← card_product]
  congr 1
  ext p
  simp only [Q, differenceFiber, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨hp, hq⟩, heq⟩, hd⟩
    exact ⟨⟨hp, hd⟩, hq, heq.symm.trans hd⟩
  · rintro ⟨⟨hp, hd⟩, hq, hd'⟩
    exact ⟨⟨⟨hp, hq⟩, hd.trans hd'.symm⟩, hd⟩

private theorem differenceFiber_zero_card (A : Finset ℕ) : (differenceFiber A 0).card = A.card := by
  have hdiag : differenceFiber A 0 = A.diag := by
    ext p
    simp only [differenceFiber, mem_filter, mem_product, difference, sub_eq_zero, Int.natCast_inj,
      mem_diag]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hp, he⟩
      exact ⟨⟨hp, he ▸ hp⟩, he⟩
  rw [hdiag, diag_card]

private theorem sqrt_sq_of_mem_squareIndices {S j : ℕ} (hj : j ∈ squareIndices S) :
    j.sqrt ^ 2 = j := by
  obtain ⟨s, _, _, rfl⟩ := mem_squareIndices.mp hj
  rw [Nat.sqrt_eq']

private theorem root_gap_mul_sum {S : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ squareIndices S ×ˢ squareIndices S) :
    ((p.1.sqrt : ℤ) - p.2.sqrt) * ((p.1.sqrt : ℤ) + p.2.sqrt) = difference p := by
  obtain ⟨ha, hb⟩ := mem_product.mp hp
  calc
    _ = ((p.1.sqrt : ℤ) ^ 2) - ((p.2.sqrt : ℤ) ^ 2) := by ring
    _ = _ := by
      rw [← Nat.cast_pow, ← Nat.cast_pow, sqrt_sq_of_mem_squareIndices ha,
        sqrt_sq_of_mem_squareIndices hb, difference]

/-- A pair with nonzero difference is determined by the absolute difference of its roots. -/
private theorem differenceFiber_card_le_divisors {S : ℕ} {d : ℤ} (hd : d ≠ 0) :
    (differenceFiber (squareIndices S) d).card ≤ d.natAbs.divisors.card := by
  let gap (p : ℕ × ℕ) := ((p.1.sqrt : ℤ) - p.2.sqrt).natAbs
  have hdAbs : d.natAbs ≠ 0 := by simpa using hd
  have hfactor {p : ℕ × ℕ} (hp : p ∈ differenceFiber (squareIndices S) d) :
      ((p.1.sqrt : ℤ) - p.2.sqrt) * ((p.1.sqrt : ℤ) + p.2.sqrt) = d :=
    (root_gap_mul_sum (mem_filter.mp hp).1).trans (mem_filter.mp hp).2
  have habs {p : ℕ × ℕ} (hp : p ∈ differenceFiber (squareIndices S) d) :
      d.natAbs = gap p * (p.1.sqrt + p.2.sqrt) := by
    simpa only [gap, Int.natAbs_mul, ← Int.natCast_add, Int.natAbs_natCast] using
      (congrArg Int.natAbs (hfactor hp)).symm
  refine card_le_card_of_injOn gap ?_ ?_
  · intro p hp
    exact Nat.mem_divisors.mpr ⟨⟨_, habs hp⟩, hdAbs⟩
  · intro p hp q hq hgap
    have hgap0 : gap p ≠ 0 := fun hz => hdAbs (by simpa [hz] using habs hp)
    have hsum : p.1.sqrt + p.2.sqrt = q.1.sqrt + q.2.sqrt := by
      apply mul_left_cancel₀ hgap0
      rw [← habs hp, hgap, ← habs hq]
    have hsumInt : (p.1.sqrt : ℤ) + p.2.sqrt = (q.1.sqrt : ℤ) + q.2.sqrt := by exact_mod_cast hsum
    have hsum0 : (p.1.sqrt : ℤ) + p.2.sqrt ≠ 0 := by
      intro hz
      exact hd (by simpa [hz] using (hfactor hp).symm)
    have hdiff : (p.1.sqrt : ℤ) - p.2.sqrt = (q.1.sqrt : ℤ) - q.2.sqrt := by
      apply mul_right_cancel₀ hsum0
      rw [hfactor hp, hsumInt, hfactor hq]
    have ha : p.1.sqrt = q.1.sqrt := by omega
    have hb : p.2.sqrt = q.2.sqrt := by omega
    obtain ⟨hp₁, hp₂⟩ := mem_product.mp (mem_filter.mp hp).1
    obtain ⟨hq₁, hq₂⟩ := mem_product.mp (mem_filter.mp hq).1
    apply Prod.ext
    · rw [← sqrt_sq_of_mem_squareIndices hp₁, ← sqrt_sq_of_mem_squareIndices hq₁, ha]
    · rw [← sqrt_sq_of_mem_squareIndices hp₂, ← sqrt_sq_of_mem_squareIndices hq₂, hb]

theorem rpow_two_thirds_pow_three {x : ℝ} (hx : 0 ≤ x) : (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
  rw [← Real.rpow_natCast (x ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hx]
  norm_num

private theorem differenceFiber_nonzero_le (S : ℕ) {d : ℤ} (hd : d ≠ 0) :
    ((differenceFiber (squareIndices S) d).card : ℝ) ≤ 16 * (S : ℝ) ^ (2 / 3 : ℝ) := by
  rcases (differenceFiber (squareIndices S) d).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h, card_empty, Nat.cast_zero]
    positivity
  have hdAbs : d.natAbs ≠ 0 := by simpa using hd
  obtain ⟨hpair, heq⟩ := mem_filter.mp hp
  have ha := le_sq_of_mem_squareIndices (mem_product.mp hpair).1
  have hb := le_sq_of_mem_squareIndices (mem_product.mp hpair).2
  have hsize : d.natAbs ≤ S ^ 2 := by
    have hsizeInt : (d.natAbs : ℤ) ≤ ((S ^ 2 : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, abs_le]
      unfold difference at heq
      omega
    exact_mod_cast hsizeInt
  have hcube : (differenceFiber (squareIndices S) d).card ^ 3 ≤ 16 ^ 3 * S ^ 2 :=
    (Nat.pow_le_pow_left (differenceFiber_card_le_divisors (S := S) hd) 3).trans
      ((card_divisors_cube_le hdAbs).trans (Nat.mul_le_mul_left _ hsize))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [mul_pow, rpow_two_thirds_pow_three (Nat.cast_nonneg S)]
  exact_mod_cast hcube

/-- An energy bound with a power saving over the cube of the number of squares. -/
theorem squareIndices_energy_le (S : ℕ) (hS : 1 ≤ S) :
    (addEnergy (squareIndices S) (squareIndices S) : ℝ) ≤
      17 * (S : ℝ) ^ 2 * (S : ℝ) ^ (2 / 3 : ℝ) := by
  let A := squareIndices S
  let D := ((A ×ˢ A).image difference).erase 0
  let r (d : ℤ) : ℝ := (differenceFiber A d).card
  have hD : Set.MapsTo difference (↑(A ×ˢ A)) (↑(insert 0 D)) := by
    intro p hp
    by_cases heq : difference p = 0
    · simp [heq]
    · exact mem_insert_of_mem (mem_erase.mpr ⟨heq, mem_image_of_mem _ hp⟩)
  have henergy : (addEnergy A A : ℝ) = (A.card : ℝ) ^ 2 + ∑ d ∈ D, r d ^ 2 := by
    rw [addEnergy_eq_sum_sq_difference A _ hD, sum_insert (by simp [D]), differenceFiber_zero_card]
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_sum, r]
  have hsum : ∑ d ∈ D, r d ≤ (S : ℝ) ^ 2 := by
    have hcard := card_filter_le (A ×ˢ A) (fun p => difference p ∈ D)
    rw [← sum_card_fiberwise_eq_card_filter, card_product, ← pow_two, show A.card = S by simp [A]]
      at hcard
    unfold r differenceFiber
    exact_mod_cast hcard
  have hroot : 1 ≤ (S : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast hS) (by norm_num)
  change (addEnergy A A : ℝ) ≤ _
  calc
    _ = (S : ℝ) ^ 2 + ∑ d ∈ D, r d ^ 2 := by simpa [A] using henergy
    _ ≤ (S : ℝ) ^ 2 + ∑ d ∈ D, (16 * (S : ℝ) ^ (2 / 3 : ℝ)) * r d := by
      refine add_le_add le_rfl (sum_le_sum fun d hd => ?_)
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (differenceFiber_nonzero_le S (mem_erase.mp hd).1) (by unfold r; positivity)
    _ ≤ (S : ℝ) ^ 2 + (16 * (S : ℝ) ^ (2 / 3 : ℝ)) * (S : ℝ) ^ 2 := by
      rw [← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ ≤ _ := by
      have h := le_mul_of_one_le_right (sq_nonneg (S : ℝ)) hroot
      linarith only [h]

end Goldbach.SquareShift
