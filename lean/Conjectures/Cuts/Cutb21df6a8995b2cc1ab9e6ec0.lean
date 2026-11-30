import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

theorem Conjectures.Cuts.Cutb21df6a8995b2cc1ab9e6ec0 :
    (∀ (A : Finset ℕ) (X : ℕ),
      let I := Finset.Ioc X (2 * X)
      let W (m : ℕ) := Finset.Icc m (m + 4)
      let pairs := (A.product A).filter (fun u => u.1 < u.2)
      (∑ m ∈ I, Nat.choose ((W m).filter (fun n => n ∈ A)).card 2) =
        ∑ u ∈ pairs, (I.filter (fun m => u.1 ∈ W m ∧ u.2 ∈ W m)).card) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ B : ℕ, ∃ X : ℕ, B ≤ X ∧
      let I := Finset.Ioc X (2 * X)
      let c (m : ℕ) := ((Finset.Icc m (m + 4)).filter Nat.Prime).card
      ((∑ m ∈ I, c m : ℕ) : ℝ) + δ * (X : ℝ) ≤ ((∑ m ∈ I, (c m) ^ 2 : ℕ) : ℝ)) →
    ∀ (x1 : ℕ), (30 : ℕ) ≤ x1 → ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ x3 < x4 ∧ x4 ≤ x3 + (4 : ℕ) ∧ Nat.Prime x3 ∧ Nat.Prime x4 := by
  intro incidence moment B hB
  obtain ⟨δ, hδ, scales⟩ := moment
  obtain ⟨X, hBX, excess⟩ := scales B
  let I := Finset.Ioc X (2 * X)
  let W (m : ℕ) := Finset.Icc m (m + 4)
  let c (m : ℕ) := ((W m).filter Nat.Prime).card
  let A := Nat.primesLE (2 * X + 4)
  let pairs := (A.product A).filter (fun u => u.1 < u.2)
  let covers (u : ℕ × ℕ) := I.filter (fun m => u.1 ∈ W m ∧ u.2 ∈ W m)
  have window (m : ℕ) (hm : m ∈ I) :
      (W m).filter (fun n => n ∈ A) = (W m).filter Nat.Prime := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hn, hp⟩
      exact ⟨hn, (Nat.mem_primesLE.mp hp).2⟩
    · rintro ⟨hn, hp⟩
      have top : n ≤ 2 * X + 4 :=
        (Finset.mem_Icc.mp hn).2.trans (Nat.add_le_add_right (Finset.mem_Ioc.mp hm).2 4)
      exact ⟨hn, Nat.mem_primesLE.mpr ⟨top, hp⟩⟩
  by_contra none
  have noCover (u : ℕ × ℕ) (hu : u ∈ pairs) : (covers u).card = 0 := by
    have empty : covers u = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨hi, hl, hr⟩ := Finset.mem_filter.mp hm
      obtain ⟨hpair, hlt⟩ := Finset.mem_filter.mp hu
      obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpair
      have start : B < m := lt_of_le_of_lt hBX (Finset.mem_Ioc.mp hi).1
      have left : m ≤ u.1 := (Finset.mem_Icc.mp hl).1
      have right : u.2 ≤ m + 4 := (Finset.mem_Icc.mp hr).2
      exact none ⟨u.1, u.2, lt_of_lt_of_le start left, hlt,
        right.trans (Nat.add_le_add_right left 4), (Nat.mem_primesLE.mp hp).2, (Nat.mem_primesLE.mp hq).2⟩
    rw [empty, Finset.card_empty]
  have noPairs : (∑ m ∈ I, (c m).choose 2) = 0 := calc
    _ = ∑ m ∈ I, Nat.choose ((W m).filter (fun n => n ∈ A)).card 2 := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [window m hm]
    _ = ∑ u ∈ pairs, (covers u).card := incidence A X
    _ = 0 := Finset.sum_eq_zero noCover
  have square (n : ℕ) : n ^ 2 = n + 2 * n.choose 2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      have step : (n + 1).choose 2 = n + n.choose 2 := by
        simpa only [Nat.choose_one_right] using Nat.choose_succ_succ' n 1
      change (n + 1) ^ 2 = n + 1 + 2 * (n + 1).choose 2
      rw [step, add_sq, ih]
      ring
  have equalSums : (∑ m ∈ I, (c m) ^ 2) = ∑ m ∈ I, c m := calc
    _ = ∑ m ∈ I, (c m + 2 * (c m).choose 2) := Finset.sum_congr rfl (fun m _ => square (c m))
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, noPairs, Nat.mul_zero, Nat.add_zero]
  change ((∑ m ∈ I, c m : ℕ) : ℝ) + δ * (X : ℝ) ≤ ((∑ m ∈ I, (c m) ^ 2 : ℕ) : ℝ) at excess
  rw [equalSums] at excess
  have xpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  exact (not_lt_of_ge excess) (lt_add_of_pos_right _ (mul_pos hδ xpos))
