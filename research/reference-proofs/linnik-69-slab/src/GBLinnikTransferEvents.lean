import GBLinnikTransfer
import Mathlib.Algebra.Order.Floor.Semiring

namespace GBLinnikTransfer

/-- A binary word split into overlapping windows is connected by the exact mask transition. -/
theorem next_div (B k : ℕ) :
    next B (k/2) (k%2 = 1) = k % (2^B) := by
  have hm := Nat.mod_lt k (show 0 < 2 by decide)
  have hd := Nat.mod_add_div k 2
  have hh : 2*(k/2) + (if k%2 = 1 then 1 else 0) = k := by
    split_ifs <;> omega
  simp [next, hh]

/-- The exact excluded cylinder, in fractional part of the doubling orbit.
The lower interval is half open and the upper interval half closed at its inner endpoint. -/
def extremeCylinder (M : ℕ) (x : ℝ) : Prop :=
  ⌊(2:ℝ)^M*x⌋ = 0 ∨ ⌊(2:ℝ)^M*x⌋ = (2:ℤ)^M - 1

theorem extremeCylinder_iff (M : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    extremeCylinder M x ↔ x < 1/(2:ℝ)^M ∨ 1-1/(2:ℝ)^M ≤ x := by
  have hp : 0 < (2:ℝ)^M := by positivity
  have ht : (((2:ℤ)^M : ℤ) : ℝ) = (2:ℝ)^M := by push_cast; rfl
  have hprod : (2:ℝ)^M * (1-1/(2:ℝ)^M) = (2:ℝ)^M - 1 := by
    field_simp
  unfold extremeCylinder
  rw [Int.floor_eq_iff, Int.floor_eq_iff]
  simp only [Int.cast_zero, zero_add, Int.cast_sub, Int.cast_one, ht]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · left
      rw [lt_div_iff₀ hp, mul_comm]
      exact h
    · right
      apply (mul_le_mul_iff_right₀ hp).mp
      rwa [← hprod] at h
  · rintro (h | h)
    · left
      constructor
      · positivity
      · rw [lt_div_iff₀ hp, mul_comm] at h
        exact h
    · right
      constructor
      · rw [← hprod]
        exact mul_le_mul_of_nonneg_left h hp.le
      · linarith [mul_lt_mul_of_pos_left hx' hp]


/-- Every excluded cylinder lies in a closed dyadic neighborhood of width
`2^{-(k+M)}`, so the automaton discards no point outside the public exceptional arcs. -/
theorem cylinder_mem_closed_arc (k M : ℕ) (x : ℝ)
    (h : extremeCylinder M (Int.fract ((2:ℝ)^k*x))) :
    ∃ a : ℤ, |x - a/(2:ℝ)^k| ≤ 1/(2:ℝ)^(k+M) := by
  let y := (2:ℝ)^k*x
  have hy := Int.fract_add_floor y
  have hp : 0 < (2:ℝ)^k := by positivity
  have hq : 0 < (2:ℝ)^M := by positivity
  have hs : (2:ℝ)^k * (1/(2:ℝ)^(k+M)) = 1/(2:ℝ)^M := by
    rw [pow_add]
    field_simp
  have hg := (extremeCylinder_iff M (Int.fract y) (Int.fract_nonneg y)
    (Int.fract_lt_one y)).mp h
  have helper (a : ℤ) (ha : |y-(a:ℝ)| ≤ 1/(2:ℝ)^M) :
      |x-(a:ℝ)/(2:ℝ)^k| ≤ 1/(2:ℝ)^(k+M) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      _ = |y-(a:ℝ)| := by
        rw [← abs_of_pos hp, ← abs_mul]
        congr 1
        dsimp [y]
        rw [abs_of_pos hp]
        field_simp
      _ ≤ 1/(2:ℝ)^M := ha
      _ = _ := by simpa only [mul_comm] using hs.symm
  rcases hg with h₀ | h₁
  · refine ⟨⌊y⌋, helper _ ?_⟩
    have he : y - (⌊y⌋ : ℝ) = Int.fract y := by linarith
    rw [he, abs_of_nonneg (Int.fract_nonneg y)]
    exact h₀.le
  · refine ⟨⌊y⌋+1, helper _ ?_⟩
    push_cast
    rw [abs_of_nonpos (by linarith [Int.fract_lt_one y])]
    linarith

/-- Integer index of the (B)-bit cylinder of the fractional part of `x`. -/
noncomputable def window (B : ℕ) (x : ℝ) : ℤ := ⌊(2:ℝ)^B * Int.fract x⌋

theorem window_eq_emod (B : ℕ) (x : ℝ) :
    window B x = ⌊(2:ℝ)^B*x⌋ % (2:ℤ)^B := by
  unfold window Int.fract
  rw [mul_sub]
  have hcast : (2:ℝ)^B * (⌊x⌋:ℝ) = ((((2:ℤ)^B)*⌊x⌋ : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hcast, Int.floor_sub_intCast]
  have hdiv : ⌊(2:ℝ)^B*x⌋ / (2:ℤ)^B = ⌊x⌋ := by
    have hp : (0:ℤ) < (2:ℤ)^B := by positivity
    simpa using Int.cast_mul_floor_div_cancel_of_pos hp x
  calc
    _ = ⌊(2:ℝ)^B*x⌋ - (2:ℤ)^B * (⌊(2:ℝ)^B*x⌋ / (2:ℤ)^B) := by rw [hdiv]
    _ = _ := (Int.emod_def _ _).symm

/-- The actual doubling orbit follows the same two-successor graph as the transfer.
The new low bit is the parity of the `(B+1)`-bit index. -/
theorem window_double (B : ℕ) (x : ℝ) :
    window B (2*x) =
      (2 * window B x + ⌊(2:ℝ)^(B+1)*x⌋ % 2) % (2:ℤ)^B := by
  rw [window_eq_emod, window_eq_emod]
  let k : ℤ := ⌊(2:ℝ)^(B+1)*x⌋
  have hh : k/2 = ⌊(2:ℝ)^B*x⌋ := by
    dsimp [k]
    rw [pow_succ]
    rw [show (2:ℝ)^B * 2 * x = ((2:ℝ)^B * x)*2 by ring]
    simpa only [Int.cast_ofNat] using
      Int.mul_cast_floor_div_cancel_of_pos (n := (2:ℤ)) (by decide) ((2:ℝ)^B*x)
  rw [show (2:ℝ)^B*(2*x) = (2:ℝ)^(B+1)*x by rw [pow_succ, mul_assoc], ← hh]
  change k % (2:ℤ)^B = (2 * ((k/2) % (2:ℤ)^B) + k%2) % (2:ℤ)^B
  have m : (2*(k/2))%(2:ℤ)^B = (2*((k/2)%(2:ℤ)^B))%(2:ℤ)^B := by
    rw [Int.mul_emod 2 (k/2), Int.mul_emod 2 ((k/2)%(2:ℤ)^B), Int.emod_emod]
  have he : k = 2*(k/2) + k%2 := by omega
  conv_lhs => rw [he,Int.add_emod]
  conv_rhs => rw [Int.add_emod, ← m]


#print axioms window_double
#print axioms next_div
#print axioms extremeCylinder_iff
#print axioms cylinder_mem_closed_arc

end GBLinnikTransfer
