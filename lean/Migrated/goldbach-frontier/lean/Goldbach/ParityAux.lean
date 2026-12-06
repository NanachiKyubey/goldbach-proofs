import Goldbach.ParityDefs

/-!
# Parity (a): the exact pair count from Jacobi's four-square count

This file contains

* the finite sets of integer solutions used throughout (`OS`, `sq4`, `E1`, `E2`, `Rset`),
* the named inputs `JacobiOdd` (Jacobi's four-square count for odd numbers; proved in `ParityJacobi`)
  and `RhoFormula` (the divisor formula for `y² + 2x²`; proved in `ParityRho`),
* the combinatorial reduction `parity_pair_count_of_jacobi : JacobiOdd → parity_pair_count`.
-/

namespace Goldbach.Parity

open Finset

noncomputable section

/-! ### Squares modulo 4, 8, 16 -/

lemma sq_mod4 (x : ℤ) : (x ^ 2 % 4 = 0 ∧ x % 2 = 0) ∨ (x ^ 2 % 4 = 1 ∧ x % 2 = 1) := by
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · left
    obtain ⟨k, hk⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
    subst hk
    refine ⟨?_, h⟩
    have : (2 * k) ^ 2 = 4 * (k ^ 2) := by ring
    rw [this]; omega
  · right
    obtain ⟨k, hk⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
    subst hk
    refine ⟨?_, h⟩
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    rw [this]; omega

lemma sq_mod16 (x : ℤ) (hx : x % 2 = 1) : x ^ 2 % 16 = 1 ∨ x ^ 2 % 16 = 9 := by
  have h16 : x % 16 = 1 ∨ x % 16 = 3 ∨ x % 16 = 5 ∨ x % 16 = 7 ∨ x % 16 = 9 ∨ x % 16 = 11 ∨
      x % 16 = 13 ∨ x % 16 = 15 := by omega
  have e : x ^ 2 % 16 = (x % 16) * (x % 16) % 16 := by rw [pow_two, Int.mul_emod]
  rcases h16 with h | h | h | h | h | h | h | h <;> rw [e, h] <;> norm_num

lemma sq_mod8 (x : ℤ) (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  rcases sq_mod16 x hx with h | h <;> omega

lemma abs_le_of_sq_le' {x M : ℤ} (h : x ^ 2 ≤ M) : -M ≤ x ∧ x ≤ M := by
  have h1 : |x| ≤ M := le_trans (Int.le_self_sq |x|) (by simpa [sq_abs] using h)
  exact abs_le.1 h1

/-! ### Finite sets of integer solutions -/

/-- A square box in `ℤ²`. -/
def box2 (B : ℕ) : Finset (ℤ × ℤ) := Icc (-(B : ℤ)) B ×ˢ Icc (-(B : ℤ)) B

/-- A cube in `ℤ⁴`. -/
def box4 (B : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  Icc (-(B : ℤ)) B ×ˢ Icc (-(B : ℤ)) B ×ˢ Icc (-(B : ℤ)) B ×ˢ Icc (-(B : ℤ)) B

/-- Signed all-odd representations `(X, Y)` of `n` by `Y² + 2X²`. -/
def OS (n : ℕ) : Finset (ℤ × ℤ) :=
  (box2 n).filter (fun q => q.1 % 2 = 1 ∧ q.2 % 2 = 1 ∧ q.2 ^ 2 + 2 * q.1 ^ 2 = (n : ℤ))

lemma mem_OS {n : ℕ} {q : ℤ × ℤ} :
    q ∈ OS n ↔ q.1 % 2 = 1 ∧ q.2 % 2 = 1 ∧ q.2 ^ 2 + 2 * q.1 ^ 2 = (n : ℤ) := by
  constructor
  · intro h; exact (mem_filter.1 h).2
  · intro h
    refine mem_filter.2 ⟨?_, h⟩
    obtain ⟨-, -, h3⟩ := h
    have b1 := abs_le_of_sq_le' (x := q.1) (M := n) (by nlinarith [sq_nonneg q.2, sq_nonneg q.1])
    have b2 := abs_le_of_sq_le' (x := q.2) (M := n) (by nlinarith [sq_nonneg q.2, sq_nonneg q.1])
    simp only [box2, mem_product, mem_Icc]
    exact ⟨b1, b2⟩

/-- Integer solutions of `a² + b² + c² + d² = M`. -/
def sq4 (M : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (box4 M).filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = (M : ℤ))

lemma mem_box4_of {B : ℕ} {t : ℤ × ℤ × ℤ × ℤ} (h1 : t.1 ^ 2 ≤ B) (h2 : t.2.1 ^ 2 ≤ B)
    (h3 : t.2.2.1 ^ 2 ≤ B) (h4 : t.2.2.2 ^ 2 ≤ B) : t ∈ box4 B := by
  simp only [box4, mem_product, mem_Icc]
  exact ⟨abs_le_of_sq_le' h1, abs_le_of_sq_le' h2, abs_le_of_sq_le' h3, abs_le_of_sq_le' h4⟩

lemma mem_sq4 {M : ℕ} {t : ℤ × ℤ × ℤ × ℤ} :
    t ∈ sq4 M ↔ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = (M : ℤ) := by
  constructor
  · intro h; exact (mem_filter.1 h).2
  · intro h
    refine mem_filter.2 ⟨?_, h⟩
    exact mem_box4_of (by nlinarith [sq_nonneg t.1, sq_nonneg t.2.1, sq_nonneg t.2.2.1, sq_nonneg t.2.2.2])
      (by nlinarith [sq_nonneg t.1, sq_nonneg t.2.1, sq_nonneg t.2.2.1, sq_nonneg t.2.2.2])
      (by nlinarith [sq_nonneg t.1, sq_nonneg t.2.1, sq_nonneg t.2.2.1, sq_nonneg t.2.2.2])
      (by nlinarith [sq_nonneg t.1, sq_nonneg t.2.1, sq_nonneg t.2.2.1, sq_nonneg t.2.2.2])

/-- Four-square representations `(u, v, x₁, x₂)` of `M` with `u + v`, `x₁`, `x₂` odd. -/
def E1 (M : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (box4 M).filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = (M : ℤ) ∧
    (t.1 + t.2.1) % 2 = 1 ∧ t.2.2.1 % 2 = 1 ∧ t.2.2.2 % 2 = 1)

/-- Four-square representations `(u, v, x₁, x₂)` of `M` with `u`, `v` odd and `x₁ + x₂` odd. -/
def E2 (M : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (box4 M).filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = (M : ℤ) ∧
    t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ (t.2.2.1 + t.2.2.2) % 2 = 1)

lemma mem_E1 {M : ℕ} {t : ℤ × ℤ × ℤ × ℤ} :
    t ∈ E1 M ↔ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = (M : ℤ) ∧
      (t.1 + t.2.1) % 2 = 1 ∧ t.2.2.1 % 2 = 1 ∧ t.2.2.2 % 2 = 1 := by
  constructor
  · intro h; exact (mem_filter.1 h).2
  · intro h
    refine mem_filter.2 ⟨?_, h⟩
    have h0 := h.1
    exact mem_box4_of (by nlinarith [sq_nonneg t.1, sq_nonneg t.2.1, sq_nonneg t.2.2.1, sq_nonneg t.2.2.2])
      (by nlinarith [sq_nonneg t.1, sq_nonneg t.2.1, sq_nonneg t.2.2.1, sq_nonneg t.2.2.2])
      (by nlinarith [sq_nonneg t.1, sq_nonneg t.2.1, sq_nonneg t.2.2.1, sq_nonneg t.2.2.2])
      (by nlinarith [sq_nonneg t.1, sq_nonneg t.2.1, sq_nonneg t.2.2.1, sq_nonneg t.2.2.2])

lemma mem_E2 {M : ℕ} {t : ℤ × ℤ × ℤ × ℤ} :
    t ∈ E2 M ↔ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = (M : ℤ) ∧
      t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ (t.2.2.1 + t.2.2.2) % 2 = 1 := by
  constructor
  · intro h; exact (mem_filter.1 h).2
  · intro h
    refine mem_filter.2 ⟨?_, h⟩
    have h0 := h.1
    exact mem_box4_of (by nlinarith [sq_nonneg t.1, sq_nonneg t.2.1, sq_nonneg t.2.2.1, sq_nonneg t.2.2.2])
      (by nlinarith [sq_nonneg t.1, sq_nonneg t.2.1, sq_nonneg t.2.2.1, sq_nonneg t.2.2.2])
      (by nlinarith [sq_nonneg t.1, sq_nonneg t.2.1, sq_nonneg t.2.2.1, sq_nonneg t.2.2.2])
      (by nlinarith [sq_nonneg t.1, sq_nonneg t.2.1, sq_nonneg t.2.2.1, sq_nonneg t.2.2.2])

/-- For `M ≡ 3 (mod 4)`, a four-square representation has exactly one even coordinate, so it
lies in `E1 M` (even coordinate among the first two) or in `E2 M` (among the last two). -/
lemma sq4_eq_union (M : ℕ) (hM : M % 4 = 3) : sq4 M = E1 M ∪ E2 M := by
  ext t
  rw [mem_sq4, mem_union, mem_E1, mem_E2]
  constructor
  · intro h
    rcases sq_mod4 t.1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases sq_mod4 t.2.1 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      rcases sq_mod4 t.2.2.1 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
      rcases sq_mod4 t.2.2.2 with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> omega
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h

lemma disjoint_E1_E2 (M : ℕ) : Disjoint (E1 M) (E2 M) := by
  rw [disjoint_left]
  intro t h1 h2
  rw [mem_E1] at h1
  rw [mem_E2] at h2
  omega

/-- The swap `(u, v, x₁, x₂) ↦ (x₁, x₂, u, v)` exchanges `E1` and `E2`. -/
lemma card_E2_eq (M : ℕ) : (E2 M).card = (E1 M).card := by
  symm
  refine card_nbij' (fun t => (t.2.2.1, t.2.2.2, t.1, t.2.1)) (fun t => (t.2.2.1, t.2.2.2, t.1, t.2.1))
    ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_coe, mem_E1] at ht
    rw [Finset.mem_coe, mem_E2]
    exact ⟨by linarith [ht.1], ht.2.2.1, ht.2.2.2, ht.2.1⟩
  · intro t ht
    rw [Finset.mem_coe, mem_E2] at ht
    rw [Finset.mem_coe, mem_E1]
    exact ⟨by linarith [ht.1], ht.2.2.2, ht.2.1, ht.2.2.1⟩
  · intro t _; rfl
  · intro t _; rfl

/-! ### The sign count: `|OS n| = 4 ρ(n)` -/

/-- The four sign pairs. -/
def signs : Finset (ℤ × ℤ) := {(1, 1), (1, -1), (-1, 1), (-1, -1)}

lemma card_signs : signs.card = 4 := by decide

lemma mem_signs {s t : ℤ} : (s, t) ∈ signs ↔ (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) := by
  simp only [signs, mem_insert, mem_singleton, Prod.mk.injEq]
  omega

lemma card_OS (n : ℕ) : (OS n).card = 4 * rho n := by
  have h : (OS n).card = (((range (n + 1) ×ˢ range (n + 1)).filter
      (fun p : ℕ × ℕ => p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.2 ^ 2 + 2 * p.1 ^ 2 = n)) ×ˢ signs).card := by
    symm
    refine card_bij (fun a _ => (a.2.1 * (a.1.1 : ℤ), a.2.2 * (a.1.2 : ℤ))) ?_ ?_ ?_
    · rintro ⟨⟨x, y⟩, ⟨s, t⟩⟩ ha
      rw [mem_product, mem_filter, mem_product, mem_range, mem_range] at ha
      obtain ⟨⟨-, hx, hy, hxy⟩, hst⟩ := ha
      change x % 2 = 1 at hx
      change y % 2 = 1 at hy
      change y ^ 2 + 2 * x ^ 2 = n at hxy
      change (s, t) ∈ signs at hst
      rw [mem_signs] at hst
      have hxy' : (y : ℤ) ^ 2 + 2 * (x : ℤ) ^ 2 = n := by exact_mod_cast hxy
      show (s * (x : ℤ), t * (y : ℤ)) ∈ OS n
      rw [mem_OS]
      show (s * (x : ℤ)) % 2 = 1 ∧ (t * (y : ℤ)) % 2 = 1 ∧ (t * (y : ℤ)) ^ 2 + 2 * (s * (x : ℤ)) ^ 2 = n
      rcases hst with ⟨rfl | rfl, rfl | rfl⟩ <;> refine ⟨by omega, by omega, by nlinarith [hxy']⟩
    · rintro ⟨⟨x, y⟩, ⟨s, t⟩⟩ ha ⟨⟨x', y'⟩, ⟨s', t'⟩⟩ ha' h
      rw [mem_product, mem_filter, mem_product, mem_range, mem_range] at ha ha'
      obtain ⟨⟨-, hx, hy, -⟩, hst⟩ := ha
      obtain ⟨⟨-, hx', hy', -⟩, hst'⟩ := ha'
      change x % 2 = 1 at hx
      change y % 2 = 1 at hy
      change x' % 2 = 1 at hx'
      change y' % 2 = 1 at hy'
      change (s, t) ∈ signs at hst
      change (s', t') ∈ signs at hst'
      rw [mem_signs] at hst hst'
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨h1, h2⟩ := h
      rcases hst with ⟨rfl | rfl, rfl | rfl⟩ <;> rcases hst' with ⟨rfl | rfl, rfl | rfl⟩ <;>
        simp only [one_mul, neg_mul] at h1 h2 <;> omega
    · intro q hq
      have hb := (mem_filter.1 hq).1
      rw [mem_OS] at hq
      obtain ⟨h1, h2, h3⟩ := hq
      simp only [box2, mem_product, mem_Icc] at hb
      obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hb
      have h3' : q.2.natAbs ^ 2 + 2 * q.1.natAbs ^ 2 = n := by
        have : ((q.2.natAbs ^ 2 + 2 * q.1.natAbs ^ 2 : ℕ) : ℤ) = n := by
          push_cast; rw [sq_abs, sq_abs]; exact h3
        exact_mod_cast this
      refine ⟨((q.1.natAbs, q.2.natAbs), ((if 0 ≤ q.1 then 1 else -1), (if 0 ≤ q.2 then 1 else -1))),
        ?_, ?_⟩
      · simp only [mem_product, mem_filter, mem_range, mem_signs]
        refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega, h3'⟩, ?_, ?_⟩ <;> split_ifs <;> simp
      · show ((if 0 ≤ q.1 then 1 else -1) * (q.1.natAbs : ℤ),
          (if 0 ≤ q.2 then 1 else -1) * (q.2.natAbs : ℤ)) = q
        ext <;> dsimp only <;> split_ifs <;> omega
  rw [h, card_product, card_signs]
  unfold rho
  ring

/-- `ρ(n) = 0` unless `n ≡ 3, 11 (mod 16)`. -/
lemma rho_eq_zero_of_mod {n : ℕ} (h3 : n % 16 ≠ 3) (h11 : n % 16 ≠ 11) : rho n = 0 := by
  unfold rho
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y⟩ _ ⟨hx, hy, hxy⟩
  change x % 2 = 1 at hx
  change y % 2 = 1 at hy
  change y ^ 2 + 2 * x ^ 2 = n at hxy
  have hx' := sq_mod16 (x : ℤ) (by omega)
  have hy' := sq_mod16 (y : ℤ) (by omega)
  have : (n : ℤ) = (y : ℤ) ^ 2 + 2 * (x : ℤ) ^ 2 := by exact_mod_cast hxy.symm
  omega

/-! ### Pairs of odd representations -/

/-- Signed all-odd solutions of `Y₁² + 2X₁² + Y₂² + 2X₂² = N`, as pairs `((X₁, Y₁), (X₂, Y₂))`. -/
def Rset (N : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (box2 N ×ˢ box2 N).filter (fun q => q.1.1 % 2 = 1 ∧ q.1.2 % 2 = 1 ∧ q.2.1 % 2 = 1 ∧
    q.2.2 % 2 = 1 ∧ (q.1.2 ^ 2 + 2 * q.1.1 ^ 2) + (q.2.2 ^ 2 + 2 * q.2.1 ^ 2) = (N : ℤ))

lemma mem_Rset {N : ℕ} {q : (ℤ × ℤ) × (ℤ × ℤ)} :
    q ∈ Rset N ↔ q.1.1 % 2 = 1 ∧ q.1.2 % 2 = 1 ∧ q.2.1 % 2 = 1 ∧
      q.2.2 % 2 = 1 ∧ (q.1.2 ^ 2 + 2 * q.1.1 ^ 2) + (q.2.2 ^ 2 + 2 * q.2.1 ^ 2) = (N : ℤ) := by
  constructor
  · intro h; exact (mem_filter.1 h).2
  · intro h
    refine mem_filter.2 ⟨?_, h⟩
    have h5 := h.2.2.2.2
    have n1 := sq_nonneg q.1.1
    have n2 := sq_nonneg q.1.2
    have n3 := sq_nonneg q.2.1
    have n4 := sq_nonneg q.2.2
    simp only [box2, mem_product]
    exact ⟨⟨by simpa using abs_le_of_sq_le' (x := q.1.1) (M := N) (by nlinarith),
      by simpa using abs_le_of_sq_le' (x := q.1.2) (M := N) (by nlinarith)⟩,
      ⟨by simpa using abs_le_of_sq_le' (x := q.2.1) (M := N) (by nlinarith),
      by simpa using abs_le_of_sq_le' (x := q.2.2) (M := N) (by nlinarith)⟩⟩

lemma card_Rset (N : ℕ) :
    (Rset N).card = ∑ a ∈ range (N + 1), (OS a).card * (OS (N - a)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun q : (ℤ × ℤ) × (ℤ × ℤ) => (q.1.2 ^ 2 + 2 * q.1.1 ^ 2).toNat)
    (t := range (N + 1))]
  · refine sum_congr rfl (fun a ha => ?_)
    rw [← card_product]
    congr 1
    ext q
    rw [mem_range] at ha
    rw [mem_filter, mem_Rset, mem_product, mem_OS, mem_OS]
    have n1 := sq_nonneg q.1.1
    have n2 := sq_nonneg q.1.2
    have n3 := sq_nonneg q.2.1
    have n4 := sq_nonneg q.2.2
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
      refine ⟨⟨h1, h2, by omega⟩, h3, h4, by omega⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
      refine ⟨⟨h1, h2, h4, h5, by omega⟩, by omega⟩
  · intro q hq
    rw [Finset.mem_coe, mem_Rset] at hq
    have n1 := sq_nonneg q.1.1
    have n2 := sq_nonneg q.1.2
    have n3 := sq_nonneg q.2.1
    have n4 := sq_nonneg q.2.2
    rw [Finset.mem_coe, mem_range]
    show (q.1.2 ^ 2 + 2 * q.1.1 ^ 2).toNat < N + 1
    omega

lemma card_Rset_eq (N : ℕ) (hN : N % 16 = 14) : (Rset N).card = 32 * pairCount N := by
  rw [card_Rset]
  have h1 : ∀ a ∈ range (N + 1), (OS a).card * (OS (N - a)).card =
      16 * ((if a % 16 = 3 then rho a * rho (N - a) else 0) +
        (if a % 16 = 11 then rho a * rho (N - a) else 0)) := by
    intro a _
    rw [card_OS, card_OS]
    by_cases h3 : a % 16 = 3
    · have h11 : ¬ a % 16 = 11 := by omega
      rw [if_pos h3, if_neg h11]; ring
    · by_cases h11 : a % 16 = 11
      · rw [if_neg h3, if_pos h11]; ring
      · rw [rho_eq_zero_of_mod h3 h11]; simp
  rw [sum_congr rfl h1, ← mul_sum, sum_add_distrib]
  have h2 : ∑ a ∈ range (N + 1), (if a % 16 = 11 then rho a * rho (N - a) else 0) =
      ∑ a ∈ range (N + 1), (if a % 16 = 3 then rho a * rho (N - a) else 0) := by
    rw [← sum_range_reflect (fun a => if a % 16 = 11 then rho a * rho (N - a) else 0) (N + 1)]
    refine sum_congr rfl (fun a ha => ?_)
    rw [mem_range] at ha
    have e1 : N + 1 - 1 - a = N - a := by omega
    have e2 : N - (N - a) = a := by omega
    simp only [e1, e2]
    by_cases h3 : a % 16 = 3
    · have : (N - a) % 16 = 11 := by omega
      simp [this, h3, mul_comm]
    · have : ¬ (N - a) % 16 = 11 := by omega
      simp [this, h3]
  rw [h2]
  have h3 : ∑ a ∈ range (N + 1), (if a % 16 = 3 then rho a * rho (N - a) else 0) = pairCount N := by
    rw [sum_range_succ]
    have : ¬ N % 16 = 3 := by omega
    rw [if_neg this, add_zero]
    unfold pairCount
    rw [sum_filter]
  rw [h3]
  ring

/-- The change of variables `u = (Y₁ + Y₂)/2`, `v = (Y₁ - Y₂)/2`, `x_i = X_i`. -/
lemma card_Rset_E1 (M : ℕ) : (Rset (2 * M)).card = (E1 M).card := by
  refine card_nbij' (fun q => ((q.1.2 + q.2.2) / 2, (q.1.2 - q.2.2) / 2, q.1.1, q.2.1))
    (fun t => ((t.2.2.1, t.1 + t.2.1), (t.2.2.2, t.1 - t.2.1))) ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_coe, mem_Rset] at hq
    rw [Finset.mem_coe, mem_E1]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hq
    obtain ⟨u, hu⟩ : ∃ u, q.1.2 + q.2.2 = 2 * u := ⟨(q.1.2 + q.2.2) / 2, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, q.1.2 - q.2.2 = 2 * v := ⟨(q.1.2 - q.2.2) / 2, by omega⟩
    have eu : (q.1.2 + q.2.2) / 2 = u := by omega
    have ev : (q.1.2 - q.2.2) / 2 = v := by omega
    have hY1 : q.1.2 = u + v := by omega
    have hY2 : q.2.2 = u - v := by omega
    show ((q.1.2 + q.2.2) / 2) ^ 2 + ((q.1.2 - q.2.2) / 2) ^ 2 + q.1.1 ^ 2 + q.2.1 ^ 2 = (M : ℤ) ∧
      ((q.1.2 + q.2.2) / 2 + (q.1.2 - q.2.2) / 2) % 2 = 1 ∧ q.1.1 % 2 = 1 ∧ q.2.1 % 2 = 1
    rw [eu, ev]
    rw [hY1, hY2] at h5
    push_cast at h5
    refine ⟨by nlinarith [h5], by omega, h1, h3⟩
  · intro t ht
    rw [Finset.mem_coe, mem_E1] at ht
    rw [Finset.mem_coe, mem_Rset]
    obtain ⟨h1, h2, h3, h4⟩ := ht
    show t.2.2.1 % 2 = 1 ∧ (t.1 + t.2.1) % 2 = 1 ∧ t.2.2.2 % 2 = 1 ∧ (t.1 - t.2.1) % 2 = 1 ∧
      ((t.1 + t.2.1) ^ 2 + 2 * t.2.2.1 ^ 2) + ((t.1 - t.2.1) ^ 2 + 2 * t.2.2.2 ^ 2) = ((2 * M : ℕ) : ℤ)
    refine ⟨h3, by omega, h4, by omega, ?_⟩
    push_cast
    nlinarith [h1]
  · intro q hq
    rw [Finset.mem_coe, mem_Rset] at hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := hq
    show ((q.1.1, (q.1.2 + q.2.2) / 2 + (q.1.2 - q.2.2) / 2), (q.2.1, (q.1.2 + q.2.2) / 2 - (q.1.2 - q.2.2) / 2)) = q
    ext <;> simp <;> omega
  · intro t ht
    show (((t.1 + t.2.1) + (t.1 - t.2.1)) / 2, ((t.1 + t.2.1) - (t.1 - t.2.1)) / 2, t.2.2.1, t.2.2.2) = t
    ext <;> simp <;> omega

lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors hp]

/-! ### Jacobi's count (named input) and the exact pair count (a) -/

/-- Jacobi's four-square count for odd numbers: `r₄(M) = 8 σ(M)`. -/
def JacobiOdd : Prop :=
  ∀ M : ℕ, M % 2 = 1 → (sq4 M).card = 8 * ArithmeticFunction.sigma 1 M

lemma card_E1_of_jacobi (hJ : JacobiOdd) (M : ℕ) (hM : M % 4 = 3) :
    (E1 M).card = 4 * ArithmeticFunction.sigma 1 M := by
  have h := hJ M (by omega)
  rw [sq4_eq_union M hM, card_union_of_disjoint (disjoint_E1_E2 M), card_E2_eq] at h
  omega

theorem parity_pair_count_of_jacobi (hJ : JacobiOdd) : parity_pair_count := by
  intro N hN
  obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
  have h1 := card_Rset_eq (2 * M) hN
  have h2 := card_Rset_E1 M
  have h3 := card_E1_of_jacobi hJ M (by omega)
  have h4 : 2 * M / 2 = M := by omega
  rw [h4]
  omega

/-! ### The `ρ` formula (named input) -/

/-- The factor of `2ρ(n)` at a prime power `q^e ‖ n`: `e + 1` for the primes `q ≡ 1, 3 (mod 8)`
(split in `ℚ(√-2)`), and `[e even]` for the others. -/
def rhoFactor (q e : ℕ) : ℕ :=
  if q % 8 = 1 ∨ q % 8 = 3 then e + 1 else if e % 2 = 0 then 1 else 0

lemma rhoFactor_split {q e : ℕ} (h : q % 8 = 1 ∨ q % 8 = 3) : rhoFactor q e = e + 1 := by
  unfold rhoFactor; rw [if_pos h]

lemma rhoFactor_nonsplit {q e : ℕ} (h : ¬ (q % 8 = 1 ∨ q % 8 = 3)) :
    rhoFactor q e = if e % 2 = 0 then 1 else 0 := by
  unfold rhoFactor; rw [if_neg h]

lemma rhoFactor_nonsplit_even {q e : ℕ} (h : ¬ (q % 8 = 1 ∨ q % 8 = 3)) (h0 : rhoFactor q e ≠ 0) :
    e % 2 = 0 := by
  rw [rhoFactor_nonsplit h] at h0
  by_contra hc
  simp [hc] at h0

/-- The divisor formula for `y² + 2x²` at `n ≡ 3 (mod 8)`: `2ρ(n) = ∏_{q^e ‖ n} rhoFactor q e`. -/
def RhoFormula : Prop :=
  ∀ n : ℕ, n % 8 = 3 → 2 * rho n = ∏ q ∈ n.primeFactors, rhoFactor q (n.factorization q)

end

end Goldbach.Parity
