import Mathlib

/-!
Cut lemma for the no-three-in-line problem (route: prove-a-uniform-net-gain).

Statement: at a prime `p > 3` such that every nonzero integer of absolute value at
most `6 K` is a square modulo `p`, and for a non-square `ν` of `ZMod p`, any three
distinct collinear grid points of the union of the four parabola shifts
`y = x ^ 2 + j ν` (`j = 0,1,2,3`, second coordinate reduced to `[0,p)`) have a
primitive integer direction `(a, b)` (horizontal step `a`) with `(K + 2) * a < p`.

Method.  The three first coordinates are pairwise distinct (equal first coordinates
would force equal second coordinates, hence equal points), and, since `a` and `b`
are coprime, `a` divides every difference of first coordinates.  Writing
`u_P - u_Q = a m_1`, `u_Q - u_R = a m_2`, `u_P - u_R = a m_3` with `Q` the point
with the middle first coordinate, the assumption `(K + 2) a ≥ p` gives
`|m_1| + |m_2| = |m_3| ≤ K + 1`.  Reducing the parabola equations modulo `p` gives
`m (b - a (u_X + u_Y)) ≡ (j_X - j_Y) ν` for each pair; the combination
`m_1 (QR) - m_2 (PQ)` yields, with `D = m_1 (j_Q - j_R) - m_2 (j_P - j_Q)`,
`a ^ 2 m_1 m_2 m_3 = D ν` in `ZMod p`.  The left side is a square (each factor is
a nonzero integer of absolute value at most `6 K`, `a ^ 2` is a square), while
`|D| ≤ 3 (|m_1| + |m_2|) ≤ 3 (K + 1) ≤ 6 K`, so `D` is a square as well and `ν`
would be a square -- a contradiction.  No estimate is used beyond the hypothesis.
-/

namespace Conjectures.Cuts.Taskdb905b35c4732011f9e6b3f4_aux

variable {p : ℕ}

/-- First coordinate of a grid point, as an integer. -/
def uu (P : Fin p × Fin (4 : ℕ)) : ℤ := ↑↑P.1

/-- Second coordinate (parabola shift index), as an integer. -/
def jj (P : Fin p × Fin (4 : ℕ)) : ℤ := ↑↑P.2

/-- Second coordinate of a grid point of the shifted-parabola set. -/
def vv (ν : ZMod p) (P : Fin p × Fin (4 : ℕ)) : ℤ := ↑(↑↑P.1 ^ (2 : ℕ) + ↑↑P.2 * ν).val

lemma uu_bounds (P : Fin p × Fin (4 : ℕ)) : 0 ≤ uu P ∧ uu P < (p : ℤ) := by
  unfold uu
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast P.1.isLt⟩

lemma jj_bounds (P : Fin p × Fin (4 : ℕ)) : 0 ≤ jj P ∧ jj P ≤ (3 : ℤ) := by
  unfold jj
  have : (P.2 : ℕ) ≤ 3 := Nat.le_of_lt_succ P.2.isLt
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast this⟩

lemma uu_cast (P : Fin p × Fin (4 : ℕ)) : ((uu P : ℤ) : ZMod p) = ((P.1 : ℕ) : ZMod p) := by
  unfold uu; push_cast; rfl

lemma jj_cast (P : Fin p × Fin (4 : ℕ)) : ((jj P : ℤ) : ZMod p) = ((P.2 : ℕ) : ZMod p) := by
  unfold jj; push_cast; rfl

lemma vv_cast (ν : ZMod p) [NeZero p] (P : Fin p × Fin (4 : ℕ)) :
    ((vv ν P : ℤ) : ZMod p) = ((P.1 : ℕ) : ZMod p) ^ (2 : ℕ) + ((P.2 : ℕ) : ZMod p) * ν := by
  unfold vv
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- `z` is a square in `ZMod p`. -/
def IsSq (z : ZMod p) : Prop := ∃ r : ZMod p, z = r ^ (2 : ℕ)

section Field

variable [Fact p.Prime]

lemma isSq_mul {x y : ZMod p} (hx : IsSq x) (hy : IsSq y) : IsSq (x * y) := by
  rcases hx with ⟨r, rfl⟩
  rcases hy with ⟨s, rfl⟩
  exact ⟨r * s, by rw [mul_pow]⟩

lemma isSq_sq (r : ZMod p) : IsSq (r ^ (2 : ℕ)) := ⟨r, rfl⟩

lemma isSq_of_mul_of_isSq {x y : ZMod p} (hxy : IsSq (x * y)) (hx : IsSq x) (hx0 : x ≠ 0) :
    IsSq y := by
  rcases hx with ⟨r, hr⟩
  rcases hxy with ⟨s, hs⟩
  refine ⟨r⁻¹ * s, ?_⟩
  calc y = x⁻¹ * (x * y) := by rw [inv_mul_cancel_left₀ hx0]
    _ = (r ^ (2 : ℕ))⁻¹ * s ^ (2 : ℕ) := by rw [hs, hr]
    _ = (r⁻¹) ^ (2 : ℕ) * s ^ (2 : ℕ) := by rw [inv_pow]
    _ = (r⁻¹ * s) ^ (2 : ℕ) := by rw [mul_pow]

lemma intCast_ne_zero_of_abs_lt {m : ℤ} (h0 : m ≠ 0) (h : |m| < (p : ℤ)) :
    ((m : ℤ) : ZMod p) ≠ 0 := by
  intro hz
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  obtain ⟨k, hk⟩ := hz
  have hp : Nat.Prime p := Fact.out
  have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hp.ne_zero
  have hk0 : k ≠ 0 := by
    intro hk0
    apply h0
    rw [hk, hk0, mul_zero]
  have h1 : (1 : ℤ) ≤ |k| := by
    rcases lt_or_gt_of_ne hk0 with hneg | hpos
    · rw [abs_of_neg hneg]; omega
    · rw [abs_of_pos hpos]; omega
  have habs : |m| = (p : ℤ) * |k| := by rw [hk, abs_mul, abs_of_pos hppos]
  have hle : (p : ℤ) * 1 ≤ (p : ℤ) * |k| := by
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hppos)
    linarith
  linarith

end Field

lemma isSq_of_int {p K : ℕ}
    (hsq : ∀ x6 : ℤ, x6 ≠ 0 → |x6| ≤ (6 : ℤ) * ↑K → ∃ r : ZMod p, (x6 : ZMod p) = r ^ (2 : ℕ))
    (x6 : ℤ) (h0 : x6 ≠ 0) (hsmall : |x6| ≤ (6 : ℤ) * ↑K) : IsSq (x6 : ZMod p) :=
  hsq x6 h0 hsmall

/-- Under the small-square condition, a non-square forces `6 K + 1 < p`. -/
lemma prime_gt_six_mul {p K : ℕ} [NeZero p]
    (hsq : ∀ x6 : ℤ, x6 ≠ 0 → |x6| ≤ (6 : ℤ) * ↑K → ∃ r : ZMod p, (x6 : ZMod p) = r ^ (2 : ℕ))
    (ν : ZMod p) (hν : ¬ ∃ r : ZMod p, ν = r ^ (2 : ℕ)) : 6 * K + 1 < p := by
  by_contra hle
  push Not at hle
  have hν0 : ν ≠ 0 := by
    intro h
    apply hν
    exact ⟨0, by rw [h]; norm_num⟩
  have hval0 : ν.val ≠ 0 := fun h => hν0 ((ZMod.val_eq_zero ν).mp h)
  have hval1 : 1 ≤ ν.val := Nat.pos_of_ne_zero hval0
  have hvalp : ν.val < p := ZMod.val_lt ν
  have hsmall : |((ν.val : ℕ) : ℤ)| ≤ (6 : ℤ) * ↑K := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    have h1 : (ν.val : ℤ) < (p : ℤ) := by exact_mod_cast hvalp
    have h6 : (p : ℤ) ≤ 6 * ↑K + 1 := by exact_mod_cast hle
    omega
  obtain ⟨r, hr⟩ := hsq ((ν.val : ℕ) : ℤ) (by exact_mod_cast hval0) hsmall
  apply hν
  refine ⟨r, ?_⟩
  rw [← hr, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Two grid points on the same vertical line that are collinear in the primitive
direction `(a, b)` with `a ≠ 0` coincide. -/
lemma eq_of_collinear_uu_eq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) (ν : ZMod p)
    (hν : ¬ ∃ r : ZMod p, ν = r ^ (2 : ℕ))
    (a : ℕ) (b : ℤ) (ha1 : 1 ≤ a) (X Y : Fin p × Fin (4 : ℕ))
    (h : (a : ℤ) * (vv ν X - vv ν Y) = b * (uu X - uu Y)) (hu : uu X = uu Y) : X = Y := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have ha0 : (a : ℤ) ≠ 0 := by omega
  have hv : vv ν X = vv ν Y := by
    have h1 : (a : ℤ) * (vv ν X - vv ν Y) = 0 := by rw [h, hu]; ring
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 ha0
    · linarith
  have hν0 : ν ≠ 0 := by
    intro h0
    apply hν
    exact ⟨0, by rw [h0]; norm_num⟩
  have hZ : ((X.1 : ℕ) : ZMod p) ^ (2 : ℕ) + ((X.2 : ℕ) : ZMod p) * ν =
      ((Y.1 : ℕ) : ZMod p) ^ (2 : ℕ) + ((Y.2 : ℕ) : ZMod p) * ν := by
    have hc : ((vv ν X : ℤ) : ZMod p) = ((vv ν Y : ℤ) : ZMod p) := by
      rw [hv]
    rwa [vv_cast, vv_cast] at hc
  have hX1 : ((X.1 : ℕ) : ZMod p) = ((Y.1 : ℕ) : ZMod p) := by
    rw [← uu_cast X, ← uu_cast Y, hu]
  rw [hX1] at hZ
  have hJ : ((X.2 : ℕ) : ZMod p) = ((Y.2 : ℕ) : ZMod p) := by
    have hmul : ((X.2 : ℕ) : ZMod p) * ν = ((Y.2 : ℕ) : ZMod p) * ν := by linear_combination hZ
    exact mul_right_cancel₀ hν0 hmul
  have hJ' : (X.2 : ℕ) = (Y.2 : ℕ) := by
    have hJ2 : (X.2 : ℕ) % p = (Y.2 : ℕ) % p := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hJ
    have hX2 : (X.2 : ℕ) < p := by have := X.2.isLt; omega
    have hY2 : (Y.2 : ℕ) < p := by have := Y.2.isLt; omega
    rw [Nat.mod_eq_of_lt hX2, Nat.mod_eq_of_lt hY2] at hJ2
    exact hJ2
  have hX1' : (X.1 : ℕ) = (Y.1 : ℕ) := by
    have : ((X.1 : ℕ) : ℤ) = ((Y.1 : ℕ) : ℤ) := hu
    exact_mod_cast this
  exact Prod.ext (Fin.ext hX1') (Fin.ext hJ')

/-- The main step: three collinear points of the four shifted parabolas, with the
second one in the middle in the first coordinate, force `(K + 2) * a < p`. -/
lemma key {p K : ℕ} (hp : Nat.Prime p) (hK : 1 ≤ K)
    (hsq : ∀ x6 : ℤ, x6 ≠ 0 → |x6| ≤ (6 : ℤ) * ↑K → ∃ r : ZMod p, (x6 : ZMod p) = r ^ (2 : ℕ))
    (ν : ZMod p) (hν : ¬ ∃ r : ZMod p, ν = r ^ (2 : ℕ))
    (P Q R : Fin p × Fin (4 : ℕ)) (a : ℕ) (b : ℤ)
    (hPQ : (a : ℤ) * (vv ν P - vv ν Q) = b * (uu P - uu Q))
    (hQR : (a : ℤ) * (vv ν Q - vv ν R) = b * (uu Q - uu R))
    (hPR : (a : ℤ) * (vv ν P - vv ν R) = b * (uu P - uu R))
    (h1 : uu P < uu Q) (h2 : uu Q < uu R)
    (ha1 : 1 ≤ a) (ha2 : a < p) (hcop : Nat.Coprime a b.natAbs) :
    (K + 2) * a < p := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hpK : 6 * K + 1 < p := prime_gt_six_mul hsq ν hν
  by_contra hge
  have hpa : (p : ℤ) ≤ ((K + 2) * a : ℕ) := by exact_mod_cast Nat.le_of_not_lt hge
  have hpa' : (p : ℤ) ≤ ((K : ℤ) + 2) * (a : ℤ) := by exact_mod_cast hpa
  have haZ : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha1
  have haZ0 : (a : ℤ) ≠ 0 := by omega
  have hcopZ : IsCoprime (a : ℤ) b := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact hcop
  obtain ⟨m1, hm1⟩ : ∃ m : ℤ, uu P - uu Q = (a : ℤ) * m := by
    have hd : (a : ℤ) ∣ b * (uu P - uu Q) := ⟨vv ν P - vv ν Q, hPQ.symm⟩
    exact hcopZ.dvd_of_dvd_mul_left hd
  obtain ⟨m2, hm2⟩ : ∃ m : ℤ, uu Q - uu R = (a : ℤ) * m := by
    have hd : (a : ℤ) ∣ b * (uu Q - uu R) := ⟨vv ν Q - vv ν R, hQR.symm⟩
    exact hcopZ.dvd_of_dvd_mul_left hd
  obtain ⟨m3, hm3⟩ : ∃ m : ℤ, uu P - uu R = (a : ℤ) * m := by
    have hd : (a : ℤ) ∣ b * (uu P - uu R) := ⟨vv ν P - vv ν R, hPR.symm⟩
    exact hcopZ.dvd_of_dvd_mul_left hd
  have hm3eq : m3 = m1 + m2 := by
    have hh : (a : ℤ) * m3 = (a : ℤ) * (m1 + m2) := by
      calc (a : ℤ) * m3 = uu P - uu R := hm3.symm
        _ = (uu P - uu Q) + (uu Q - uu R) := by ring
        _ = (a : ℤ) * m1 + (a : ℤ) * m2 := by rw [hm1, hm2]
        _ = (a : ℤ) * (m1 + m2) := by ring
    exact mul_left_cancel₀ haZ0 hh
  have hm1neg : m1 < 0 := by
    have : (a : ℤ) * m1 < 0 := by rw [← hm1]; linarith
    nlinarith
  have hm2neg : m2 < 0 := by
    have : (a : ℤ) * m2 < 0 := by rw [← hm2]; linarith
    nlinarith
  have hm3neg : m3 < 0 := by rw [hm3eq]; linarith
  have hm3bound : |m3| ≤ (K : ℤ) + 1 := by
    have habs : |(a : ℤ) * m3| ≤ (p : ℤ) - 1 := by
      rw [← hm3, abs_le]
      have hP := uu_bounds P
      have hR := uu_bounds R
      omega
    rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (a : ℤ))] at habs
    by_contra hc
    push Not at hc
    nlinarith
  have hsum : |m1| + |m2| = |m3| := by
    rw [abs_of_neg hm1neg, abs_of_neg hm2neg, abs_of_neg hm3neg, hm3eq]
    ring
  have hm1bound : |m1| ≤ (K : ℤ) + 1 := by
    have := hm3bound
    have := abs_nonneg m2
    omega
  have hm2bound : |m2| ≤ (K : ℤ) + 1 := by
    have := hm3bound
    have := abs_nonneg m1
    omega
  have hm1small : |m1| ≤ (6 : ℤ) * ↑K := by
    have : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
    linarith [hm1bound]
  have hm2small : |m2| ≤ (6 : ℤ) * ↑K := by
    have : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
    linarith [hm2bound]
  have hm3small : |m3| ≤ (6 : ℤ) * ↑K := by
    have : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
    linarith [hm3bound]
  have hv1 : vv ν P - vv ν Q = b * m1 := by
    have hh : (a : ℤ) * (vv ν P - vv ν Q) = (a : ℤ) * (b * m1) := by rw [hPQ, hm1]; ring
    exact mul_left_cancel₀ haZ0 hh
  have hv2 : vv ν Q - vv ν R = b * m2 := by
    have hh : (a : ℤ) * (vv ν Q - vv ν R) = (a : ℤ) * (b * m2) := by rw [hQR, hm2]; ring
    exact mul_left_cancel₀ haZ0 hh
  have hA : ((a : ℤ) : ZMod p) = (a : ZMod p) := by push_cast; rfl
  have hZ1 : ((m1 : ℤ) : ZMod p) * ((b : ZMod p) - (a : ZMod p) *
      (((P.1 : ℕ) : ZMod p) + ((Q.1 : ℕ) : ZMod p))) =
      (((P.2 : ℕ) : ZMod p) - ((Q.2 : ℕ) : ZMod p)) * ν := by
    have hc : ((vv ν P : ℤ) : ZMod p) - ((vv ν Q : ℤ) : ZMod p) =
        (b : ZMod p) * ((m1 : ℤ) : ZMod p) := by
      have h : ((vv ν P - vv ν Q : ℤ) : ZMod p) = ((b * m1 : ℤ) : ZMod p) := by rw [hv1]
      simpa only [Int.cast_sub, Int.cast_mul] using h
    rw [vv_cast, vv_cast] at hc
    have hu : ((uu P : ℤ) : ZMod p) - ((uu Q : ℤ) : ZMod p) =
        ((a : ℤ) : ZMod p) * ((m1 : ℤ) : ZMod p) := by
      have h : ((uu P - uu Q : ℤ) : ZMod p) = (((a : ℤ) * m1 : ℤ) : ZMod p) := by rw [hm1]
      simpa only [Int.cast_sub, Int.cast_mul] using h
    rw [uu_cast, uu_cast, hA] at hu
    linear_combination (((P.1 : ℕ) : ZMod p) + ((Q.1 : ℕ) : ZMod p)) * hu - hc
  have hZ2 : ((m2 : ℤ) : ZMod p) * ((b : ZMod p) - (a : ZMod p) *
      (((Q.1 : ℕ) : ZMod p) + ((R.1 : ℕ) : ZMod p))) =
      (((Q.2 : ℕ) : ZMod p) - ((R.2 : ℕ) : ZMod p)) * ν := by
    have hc : ((vv ν Q : ℤ) : ZMod p) - ((vv ν R : ℤ) : ZMod p) =
        (b : ZMod p) * ((m2 : ℤ) : ZMod p) := by
      have h : ((vv ν Q - vv ν R : ℤ) : ZMod p) = ((b * m2 : ℤ) : ZMod p) := by rw [hv2]
      simpa only [Int.cast_sub, Int.cast_mul] using h
    rw [vv_cast, vv_cast] at hc
    have hu : ((uu Q : ℤ) : ZMod p) - ((uu R : ℤ) : ZMod p) =
        ((a : ℤ) : ZMod p) * ((m2 : ℤ) : ZMod p) := by
      have h : ((uu Q - uu R : ℤ) : ZMod p) = (((a : ℤ) * m2 : ℤ) : ZMod p) := by rw [hm2]
      simpa only [Int.cast_sub, Int.cast_mul] using h
    rw [uu_cast, uu_cast, hA] at hu
    linear_combination (((Q.1 : ℕ) : ZMod p) + ((R.1 : ℕ) : ZMod p)) * hu - hc
  set D : ℤ := m1 * (jj Q - jj R) - m2 * (jj P - jj Q)
  have hDcast : ((D : ℤ) : ZMod p) = ((m1 : ℤ) : ZMod p) *
      (((Q.2 : ℕ) : ZMod p) - ((R.2 : ℕ) : ZMod p)) -
      ((m2 : ℤ) : ZMod p) * (((P.2 : ℕ) : ZMod p) - ((Q.2 : ℕ) : ZMod p)) := by
    unfold D; push_cast; simp only [jj_cast]
  have hcomb : (a : ZMod p) ^ (2 : ℕ) * ((m1 : ℤ) : ZMod p) * ((m2 : ℤ) : ZMod p) *
      ((m3 : ℤ) : ZMod p) = ((D : ℤ) : ZMod p) * ν := by
    have hu3 : ((uu P : ℤ) : ZMod p) - ((uu R : ℤ) : ZMod p) =
        ((a : ℤ) : ZMod p) * ((m3 : ℤ) : ZMod p) := by
      have h : ((uu P - uu R : ℤ) : ZMod p) = (((a : ℤ) * m3 : ℤ) : ZMod p) := by rw [hm3]
      simpa only [Int.cast_sub, Int.cast_mul] using h
    rw [uu_cast, uu_cast, hA] at hu3
    rw [hDcast]
    linear_combination ((m1 : ℤ) : ZMod p) * hZ2 - ((m2 : ℤ) : ZMod p) * hZ1 -
      ((m1 : ℤ) : ZMod p) * ((m2 : ℤ) : ZMod p) * (a : ZMod p) * hu3
  have hDbound : |D| ≤ (6 : ℤ) * ↑K := by
    have hqa : |jj Q - jj R| ≤ 3 := by
      rw [abs_le]
      have := jj_bounds Q; have := jj_bounds R
      omega
    have hpb : |jj P - jj Q| ≤ 3 := by
      rw [abs_le]
      have := jj_bounds P; have := jj_bounds Q
      omega
    have e1 : |m1 * (jj Q - jj R)| ≤ 3 * |m1| := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left hqa (abs_nonneg m1)
      linarith
    have e2 : |m2 * (jj P - jj Q)| ≤ 3 * |m2| := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left hpb (abs_nonneg m2)
      linarith
    have htri : |D| ≤ |m1 * (jj Q - jj R)| + |m2 * (jj P - jj Q)| := by
      unfold D; exact abs_sub _ _
    have : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
    have hsum' : |m1| + |m2| ≤ (K : ℤ) + 1 := by rw [hsum]; exact hm3bound
    linarith
  have hsqL : IsSq ((a : ZMod p) ^ (2 : ℕ) * ((m1 : ℤ) : ZMod p) * ((m2 : ℤ) : ZMod p) *
      ((m3 : ℤ) : ZMod p)) :=
    isSq_mul (isSq_mul (isSq_mul (isSq_sq _) (isSq_of_int hsq m1 (by omega) hm1small))
      (isSq_of_int hsq m2 (by omega) hm2small)) (isSq_of_int hsq m3 (by omega) hm3small)
  rw [hcomb] at hsqL
  by_cases hD : ((D : ℤ) : ZMod p) = 0
  · have hne : (a : ZMod p) ^ (2 : ℕ) * ((m1 : ℤ) : ZMod p) * ((m2 : ℤ) : ZMod p) *
        ((m3 : ℤ) : ZMod p) ≠ 0 := by
      have hA0 : (a : ZMod p) ≠ 0 := by
        intro hz
        rw [ZMod.natCast_eq_zero_iff] at hz
        have := Nat.le_of_dvd ha1 hz
        omega
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hA0) ?_) ?_) ?_
      · exact intCast_ne_zero_of_abs_lt (by omega) (by
          have := hm1bound; have : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
          have := hpK; omega)
      · exact intCast_ne_zero_of_abs_lt (by omega) (by
          have := hm2bound; have : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
          have := hpK; omega)
      · exact intCast_ne_zero_of_abs_lt (by omega) (by
          have := hm3bound; have : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
          have := hpK; omega)
    exact hne (by rw [hD, zero_mul] at hcomb; exact hcomb)
  · have hDne : D ≠ 0 := by
      intro h0
      apply hD
      rw [h0]; simp
    have hDsq : IsSq ((D : ℤ) : ZMod p) := isSq_of_int hsq D hDne hDbound
    exact hν (isSq_of_mul_of_isSq hsqL hDsq hD)

end Conjectures.Cuts.Taskdb905b35c4732011f9e6b3f4_aux

open Conjectures.Cuts.Taskdb905b35c4732011f9e6b3f4_aux

theorem Conjectures.Cuts.Taskdb905b35c4732011f9e6b3f4 :
  ∀ (x1 x2 : ℕ),   Nat.Prime x1 →     (3 : ℕ) < x1 →       (1 : ℕ) ≤ x2 →         (∀ (x6 : ℤ), x6 ≠ (0 : ℤ) → |x6| ≤ (6 : ℤ) * ↑x2 → ∃ (x9 : ZMod x1), ↑x6 = x9 ^ (2 : ℕ)) →           ∀ (x7 : ZMod x1),             (¬∃ (x8 : ZMod x1), x7 = x8 ^ (2 : ℕ)) →               have x9 : Fin x1 × Fin (4 : ℕ) → ℤ := fun (x9 : Fin x1 × Fin (4 : ℕ)) => ↑↑x9.1;               have x10 : Fin x1 × Fin (4 : ℕ) → ℤ := fun (x10 : Fin x1 × Fin (4 : ℕ)) => ↑(↑↑x10.1 ^ (2 : ℕ) + ↑↑x10.2 * x7).val;               ∀ (x11 x12 x13 : Fin x1 × Fin (4 : ℕ)), x11 ≠ x12 → x11 ≠ x13 → x12 ≠ x13 → ∀ (x17 : ℕ) (x18 : ℤ), (1 : ℕ) ≤ x17 → x17 < x1 → |x18| < ↑x1 → x17.Coprime x18.natAbs → ↑x17 * (x10 x12 - x10 x11) = x18 * (x9 x12 - x9 x11) → ↑x17 * (x10 x13 - x10 x11) = x18 * (x9 x13 - x9 x11) → (x2 + (2 : ℕ)) * x17 < x1 := by
  intro x1 x2 hp hp3 hK hsq x7 hν x9 x10 x11 x12 x13 hne12 hne13 hne23 x17 x18 ha1 ha2 hb hcop e1 e2
  have hx9 : ∀ P, x9 P = uu P := fun _ => rfl
  have hx10 : ∀ P, x10 P = vv x7 P := fun _ => rfl
  have e12 : (x17 : ℤ) * (vv x7 x12 - vv x7 x11) = x18 * (uu x12 - uu x11) := by
    have h := e1
    rw [hx10, hx10, hx9, hx9] at h
    exact h
  have e13 : (x17 : ℤ) * (vv x7 x13 - vv x7 x11) = x18 * (uu x13 - uu x11) := by
    have h := e2
    rw [hx10, hx10, hx9, hx9] at h
    exact h
  have e21 : (x17 : ℤ) * (vv x7 x11 - vv x7 x12) = x18 * (uu x11 - uu x12) := by
    linear_combination -e12
  have e31 : (x17 : ℤ) * (vv x7 x11 - vv x7 x13) = x18 * (uu x11 - uu x13) := by
    linear_combination -e13
  have e23 : (x17 : ℤ) * (vv x7 x13 - vv x7 x12) = x18 * (uu x13 - uu x12) := by
    linear_combination e13 - e12
  have e32 : (x17 : ℤ) * (vv x7 x12 - vv x7 x13) = x18 * (uu x12 - uu x13) := by
    linear_combination -e23
  have hu12 : uu x11 ≠ uu x12 := fun h =>
    hne12 (eq_of_collinear_uu_eq hp hp3 x7 hν x17 x18 ha1 x11 x12 e21 h)
  have hu13 : uu x11 ≠ uu x13 := fun h =>
    hne13 (eq_of_collinear_uu_eq hp hp3 x7 hν x17 x18 ha1 x11 x13 e31 h)
  have hu23 : uu x12 ≠ uu x13 := fun h =>
    hne23 (eq_of_collinear_uu_eq hp hp3 x7 hν x17 x18 ha1 x12 x13 e32 h)
  have hsort : (uu x11 < uu x12 ∧ uu x12 < uu x13) ∨ (uu x11 < uu x13 ∧ uu x13 < uu x12) ∨
      (uu x12 < uu x11 ∧ uu x11 < uu x13) ∨ (uu x12 < uu x13 ∧ uu x13 < uu x11) ∨
      (uu x13 < uu x11 ∧ uu x11 < uu x12) ∨ (uu x13 < uu x12 ∧ uu x12 < uu x11) := by
    rcases lt_trichotomy (uu x11) (uu x12) with h | h | h
    · rcases lt_trichotomy (uu x12) (uu x13) with h' | h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact absurd h' hu23
      · rcases lt_trichotomy (uu x11) (uu x13) with h'' | h'' | h''
        · exact Or.inr (Or.inl ⟨h'', h'⟩)
        · exact absurd h'' hu13
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h'', h⟩))))
    · exact absurd h hu12
    · rcases lt_trichotomy (uu x11) (uu x13) with h' | h' | h'
      · exact Or.inr (Or.inr (Or.inl ⟨h, h'⟩))
      · exact absurd h' hu13
      · rcases lt_trichotomy (uu x12) (uu x13) with h'' | h'' | h''
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h'', h'⟩)))
        · exact absurd h'' hu23
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h'', h⟩))))
  rcases hsort with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact key hp hK hsq x7 hν x11 x12 x13 x17 x18 e21 e32 e31 h h' ha1 ha2 hcop
  · exact key hp hK hsq x7 hν x11 x13 x12 x17 x18 e31 e23 e21 h h' ha1 ha2 hcop
  · exact key hp hK hsq x7 hν x12 x11 x13 x17 x18 e12 e31 e32 h h' ha1 ha2 hcop
  · exact key hp hK hsq x7 hν x12 x13 x11 x17 x18 e32 e13 e12 h h' ha1 ha2 hcop
  · exact key hp hK hsq x7 hν x13 x11 x12 x17 x18 e13 e21 e23 h h' ha1 ha2 hcop
  · exact key hp hK hsq x7 hν x13 x12 x11 x17 x18 e23 e12 e13 h h' ha1 ha2 hcop
