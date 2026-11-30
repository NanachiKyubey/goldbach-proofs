import Mathlib

/-!
Cut lemma (premise 1/2) of L-no-three-in-line-cut-a170b4306e907bbdba787103,
route: prove-a-uniform-net-gain.

Statement: for `0 < x1` and any `x2 : ℤ`, with `g = gcd x1 |x2|`, `a = x1 / g` and
`b = x2 / g`, the pair `(a, b)` is primitive (`0 < a`, `a` coprime to `|b|`), `(x1, x2)`
is `g` times `(a, b)`, and a point `(y, z)` with `0 < y < x1` lies on the line of
direction `(x2, x1)` through the origin exactly when `(y, z) = k • (a, b)` for some
`1 ≤ k < g`.

Method.  Positivity and the factorisation come from `Nat.gcd_dvd_left`,
`Nat.gcd_dvd_right`, `Nat.mul_div_cancel'` and `Int.mul_ediv_cancel'`; coprimality is
`Nat.coprime_div_gcd_div_gcd` after reading `|b| = |x2| / g` off the factorisation
`x2 = g * b` (with `Int.natAbs_mul` and `Nat.eq_div_of_mul_eq_right`).  For the
equivalence, cancel `g` (resp. `a`) in the integer relation, take absolute values to
get `a ∣ y * |b|`, and use coprimality to split off `a ∣ y`; the bounds on `k` follow
from `0 < y < x1 = g * a` and `0 < a`.  The converse is `ring` on the factorisations.

Adapted from the accepted cut proof Conjectures.Cuts.Task5582214e939dcac22ea2877e
(gcd normalisation of a direction to a primitive pair), same Mathlib toolbox.
-/

theorem Conjectures.Cuts.Task6398aebf7a13c30fcf5de89a :
  ∀ (x1 : ℕ) (x2 : ℤ),   (0 : ℕ) < x1 →     have x4 : ℕ := x1.gcd x2.natAbs;     have x5 : ℕ := x1 / x4;     have x6 : ℤ := x2 / ↑x4;     (0 : ℕ) < x5 ∧ x5.Coprime x6.natAbs ∧ x1 = x4 * x5 ∧ x2 = ↑x4 * x6 ∧ ∀ (x7 : ℕ) (x8 : ℤ), (0 : ℕ) < x7 → x7 < x1 → (↑x1 * x8 = ↑x7 * x2 ↔ ∃ (x11 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 < x4 ∧ x7 = x11 * x5 ∧ x8 = ↑x11 * x6) := by
  intro x1 x2 hx1
  dsimp only
  set g : ℕ := x1.gcd x2.natAbs with hg
  set a : ℕ := x1 / g with ha
  set b : ℤ := x2 / (g : ℤ) with hb
  have hg_pos : 0 < g := by
    rw [hg]
    exact Nat.gcd_pos_of_pos_left x2.natAbs hx1
  have hg_ne : g ≠ 0 := hg_pos.ne'
  have hg1 : g ∣ x1 := by
    rw [hg]
    exact Nat.gcd_dvd_left x1 x2.natAbs
  have hg2 : g ∣ x2.natAbs := by
    rw [hg]
    exact Nat.gcd_dvd_right x1 x2.natAbs
  have hx1_eq : x1 = g * a := by
    have h := Nat.mul_div_cancel' hg1
    rw [← ha] at h
    exact h.symm
  have hgx1 : (g : ℤ) * (a : ℤ) = (x1 : ℤ) := by
    exact_mod_cast hx1_eq.symm
  have hb_eq : x2 = (g : ℤ) * b := by
    have hgz : (g : ℤ) ∣ x2 := Int.ofNat_dvd_left.mpr hg2
    have h := Int.mul_ediv_cancel' hgz
    rw [← hb] at h
    exact h.symm
  have ha_pos : 0 < a := by
    rw [ha]
    exact Nat.div_pos (Nat.le_of_dvd hx1 hg1) hg_pos
  have hb_abs : b.natAbs = x2.natAbs / g := by
    have hmul : g * b.natAbs = x2.natAbs := by
      have h1 := congrArg Int.natAbs hb_eq
      simpa [Int.natAbs_mul] using h1.symm
    exact Nat.eq_div_of_mul_eq_right hg_ne hmul
  have hcop : a.Coprime b.natAbs := by
    rw [hb_abs, ha, hg]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  refine ⟨ha_pos, hcop, hx1_eq, hb_eq, ?_⟩
  intro y z hy hylt
  constructor
  · intro h
    have hred : (a : ℤ) * z = (y : ℤ) * b := by
      have h2 : (g : ℤ) * ((a : ℤ) * z) = (g : ℤ) * ((y : ℤ) * b) := by
        calc (g : ℤ) * ((a : ℤ) * z) = ((g : ℤ) * (a : ℤ)) * z := by ring
          _ = (x1 : ℤ) * z := by rw [hgx1]
          _ = (y : ℤ) * x2 := h
          _ = (y : ℤ) * ((g : ℤ) * b) := by rw [hb_eq]
          _ = (g : ℤ) * ((y : ℤ) * b) := by ring
      exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hg_ne) h2
    have hna : a * z.natAbs = y * b.natAbs := by
      have h1 := congrArg Int.natAbs hred
      simpa [Int.natAbs_mul] using h1
    have hdvd : a ∣ y * b.natAbs := ⟨z.natAbs, hna.symm⟩
    have hdvd_y : a ∣ y := hcop.dvd_of_dvd_mul_right hdvd
    obtain ⟨k, hk⟩ := hdvd_y
    have hyz : (y : ℤ) = ((a * k : ℕ) : ℤ) := by rw [hk]
    have hz : z = (k : ℤ) * b := by
      apply mul_left_cancel₀ (Int.ofNat_ne_zero.mpr ha_pos.ne')
      calc (a : ℤ) * z = (y : ℤ) * b := hred
        _ = ((a * k : ℕ) : ℤ) * b := by rw [hyz]
        _ = (a : ℤ) * ((k : ℤ) * b) := by push_cast; ring
    have hkpos : 1 ≤ k := by
      have hkne : k ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hk
        omega
      exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero hkne)
    have hklt : k < g := by
      have hlt : a * k < a * g := by
        calc a * k = y := hk.symm
          _ < x1 := hylt
          _ = g * a := hx1_eq
          _ = a * g := mul_comm g a
      exact Nat.lt_of_mul_lt_mul_left hlt
    exact ⟨k, hkpos, hklt, by rw [hk, mul_comm], hz⟩
  · rintro ⟨k, _hk1, _hk2, hyk, hzk⟩
    have hyz : (y : ℤ) = (k : ℤ) * (a : ℤ) := by
      rw [hyk]
      push_cast
      ring
    rw [← hgx1, hzk, hyz, hb_eq]
    ring
