import Mathlib

/-! Simultaneous Dirichlet approximation for complex characters of a finite group. -/

namespace Goldbach.Bogolyubov
open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A Bohr neighbourhood in the chordal metric on the unit circle. -/
def InBohr (F : Finset (AddChar G ℂ)) (ρ : ℝ) (x : G) : Prop :=
  ∀ χ ∈ F, ‖χ x - 1‖ ≤ ρ

private noncomputable def phaseBox (q : ℕ) (hq : 0 < q) (z : ℂ) : Fin (8 * q) :=
  ⟨⌊(z.arg + 4) * q⌋₊, by
    have ha := abs_le.mp (Complex.abs_arg_le_pi z)
    have hπ := Real.pi_lt_four
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    apply (Nat.floor_lt (mul_nonneg (by linarith) (Nat.cast_nonneg _) : 0 ≤ (z.arg + 4) * q)).2
    push_cast
    nlinarith [mul_pos (show 0 < 4 - z.arg by linarith) hq']⟩

private lemma phaseBox_close {q : ℕ} (hq : 0 < q) {z w : ℂ}
    (h : phaseBox q hq z = phaseBox q hq w) :
    |z.arg - w.arg| * q ≤ 1 := by
  have hπ := Real.pi_lt_four
  have hz := abs_le.mp (Complex.abs_arg_le_pi z)
  have hw := abs_le.mp (Complex.abs_arg_le_pi w)
  have e := congrArg Fin.val h
  change ⌊(z.arg + 4) * q⌋₊ = ⌊(w.arg + 4) * q⌋₊ at e
  have h₁ := Nat.floor_le (show 0 ≤ (z.arg + 4) * q by exact mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have h₂ := Nat.floor_le (show 0 ≤ (w.arg + 4) * q by exact mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have h₃ := Nat.sub_one_lt_floor ((z.arg + 4) * q)
  have h₄ := Nat.sub_one_lt_floor ((w.arg + 4) * q)
  rw [e] at h₁ h₃
  rw [← abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q), ← abs_mul, abs_le]
  constructor <;> linarith

private lemma phase_formula (χ : AddChar G ℂ) (x : G) :
    Complex.exp (Complex.I * (χ x).arg) = χ x := by
  simpa [mul_comm] using Complex.norm_mul_exp_arg_mul_I (χ x)

/-- The exact pigeonhole condition. The loss of eight comes from parametrizing the
unit circle by an interval of length less than eight. -/
theorem dirichlet_bohr (F : Finset (AddChar G ℂ)) {q : ℕ} (hq : 0 < q)
    (hcard : (8 * q) ^ F.card < Fintype.card G) :
    ∃ d : G, d ≠ 0 ∧ ∀ j : ℤ, InBohr F (|(j : ℝ)| / (q : ℝ)) (j • d) := by
  classical
  let box (x : G) (χ : F) := phaseBox q hq (χ.val x)
  have hc : Fintype.card (F → Fin (8 * q)) < Fintype.card G := by simpa using hcard
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt box hc
  refine ⟨x - y, sub_ne_zero.mpr hxy, ?_⟩
  intro j χ hχ
  have hab := phaseBox_close hq (congrFun he ⟨χ, hχ⟩)
  change |(χ x).arg - (χ y).arg| * q ≤ 1 at hab
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hphase : χ (j • (x - y)) =
      Complex.exp (Complex.I * ((j : ℝ) * ((χ x).arg - (χ y).arg) : ℝ)) := by
    rw [AddChar.map_zsmul_eq_zpow, AddChar.map_sub_eq_div]
    conv_lhs => rw [← phase_formula χ x, ← phase_formula χ y, ← Complex.exp_sub, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [hphase]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, le_div_iff₀ hq', mul_assoc]
  simpa using mul_le_mul_of_nonneg_left hab (abs_nonneg (j : ℝ))

/-- Rounding the length costs at most one step. The statement works also for rank zero,
a trivial group, and a modulus with small prime factors. -/
theorem bohr_progression (F : Finset (AddChar G ℂ)) {K : ℕ} (hK : 0 < K) :
    ∃ (d : G) (L : ℕ), (L = 0 ∨ d ≠ 0) ∧
      (∀ j : ℤ, |j| ≤ (L : ℤ) → InBohr F (1 / (K : ℝ)) (j • d)) ∧
      Fintype.card G ≤ (8 * K * (L + 1)) ^ (F.card + 1) := by
  classical
  let P (n : ℕ) := Fintype.card G ≤ (8 * K * (n + 1)) ^ (F.card + 1)
  have hex : ∃ n, P n := by
    refine ⟨Fintype.card G, ?_⟩
    exact (show Fintype.card G ≤ 8 * K * (Fintype.card G + 1) by nlinarith).trans
      (Nat.le_self_pow (by omega) _)
  let L := Nat.find hex
  have hL : P L := Nat.find_spec hex
  by_cases h₀ : L = 0
  · refine ⟨0, L, Or.inl h₀, ?_, hL⟩
    intro j _ χ _
    simp
  have hlt : (8 * K * L) ^ (F.card + 1) < Fintype.card G := by
    have hh := Nat.find_min hex (show L - 1 < L by omega)
    have hpred : L - 1 + 1 = L := by omega
    simpa [P, hpred] using hh
  have hq : 0 < K * L := Nat.mul_pos hK (Nat.pos_of_ne_zero h₀)
  have hc : (8 * (K * L)) ^ F.card < Fintype.card G := by
    rw [← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)) hlt
  obtain ⟨d, hd, hj⟩ := dirichlet_bohr F hq hc
  refine ⟨d, L, Or.inr hd, ?_, hL⟩
  intro j hjL χ hχ
  refine (hj j χ hχ).trans ?_
  have hh : |(j : ℝ)| ≤ (L : ℝ) := by exact_mod_cast hjL
  rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]

end Goldbach.Bogolyubov
