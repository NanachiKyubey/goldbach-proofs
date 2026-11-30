import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LinnikArcGeometry

theorem dirichlet_real_cutoff (α X : ℝ) (hX : 1 ≤ X) :
    ∃ r : ℚ, r.den ≤ ⌊X⌋₊ ∧ (r.den : ℝ) ≤ X ∧
      |α - (r : ℝ)| ≤ 1 / ((r.den : ℝ) * X) ∧
      |α - (r : ℝ)| ≤ 1 / ((r.den : ℝ) * (⌊X⌋₊ : ℝ)) := by
  have hn : 0 < ⌊X⌋₊ := Nat.floor_pos.mpr hX
  obtain ⟨r, hr, hrd⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn
  have hd : 0 ≤ (r.den : ℝ) := Nat.cast_nonneg _
  have hf : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  refine ⟨r, hrd, (Nat.cast_le.mpr hrd).trans hf, ?_, ?_⟩
  · exact hr.trans (one_div_le_one_div_of_le (by positivity)
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one X).le hd))
  · exact hr.trans (one_div_le_one_div_of_le (by positivity)
      (by
        rw [mul_comm (r.den : ℝ)]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd))

theorem dirichlet_sqrt (α Y : ℝ) (hY : 1 ≤ Y) :
    ∃ r : ℚ, r.den ≤ ⌊(23/10 : ℝ) * Real.sqrt Y⌋₊ ∧
      (r.den : ℝ) ≤ (23/10 : ℝ) * Real.sqrt Y ∧
      |α - (r : ℝ)| ≤ 1 / ((r.den : ℝ) * ((23/10 : ℝ) * Real.sqrt Y)) ∧
      |α - (r : ℝ)| ≤ 1 / ((r.den : ℝ) * (⌊(23/10 : ℝ) * Real.sqrt Y⌋₊ : ℝ)) := by
  have hy := Real.sqrt_le_sqrt hY
  rw [Real.sqrt_one] at hy
  exact dirichlet_real_cutoff _ _ (by linarith)

theorem fraction_separation {a b : ℤ} {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (h : (a : ℝ) / (q : ℝ) ≠ (b : ℝ) / (r : ℝ)) :
    1 / ((q : ℝ) * (r : ℝ)) ≤ |(a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ)| := by
  have hqR : (0 : ℝ) < q := by positivity
  have hrR : (0 : ℝ) < r := by positivity
  have hx : (a * (r : ℤ) - b * (q : ℤ)) ≠ 0 := by
    intro hz
    apply h
    apply (div_eq_div_iff hqR.ne' hrR.ne').mpr
    exact_mod_cast sub_eq_zero.mp hz
  have hxI : (1 : ℤ) ≤ |a * (r : ℤ) - b * (q : ℤ)| := by
    have hp := abs_pos.mpr hx
    omega
  have hxR : (1 : ℝ) ≤ |(a : ℝ) * (r : ℝ) - (b : ℝ) * (q : ℝ)| := by exact_mod_cast hxI
  rw [div_sub_div _ _ hqR.ne' hrR.ne', abs_div, abs_of_pos (mul_pos hqR hrR)]
  exact div_le_div_of_nonneg_right (by simpa only [mul_comm (q : ℝ)] using hxR) (mul_pos hqR hrR).le

theorem rat_separation {r s : ℚ} (h : r ≠ s) :
    1 / ((r.den : ℝ) * (s.den : ℝ)) ≤ |(r : ℝ) - (s : ℝ)| := by
  have hR : (r : ℝ) ≠ (s : ℝ) := by exact_mod_cast h
  rw [Rat.cast_def r, Rat.cast_def s] at hR ⊢
  exact fraction_separation r.pos s.pos hR

theorem core_nonoverlap {r s : ℚ} {α Q R : ℝ}
    (hr : (r.den : ℝ) ≤ Q) (hs : (s.den : ℝ) ≤ Q)
    (hR : 0 ≤ R) (hsep : 2 * R * Q < 1)
    (har : |α - (r : ℝ)| ≤ R / (r.den : ℝ))
    (has : |α - (s : ℝ)| ≤ R / (s.den : ℝ)) : r = s := by
  by_contra! hh
  have hp : (0 : ℝ) < (r.den : ℝ) * (s.den : ℝ) := by
    exact mul_pos (Nat.cast_pos.mpr r.pos) (Nat.cast_pos.mpr s.pos)
  have he : |(r : ℝ) - (s : ℝ)| ≤ R / (r.den : ℝ) + R / (s.den : ℝ) := by
    have ht := abs_sub_le (r : ℝ) α (s : ℝ)
    rw [abs_sub_comm (r : ℝ) α] at ht
    exact ht.trans (add_le_add har has)
  have hstep := (div_le_iff₀ hp).mp ((rat_separation hh).trans he)
  have hh' : (R / (r.den : ℝ) + R / (s.den : ℝ)) *
      ((r.den : ℝ) * (s.den : ℝ)) = R * ((r.den : ℝ) + (s.den : ℝ)) := by
    have hqR : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
    have hsR : (0 : ℝ) < s.den := Nat.cast_pos.mpr s.pos
    field_simp
    ring
  have hle : R * ((r.den : ℝ) + (s.den : ℝ)) ≤ 2 * R * Q := by
    calc
      _ ≤ R * (Q + Q) := mul_le_mul_of_nonneg_left (add_le_add hr hs) hR
      _ = _ := by ring
  exact (not_lt_of_ge (hstep |>.trans_eq hh' |>.trans hle)) hsep


theorem core_nonoverlap_quarter {r s : ℚ} {α Q : ℝ} (hQ : 0 < Q)
    (hr : (r.den : ℝ) ≤ Q) (hs : (s.den : ℝ) ≤ Q)
    (har : |α - (r : ℝ)| ≤ 1 / (4 * (r.den : ℝ) * Q))
    (has : |α - (s : ℝ)| ≤ 1 / (4 * (s.den : ℝ) * Q)) : r = s := by
  have hconv (d : ℕ) : 1 / (4 * (d : ℝ) * Q) = (1 / (4 * Q)) / (d : ℝ) := by
    rw [div_div]
    congr 1
    ring
  refine core_nonoverlap hr hs (R := 1 / (4*Q)) (by positivity) ?_
    ((hconv r.den) ▸ har) ((hconv s.den) ▸ has)
  have hcancel : 2 * (1 / (4 * Q)) * Q = (1 / 2 : ℝ) := by
    field_simp
    ring
  rw [hcancel]
  norm_num

theorem global_core_nonoverlap {r s : ℚ} {α N : ℝ} (hN : 0 < N)
    (hr : (r.den : ℝ) ≤ 25 * N ^ (1/4 : ℝ))
    (hs : (s.den : ℝ) ≤ 25 * N ^ (1/4 : ℝ))
    (har : |α - (r : ℝ)| ≤ 1 / (4 * (r.den : ℝ) * (25 * N ^ (1/4 : ℝ))))
    (has : |α - (s : ℝ)| ≤ 1 / (4 * (s.den : ℝ) * (25 * N ^ (1/4 : ℝ)))) :
    r = s := core_nonoverlap_quarter (by positivity) hr hs har has

theorem dirichlet_sqrt_reduced (α Y : ℝ) (hY : 1 ≤ Y) :
    ∃ (a : ℤ) (q : ℕ), 0 < q ∧ a.natAbs.Coprime q ∧
      q ≤ ⌊(23/10 : ℝ) * Real.sqrt Y⌋₊ ∧
      (q : ℝ) ≤ (23/10 : ℝ) * Real.sqrt Y ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * ((23/10 : ℝ) * Real.sqrt Y)) ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (⌊(23/10 : ℝ) * Real.sqrt Y⌋₊ : ℝ)) := by
  obtain ⟨r, hfloor, hcut, hstrong, hweak⟩ := dirichlet_sqrt α Y hY
  rw [Rat.cast_def] at hstrong hweak
  exact ⟨r.num, r.den, r.pos, r.reduced, hfloor, hcut, hstrong, hweak⟩

theorem cross_arc_nonoverlap {r s : ℚ} {α R S : ℝ}
    (hsep : R * (s.den : ℝ) + S * (r.den : ℝ) < 1)
    (har : |α - (r : ℝ)| ≤ R / (r.den : ℝ))
    (has : |α - (s : ℝ)| ≤ S / (s.den : ℝ)) : r = s := by
  by_contra! hh
  have hqR : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hsR : (0 : ℝ) < s.den := Nat.cast_pos.mpr s.pos
  have he : |(r : ℝ) - (s : ℝ)| ≤ R / (r.den : ℝ) + S / (s.den : ℝ) := by
    have ht := abs_sub_le (r : ℝ) α (s : ℝ)
    rw [abs_sub_comm (r : ℝ) α] at ht
    exact ht.trans (add_le_add har has)
  have hstep := (div_le_iff₀ (mul_pos hqR hsR)).mp ((rat_separation hh).trans he)
  have hh' : (R / (r.den : ℝ) + S / (s.den : ℝ)) *
      ((r.den : ℝ) * (s.den : ℝ)) = R * (s.den : ℝ) + S * (r.den : ℝ) := by
    field_simp
  exact (not_lt_of_ge (hstep.trans_eq hh')) hsep

/-- If the Dirichlet approximation also has small denominator, the only possible
global core at that point is the core centred at this very approximation. -/
theorem dirichlet_core_coincidence {r s : ℚ} {α D Q : ℝ} (hQ : 0 < Q)
    (hD : 0 < D) (hDQ : 2 * Q ≤ D)
    (hr : (r.den : ℝ) ≤ Q) (hs : (s.den : ℝ) ≤ Q)
    (har : |α - (r : ℝ)| ≤ 1 / ((r.den : ℝ) * D))
    (has : |α - (s : ℝ)| ≤ 1 / (4 * (s.den : ℝ) * Q)) : r = s := by
  have hr' : |α - (r : ℝ)| ≤ (1 / D) / (r.den : ℝ) := by
    simpa only [div_div, mul_comm D] using har
  have hs' : |α - (s : ℝ)| ≤ (1 / (4 * Q)) / (s.den : ℝ) := by
    rw [div_div, show 4 * Q * (s.den : ℝ) = 4 * (s.den : ℝ) * Q by ring]
    exact has
  refine cross_arc_nonoverlap ?_ hr' hs'
  have h1 : (1 / D) * (s.den : ℝ) ≤ 1/2 := by
    rw [one_div_mul_eq_div, div_le_iff₀ hD]
    linarith
  have h2 : (1 / (4*Q)) * (r.den : ℝ) ≤ 1/4 := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : 0 < 4*Q)]
    linarith
  linarith

end LinnikArcGeometry

#print axioms LinnikArcGeometry.dirichlet_sqrt
#print axioms LinnikArcGeometry.global_core_nonoverlap
