import Goldbach.DoubleSieve5ChambersAuxMass

/-! Outward integer rounding and the lower mass of an exact moment row. -/

namespace Goldbach.DS5Chambers

open Finset MeasureTheory
open scoped Classical

noncomputable section

theorem floorDiv_le {a b : ℕ} (hb : 0 < b) : (a / b : ℕ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

theorem le_ceilDiv {a b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ ceilDiv a b := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have he := Nat.mod_add_div (a + b - 1) b
  have hm := Nat.mod_lt (a + b - 1) hb
  exact_mod_cast (show a ≤ ceilDiv a b * b by rw [ceilDiv, mul_comm]; omega)

theorem multiplicity_pos (cells : List ℕ) : 0 < multiplicity cells := by
  apply List.prod_pos
  intro a ha
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  exact Nat.factorial_pos _

private theorem zipIdx_eq_ofFn (cells : List ℕ) :
    cells.zipIdx = List.ofFn fun i : Fin cells.length => (cells[i.val], i.val) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- Exactness of the common-denominator volume and first moments for the
particular measure carried by a row. -/
def Moments.Exact {α : Type*} [MeasurableSpace α] {k : ℕ}
    (m : Moments) (μ : Measure α) (u : Fin k → α → ℝ) : Prop :=
  0 < m.denominator ∧
    μ.real Set.univ = (m.volume : ℝ) / m.denominator ∧
    ∀ i, (∫ x, u i x ∂μ) = (m.first.getD i.val 0 : ℝ) / m.denominator

/-- The natural-number lower price bound for a single piece, in the same
eliminated-coordinate measure used for the upper bound. -/
theorem massLower_sound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (H : ℕ) (cells : List ℕ) (m : Moments)
    {u : Fin cells.length → α → ℝ} (hm : m.Exact μ u) (hv : 0 < m.volume)
    (hb : ∀ i : Fin cells.length, 0 < cells[i.val])
    (hu : ∀ᵐ x ∂μ, ∀ i, 0 ≤ u i x)
    (hi : ∀ i, Integrable (u i) μ)
    (hd : Integrable (fun x => reciprocal (fun i : Fin cells.length => (cells[i.val] : ℝ))
      (fun i => u i x)) μ) :
    (massLower H cells m : ℝ) / momentScale ≤
      (H : ℝ) / multiplicity cells *
        ∫ x, reciprocal (fun i : Fin cells.length => (cells[i.val] : ℝ)) (fun i => u i x) ∂μ := by
  let b := fun i : Fin cells.length => (cells[i.val] : ℝ)
  let p := fun i : Fin cells.length => (m.first.getD i.val 0 : ℝ)
  let V : ℝ := m.volume
  let D : ℝ := m.denominator
  let w := fun i => p i / V
  have hVp : 0 < V := Nat.cast_pos.mpr hv
  have hDp : 0 < D := Nat.cast_pos.mpr hm.1
  have hw (i : Fin cells.length) : 0 ≤ w i := by dsimp [w, p]; positivity
  have hpos (i : Fin cells.length) : 0 < b i + w i :=
    add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (hb i)) (hw i)
  have hc (i : Fin cells.length) : (∫ x, u i x ∂μ) = μ.real Set.univ * w i := by
    rw [hm.2.2, hm.2.1]
    change p i / D = V / D * (p i / V)
    field_simp
  have h := integral_reciprocal_lower μ
    (hu.mono fun _ hx i => add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (hb i)) (hx i))
    hpos hi hd hc
  let f := (cells.zipIdx.map fun (b, i) => b * m.volume + m.first.getD i 0).prod
  have hfp : 0 < f := by
    dsimp [f]
    rw [zipIdx_eq_ofFn, List.map_ofFn, List.prod_ofFn]
    exact prod_pos fun i _ => add_pos_of_pos_of_nonneg (Nat.mul_pos (hb i) hv) (Nat.zero_le _)
  have hfactor : (f : ℝ) = V ^ cells.length * ∏ i, (b i + w i) := by
    dsimp [f]
    have hpow : (∏ _ : Fin cells.length, V) = V ^ cells.length := by simp
    rw [zipIdx_eq_ofFn, List.map_ofFn, List.prod_ofFn, Nat.cast_prod, ← hpow, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_mul]
    change b i * V + p i = V * (b i + p i / V)
    field_simp
  let B := m.denominator * multiplicity cells * f
  have hB : 0 < B := Nat.mul_pos (Nat.mul_pos hm.1 (multiplicity_pos cells)) hfp
  have hscale : (0 : ℝ) < momentScale := by norm_num [momentScale]
  unfold massLower massLowerFrom
  change (↑((momentScale * H * m.volume ^ (cells.length + 1)) / B) : ℝ) / momentScale ≤ _
  apply (div_le_div_of_nonneg_right (floorDiv_le hB) hscale.le).trans
  calc
    _ = (H : ℝ) / multiplicity cells * (μ.real Set.univ * reciprocal b w) := by
      change (((momentScale * H * m.volume ^ (cells.length + 1) : ℕ) : ℝ) / (B : ℝ)) /
        momentScale = _
      simp only [B, Nat.cast_mul, Nat.cast_pow, hm.2.1, hfactor, pow_succ, reciprocal,
        Finset.prod_inv_distrib]
      have hz : (∏ i, (b i + w i)) ≠ 0 := ne_of_gt (prod_pos fun i _ => hpos i)
      have hsym : (0 : ℝ) < multiplicity cells := Nat.cast_pos.mpr (multiplicity_pos cells)
      change momentScale * (H : ℝ) * (V ^ cells.length * V) /
        (D * (multiplicity cells : ℝ) * (V ^ cells.length * ∏ i, (b i + w i))) /
        momentScale = (H : ℝ) / multiplicity cells * (V / D * (∏ i, (b i + w i))⁻¹)
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end

end Goldbach.DS5Chambers
