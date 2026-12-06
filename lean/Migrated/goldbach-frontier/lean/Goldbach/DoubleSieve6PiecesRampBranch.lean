import Goldbach.DoubleSieve6PiecesRamps

/-! Apply the sharp-interval branch estimates to one finite average.
The uniformity is over all heights and targets at the same record. -/

namespace Goldbach.DS6.Pieces

open Finset
open scoped Classical

noncomputable section

private theorem ramp_fourier (g : Grid) (D : Table) (t : ℝ) (slot : Slot) {X : ℕ}
    (hX : 0 < X) (α : ℝ) :
    dsWhat (rampWeight g D t slot) X α =
      (∑ j ∈ Icc 1 X, dsWhat (sharpWeight g D t (fun _ => rampSlice slot X j)) X α) / (X : ℂ) := by
  unfold dsWhat dsWC expSum
  simp only [rampWeight_layers g D t slot hX, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]

theorem ramp_mixed_le (g : Grid) (D : Table) (t : ℝ) (slot : Slot) (F : TypeSum) {X : ℕ}
    (hX : 0 < X) (A : Finset ℕ) :
    Mixed F (rampWeight g D t slot) X A ≤
      (∑ j ∈ Icc 1 X, Mixed F (sharpWeight g D t (fun _ => rampSlice slot X j)) X A) / X := by
  let W (j : ℕ) := sharpWeight g D t (fun _ => rampSlice slot X j)
  let Z (k j : ℕ) :=
    ‖F X (α_k X k)‖ * ‖dsWhat (W j) X (α_k X k)‖ * ‖gridFourier (Aℤ A) (P X) k‖
  have hterm (k : ℕ) :
      dsMixed (F X) (rampWeight g D t slot) X k * ‖gridFourier (Aℤ A) (P X) k‖ ≤
        (∑ j ∈ Icc 1 X, Z k j) / X := by
    have hFourier :
        ‖dsWhat (rampWeight g D t slot) X (α_k X k)‖ ≤
          (∑ j ∈ Icc 1 X, ‖dsWhat (W j) X (α_k X k)‖) / X := by
      rw [ramp_fourier g D t slot hX, norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)
    calc
      _ ≤ ‖F X (α_k X k)‖ * ((∑ j ∈ Icc 1 X, ‖dsWhat (W j) X (α_k X k)‖) / X) *
          ‖gridFourier (Aℤ A) (P X) k‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFourier (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by
        simp only [Z, ← sum_mul, ← mul_sum]
        ring
  calc
    _ ≤ (∑ k ∈ grid (P X), (∑ j ∈ Icc 1 X, Z k j) / X) / (P X : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun k _ => hterm k) (Nat.cast_nonneg _)
    _ = _ := by
      simp only [Mixed, srAvg, dsMixed, Z, W, ← sum_div]
      rw [sum_comm, div_right_comm]

theorem uniform_sharp_slices (p : RangeParams) (g : Grid) (D : Table) (slot : Slot)
    (F : TypeSum) {c : ℝ}
    (hsharp : ∀ I : ℕ → ℝ × ℝ, SharpSupport I → sr2Eventually fun X =>
      ∀ A : Finset ℕ, Targets X p.a A →
        Mixed F (sharpWeight g D p.t I) X A < c * x X * m A) :
    sr2Eventually fun X => ∀ j ∈ Icc 1 X, ∀ A : Finset ℕ, Targets X p.a A →
      Mixed F (sharpWeight g D p.t (fun _ => rampSlice slot X j)) X A < c * x X * m A := by
  let Bad (X : ℕ) := ∃ j ∈ Icc 1 X, ∃ A : Finset ℕ, Targets X p.a A ∧
    ¬ Mixed F (sharpWeight g D p.t (fun _ => rampSlice slot X j)) X A < c * x X * m A
  let level (X : ℕ) := if h : Bad X then h.choose else 1
  let I (X : ℕ) := rampSlice slot X (level X)
  have hI : SharpSupport I := by
    intro X hX
    apply rampSlice_support
    dsimp only [level]
    split_ifs with h
    · exact h.choose_spec.1
    · exact mem_Icc.mpr ⟨le_rfl, by omega⟩
  obtain ⟨X₀, hX₀, hBound⟩ := hsharp I hI
  refine ⟨X₀, hX₀, fun X hX j hj A hA => ?_⟩
  by_contra hbad
  have hb : Bad X := ⟨j, hj, A, hA, hbad⟩
  obtain ⟨B, hB, hfail⟩ := hb.choose_spec.2
  have he : dsWhat (sharpWeight g D p.t I) X =
      dsWhat (sharpWeight g D p.t (fun _ => rampSlice slot X hb.choose)) X := by
    unfold dsWhat dsWC
    congr 1
    funext n
    simp only [sharpWeight, I, level, dif_pos hb]
  exact hfail (by simpa only [Mixed, dsMixed, he] using hBound X hX B hB)

theorem branchBound_of_sharp (b : Branch) (p : RangeParams) (g : Grid) (D : Table)
    (hweight : b.decomposed = rampWeight g D p.t b.slot)
    (hWhole : WholeOK (b.wholeTransform p.primeSide) b.stepTransform p)
    (hsharp : ∀ I : ℕ → ℝ × ℝ, SharpSupport I → Admissible (sharpWeight g D p.t I) p) :
    branchBound b p.primeSide p.a := by
  intro c hc
  let F := b.wholeTransform p.primeSide
  have hs (I : ℕ → ℝ × ℝ) (hI : SharpSupport I) :
      sr2Eventually fun X => ∀ A : Finset ℕ, Targets X p.a A →
        Mixed F (sharpWeight g D p.t I) X A < c * x X * m A := by
    obtain ⟨hN, T, E, R, bs, hD, hT, hE, hB, hModes⟩ := hsharp I hI
    exact ds6_branch_of p hc hWhole hN hD hT hE hB hModes
  obtain ⟨X₀, hX₀, hS⟩ := uniform_sharp_slices p g D b.slot F hs
  refine ⟨X₀, hX₀, fun X hX A hA => ?_⟩
  have hX3 := hX₀.trans hX
  have hX0 : 0 < X := by omega
  have hpos : 0 < (X : ℝ) := Nat.cast_pos.mpr hX0
  have hne : (Icc 1 X).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hX0⟩⟩
  have hsum : (∑ j ∈ Icc 1 X,
      Mixed F (sharpWeight g D p.t (fun _ => rampSlice b.slot X j)) X A) <
      (X : ℝ) * (c * x X * m A) := by
    simpa [sum_const, nsmul_eq_mul, Nat.card_Icc] using
      sum_lt_sum_of_nonempty hne (fun j hj => hS X hX j hj A hA)
  have h := (ramp_mixed_le g D p.t b.slot F hX0 A).trans_lt
    ((div_lt_iff₀ hpos).mpr (hsum.trans_eq (mul_comm _ _)))
  simpa only [Branch.mixed, Branch.wholeTransform, Mixed, F, hweight] using h

end

end Goldbach.DS6.Pieces
