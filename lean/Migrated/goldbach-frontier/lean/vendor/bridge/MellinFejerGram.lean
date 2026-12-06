import MellinGridGram

namespace GoldbachBridge.MellinGrid

open Finset
open scoped ComplexConjugate

private theorem fejer_phase_sub (u v : ℝ) :
    gridPhase u*conj (gridPhase v) = gridPhase (u-v) := by
  unfold gridPhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
  ring

/-- Rectangular samples with angular phase at the signed time (u−v)/N. -/
noncomputable def fejerRectValue {ι : Type*} (S : Finset ι) (f : ι → ℝ) (b : ι → ℂ)
    (N u v : ℕ) : ℂ :=
  gridValue S (fun i => 2*f i)
    (fun i => b i*conj (gridPhase ((2*f i)*v/(2*N : ℕ)))) (2*N) u

private theorem fejer_rectangle_at_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (b : ι → ℂ) (N j v : ℕ) (hN : 0 < N) :
    fejerRectValue S f b N (j+v) v = gridValue S f b N j := by
  apply sum_congr rfl
  intro i _
  change (b i*conj (gridPhase _))*gridPhase _ = b i*gridPhase _
  rw [show (b i*conj (gridPhase ((2*f i)*v/(2*N : ℕ))))*
      gridPhase ((2*f i)*(j+v : ℕ)/(2*N : ℕ)) =
      b i*(gridPhase ((2*f i)*(j+v : ℕ)/(2*N : ℕ))*
        conj (gridPhase ((2*f i)*v/(2*N : ℕ)))) by ring, fejer_phase_sub]
  congr 2
  push_cast
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  ring

/-- N copies of every original grid sample occur in the double rectangle. -/
theorem mellin_fejer_rectangle_dominates {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (b : ι → ℂ) (N : ℕ) (hN : 0 < N) :
    (N : ℝ)*(∑ j ∈ range N, ‖gridValue S f b N j‖^2) ≤
      ∑ v ∈ range (2*N), ∑ u ∈ range (2*N), ‖fejerRectValue S f b N u v‖^2 := by
  have row (v : ℕ) (hv : v ∈ range N) : (∑ j ∈ range N, ‖gridValue S f b N j‖^2) ≤
      ∑ u ∈ range (2*N), ‖fejerRectValue S f b N u v‖^2 := by
    have sub : (range N).image (fun j => j+v) ⊆ range (2*N) := by
      intro u hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      have hjN := mem_range.mp hj
      have hvN := mem_range.mp hv
      exact mem_range.mpr (by omega)
    calc
      _ = ∑ j ∈ range N, ‖fejerRectValue S f b N (j+v) v‖^2 := by
        simp only [fejer_rectangle_at_sum S f b N _ _ hN]
      _ = ∑ u ∈ (range N).image (fun j => j+v), ‖fejerRectValue S f b N u v‖^2 := by
        rw [sum_image]
        intro j _ k _ eqn
        exact Nat.add_right_cancel eqn
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
  calc
    _ = ∑ _v ∈ range N, ∑ j ∈ range N, ‖gridValue S f b N j‖^2 := by simp
    _ ≤ ∑ v ∈ range N, ∑ u ∈ range (2*N), ‖fejerRectValue S f b N u v‖^2 := sum_le_sum row
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)

/-- The two independent time indices contribute conjugate factors of the same Gram kernel. -/
theorem mellin_fejer_rectangle_identity {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (b : ι → ℂ) (N : ℕ) :
    (((∑ v ∈ range (2*N), ∑ u ∈ range (2*N), ‖fejerRectValue S f b N u v‖^2) : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ k ∈ S, b i*conj (b k)*gramKernel (2*N) (2*(f i-f k))*
        conj (gramKernel (2*N) (2*(f i-f k))) := by
  let K (i k : ι) := gramKernel (2*N) (2*(f i-f k))
  let P (i k : ι) (v : ℕ) := gridPhase (2*(f i-f k)*v/(2*N : ℕ))
  have diff (i k : ι) (v : ℕ) : P i k v =
      gridPhase (2*f i*v/(2*N : ℕ))*conj (gridPhase (2*f k*v/(2*N : ℕ))) := by
    rw [fejer_phase_sub]
    unfold P
    congr 1
    ring
  have per (v : ℕ) :
      (((∑ u ∈ range (2*N), ‖fejerRectValue S f b N u v‖^2) : ℝ) : ℂ) =
        ∑ i ∈ S, ∑ k ∈ S, (b i*conj (b k)*K i k)*conj (P i k v) := by
    simp only [fejerRectValue]
    rw [mellin_grid_gram_identity]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    rw [diff, show 2*f i-2*f k = 2*(f i-f k) by ring]
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    dsimp only [K]
    ring
  calc
    _ = ∑ v ∈ range (2*N), ∑ i ∈ S, ∑ k ∈ S, (b i*conj (b k)*K i k)*conj (P i k v) := by
      rw [Complex.ofReal_sum]
      exact sum_congr rfl (fun v _ => per v)
    _ = ∑ i ∈ S, ∑ k ∈ S, ∑ v ∈ range (2*N), (b i*conj (b k)*K i k)*conj (P i k v) := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro k _
      rw [← mul_sum, ← map_sum]
      rfl

/-- Quadratic decay of the rectangular Gram entry on the full no-alias band. -/
theorem mellin_fejer_kernel_bound (N : ℕ) (hN : 0 < N) (u : ℝ) (hu : |u| ≤ N) :
    ‖gramKernel (2*N) (2*u)‖^2 ≤ 256*(N : ℝ)^2*(1/(1+|u|))^2 := by
  have h₁ : |2*u| ≤ (↑(2*N : ℕ) : ℝ) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ)<2)]
    push_cast
    linarith
  have hK := mellin_grid_kernel_bound (2*N) (by omega) (2*u) h₁
  have hup : ‖gramKernel (2*N) (2*u)‖ ≤ 16*(N : ℝ)/(1+|u|) := calc
    _ ≤ _ := hK
    _ ≤ _ := by
      push_cast
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ)<2), show 8*(2*(N : ℝ))=16*N by ring]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith only [abs_nonneg u]
  exact (pow_le_pow_left₀ (norm_nonneg _) hup 2).trans_eq (by ring)

/-- Log-free, squared-kernel double-sum majorant for the original scannable samples. -/
theorem mellin_grid_fejer_double_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) (b : ι → ℂ)
    (N : ℕ) (hN : 0 < N) (hband : ∀ i ∈ S, ∀ k ∈ S, |f i-f k| ≤ N) :
    ∑ j ∈ range N, ‖gridValue S f b N j‖^2 ≤
      256*(N : ℝ)*∑ i ∈ S, ∑ k ∈ S, ‖b i‖*‖b k‖*(1/(1+|f i-f k|))^2 := by
  let K (i k : ι) := gramKernel (2*N) (2*(f i-f k))
  let rect := ∑ v ∈ range (2*N), ∑ u ∈ range (2*N), ‖fejerRectValue S f b N u v‖^2
  have major : rect ≤ 256*(N : ℝ)^2*∑ i ∈ S, ∑ k ∈ S, ‖b i‖*‖b k‖*(1/(1+|f i-f k|))^2 := calc
    _ = ‖(rect : ℂ)‖ := (Complex.norm_of_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sq_nonneg _)).symm
    _ = _ := congrArg norm (mellin_fejer_rectangle_identity S f b N)
    _ ≤ ∑ i ∈ S, ∑ k ∈ S, ‖b i*conj (b k)*K i k*conj (K i k)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      simp only [norm_mul,Complex.norm_conj]
      calc
        _ = (‖b i‖*‖b k‖)*‖K i k‖^2 := by ring
        _ ≤ (‖b i‖*‖b k‖)*(256*(N : ℝ)^2*(1/(1+|f i-f k|))^2) :=
          mul_le_mul_of_nonneg_left (mellin_fejer_kernel_bound N hN _ (hband i hi k hk)) (by positivity)
        _ = _ := by ring
  have h := (mellin_fejer_rectangle_dominates S f b N hN).trans major
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hN : (0 : ℝ)<N)
  exact h.trans_eq (by ring)

/-- Weighted Schur estimate for the squared kernel. Zero multiplicities are allowed,
and the bound on each row is supplied separately from the time-grid argument. -/
theorem mellin_grid_fejer_weighted_schur {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (m : ι → ℕ) (b : ι → ℂ) (N : ℕ) (C : ℝ) (hN : 0 < N)
    (hband : ∀ i ∈ S, ∀ k ∈ S, |f i-f k| ≤ N)
    (hrow : ∀ i ∈ S, ∑ k ∈ S, (m k : ℝ)*(1/(1+|f k-f i|))^2 ≤ C) :
    ∑ j ∈ range N, ‖gridValue S f (fun i => (m i : ℂ)*b i) N j‖^2 ≤
      256*N*C*∑ i ∈ S, (m i : ℝ)*‖b i‖^2 := by
  let p (i : ι) := (m i : ℝ)
  let v (i : ι) := ‖b i‖
  let w (i k : ι) := (1/(1+|f i-f k|))^2
  let Q (i k : ι) := p i*(v i)^2*(p k*w i k)
  let D := ∑ i ∈ S, ∑ k ∈ S, (p i*v i)*(p k*v k)*w i k
  have sym (i k : ι) : w k i = w i k := by dsimp [w]; rw [abs_sub_comm]
  have p0 (i : ι) : 0 ≤ p i := Nat.cast_nonneg _
  have w0 (i k : ι) : 0 ≤ w i k := sq_nonneg _
  have point (i k : ι) : 2*((p i*v i)*(p k*v k)*w i k) ≤ Q i k+Q k i := by
    have ham : 2*(v i*v k) ≤ (v i)^2+(v k)^2 := by nlinarith only [sq_nonneg (v i-v k)]
    have h := mul_le_mul_of_nonneg_left ham (mul_nonneg (mul_nonneg (p0 i) (p0 k)) (w0 i k))
    dsimp only [Q]
    rw [sym i k]
    linarith only [h]
  have hQ : (∑ i ∈ S, ∑ k ∈ S, Q i k) ≤ C*∑ i ∈ S, p i*(v i)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    dsimp only [Q]
    rw [← mul_sum,mul_comm C]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (p0 i) (sq_nonneg _))
    exact (sum_congr rfl (fun k _ => congrArg (fun y : ℝ => p k*y) (sym i k).symm)).trans_le (hrow i hi)
  have hD : 2*D ≤ 2*(∑ i ∈ S, ∑ k ∈ S, Q i k) := calc
    _ = ∑ i ∈ S, ∑ k ∈ S, 2*((p i*v i)*(p k*v k)*w i k) := by simp only [D,mul_sum]
    _ ≤ ∑ i ∈ S, ∑ k ∈ S, (Q i k+Q k i) := sum_le_sum fun i _ => sum_le_sum fun k _ => point i k
    _ = _ := by
      simp only [sum_add_distrib,two_mul]
      rw [sum_comm (f := fun i k => Q k i)]
  have hschur : D ≤ C*(∑ i ∈ S, p i*(v i)^2) := by linarith only [hD,hQ]
  have hgram := mellin_grid_fejer_double_sum S f (fun i => (m i : ℂ)*b i) N hN hband
  simp only [norm_mul,Complex.norm_natCast] at hgram
  exact hgram.trans ((mul_le_mul_of_nonneg_left hschur
    (by positivity : 0 ≤ 256*(N : ℝ))).trans_eq (by dsimp only [p,v]; ring))

end GoldbachBridge.MellinGrid
