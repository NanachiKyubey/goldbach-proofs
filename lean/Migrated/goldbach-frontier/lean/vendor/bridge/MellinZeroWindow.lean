import MellinZeroWindowCoefficients

namespace GoldbachBridge.GRHTransfer

open Finset ArithmeticFunction GlobalTheory.Mem.An GlobalTheory.ExplicitFormulaRight
  Formalism.MainNotions

noncomputable section

/-- The sharp von Mangoldt mass in the half-open multiplicative interval
`x < n ≤ (1+δ)x`. Both endpoints are floored before forming the integer interval. -/
def mellinMangoldtWindow (x δ : ℝ) : ℝ := ∑ n ∈ Ioc ⌊x⌋₊ ⌊(1 + δ) * x⌋₊, (Λ n : ℝ)

theorem mem_mellin_mangoldt_window {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) (n : ℕ) :
    n ∈ Ioc ⌊x⌋₊ ⌊(1 + δ) * x⌋₊ ↔ x < (n : ℝ) ∧ (n : ℝ) ≤ (1 + δ) * x := by
  rw [mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by positivity)]

/-- One frequency polynomial, with the same coefficients at every sample time. -/
def mellinWindowPolynomial (X δ T t : ℝ) : ℂ :=
  ∑ ρ ∈ mellinZeros T, mellinWindowCoeff X δ ρ *
    Complex.exp (((t * ρ.im : ℝ) : ℂ) * Complex.I)

private theorem principal_psi0_eq (u : ℝ) :
    GlobalTheoryTheory.psi0 (1 : DirichletCharacter ℂ 1) u =
      ((∑ n ∈ Icc 1 ⌊u⌋₊, (Λ n : ℝ)) - u : ℝ) := by
  classical
  unfold GlobalTheoryTheory.psi0
  simp only [if_true, Complex.ofReal_sub, Complex.ofReal_sum, sub_left_inj]
  apply sum_congr rfl
  intro n _
  rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n 1).2 (Nat.coprime_one_right _)), mul_one]

theorem mellin_mangoldt_window_psi_difference {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) :
    GlobalTheoryTheory.psi0 (1 : DirichletCharacter ℂ 1) ((1 + δ) * x) -
        GlobalTheoryTheory.psi0 (1 : DirichletCharacter ℂ 1) x =
      ((mellinMangoldtWindow x δ - δ * x : ℝ) : ℂ) := by
  have hfloor : ⌊x⌋₊ ≤ ⌊(1 + δ) * x⌋₊ := Nat.floor_mono (by nlinarith [mul_nonneg hδ hx])
  have heq : Icc 1 ⌊(1 + δ) * x⌋₊ = Icc 1 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ ⌊(1 + δ) * x⌋₊ := by
    ext n
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hdis : Disjoint (Icc 1 ⌊x⌋₊) (Ioc ⌊x⌋₊ ⌊(1 + δ) * x⌋₊) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    exact (not_lt_of_ge (mem_Icc.mp hn).2) (mem_Ioc.mp hm).1
  rw [principal_psi0_eq, principal_psi0_eq, heq, Finset.sum_union hdis, mellinMangoldtWindow,
    ← Complex.ofReal_sub]
  congr 1
  ring

theorem mellin_zero_sums_difference (hζ : MellinZetaStrip)
    {X δ t T : ℝ} (hX : 0 < X) (hδ : 0 ≤ δ) :
    let x := (X / 2) * Real.exp t
    zsum (1 : DirichletCharacter ℂ 1) 0 T (fun ρ => (((1 + δ) * x : ℝ) : ℂ) ^ ρ / ρ) -
        zsum (1 : DirichletCharacter ℂ 1) 0 T (fun ρ => (x : ℂ) ^ ρ / ρ) =
      (Real.sqrt x : ℂ) * mellinWindowPolynomial X δ T t := by
  classical
  dsimp only
  unfold zsum
  rw [finsum_mem_eq_finite_toFinset_sum _ (zfin (1 : DirichletCharacter ℂ 1) 0 T),
    finsum_mem_eq_finite_toFinset_sum _ (zfin (1 : DirichletCharacter ℂ 1) 0 T),
    ← Finset.sum_sub_distrib, mellinWindowPolynomial, Finset.mul_sum]
  apply sum_congr rfl
  intro ρ hρ
  exact mellin_window_zero_difference hζ hX hδ hρ

/-- The source explicit formula at the actual height `T`, uniformly for
endpoints `T ≤ u ≤ 4X`. Its conductor-one low-zero term is a fixed finite constant. -/
theorem mellin_endpoint_error :
    ∃ C : ℝ, 0 < C ∧ ∀ {X T u : ℝ}, 4 ≤ X → 2 ≤ T → T ≤ u → u ≤ 4 * X → T ≤ X →
      ‖GlobalTheoryTheory.psi0 (1 : DirichletCharacter ℂ 1) u +
          zsum (1 : DirichletCharacter ℂ 1) 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤
        C * (X * Real.log (4 * X) ^ 2 / T + Real.log (4 * X) ^ 2) := by
  obtain ⟨A, hA⟩ := GlobalTheory.T.norm_psi0_add_zsum_le
  let S := zsumR (1 : DirichletCharacter ℂ 1) 0 1 (fun ρ => 1 / ‖ρ‖)
  have hS : 0 ≤ S := by
    dsimp [S]
    rw [zsumR_eq]
    positivity
  let B := |A| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hAB : A ≤ B := (le_abs_self _).trans (by dsimp [B]; linarith)
  refine ⟨B * (17 + S), by positivity, ?_⟩
  intro X T u hX hT hTu hu hTX
  let L := Real.log (4 * X)
  have hX0 : 0 < X := by linarith
  have hT0 : 0 < T := by linarith
  have hu0 : 0 < u := by linarith
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (by linarith))
  have hL2 : 1 ≤ L ^ 2 := by nlinarith [sq_nonneg (L - 1)]
  have hLle : L ≤ L ^ 2 := by nlinarith [sq_nonneg (L - 1)]
  have hProd : u * T ≤ (4 * X) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hu (by linarith) hT0.le (by positivity)
  have hlog : Real.log (u * T) ≤ 2 * L := by
    simpa [Real.log_pow, L] using Real.log_le_log (mul_pos hu0 hT0) hProd
  have hlog0 : 0 ≤ Real.log (u * T) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  have hsq : Real.log (u * T) ^ 2 ≤ 4 * L ^ 2 := by
    calc
      _ ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
      _ = _ := by ring
  have hE : u * Real.log (u * T) ^ 2 / T ≤ 16 * (X * L ^ 2 / T) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hT0.le
    calc
      _ ≤ (4 * X) * (4 * L ^ 2) := mul_le_mul hu hsq (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hg : Real.log u ≤ L ^ 2 := (Real.log_le_log hu0 hu).trans hLle
  have hg0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hsL : S ≤ S * L ^ 2 := le_mul_of_one_le_right hS hL2
  have hraw := hA 1 (1 : DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one
    u T hT hTu
  simp only [Nat.cast_one, one_mul] at hraw
  change ‖_‖ ≤ A * (u * Real.log (u * T) ^ 2 / T + Real.log u + S) at hraw
  apply hraw.trans
  calc
    _ ≤ B * (u * Real.log (u * T) ^ 2 / T + Real.log u + S) :=
      mul_le_mul_of_nonneg_right hAB (by positivity)
    _ ≤ B * ((17 + S) * (X * L ^ 2 / T + L ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hB.le
      have hxE : 0 ≤ X * L ^ 2 / T := by positivity
      nlinarith only [hE, hg, hsL, mul_nonneg hS hxE, hxE, sq_nonneg L]
    _ = _ := by dsimp only [L]; ring

/-- Uniform approximation of the actual sharp Mangoldt discrepancy by a finite
exponential polynomial for all sample times, at a single height `2 ≤ T ≤ X/2`. -/
theorem mellin_mangoldt_window_explicit (hζ : MellinZetaStrip) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X T δ t : ℝ}, 4 ≤ X → 2 ≤ T → T ≤ X / 2 →
      0 ≤ δ → δ ≤ 1 → 0 ≤ t → t ≤ 1 →
      let x := (X / 2) * Real.exp t
      ‖((mellinMangoldtWindow x δ - δ * x : ℝ) : ℂ) +
          (Real.sqrt x : ℂ) * mellinWindowPolynomial X δ T t‖ ≤
        C * (X * Real.log (4 * X) ^ 2 / T + Real.log (4 * X) ^ 2) := by
  obtain ⟨C, hC, bound⟩ := mellin_endpoint_error
  refine ⟨2 * C, by positivity, ?_⟩
  intro X T δ t hX hT hTX hδ hδ₁ ht ht₁
  let x := (X / 2) * Real.exp t
  let y := (1 + δ) * x
  let error (u : ℝ) := GlobalTheoryTheory.psi0 (1 : DirichletCharacter ℂ 1) u +
    zsum (1 : DirichletCharacter ℂ 1) 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)
  have hX0 : 0 < X := by linarith
  have hTx : T ≤ x := hTX.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp ht))
  have hx0 : 0 ≤ x := by linarith
  have hxy : x ≤ y := by dsimp [y]; nlinarith [mul_nonneg hδ hx0]
  have hxU : x ≤ (X / 2) * 3 := mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr ht₁).trans Real.exp_one_lt_three.le) (by positivity)
  have hyU : y ≤ 4 * X := by
    have e := mul_le_mul_of_nonneg_right (by linarith : 1 + δ ≤ 2) hx0
    dsimp [y]
    nlinarith
  have hxE := bound hX hT hTx (hxy.trans hyU) (by linarith : T ≤ X)
  have hyE := bound hX hT (hTx.trans hxy) hyU (by linarith : T ≤ X)
  have hpoly := mellin_zero_sums_difference (t := t) (T := T) hζ hX0 hδ
  have hpsi := mellin_mangoldt_window_psi_difference hx0 hδ
  have eqn : ((mellinMangoldtWindow x δ - δ * x : ℝ) : ℂ) +
        (Real.sqrt x : ℂ) * mellinWindowPolynomial X δ T t = error y - error x := by
    rw [← hpsi, ← hpoly]
    dsimp only [error, y, x]
    abel
  change ‖((mellinMangoldtWindow x δ - δ * x : ℝ) : ℂ) +
    (Real.sqrt x : ℂ) * mellinWindowPolynomial X δ T t‖ ≤ _
  rw [eqn]
  exact (norm_sub_le _ _).trans ((add_le_add hyE hxE).trans_eq (by ring))

/-- Exact decomposition, with a single remainder function for all sample times. -/
theorem mellin_mangoldt_window_decomposition (hζ : MellinZetaStrip) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X T δ : ℝ}, 4 ≤ X → 2 ≤ T → T ≤ X / 2 →
      0 ≤ δ → δ ≤ 1 → ∃ R : ℝ → ℂ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      let x := (X / 2) * Real.exp t
      ((mellinMangoldtWindow x δ - δ * x : ℝ) : ℂ) =
          -((Real.sqrt x : ℂ) * mellinWindowPolynomial X δ T t) + R t ∧
        ‖R t‖ ≤ C * (X * Real.log (4 * X) ^ 2 / T + Real.log (4 * X) ^ 2) := by
  obtain ⟨C, hC, h⟩ := mellin_mangoldt_window_explicit hζ
  refine ⟨C, hC, ?_⟩
  intro X T δ hX hT hTX hδ hδ₁
  refine ⟨fun t => let x := X / 2 * Real.exp t
    ((mellinMangoldtWindow x δ - δ * x : ℝ) : ℂ) +
      (Real.sqrt x : ℂ) * mellinWindowPolynomial X δ T t, ?_⟩
  intro t ht ht₁
  exact ⟨by dsimp only; abel, h hX hT hTX hδ hδ₁ ht ht₁⟩

end
end GoldbachBridge.GRHTransfer
