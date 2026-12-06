import MellinGridCover
import MellinGoldbachWeights
import MellinZeroWindow

namespace GoldbachBridge.GRHTransfer

open Finset ArithmeticFunction
open scoped Classical

noncomputable section

/-- All integer centers sampled in the middle half of the Mellin grid's range. -/
def mellinCentralCenters (X : ℕ) : Finset ℕ :=
  (Icc 0 X).filter fun y => (X : ℝ)/2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 3*(X : ℝ)/4

/-- Centers at which the actual unweighted count of ordinary primes is below the stated threshold. -/
def mellinPoorPrimeCenters (X h : ℕ) : Finset ℕ :=
  (mellinCentralCenters X).filter fun y =>
    (((Ioc y (y+h)).filter Nat.Prime).card : ℝ) < (h : ℝ)/(64*Real.log (2*(X : ℝ)))

theorem mem_mellin_central_centers {X y : ℕ} :
    y ∈ mellinCentralCenters X ↔ y ≤ X ∧ (X : ℝ)/2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 3*(X : ℝ)/4 := by
  simp [mellinCentralCenters, mem_filter, mem_Icc]

theorem mellin_primes_at_good_center {X h y : ℕ} (hy : y ∈ mellinCentralCenters X)
    (hgood : y ∉ mellinPoorPrimeCenters X h) :
    (h : ℝ)/(64*Real.log (2*(X : ℝ))) ≤ (((Ioc y (y+h)).filter Nat.Prime).card : ℝ) :=
  le_of_not_gt (fun e => hgood (mem_filter.mpr ⟨hy, e⟩))

/-- Centers whose sampled oscillatory term can consume one sixteenth of the length. -/
def mellinSpectralBadCenters (X h : ℕ) (F : ℕ → ℂ) : Finset ℕ :=
  (mellinCentralCenters X).filter
    (fun y => (h : ℝ)/16 ≤ Real.sqrt (2*(X : ℝ)) * ‖F (mellinGridIndex X y)‖)

theorem mellin_spectral_bad_centers_energy {X h : ℕ} (hX : 8 ≤ X) (F : ℕ → ℂ) :
    ((mellinSpectralBadCenters X h F).card : ℝ) * ((h : ℝ)/16)^2 ≤
      (2*(X : ℝ)) * ∑ j ∈ range (4*X), ‖F j‖^2 := by
  let B := mellinSpectralBadCenters X h F
  have central {y : ℕ} (hy : y ∈ B) := (mem_mellin_central_centers.mp (mem_filter.mp hy).1).2
  have hinj : Set.InjOn (mellinGridIndex X) (B : Set ℕ) :=
    (mellin_grid_index_injOn hX).mono fun _ h => central h
  have hrange : B.image (mellinGridIndex X) ⊆ range (4*X) := by
    intro j hj
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
    exact (mellin_grid_index_spec hX (central hy).1 (central hy).2).1
  calc
    _ = ∑ _y ∈ B, ((h : ℝ)/16)^2 := by simp [B]
    _ ≤ ∑ y ∈ B, (Real.sqrt (2*(X : ℝ)) * ‖F (mellinGridIndex X y)‖)^2 := by
      apply sum_le_sum
      intro y hy
      exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hy).2 2
    _ = (2*(X : ℝ)) * ∑ j ∈ B.image (mellinGridIndex X), ‖F j‖^2 := by
      rw [sum_image hinj, mul_sum]
      apply sum_congr rfl
      intro y _
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hrange (fun j _ _ => sq_nonneg ‖F j‖)) (by positivity)

private theorem central_mangoldt_mass {X h y : ℕ} (hX : 8 ≤ X) (hh : 4 ≤ h)
    (hy : y ∈ mellinCentralCenters X) (F : ℕ → ℂ) (hs : y ∉ mellinSpectralBadCenters X h F)
    (hE : let j := mellinGridIndex X y
          let x := mellinGridPoint X j
          let δ := (h : ℝ)/(4*(X : ℝ))
          ‖((mellinMangoldtWindow x δ - δ*x : ℝ) : ℂ) +
            (Real.sqrt x : ℂ) * F j‖ ≤ (h : ℝ)/32) :
    (h : ℝ)/32 ≤ ∑ q ∈ Ioc y (y+h), vonMangoldt q := by
  let j := mellinGridIndex X y
  let x := mellinGridPoint X j
  let δ := (h : ℝ)/(4*(X : ℝ))
  obtain ⟨_, hlo, hhi⟩ := mem_mellin_central_centers.mp hy
  obtain ⟨hj, _, hlen, hwin⟩ := mellin_grid_window_spec hX hlo hhi hh
  obtain ⟨hx₁, hx₂⟩ := mellin_grid_point_bounds (by omega : 0 < X) hj
  have hx0 : 0 ≤ x := (by positivity : 0 ≤ (X : ℝ)/2).trans hx₁
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hsub : Ioc ⌊x⌋₊ ⌊(1+δ)*x⌋₊ ⊆ Ioc y (y+h) := by
    intro q hq
    obtain ⟨hl, hr⟩ := (mem_mellin_mangoldt_window hx0 hδ q).mp hq
    exact hwin q hl hr
  have hmon : mellinMangoldtWindow x δ ≤ ∑ q ∈ Ioc y (y+h), vonMangoldt q :=
    sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => vonMangoldt_nonneg)
  have hG : Real.sqrt (2*(X : ℝ)) * ‖F j‖ < (h : ℝ)/16 :=
    lt_of_not_ge (fun e => hs (mem_filter.mpr ⟨hy, e⟩))
  have hpoly : ‖(Real.sqrt x : ℂ) * F j‖ ≤ (h : ℝ)/16 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx₂.le) (norm_nonneg _)).trans hG.le
  let W := mellinMangoldtWindow x δ
  change ‖((W - δ*x : ℝ) : ℂ) + (Real.sqrt x : ℂ) * F j‖ ≤ (h : ℝ)/32 at hE
  have hD : |W - δ*x| ≤ (h : ℝ)/32 + (h : ℝ)/16 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    exact (norm_le_add_norm_add _ _).trans (add_le_add hE hpoly)
  change (h : ℝ)/8 ≤ δ*x at hlen
  change W ≤ _ at hmon
  linarith only [hmon, hlen, (abs_le.mp hD).1]

/-- All moving intervals over any subset of integer centers contain a fixed
prime power in at most `h` rows. -/
theorem mellin_center_composite_mass (P : Finset ℕ) {X h : ℕ} (hh : h ≤ X)
    (hP : ∀ y ∈ P, y ≤ X) :
    ∑ y ∈ P, ∑ q ∈ Ioc y (y+h), mellinCompositeWeight q ≤
      (h : ℝ) * (Chebyshev.psi ((2*X:ℕ):ℝ) - Chebyshev.theta ((2*X:ℕ):ℝ)) := by
  have reindex (y : ℕ) : ∑ q ∈ Ioc y (y+h), mellinCompositeWeight q =
      ∑ i ∈ Ioc 0 h, mellinCompositeWeight (y+i) := by
    apply sum_nbij' (fun q => q-y) (fun i => y+i)
    · intro q hq; obtain ⟨a,b⟩ := mem_Ioc.mp hq; exact mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro i hi; obtain ⟨a,b⟩ := mem_Ioc.mp hi; exact mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro q hq; have := (mem_Ioc.mp hq).1; omega
    · intro i _; omega
    · intro q hq; have := (mem_Ioc.mp hq).1; congr 1; omega
  have each (i : ℕ) (hi : i ∈ Ioc 0 h) : ∑ y ∈ P, mellinCompositeWeight (y+i) ≤
      Chebyshev.psi ((2*X:ℕ):ℝ) - Chebyshev.theta ((2*X:ℕ):ℝ) := by
    have inj : Set.InjOn (fun y : ℕ => y+i) (P : Set ℕ) := fun _ _ _ _ he => Nat.add_right_cancel he
    have sub : P.image (fun y => y+i) ⊆ Icc 0 (2*X) := by
      intro q hq
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
      have := hP y hy
      have := (mem_Ioc.mp hi).2
      exact mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    rw [← mellin_composite_weight_total, ← sum_image inj]
    exact sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => mellin_composite_weight_nonneg q)
  calc
    _ = ∑ y ∈ P, ∑ i ∈ Ioc 0 h, mellinCompositeWeight (y+i) := sum_congr rfl (fun y _ => reindex y)
    _ = ∑ i ∈ Ioc 0 h, ∑ y ∈ P, mellinCompositeWeight (y+i) := sum_comm
    _ ≤ _ := (sum_le_sum each).trans_eq (by simp [Nat.card_Ioc, mul_sub])

/-- Once the sampled rows satisfy the explicit formula with the given budget,
every failure of the ordinary-prime threshold is charged either to the spectral
exceptional set or to the global nonprime prime-power mass. -/
theorem mellin_poor_centers_finite {X h : ℕ} (hX : 8 ≤ X) (hh : 4 ≤ h) (hhX : h ≤ X)
    (F : ℕ → ℂ) (hE : ∀ j ∈ range (4*X), let x := mellinGridPoint X j
          let δ := (h : ℝ)/(4*(X : ℝ))
          ‖((mellinMangoldtWindow x δ - δ*x : ℝ) : ℂ) +
              (Real.sqrt x : ℂ)*F j‖ ≤ (h : ℝ)/32) :
    ((mellinPoorPrimeCenters X h).card : ℝ) ≤ ((mellinSpectralBadCenters X h F).card : ℝ) +
      64 * (Chebyshev.psi ((2*X:ℕ):ℝ) - Chebyshev.theta ((2*X:ℕ):ℝ)) := by
  let P := mellinPoorPrimeCenters X h
  let B := mellinSpectralBadCenters X h F
  let D := P \ B
  let W := Chebyshev.psi ((2*X:ℕ):ℝ) - Chebyshev.theta ((2*X:ℕ):ℝ)
  have hXr : (8 : ℝ) ≤ X := by exact_mod_cast hX
  have hl : 0 < Real.log (2*(X:ℝ)) := Real.log_pos (by linarith)
  have hh0 : 0 < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have center {y : ℕ} (hy : y ∈ D) : y ∈ mellinCentralCenters X :=
    (mem_filter.mp (mem_sdiff.mp hy).1).1
  have each (y : ℕ) (hy : y ∈ D) : (h : ℝ)/64 ≤ ∑ q ∈ Ioc y (y+h), mellinCompositeWeight q := by
    obtain ⟨hyX, hlo, hhi⟩ := mem_mellin_central_centers.mp (center hy)
    have hmass := central_mangoldt_mass hX hh (center hy) F (mem_sdiff.mp hy).2
      (hE _ (mellin_grid_index_spec hX hlo hhi).1)
    have hpoor : (((Ioc y (y+h)).filter Nat.Prime).card : ℝ) < (h : ℝ)/(64*Real.log (2*(X:ℝ))) :=
      (mem_filter.mp (mem_sdiff.mp hy).1).2
    have hpc := (lt_div_iff₀ (show (0:ℝ) < 64*Real.log (2*(X:ℝ)) by positivity)).mp hpoor
    have hsum : (∑ q ∈ Ioc y (y+h), if q.Prime then Real.log q else 0) ≤
        (((Ioc y (y+h)).filter Nat.Prime).card:ℝ)*Real.log (2*(X:ℝ)) := by
      rw [← sum_filter]
      apply (sum_le_sum (g := fun _ => Real.log (2*(X:ℝ))) (fun q hq => ?_)).trans (by simp)
      obtain ⟨hq, hp⟩ := mem_filter.mp hq
      apply Real.log_le_log (Nat.cast_pos.mpr hp.pos)
      have hqX : q ≤ 2*X := by have := (mem_Ioc.mp hq).2; omega
      exact_mod_cast hqX
    unfold mellinCompositeWeight
    rw [sum_sub_distrib]
    linarith only [hpc, hsum, hmass]
  have hD : (D.card : ℝ)*((h:ℝ)/64) ≤ (h:ℝ)*W := calc
    _ = ∑ _y ∈ D, (h:ℝ)/64 := by simp
    _ ≤ ∑ y ∈ D, ∑ q ∈ Ioc y (y+h), mellinCompositeWeight q := sum_le_sum each
    _ ≤ _ := mellin_center_composite_mass D hhX (fun y hy => (mem_mellin_central_centers.mp (center hy)).1)
  have hD' : (D.card : ℝ) ≤ 64*W := by
    apply (mul_le_mul_iff_left₀ hh0).mp
    nlinarith only [hD]
  have hcard : (P.card : ℝ) ≤ (D.card : ℝ)+(B.card : ℝ) := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := P) (t := B))
  change (P.card : ℝ) ≤ (B.card : ℝ)+64*W
  linarith only [hcard, hD']

end
end GoldbachBridge.GRHTransfer
