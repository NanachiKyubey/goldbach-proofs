import Goldbach.MajorArcSqrtAuxExplicit

/-! Zero counts for the Gram matrix, and the explicit formula at one common height. -/

namespace Goldbach.MovingWindow

open Finset GlobalTheory.Mem.An GlobalTheory.ExplicitFormulaRight Formalism.MainNotions
open scoped Classical

noncomputable section

open private centered_prefix_sub_psi0 from Goldbach.MajorArcSqrtAuxExplicit

def zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Finset ℂ :=
  (zfin χ 0 T).toFinset

theorem mem_zeros {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {T : ℝ} {ρ : ℂ} :
    ρ ∈ zeros χ T ↔ ρ ∈ zerosIn χ 0 T := (zfin χ 0 T).mem_toFinset

theorem zsum_eq_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (f : ℂ → ℂ) :
    zsum χ 0 T f = ∑ ρ ∈ zeros χ T, (zmult χ ρ : ℂ) * f ρ :=
  finsum_mem_eq_finite_toFinset_sum _ (zfin χ 0 T)

private theorem ordinate_kernel_le_windows {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T t : ℝ} (ht : |t| ≤ T) {ρ : ℂ} (hρ : ρ ∈ zerosIn χ 0 T) :
    (1 + |t - ρ.im|)⁻¹ ≤ ∑ k ∈ range (⌊2 * T⌋₊ + 1), ((k : ℝ) + 1)⁻¹ *
      ((if ρ ∈ zerosIn χ (t + k) 1 then 1 else 0) +
       (if ρ ∈ zerosIn χ (t - k) 1 then 1 else 0)) := by
  obtain ⟨hre₀, hre₁, hT, hz⟩ := hρ
  rw [sub_zero] at hT
  let d := ρ.im - t
  let k := ⌊|d|⌋₊
  have hdist : |d| ≤ 2 * T := (abs_sub _ _).trans (by linarith)
  have hk : k ∈ range (⌊2 * T⌋₊ + 1) := mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hdist))
  have hkle : (k : ℝ) ≤ |d| := Nat.floor_le (abs_nonneg _)
  have hklt : |d| < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcover : (1 : ℝ) ≤ (if ρ ∈ zerosIn χ (t + k) 1 then 1 else 0) +
      (if ρ ∈ zerosIn χ (t - k) 1 then 1 else 0) := by
    rcases le_or_gt 0 d with hd | hd
    · have hmem : ρ ∈ zerosIn χ (t + k) 1 := by
        rw [abs_of_nonneg hd] at hkle hklt
        dsimp only [d] at hkle hklt
        exact ⟨hre₀, hre₁, abs_le.mpr ⟨by linarith, by linarith⟩, hz⟩
      rw [if_pos hmem]
      split_ifs <;> norm_num
    · have hmem : ρ ∈ zerosIn χ (t - k) 1 := by
        rw [abs_of_neg hd] at hkle hklt
        dsimp only [d] at hkle hklt
        exact ⟨hre₀, hre₁, abs_le.mpr ⟨by linarith, by linarith⟩, hz⟩
      rw [if_pos hmem]
      split_ifs <;> norm_num
  calc
    _ ≤ ((k : ℝ) + 1)⁻¹ := by rw [abs_sub_comm t ρ.im]; exact inv_anti₀ (by positivity) (by linarith)
    _ ≤ ((k : ℝ) + 1)⁻¹ *
        ((if ρ ∈ zerosIn χ (t + k) 1 then 1 else 0) +
         (if ρ ∈ zerosIn χ (t - k) 1 then 1 else 0)) :=
      le_mul_of_one_le_right (by positivity) hcover
    _ ≤ _ := by
      refine single_le_sum (f := fun j : ℕ => ((j : ℝ) + 1)⁻¹ *
        ((if ρ ∈ zerosIn χ (t + j) 1 then 1 else 0) +
         (if ρ ∈ zerosIn χ (t - j) 1 then 1 else 0))) ?_ hk
      intro j _
      apply mul_nonneg (by positivity)
      apply add_nonneg <;> split_ifs <;> norm_num

private theorem shifted_harmonic_le (q : ℕ) [NeZero q] {T : ℝ} (hT : 2 ≤ T) :
    (∑ k ∈ range (⌊2 * T⌋₊ + 1), ((k : ℝ) + 1)⁻¹) ≤ 3 * Real.log (2 * q * T) := by
  let n := ⌊2 * T⌋₊ + 1
  have hsum : (∑ k ∈ range n, ((k : ℝ) + 1)⁻¹) = ∑ k ∈ Icc 1 n, (k : ℝ)⁻¹ := by
    calc
      _ = ∑ k ∈ Ico 0 n, (((k + 1 : ℕ) : ℝ))⁻¹ := by
        rw [range_eq_Ico]; simp only [Nat.cast_add, Nat.cast_one]
      _ = _ := by rw [sum_Ico_add' (fun k : ℕ => (k : ℝ)⁻¹) 0 n (c := 1), zero_add, Ico_add_one_right_eq_Icc]
  have h := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hL := majorArc_log_one_le hq hT
  have hn : (n : ℝ) ≤ 2 * T + 1 := by
    simpa only [n, Nat.cast_add, Nat.cast_one, add_le_add_iff_right] using
      (Nat.floor_le (show 0 ≤ 2 * T by linarith))
  have hscale : 2 * T + 1 ≤ (2 * (q : ℝ) * T) ^ 2 := by
    have hqT := mul_le_mul_of_nonneg_right hq (show 0 ≤ T by linarith)
    have hs : (2 * T) ^ 2 ≤ (2 * (q : ℝ) * T) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith only [hqT]) 2
    nlinarith only [hT, hs, sq_nonneg (T - 2)]
  have hlog := Real.log_le_log (show 0 < (n : ℝ) by exact_mod_cast Nat.succ_pos _) (hn.trans hscale)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  change (∑ k ∈ range n, ((k : ℝ) + 1)⁻¹) ≤ _
  rw [hsum]
  linarith only [h, hL, hlog]

/-- The Gram row estimate with the exact interval kernel. The harmonic sum
over ordinate bins uses one logarithm in addition to the zero-count logarithm. -/
theorem zero_row_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ {T t : ℝ}, 2 ≤ T → |t| ≤ T → ∀ S ⊆ zeros χ T,
        (∑ ρ ∈ S, (zmult χ ρ : ℝ) / (1 + |t - ρ.im|)) ≤ C * Real.log (2 * q * T) ^ 2 := by
  obtain ⟨C, hC⟩ := zeroCount_holds
  let A := |C| + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hCA : C ≤ A := (le_abs_self _).trans (by dsimp [A]; linarith)
  refine ⟨12 * A, by positivity, ?_⟩
  intro q _ χ hχ T t hT ht S hS
  let L := Real.log (2 * (q : ℝ) * T)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hqT : 2 ≤ (q : ℝ) * T := by
    exact hT.trans (le_mul_of_one_le_left (by linarith) hq)
  have hcut (u : ℝ) (hu : |u| ≤ 3 * T) :
      zsumR χ u 1 (fun _ => 1) ≤ 2 * A * L := by
    have hbase : 1 ≤ (q : ℝ) * (|u| + 2) :=
      one_le_mul_of_one_le_of_one_le hq (by linarith [abs_nonneg u])
    have hlogarg : (q : ℝ) * (|u| + 2) ≤ (2 * q * T) ^ 2 := by
      calc
        _ ≤ (q : ℝ) * (4 * T) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := by nlinarith only [hqT, sq_nonneg ((q : ℝ) * T - 2)]
    have hlog := Real.log_le_log (by linarith only [hbase]) hlogarg
    rw [Real.log_pow] at hlog
    exact (hC q χ hχ u).trans ((mul_le_mul_of_nonneg_right hCA (Real.log_nonneg hbase)).trans
      ((mul_le_mul_of_nonneg_left hlog hA.le).trans_eq (by dsimp [L]; ring)))
  let N := ⌊2 * T⌋₊ + 1
  let B (u : ℝ) (ρ : ℂ) : ℝ := if ρ ∈ zerosIn χ u 1 then 1 else 0
  have hbins (k : ℕ) (hk : k ∈ range N) (u : ℝ) (hu : |u| ≤ |t| + (k : ℝ)) :
      (∑ ρ ∈ S, (zmult χ ρ : ℝ) * B u ρ) ≤ 2 * A * L := by
    have hkT : (k : ℝ) ≤ 2 * T :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hk))).trans (Nat.floor_le (by linarith))
    exact (sum_indicator_le_zsumR χ u 1 S (zfin χ u 1)).trans (hcut u (by linarith))
  change (∑ ρ ∈ S, (zmult χ ρ : ℝ) / (1 + |t - ρ.im|)) ≤ 12 * A * L ^ 2
  calc
    _ ≤ ∑ ρ ∈ S, (zmult χ ρ : ℝ) * ∑ k ∈ range N, ((k : ℝ) + 1)⁻¹ *
        (B (t + k) ρ + B (t - k) ρ) := by
      apply sum_le_sum
      intro ρ hρ
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (ordinate_kernel_le_windows χ ht (mem_zeros.mp (hS hρ)))
        (Nat.cast_nonneg _)
    _ = ∑ k ∈ range N, ((k : ℝ) + 1)⁻¹ *
        ((∑ ρ ∈ S, (zmult χ ρ : ℝ) * B (t + k) ρ) +
         (∑ ρ ∈ S, (zmult χ ρ : ℝ) * B (t - k) ρ)) := by
      simp only [mul_sum, ← sum_add_distrib]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun ρ _ => by ring
    _ ≤ ∑ k ∈ range N, ((k : ℝ) + 1)⁻¹ * (4 * A * L) := by
      apply sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hk₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h₁ := hbins k hk (t + k) (by simpa only [abs_of_nonneg hk₀] using abs_add_le t (k : ℝ))
      have h₂ := hbins k hk (t - k) (by simpa only [abs_of_nonneg hk₀] using abs_sub t (k : ℝ))
      linarith only [h₁, h₂]
    _ ≤ (3 * L) * (4 * A * L) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (shifted_harmonic_le q hT)
        (by positivity [majorArc_log_one_le hq hT] : 0 ≤ 4 * A * L)
    _ = _ := by ring

/-- The centered prefix explicit formula, uniform for a bounded ratio of
endpoint to truncation height. Both ends of every window use the same zeros. -/
theorem fixed_height_explicit (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ {T u : ℝ}, 2 ≤ T → T ≤ u → u ≤ 128 * T →
        ‖(∑ n ∈ Icc 0 ⌊u⌋₊, majorArcCentered χ n) +
          zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤ C * Real.log (2 * q * T) ^ 2 := by
  obtain ⟨A, hA⟩ := GlobalTheory.T.norm_psi0_add_zsum_le
  obtain ⟨B, hB, hZ⟩ := majorArc_zero_reciprocal_bound H
  let a := |A| + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hAa : A ≤ a := (le_abs_self A).trans (by dsimp [a]; linarith)
  refine ⟨a * (3205 + B) + 1, by positivity, ?_⟩
  intro q _ χ hχ T u hT hTu huT
  let L := Real.log (2 * (q : ℝ) * T)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hTp : 0 < T := by linarith
  have hup : 0 < u := hTp.trans_le hTu
  have hL : 1 ≤ L := majorArc_log_one_le hq hT
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL, sq_nonneg (L - 1)]
  have hqu : 1 ≤ (q : ℝ) * u := one_le_mul_of_one_le_of_one_le hq (by linarith)
  have hquT : 1 ≤ (q : ℝ) * u * T := one_le_mul_of_one_le_of_one_le hqu (by linarith)
  have hscale : (q : ℝ) * u * T ≤ (2 * q * T) ^ 5 := by
    have hq₂ : (q : ℝ) ≤ q ^ 2 := by
      simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg q)
    have hqT : 4 ≤ 2 * (q : ℝ) * T := by
      have h := le_mul_of_one_le_left hTp.le hq
      linarith
    calc
      _ ≤ (q : ℝ) * (128 * T) * T := by gcongr
      _ = (q : ℝ) * (128 * T ^ 2) := by ring
      _ ≤ (q : ℝ) ^ 2 * (128 * T ^ 2) := by gcongr
      _ = 32 * (2 * (q : ℝ) * T) ^ 2 := by ring
      _ ≤ (2 * (q : ℝ) * T) ^ 3 * (2 * (q : ℝ) * T) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact (by norm_num : (32 : ℝ) ≤ (4 : ℝ) ^ 3).trans (pow_le_pow_left₀ (by norm_num) hqT 3)
      _ = _ := by ring
  have hlog := Real.log_le_log (by linarith only [hquT]) hscale
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hsq : Real.log ((q : ℝ) * u * T) ^ 2 ≤ 25 * L ^ 2 :=
    (pow_le_pow_left₀ (Real.log_nonneg hquT) hlog 2).trans_eq (by dsimp only [L]; ring)
  have hscaled : u * Real.log (q * u * T) ^ 2 / T ≤ 3200 * L ^ 2 := by
    apply (div_le_iff₀ hTp).2
    exact (mul_le_mul huT hsq (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hlog' : Real.log ((q : ℝ) * u) ≤ 5 * L ^ 2 := by
    have hmono : (q : ℝ) * u ≤ (q : ℝ) * u * T :=
      le_mul_of_one_le_right (by positivity) (show 1 ≤ T by linarith)
    refine (Real.log_le_log (by linarith only [hqu]) hmono).trans ?_
    linarith only [hlog, hLsq]
  have hZlow := (hZ q χ hχ T hT).1
  have hZ₀ : 0 ≤ zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) := by rw [zsumR_eq]; positivity
  have hraw := hA q χ hχ u T hT hTu
  let Z := zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)
  let P := ∑ n ∈ Icc 0 ⌊u⌋₊, majorArcCentered χ n
  have herror : ‖GlobalTheoryTheory.psi0 χ u + Z‖ ≤ a * ((3205 + B) * L ^ 2) := by
    refine hraw.trans ((mul_le_mul_of_nonneg_right hAa
      (by positivity [Real.log_nonneg hqu])).trans (mul_le_mul_of_nonneg_left ?_ ha.le))
    change zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) ≤ B * L ^ 2 at hZlow
    linarith only [hscaled, hlog', hZlow]
  change ‖P + Z‖ ≤ _
  rw [show P + Z = (P - GlobalTheoryTheory.psi0 χ u) + (GlobalTheoryTheory.psi0 χ u + Z) by abel]
  refine (norm_add_le _ _).trans ((add_le_add (centered_prefix_sub_psi0 χ hup.le) herror).trans ?_)
  change 1 + a * ((3205 + B) * L ^ 2) ≤ (a * (3205 + B) + 1) * L ^ 2
  linarith only [hL, hLsq]

end

end Goldbach.MovingWindow
