import Goldbach.BohrCubicBands
import Goldbach.BohrCubicCorrelation

/-! A Bohr set of cubic logarithmic rank in the sixfold difference set. -/

namespace Goldbach.BohrCubic
open Finset Bogolyubov
open scoped Classical Pointwise BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem orbit_density {N a u d m t : ℕ} (ha : 0 < a)
    (hU : a^m ≤ 2*u) (hf : u*N ≤ N^m*d) (ht : N ≤ 2^t*a) :
    N ≤ 2^(1+t*m)*d := by
  have h₁ := Nat.mul_le_mul_right N hU
  have h₂ := Nat.mul_le_mul_left 2 hf
  have h₃ := Nat.pow_le_pow_left ht m
  rw [mul_pow, ← pow_mul] at h₃
  apply Nat.le_of_mul_le_mul_left (c := a^m) _ (pow_pos ha _)
  rw [pow_add, pow_one]
  linarith only [h₁, h₂, Nat.mul_le_mul_right d h₃]

omit [AddCommGroup G] [Fintype G] in
private theorem good_tuples {m : ℕ} (A : Finset G) (q : (Fin m → G) → ℝ)
    {M : ℝ} (hM : 0 < M) (hq : ∀ w, 0 ≤ q w) (h : (𝔼 w ∈ tuples A m, q w) ≤ M) :
    ∃ U : Finset (Fin m → G), A.card^m ≤ 2*U.card ∧ ∀ w ∈ U, q w ≤ 2*M := by
  classical
  refine ⟨(tuples A m).filter (fun w => q w ≤ 2*M), ?_, fun w hw => (mem_filter.mp hw).2⟩
  simpa only [tuples, Fintype.card_piFinset_const] using half_good (tuples A m) q hM hq h

/-- Translations between good samples in one diagonal orbit nearly preserve
the indicator of the chosen level set in counting `L¹`. -/
theorem level_periods (A : Finset G) (hA : A.Nonempty) (t : ℕ)
    (ht : Fintype.card G ≤ 2 ^ t * A.card) :
    ∃ V T : Finset G, V.Nonempty ∧ V ⊆ (A+A)-A ∧ T.Nonempty ∧
      Fintype.card G ≤ 2 ^ (1 + t * sampleCount (mesh t)) * T.card ∧
      ∀ a ∈ T, ∑ x : G, |bit (x+a ∈ V) - bit (x ∈ V)| ≤ (V.card : ℝ) / 32 := by
  classical
  let b := mesh t
  let m := sampleCount b
  let f := sumIndicator A
  let g := averageShift A f
  have hb : 0 < b := by dsimp [b, mesh]; omega
  have hg (x : G) : 0 ≤ g x := expect_nonneg (fun a _ => (sumIndicator_bounds A (x+a)).1)
  obtain ⟨hA₀, hsup⟩ := level_support A hA b hb
  obtain ⟨j, hj, htilt⟩ := tilted_level g hg t
    (ht.trans (Nat.mul_le_mul_left _ (card_le_card hA₀))) (hA.mono hA₀)
  let v := threshold b (j+1)
  let V := level g b (j+1)
  have hV : V.Nonempty := (hA.mono hA₀).mono (level_mono _ b (Nat.zero_le _))
  have hVc : (0 : ℝ) < V.card := Nat.cast_pos.mpr hV.card_pos
  let q (w : Fin m → G) := mismatch f v V w
  obtain ⟨U, hUc, good⟩ := good_tuples A q (M := (V.card : ℝ) / 128) (by positivity)
    (fun w => sum_nonneg (fun _ _ => abs_nonneg _)) (band_error A hA f (sumIndicator_bounds A) b hb j htilt)
  have hU : U.Nonempty := card_pos.mp (by have := pow_pos hA.card_pos m; omega)
  obtain ⟨T, w, t₀, hT, hTc, h₀, hw⟩ := tuple_fibre U hU
  refine ⟨V, T, hV, hsup _ (by change j+1 < mesh t; omega), hT, ?_, ?_⟩
  · exact orbit_density hA.card_pos hUc hTc ht
  intro a ha
  let w₀ (i : Fin m) := w i + t₀
  let w₁ (i : Fin m) := w i + (t₀+a)
  have h₁ := good w₀ h₀
  have h₂ := good w₁ (hw a ha)
  have he (x : G) : empirical f v w₀ (x+a) = empirical f v w₁ x := by
    have hh : ∀ i, (x+a) + w₀ i = x + w₁ i := fun i => by dsimp [w₀,w₁]; abel
    simp only [empirical, sampleSum, hh]
  calc
    _ ≤ ∑ x : G, (|empirical f v w₀ (x+a) - bit (x+a ∈ V)| +
        |empirical f v w₁ x - bit (x ∈ V)|) := by
      apply sum_le_sum
      intro x _
      rw [abs_sub_comm (empirical f v w₀ (x+a)), he]
      exact abs_sub_le _ _ _
    _ = q w₀ + q w₁ := by
      rw [sum_add_distrib, sum_translate (fun x => |empirical f v w₀ x - bit (x ∈ V)|)]
      rfl
    _ ≤ _ := by linarith only [h₁, h₂]

/-- The binary-density form used for transferring to a Freiman model. -/
theorem dense_bohr_binary (A : Finset G) (hA : A.Nonempty) (t : ℕ)
    (ht : Fintype.card G ≤ 2 ^ t * A.card) :
    ∃ F : Finset (AddChar G ℂ), (F.card : ℝ) + 1 ≤ 2 ^ 40 * ((t : ℝ)+1) ^ (3 : ℕ) ∧
      ∀ x, InBohr F (1 / (10 * (F.card + 1 : ℝ))) x → x ∈ (A+A+A)-(A+A+A) := by
  classical
  obtain ⟨V, T, hV, hVA, hT, hsize, hp⟩ := level_periods A hA t ht
  obtain ⟨F, hF, hin⟩ := autocorrelation_bohr V T hV hT hp
  refine ⟨F, ?_, fun x hx => ?_⟩
  · let q := 1 + t * sampleCount (mesh t)
    have hTc : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
    have hNc : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    have hd : (Fintype.card G : ℝ) / T.card ≤ 2 ^ q :=
      (div_le_iff₀ hTc).mpr (by exact_mod_cast hsize)
    have hh := Real.log_le_log (div_pos hNc hTc) hd
    rw [Real.log_pow] at hh
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hq : Real.log ((Fintype.card G : ℝ) / T.card) ≤ q :=
      hh.trans (by simpa using mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) q))
    have hh' := hF.trans (mul_le_mul_of_nonneg_left hq (by norm_num))
    dsimp only [q, sampleCount, mesh] at hh'
    push_cast at hh'
    linarith only [hh', Nat.cast_nonneg (α := ℝ) t, sq_nonneg (t : ℝ),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) t) 3]
  · obtain ⟨y, hy, z, hz, rfl⟩ := mem_sub.mp (hin _ hx)
    obtain ⟨u, hu, a, ha, rfl⟩ := mem_sub.mp (hVA hy)
    obtain ⟨w, hw, d, hd, rfl⟩ := mem_sub.mp (hVA hz)
    rw [show u-a-(w-d) = (u+d)-(w+a) by abel]
    exact sub_mem_sub (add_mem_add hu hd) (add_mem_add hw ha)

/-- A nonempty subset of density `α` of any finite abelian group has a Bohr
neighbourhood of rank at most `2^43 (1 + log(1/α))³` in `3A-3A`, with chordal
radius `1/(10(r+1))`. -/
theorem dense_bohr (A : Finset G) (hA : A.Nonempty) :
    ∃ F : Finset (AddChar G ℂ),
      (F.card : ℝ) + 1 ≤ 2 ^ 43 * (1 + Real.log ((Fintype.card G : ℝ) / A.card)) ^ (3 : ℕ) ∧
      ∀ x, InBohr F (1 / (10 * (F.card + 1 : ℝ))) x → x ∈ (A+A+A)-(A+A+A) := by
  let d := (Fintype.card G : ℝ) / A.card
  have ha : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hd : 1 ≤ d := (one_le_div ha).mpr (by exact_mod_cast card_le_univ A)
  have hlog := Real.log_nonneg hd
  let t := ⌈2 * Real.log d⌉₊
  have ht : 2 * Real.log d ≤ t := Nat.le_ceil _
  have hden : Fintype.card G ≤ 2^t * A.card := by
    have hh : d ≤ (2 : ℝ)^t := by
      apply (Real.log_le_log_iff (zero_lt_one.trans_le hd) (by positivity)).mp
      rw [Real.log_pow]
      have h2 := mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
        (Nat.cast_nonneg (α := ℝ) t)
      linarith
    exact_mod_cast (div_le_iff₀ ha).mp hh
  obtain ⟨F, hF, hin⟩ := dense_bohr_binary A hA t hden
  refine ⟨F, hF.trans ?_, hin⟩
  have ht' : (t : ℝ) + 1 ≤ 2 * (1 + Real.log d) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.log d by linarith)
    dsimp only [t]; linarith
  calc
    _ ≤ 2 ^ 40 * (2 * (1 + Real.log d)) ^ (3 : ℕ) := by gcongr
    _ = _ := by change _ = (2 : ℝ)^43 * (1+Real.log d)^3; ring

end Goldbach.BohrCubic
