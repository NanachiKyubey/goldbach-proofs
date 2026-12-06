import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

namespace GoldbachBridge.MellinGrid

open Finset
open scoped ComplexConjugate

/-- The Mellin phase with angular frequency in radians. -/
noncomputable def gridPhase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

/-- Gram entry on the N samples indexed by 0 through N−1. -/
noncomputable def gramKernel (N : ℕ) (u : ℝ) : ℂ :=
  ∑ j ∈ range N, gridPhase (u * j / N)

/-- A finite Mellin polynomial sampled on the logarithmic grid. -/
noncomputable def gridValue {ι : Type*} (S : Finset ι) (f : ι → ℝ) (b : ι → ℂ)
    (N j : ℕ) : ℂ := ∑ i ∈ S, b i * gridPhase (f i * j / N)

private theorem phase_norm (x : ℝ) : ‖gridPhase x‖ = 1 := Complex.norm_exp_I_mul_ofReal x

private theorem phase_pow (x : ℝ) (j : ℕ) : gridPhase ((j : ℝ)*x) = (gridPhase x)^j := by
  unfold gridPhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem phase_sub (u v : ℝ) : gridPhase u * conj (gridPhase v) = gridPhase (u-v) := by
  unfold gridPhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
  ring

private theorem chord_lower {x : ℝ} (hx : |x| ≤ 1) : |x|/2 ≤ ‖gridPhase x-1‖ := by
  have hπ := Real.two_le_pi
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hsmall : |x/2| ≤ Real.pi/2 := by rw [abs_div, abs_of_pos htwo]; linarith
  have hch := Real.mul_abs_le_abs_sin hsmall
  have hhalf : (1/2 : ℝ) ≤ 2/Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
  have hp := mul_le_mul_of_nonneg_right hhalf (abs_nonneg (x/2))
  rw [gridPhase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos htwo]
  rw [abs_div, abs_of_pos htwo] at hp hch
  linarith

/-- On the no-alias band, a Gram entry decays as N divided by one plus separation. -/
theorem mellin_grid_kernel_bound (N : ℕ) (hN : 0 < N) (u : ℝ) (hu : |u| ≤ N) :
    ‖gramKernel N u‖ ≤ 8*(N : ℝ)/(1+|u|) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let x := u/(N : ℝ)
  have hx : |x| = |u|/N := by simp only [x, abs_div, abs_of_pos hNr]
  have hshort : |x| ≤ 1 := hx.trans_le ((div_le_one hNr).mpr hu)
  have trivial : ‖gramKernel N u‖ ≤ N := calc
    _ ≤ ∑ j ∈ range N, ‖gridPhase (u*j/N)‖ := norm_sum_le _ _
    _ = _ := by simp [phase_norm]
  have hgeom : gramKernel N u = ∑ j ∈ range N, (gridPhase x)^j := by
    apply sum_congr rfl
    intro j _
    rw [← phase_pow]
    congr 1
    unfold x
    ring
  have product : ‖gramKernel N u‖ * ‖gridPhase x-1‖ ≤ 2 := calc
    _ = ‖(gridPhase x)^N-1‖ := by rw [← norm_mul, hgeom, geom_sum_mul]
    _ ≤ ‖(gridPhase x)^N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = _ := by norm_num [phase_norm]
  have bound := (mul_le_mul_of_nonneg_left (chord_lower hshort) (norm_nonneg _)).trans product
  have hprod : ‖gramKernel N u‖*|u| ≤ 4*(N : ℝ) := by
    rw [hx] at bound
    have eqn : (‖gramKernel N u‖*|u|/2)/(N : ℝ) =
        ‖gramKernel N u‖*(|u|/(N : ℝ)/2) := by ring
    have h' := (div_le_iff₀ hNr).mp (eqn.trans_le bound)
    linarith
  apply (le_div_iff₀ (by positivity : 0 < 1+|u|)).mpr
  linarith only [hprod,trivial,hNr]

/-- Exact Gram expansion for complex coefficients, retaining coincident frequencies. -/
theorem mellin_grid_gram_identity {ι : Type*} (S : Finset ι) (f : ι → ℝ) (b : ι → ℂ) (N : ℕ) :
    (((∑ j ∈ range N, ‖gridValue S f b N j‖^2) : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ k ∈ S, b i * conj (b k) * gramKernel N (f i-f k) := by
  have hp (j : ℕ) (i k : ι) :
      (b i*gridPhase (f i*j/N)) * conj (b k*gridPhase (f k*j/N)) =
        b i*conj (b k)*gridPhase ((f i-f k)*j/N) := by
    rw [map_mul, show (f i-f k)*(j : ℝ)/N = f i*j/N-f k*j/N by ring, ← phase_sub]
    ring
  have per (j : ℕ) : ((‖gridValue S f b N j‖^2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ k ∈ S, b i*conj (b k)*gridPhase ((f i-f k)*j/N) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, gridValue, map_sum, sum_mul]
    simp only [mul_sum, hp]
  calc
    _ = ∑ j ∈ range N, ∑ i ∈ S, ∑ k ∈ S, b i*conj (b k)*gridPhase ((f i-f k)*j/N) := by
      rw [Complex.ofReal_sum]
      exact sum_congr rfl (fun j _ => per j)
    _ = ∑ i ∈ S, ∑ k ∈ S, ∑ j ∈ range N, b i*conj (b k)*gridPhase ((f i-f k)*j/N) := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by simp only [gramKernel,mul_sum]

/-- Absolute double-sum form, usable directly with nonuniform zero multiplicities. -/
theorem mellin_grid_gram_double_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) (b : ι → ℂ)
    (N : ℕ) (hN : 0 < N) (hband : ∀ i ∈ S, ∀ k ∈ S, |f i-f k| ≤ N) :
    ∑ j ∈ range N, ‖gridValue S f b N j‖^2 ≤
      8*(N : ℝ)*∑ i ∈ S, ∑ k ∈ S, ‖b i‖*‖b k‖/(1+|f i-f k|) := by
  calc
    _ = ‖(((∑ j ∈ range N, ‖gridValue S f b N j‖^2) : ℝ) : ℂ)‖ :=
      (Complex.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)).symm
    _ = _ := congrArg norm (mellin_grid_gram_identity S f b N)
    _ ≤ ∑ i ∈ S, ∑ k ∈ S, ‖b i*conj (b k)*gramKernel N (f i-f k)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      rw [norm_mul, norm_mul, Complex.norm_conj]
      calc
        _ ≤ ‖b i‖*‖b k‖*(8*N/(1+|f i-f k|)) := mul_le_mul_of_nonneg_left
          (mellin_grid_kernel_bound N hN _ (hband i hi k hk)) (by positivity)
        _ = _ := by ring

private theorem schur_sum {ι : Type*} (S : Finset ι) (v : ι → ℝ) (w : ι → ι → ℝ) (C : ℝ)
    (hw : ∀ i k, 0 ≤ w i k) (hsym : ∀ i k, w i k = w k i)
    (hrow : ∀ i ∈ S, ∑ k ∈ S, w i k ≤ C) :
    ∑ i ∈ S, ∑ k ∈ S, v i*v k*w i k ≤ C*∑ i ∈ S, (v i)^2 := by
  have htwo (i k : ι) : 2*(v i*v k*w i k) ≤ ((v i)^2+(v k)^2)*w i k := by
    have hx := mul_le_mul_of_nonneg_right
      (show 2*(v i*v k) ≤ (v i)^2+(v k)^2 by nlinarith only [sq_nonneg (v i-v k)]) (hw i k)
    linarith only [hx]
  have hswap : (∑ i ∈ S, ∑ k ∈ S, (v k)^2*w i k) =
      ∑ i ∈ S, ∑ k ∈ S, (v i)^2*w i k := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [hsym k i]
  have h₁ : 2*(∑ i ∈ S, ∑ k ∈ S, v i*v k*w i k) ≤
      2*(∑ i ∈ S, (v i)^2*(∑ k ∈ S, w i k)) := calc
    _ = ∑ i ∈ S, ∑ k ∈ S, 2*(v i*v k*w i k) := by simp only [mul_sum]
    _ ≤ ∑ i ∈ S, ∑ k ∈ S, ((v i)^2+(v k)^2)*w i k :=
      sum_le_sum fun i _ => sum_le_sum fun k _ => htwo i k
    _ = (∑ i ∈ S, ∑ k ∈ S, (v i)^2*w i k) + (∑ i ∈ S, ∑ k ∈ S, (v i)^2*w i k) := by
      simp only [add_mul,sum_add_distrib,hswap]
    _ = _ := by rw [two_mul]; simp only [mul_sum]
  have h₂ : (∑ i ∈ S, (v i)^2*(∑ k ∈ S, w i k)) ≤ C*∑ i ∈ S, (v i)^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)).trans_eq
      (mul_comm _ _)
  linarith only [h₁,h₂]

/-- Schur form with a frequency-dependent row estimate supplied by the caller. -/
theorem mellin_grid_gram_schur {ι : Type*} (S : Finset ι) (f : ι → ℝ) (b : ι → ℂ)
    (N : ℕ) (C : ℝ) (hN : 0 < N) (hband : ∀ i ∈ S, ∀ k ∈ S, |f i-f k| ≤ N)
    (hrow : ∀ i ∈ S, ∑ k ∈ S, 1/(1+|f i-f k|) ≤ C) :
    ∑ j ∈ range N, ‖gridValue S f b N j‖^2 ≤ 8*N*C*∑ i ∈ S, ‖b i‖^2 := by
  have h := schur_sum S (fun i => ‖b i‖) (fun i k => 1/(1+|f i-f k|)) C
    (fun _ _ => by positivity) (fun i k => by rw [abs_sub_comm]) hrow
  simp only [mul_one_div] at h
  exact (mellin_grid_gram_double_sum S f b N hN hband).trans
    ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 8*(N : ℝ))).trans_eq (by ring))

private noncomputable def binGap (x y : ℝ) : ℕ := (⌊x⌋-⌊y⌋).natAbs

private theorem bin_gap_lt (x y : ℝ) : (binGap x y : ℝ) < |x-y|+1 := by
  have cast : (binGap x y : ℝ) = |(⌊x⌋ : ℝ)-(⌊y⌋ : ℝ)| := by
    rw [binGap,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
  rw [cast,abs_lt]
  have h₁ := Int.floor_le x
  have h₂ := Int.lt_floor_add_one x
  have h₃ := Int.floor_le y
  have h₄ := Int.lt_floor_add_one y
  constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y)]

private theorem bin_gap_fiber_card {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (B m : ℕ) (x : ℝ) (hbin : ∀ k : ℤ, (S.filter (fun i => ⌊f i⌋ = k)).card ≤ B) :
    (S.filter (fun i => binGap x (f i) = m)).card ≤ 2*B := by
  classical
  have hsub : S.filter (fun i => binGap x (f i)=m) ⊆
      S.filter (fun i => ⌊f i⌋=⌊x⌋-(m : ℤ)) ∪ S.filter (fun i => ⌊f i⌋=⌊x⌋+(m : ℤ)) := by
    intro i hi
    obtain ⟨hin,hgap⟩ := mem_filter.mp hi
    change (⌊x⌋-⌊f i⌋).natAbs = m at hgap
    rcases Int.natAbs_eq (⌊x⌋-⌊f i⌋) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hin, by omega⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hin, by omega⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by
    linarith only [hbin (⌊x⌋-m),hbin (⌊x⌋+m)]))

/-- Integer unit bins imply a harmonic bound on each row of the absolute Gram majorant. -/
theorem mellin_grid_bin_row {ι : Type*} (S : Finset ι) (f : ι → ℝ) (B : ℕ) (T x : ℝ)
    (hT : 0 ≤ T) (hx : |x| ≤ T) (hf : ∀ i ∈ S, |f i| ≤ T)
    (hbin : ∀ k : ℤ, (S.filter (fun i => ⌊f i⌋ = k)).card ≤ B) :
    ∑ i ∈ S, 1/(1+|x-f i|) ≤ 4*(1+Real.log (2*T+2))*B := by
  classical
  let D := ⌊2*T⌋₊+2
  have hDpos : 0 < D := by dsimp [D]; omega
  have hDr : (D : ℝ) ≤ 2*T+2 := by
    dsimp [D]
    push_cast
    linarith only [Nat.floor_le (by positivity : 0 ≤ 2*T)]
  have member : ∀ i ∈ S, binGap x (f i) ∈ range D := by
    intro i hi
    have hdist : |x-f i| ≤ 2*T := (abs_sub x (f i)).trans (by linarith [hf i hi])
    have hgap := bin_gap_lt x (f i)
    apply mem_range.mpr
    exact_mod_cast (show (binGap x (f i) : ℝ) < D by
      dsimp [D]
      push_cast
      linarith only [hdist,hgap,Nat.lt_floor_add_one (2*T)])
  have hsplit (m : ℕ) :
      (∑ i ∈ S.filter (fun i => binGap x (f i)=m), 1/(1+|x-f i|)) ≤
        4*(B : ℝ)*((↑(m+1) : ℝ)⁻¹) := by
    calc
      _ ≤ ∑ _i ∈ S.filter (fun i => binGap x (f i)=m), (2/((m : ℝ)+1)) := by
        apply sum_le_sum
        intro i hi
        have hgap := bin_gap_lt x (f i)
        rw [(mem_filter.mp hi).2] at hgap
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        linarith only [hgap, abs_nonneg (x-f i)]
      _ = ((S.filter (fun i => binGap x (f i)=m)).card : ℝ)*(2/((m : ℝ)+1)) := by simp
      _ ≤ (2*(B : ℝ))*(2/((m : ℝ)+1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast bin_gap_fiber_card S f B m x hbin
      _ = _ := by push_cast; ring
  calc
    _ = ∑ m ∈ range D, ∑ i ∈ S.filter (fun i => binGap x (f i)=m), 1/(1+|x-f i|) :=
      (sum_fiberwise_of_maps_to member _).symm
    _ ≤ ∑ m ∈ range D, 4*B*((↑(m+1) : ℝ)⁻¹) := sum_le_sum fun m _ => hsplit m
    _ = 4*B*(harmonic D : ℝ) := by simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,mul_sum]
    _ ≤ 4*B*(1+Real.log (2*T+2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (harmonic_le_one_add_log D).trans (add_le_add le_rfl
        (Real.log_le_log (Nat.cast_pos.mpr hDpos) hDr))
    _ = _ := by ring

/-- Mean square of a sampled Mellin polynomial with at most B indexed frequencies
in each integer unit bin. Different indices may carry the same frequency. -/
theorem mellin_grid_mean_square {ι : Type*} (S : Finset ι) (f : ι → ℝ) (b : ι → ℂ)
    (N B : ℕ) (T : ℝ) (hN : 0 < N) (hT : 0 ≤ T) (hband : 2*T ≤ N)
    (hf : ∀ i ∈ S, |f i| ≤ T) (hbin : ∀ k : ℤ, (S.filter (fun i => ⌊f i⌋ = k)).card ≤ B) :
    ∑ j ∈ range N, ‖gridValue S f b N j‖^2 ≤
      32*N*(1+Real.log (2*T+2))*B*∑ i ∈ S, ‖b i‖^2 := by
  have hd i (hi : i ∈ S) k (hk : k ∈ S) : |f i-f k| ≤ N :=
    (abs_sub ..).trans (by linarith only [hf i hi,hf k hk,hband])
  exact (mellin_grid_gram_schur S f b N (4*(1+Real.log (2*T+2))*B) hN hd
    (fun i hi => mellin_grid_bin_row S f B T (f i) hT (hf i hi) hf hbin)).trans_eq (by ring)

/-- Natural multiplicities are permitted, including zero. In a bin they are counted
with total multiplicity and in the coefficient energy they appear to the first power. -/
theorem mellin_grid_weighted_mean_square {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (b : ι → ℂ) (m : ι → ℕ) (N B : ℕ) (T : ℝ)
    (hN : 0 < N) (hT : 0 ≤ T) (hband : 2*T ≤ N)
    (hf : ∀ i ∈ S, |f i| ≤ T)
    (hbin : ∀ k : ℤ, ∑ i ∈ S.filter (fun i => ⌊f i⌋=k), m i ≤ B) :
    ∑ j ∈ range N, ‖gridValue S f (fun i => (m i : ℂ)*b i) N j‖^2 ≤
      32*N*(1+Real.log (2*T+2))*B*∑ i ∈ S, (m i : ℝ)*‖b i‖^2 := by
  classical
  let copies : Finset (Σ _i : ι, ℕ) := S.sigma (fun i => range (m i))
  have hcopies (k : ℤ) :
      (copies.filter (fun x => ⌊f x.1⌋=k)).card ≤ B := by
    have heq : copies.filter (fun x => ⌊f x.1⌋=k) =
        (S.filter (fun i => ⌊f i⌋=k)).sigma (fun i => range (m i)) := by
      ext z
      simp [copies,and_left_comm,and_comm]
    rw [heq, card_sigma]
    simpa only [card_range] using hbin k
  have h := mellin_grid_mean_square copies (fun x => f x.1) (fun x => b x.1) N B T
    hN hT hband (fun x hx => hf _ (mem_sigma.mp hx).1) hcopies
  have hval (j : ℕ) : gridValue copies (fun x => f x.1) (fun x => b x.1) N j =
      gridValue S f (fun i => (m i : ℂ)*b i) N j := by
    simp only [gridValue,copies,sum_sigma,sum_const,card_range,nsmul_eq_mul,mul_assoc]
  have henergy : (∑ x ∈ copies, ‖b x.1‖^2) = ∑ i ∈ S, (m i : ℝ)*‖b i‖^2 := by
    simp only [copies,sum_sigma,sum_const,card_range,nsmul_eq_mul]
  simpa only [hval,henergy] using h

end GoldbachBridge.MellinGrid
