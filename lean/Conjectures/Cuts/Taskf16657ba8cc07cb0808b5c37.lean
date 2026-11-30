import Mathlib

open Finset MeasureTheory
open scoped Topology

namespace PacketMesh

noncomputable section

private def weight (k : ℕ) : ℝ := if k.Prime then Real.log (k : ℝ) else 0
private def high (n k : ℕ) : ℝ := weight k - (if k^3 ≤ n then weight k else 0)
private def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)
private def value (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n+1), (high n k : ℂ)*phase (2*Real.pi*((k : ℝ)*t))

private theorem weight_pos (k : ℕ) : 0 ≤ weight k := by
  unfold weight
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

private theorem phase_distance (x z : ℝ) : ‖phase x - phase z‖ ≤ |x-z| := by
  have h : phase x - phase z = (phase (x-z)-1)*phase z := by
    rw [sub_mul, one_mul]
    unfold phase
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, sub_add_cancel]
  rw [h, norm_mul, show ‖phase z‖ = 1 from Complex.norm_exp_ofReal_mul_I z, mul_one]
  simpa only [phase, mul_comm, Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-z)

private theorem nearby {n : ℕ} {x z : ℝ}
    (h : |x-z| ≤ 1/(((n+1)^2 : ℕ) : ℝ)) : ‖value n x - value n z‖ ≤ 16 := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  have coeff (k : ℕ) : 0 ≤ high n k ∧ high n k ≤ weight k := by
    unfold high
    split_ifs <;> simp [weight_pos]
  have small : ((n : ℝ)+1)^2 * |x-z| ≤ 1 := by
    push_cast at h
    have hh := (le_div_iff₀ (sq_pos_of_pos hn)).mp h
    linarith
  have wt : (∑ k ∈ range (n+1), weight k) = Chebyshev.theta n := by
    rw [Chebyshev.theta_eq_sum_Icc]; simp only [Nat.floor_natCast]
    rw [Finset.sum_filter, ←Nat.range_succ_eq_Icc_zero]; rfl
  have hlog : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hw : Chebyshev.theta n ≤ 2 * (n : ℝ) :=
    (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
      (mul_le_mul_of_nonneg_right hlog (by positivity))
  unfold value
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ range (n+1), ‖(high n k : ℂ)*phase (2*Real.pi*((k:ℝ)*x)) -
        (high n k : ℂ)*phase (2*Real.pi*((k:ℝ)*z))‖ := norm_sum_le .. 
    _ ≤ ∑ k ∈ range (n+1), weight k * (2*Real.pi*(n:ℝ)*|x-z|) := by
      apply sum_le_sum
      intro k hk
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (coeff k).1]
      apply mul_le_mul (coeff k).2 _ (norm_nonneg _) (weight_pos k)
      apply (phase_distance _ _).trans
      rw [show 2*Real.pi*((k:ℝ)*x) - 2*Real.pi*((k:ℝ)*z) = (2*Real.pi*(k:ℝ))*(x-z) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*(k:ℝ))]
      gcongr
      exact_mod_cast (show k ≤ n from Nat.le_of_lt_succ (mem_range.mp hk))
    _ = Chebyshev.theta n * (2*Real.pi*(n:ℝ)*|x-z|) := by rw [← sum_mul, wt]
    _ ≤ (2*(n:ℝ)) * (2*4*(n:ℝ)*|x-z|) := by gcongr; exact Real.pi_le_four
    _ ≤ 16 := by
      have hsq : (n:ℝ)^2 ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
      nlinarith only [(mul_le_mul_of_nonneg_right hsq (abs_nonneg (x-z))).trans small]

private theorem wider {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : 4096 ≤ y) (hab : |a-b| ≤ 16) (hl : y < a^2) (hu : a^2 ≤ 2*y) :
    y/4 < b^2 ∧ b^2 ≤ 4*y := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hab
  have h64 : 64 ≤ a := by nlinarith only [hl,hy,sq_nonneg (a-64),ha, mul_nonneg ha (by linarith : 0 ≤ a+64)]
  have lb : a/2 < b := by linarith
  have ub : b ≤ (5/4)*a := by linarith
  constructor
  · nlinarith only [hl,mul_pos (sub_pos.mpr lb) (by linarith : 0 < b+a/2)]
  · nlinarith only [hu,hy,pow_le_pow_left₀ hb ub 2]

private theorem grid_cell (M : ℕ) (hM : 0 < M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ i < M, t ∈ Set.Icc ((i : ℝ)/M) (((i : ℝ)+1)/M) := by
  have hp : (0 : ℝ) < M := by exact_mod_cast hM
  by_cases he : t = 1
  · subst t
    refine ⟨M-1, by omega, ?_, ?_⟩
    all_goals rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    · rw [div_le_iff₀ hp]; linarith
    · rw [le_div_iff₀ hp]; linarith
  · have hlt : t*(M : ℝ) < M := by nlinarith only [mul_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 he)) hp]
    refine ⟨⌊t*(M : ℝ)⌋₊, (Nat.floor_lt (mul_nonneg ht.1 hp.le)).mpr hlt, ?_, ?_⟩
    · exact (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg ht.1 hp.le))
    · exact (le_div_iff₀ hp).mpr (Nat.lt_floor_add_one _).le

private theorem grid_area (M : ℕ) (C : Set ℕ) (hC : ∀ i ∈ C, i < M) (A : Set ℝ)
    (cover : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ A →
      ∃ i ∈ C, t ∈ Set.Icc ((i : ℝ)/M) (((i : ℝ)+1)/M)) (hM : 0 < M) :
    (∫ t in (0 : ℝ)..1, A.indicator (fun _ => (1 : ℝ)) t) ≤ (C.ncard : ℝ)/M := by
  classical
  let s := (range M).filter (fun i => i ∈ C)
  have hm (i : ℕ) : i ∈ s ↔ i ∈ C := by
    simp only [s, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨hC i h, h⟩⟩
  have hc : (s : Set ℕ) = C := Set.ext hm
  let cell (i : ℕ) := Set.Icc ((i : ℝ)/M) (((i : ℝ)+1)/M)
  let U := ⋃ i ∈ s, cell i
  have hp : (0 : ℝ) < M := by exact_mod_cast hM
  have hU : MeasurableSet U := MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    (measurableSet_Icc : MeasurableSet (cell i))
  have hf : volume U ≠ ⊤ := ne_of_lt <| (measure_biUnion_finset_le s cell).trans_lt
    (ENNReal.sum_lt_top.mpr (fun i _ => by dsimp [cell]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
  by_cases hI : IntervalIntegrable (A.indicator (fun _ => (1 : ℝ))) volume 0 1
  · calc
      _ ≤ ∫ t in (0 : ℝ)..1, U.indicator (fun _ => (1 : ℝ)) t := by
        apply intervalIntegral.integral_mono_on (by norm_num) hI
          ⟨intervalIntegrable_const.1.indicator hU, intervalIntegrable_const.2.indicator hU⟩
        intro t ht
        by_cases ha : t ∈ A
        · obtain ⟨i, hi, hc⟩ := cover t ht ha
          have hu : t ∈ U := Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨(hm i).mpr hi, hc⟩⟩
          simp [ha, hu]
        · by_cases hu : t ∈ U <;> simp [ha,hu]
      _ ≤ volume.real U := by
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_indicator_const _ hU,
          smul_eq_mul, mul_one, measureReal_restrict_apply hU]
        exact measureReal_mono Set.inter_subset_left hf
      _ ≤ ∑ i ∈ s, volume.real (cell i) := measureReal_biUnion_finset_le s cell
      _ = _ := by
        have hlen (i : ℕ) : volume.real (cell i) = 1/(M : ℝ) := by
          change volume.real (Set.Icc ((i : ℝ)/M) (((i : ℝ)+1)/M)) = _
          rw [Real.volume_real_Icc_of_le (div_le_div_of_nonneg_right (by linarith) hp.le)]
          ring
        simp only [hlen, sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset, hc, mul_one_div]
  · rw [intervalIntegral.integral_undef hI]; positivity

theorem sampling : ∃ N : ℕ, ∀ n ≥ N, ∀ (D : Set ℝ) (y : ℝ), (n : ℝ) ≤ y →
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
      let F := fun t : ℝ => ‖∑ k ∈ Finset.range (n+1),
        ((w k - (if k^3 ≤ n then w k else 0) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ((k : ℝ)*t) : ℝ) : ℂ) * Complex.I)‖^2
      let M : ℕ := (n+1)^2
      let g := fun i : ℕ => (i : ℝ)/(M : ℝ)
      let C := {i : ℕ | i < M ∧ (∃ t ∈ D, |t - g i| ≤ 1/(M : ℝ)) ∧
        y/4 < F (g i) ∧ F (g i) ≤ 4*y}
      (∫ t in (0 : ℝ)..1, (D ∩ {x : ℝ | y < F x ∧ F x ≤ 2*y}).indicator
        (fun _ => (1 : ℝ)) t) ≤ (C.ncard : ℝ)/(M : ℝ) := by
  refine ⟨4096, ?_⟩
  intro n hn D y hy w F M g C
  have hM : 0 < M := by dsimp [M]; positivity
  apply grid_area M C (fun _ h => h.1) _ _ hM
  intro t ht hbin
  obtain ⟨i, hi, hcell⟩ := grid_cell M hM t ht
  have hd : |t-g i| ≤ 1/(M : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hcell.1)]
    change t - (i : ℝ)/M ≤ 1/(M : ℝ)
    linarith only [hcell.2, add_div (i : ℝ) 1 (M : ℝ)]
  have hclose := (abs_norm_sub_norm_le (value n t) (value n (g i))).trans (nearby hd)
  have hwide := wider (norm_nonneg _) (norm_nonneg _)
    (le_trans (by exact_mod_cast hn : (4096 : ℝ) ≤ n) hy) hclose hbin.2.1 hbin.2.2
  exact ⟨i, ⟨hi, ⟨t,hbin.1,hd⟩,hwide⟩, hcell⟩

end

end PacketMesh


theorem Conjectures.Cuts.Taskf16657ba8cc07cb0808b5c37 : (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     ∀ (x4 : Set ℝ) (x5 : ℝ),       ↑x2 ≤ x5 →         have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);         have x8 : ℝ → ℝ := fun (x8 : ℝ) => ‖∑ x9 ∈ Finset.range (x2 + (1 : ℕ)), ↑(x7 x9 - if x9 ^ (3 : ℕ) ≤ x2 then x7 x9 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x9 * x8)) * Complex.I)‖ ^ (2 : ℕ);         have x9 : ℕ := (x2 + (1 : ℕ)) ^ (2 : ℕ);         have x10 : ℕ → ℝ := fun (x10 : ℕ) => ↑x10 / ↑x9;         have x11 : Set ℕ := {x11 : ℕ | x11 < x9 ∧ (∃ x12 ∈ x4, |x12 - x10 x11| ≤ (1 : ℝ) / ↑x9) ∧ x5 / (4 : ℝ) < x8 (x10 x11) ∧ x8 (x10 x11) ≤ (4 : ℝ) * x5};         ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x4 ∩ {x13 : ℝ | x5 < x8 x13 ∧ x8 x13 ≤ (2 : ℝ) * x5}).indicator (fun (x13 : ℝ) => (1 : ℝ)) x12 ≤ ↑x11.ncard / ↑x9) := PacketMesh.sampling
