import Conjectures.Goldbach.AnalyticLargeSieve

open Finset

namespace EighthLargeSieve

noncomputable def S (N : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range N, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) : ℂ) *
    Complex.exp ((↑((2 : ℝ) * Real.pi * (↑k : ℝ) * t) : ℂ) * Complex.I)

theorem full_moment (N : ℕ) (hN : 2 ≤ N) :
    (∑ q ∈ Icc 1 N.sqrt, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      ‖S N ((a : ℝ) / q)‖ ^ 2) ≤ (Real.pi + 1) * (N : ℝ) ^ 2 * (Real.log N) ^ 2 := by
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hweight : ∀ k ∈ range N,
      ‖(↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) : ℂ)‖ ^ 2 ≤ (Real.log N) ^ 2 := by
    intro k hk
    have hnonneg : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
    have hle : ArithmeticFunction.vonMangoldt k ≤ Real.log N := by
      by_cases hz : k = 0
      · simpa [hz] using hlog
      · refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
        · exact_mod_cast Nat.pos_of_ne_zero hz
        · exact_mod_cast (mem_range.mp hk).le
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact pow_le_pow_left₀ hnonneg hle 2
  have henergy : (∑ k ∈ range N, ‖(↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) : ℂ)‖ ^ 2)
      ≤ (N : ℝ) * (Real.log N) ^ 2 := by
    calc
      _ ≤ ∑ _k ∈ range N, (Real.log N) ^ 2 := sum_le_sum hweight
      _ = _ := by simp
  have hls : (∑ q ∈ Icc 1 N.sqrt, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      ‖S N ((a : ℝ) / q)‖ ^ 2) ≤ (Real.pi * (N : ℝ) + (N.sqrt : ℝ) ^ 2) *
        ∑ k ∈ range N, ‖(↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) : ℂ)‖ ^ 2 := by
    simpa only [Nat.zero_add, Nat.Ico_zero_eq_range, S, mul_assoc] using
      (Conjectures.Goldbach.AnalyticLargeSieve 0 N N.sqrt
        (fun k : ℕ => (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) : ℂ)))
  have hsq : (N.sqrt : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
  calc
    _ ≤ _ := hls
    _ ≤ (Real.pi * (N : ℝ) + (N.sqrt : ℝ) ^ 2) * ((N : ℝ) * (Real.log N) ^ 2) :=
      mul_le_mul_of_nonneg_left henergy (by positivity)
    _ ≤ (Real.pi * (N : ℝ) + (N : ℝ)) * ((N : ℝ) * (Real.log N) ^ 2) :=
      mul_le_mul_of_nonneg_right (add_le_add_right hsq _) (by positivity)
    _ = _ := by ring

end EighthLargeSieve

namespace EighthDense

open Finset Filter

theorem absorb_log {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ N ≥ T, (Real.pi+1)*(Real.log (N : ℝ))^2 ≤ (N:ℝ)^δ := by
  have hc : 0 < Real.pi + 1 := by positivity
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) hδ).bound (inv_pos.mpr hc)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  apply Filter.eventually_atTop.mp
  filter_upwards [hn] with N hN
  have hp : 0 ≤ (N:ℝ)^δ := Real.rpow_nonneg (by positivity) _
  simp only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (N:ℝ))),
    abs_of_nonneg hp] at hN
  calc (Real.pi+1)*(Real.log (N:ℝ))^2
      ≤ (Real.pi+1)*((Real.pi+1)⁻¹*(N:ℝ)^δ) := mul_le_mul_of_nonneg_left hN hc.le
    _ = (N:ℝ)^δ := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

theorem energy_count (Q : Finset ℕ) (U : ℕ → Finset ℕ) (f : ℕ → ℕ → ℝ)
    (t m : ℝ) (ht : 0 ≤ t) :
    (((Q.filter fun q => m ≤ (((U q).filter fun a => t < f q a).card : ℝ)).card : ℝ) *
      (m*t^2)) ≤ ∑ q ∈ Q, ∑ a ∈ U q, (f q a)^2 := by
  classical
  let B (q : ℕ) := (U q).filter fun a => t < f q a
  let D := Q.filter fun q => m ≤ ((B q).card : ℝ)
  have he (q : ℕ) (hq : q ∈ D) : m*t^2 ≤ ∑ a ∈ U q, (f q a)^2 := by
    calc m*t^2 ≤ ((B q).card : ℝ)*t^2 :=
             mul_le_mul_of_nonneg_right (mem_filter.mp hq).2 (sq_nonneg _)
      _ = ∑ _a ∈ B q, t^2 := by simp
      _ ≤ ∑ a ∈ B q, (f q a)^2 :=
             sum_le_sum fun a ha => pow_le_pow_left₀ ht (mem_filter.mp ha).2.le _
      _ ≤ ∑ a ∈ U q, (f q a)^2 :=
             sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  calc (D.card : ℝ)*(m*t^2) = ∑ _q ∈ D, m*t^2 := by simp
    _ ≤ ∑ q ∈ D, ∑ a ∈ U q, (f q a)^2 := sum_le_sum he
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                (fun q _ _ => sum_nonneg fun a _ => sq_nonneg (f q a))

theorem dense_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ N ≥ T, 2 ≤ N → ∀ (Q : Finset ℕ) (U : ℕ → Finset ℕ) (f : ℕ → ℕ → ℝ),
      (∑ q ∈ Q, ∑ a ∈ U q, (f q a)^2) ≤ (Real.pi+1)*(N:ℝ)^2*(Real.log (N:ℝ))^2 →
      (((Q.filter fun q => (N:ℝ)^(11/60:ℝ) ≤
          (((U q).filter fun a => (N:ℝ)^(3/4:ℝ) < f q a).card : ℝ)).card : ℝ))
        ≤ (N:ℝ)^((19/60:ℝ)+δ) := by
  obtain ⟨T, hT⟩ := absorb_log hδ
  refine ⟨T, ?_⟩
  intro N hNT hN Q U f henergy
  have hx : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hw : 0 < (N:ℝ)^(11/60:ℝ)*((N:ℝ)^(3/4:ℝ))^2 := by positivity
  apply (mul_le_mul_iff_of_pos_right hw).mp
  have he := energy_count Q U f ((N:ℝ)^(3/4:ℝ)) ((N:ℝ)^(11/60:ℝ)) (by positivity)
  calc _ ≤ (Real.pi+1)*(N:ℝ)^2*(Real.log (N:ℝ))^2 := he.trans henergy
    _ = ((Real.pi+1)*(Real.log (N:ℝ))^2)*(N:ℝ)^2 := by ring
    _ ≤ (N:ℝ)^δ*(N:ℝ)^2 := mul_le_mul_of_nonneg_right (hT N hNT) (sq_nonneg _)
    _ = (N:ℝ)^((19/60:ℝ)+δ)*((N:ℝ)^(11/60:ℝ)*((N:ℝ)^(3/4:ℝ))^2) := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx,
        ← Real.rpow_two, ← Real.rpow_add hx]
      congr 1
      norm_num
      ring

theorem band_from_full_moment (S : ℕ → ℝ → ℂ)
    (hFull : ∀ N : ℕ, 2 ≤ N →
      (∑ q ∈ Finset.Icc 1 N.sqrt, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖S N ((a:ℝ)/q)‖^2) ≤ (Real.pi+1)*(N:ℝ)^2*(Real.log (N:ℝ))^2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ N ≥ T, 2 ≤ N →
      let Q := (Finset.Icc 2 N.sqrt).filter fun q => q.Prime ∧ N ≤ 4*q^2
      let bad (q : ℕ) := ((Finset.range q).filter fun a => a.Coprime q).filter
        fun (a : ℕ) => (N:ℝ)^(3/4:ℝ) < ‖S N ((a:ℝ)/q)‖
      ((Q.filter fun q => (N:ℝ)^(11/60:ℝ) ≤ ((bad q).card:ℝ)).card:ℝ)
        ≤ (N:ℝ)^((19/60:ℝ)+δ) := by
  classical
  obtain ⟨T, hT⟩ := dense_bound hδ
  refine ⟨T, ?_⟩
  intro N hNT hN
  dsimp only
  apply hT N hNT hN _ _ (fun q a => ‖S N ((a:ℝ)/q)‖)
  apply le_trans _ (hFull N hN)
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    exact Finset.mem_Icc.mpr ⟨(by decide : 1 ≤ 2).trans (mem_Icc.mp (mem_filter.mp hq).1).1,
      (mem_Icc.mp (mem_filter.mp hq).1).2⟩
  · intro q hq hout
    exact sum_nonneg fun _ _ => sq_nonneg _

end EighthDense

theorem EighthDense.exact_dense : (
  let S (N : ℕ) (t : ℝ) : ℂ :=
    ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I)
  ∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ N : ℕ, T ≤ N → 2 ≤ N →
    let band := (Finset.Icc 2 N.sqrt).filter fun q => Nat.Prime q ∧ N ≤ 4*q^2
    let bad (q : ℕ) := ((Finset.range q).filter fun a => a.Coprime q).filter
        fun (a : ℕ) => (N : ℝ)^(3/4 : ℝ) < ‖S N ((a : ℝ) / q)‖
    (((band.filter fun q => (N : ℝ)^(11/60 : ℝ) ≤ ((bad q).card : ℝ)).card : ℝ)
      ≤ (N : ℝ)^((19/60 : ℝ) + δ)
)) := by
  exact fun (δ : ℝ) (hδ : 0 < δ) => EighthDense.band_from_full_moment EighthLargeSieve.S EighthLargeSieve.full_moment hδ

theorem Conjectures.Cuts.Taska29e2c8e87f65f3d0b683cd3 : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * (↑x3 : ℝ) * x2) : ℂ) * Complex.I); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         x4 ≤ x5 →           (2 : ℕ) ≤ x5 →             have x8 : Finset ℕ := {x8 ∈ Finset.Icc (2 : ℕ) x5.sqrt | Nat.Prime x8 ∧ x5 ≤ (4 : ℕ) * x8 ^ (2 : ℕ)};             have x9 : ℕ → Finset ℕ := fun (x9 : ℕ) => {x10 ∈ {x10 ∈ Finset.range x9 | x10.Coprime x9} | (↑x5 : ℝ) ^ (3 / 4 : ℝ) < ‖x1 x5 ((↑x10 : ℝ) / (↑x9 : ℝ))‖};             (↑{x10 ∈ x8 | (↑x5 : ℝ) ^ (11 / 60 : ℝ) ≤ (↑(x9 x10).card : ℝ)}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((19 / 60 : ℝ) + x2)) :=
  EighthDense.exact_dense
