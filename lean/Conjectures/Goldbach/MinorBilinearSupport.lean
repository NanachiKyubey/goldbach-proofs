import Mathlib
import Conjectures.Goldbach.ContinuousParseval

open MeasureTheory

namespace Conjectures.Goldbach.MinorBilinearSupport_aux

noncomputable def E (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

noncomputable def S (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  Finset.sum (Finset.range (n + 1)) (fun k => (u k : ℂ) * E ((k : ℝ) * t))

noncomputable def Q (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

noncomputable def arcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}

noncomputable def bilin (n : ℕ) (a b : ℕ → ℝ) : ℂ :=
  intervalIntegral
    (fun t => (arcs n)ᶜ.indicator (fun u => S n a u * S n b u * E (-(n : ℝ) * u)) t)
    (0 : ℝ) 1 volume

noncomputable def w (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

noncomputable def cut (K k : ℕ) : ℝ := if k ≤ K then w k else 0

noncomputable def rest (K k : ℕ) : ℝ := w k - cut K k

lemma norm_E (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

lemma continuous_E : Continuous E := by
  unfold E
  fun_prop

lemma continuous_S (n : ℕ) (u : ℕ → ℝ) : Continuous (S n u) := by
  unfold S
  exact continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_E.comp (by fun_prop)))

lemma norm_S_le (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    ‖S n u t‖ ≤ Finset.sum (Finset.range (n + 1)) (fun k => |u k|) := by
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum (fun k _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_E, mul_one]

lemma measurable_arcs (R n : ℕ) :
    MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ R ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (R : ℝ) / ((q : ℝ) * (n : ℝ))} := by
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro a
  by_cases h : 1 ≤ q ∧ q ≤ R ∧ a ≤ q ∧ Nat.Coprime a q
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    have hmeas : MeasurableSet {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (R : ℝ) / (q * n)} :=
      measurableSet_le
        (show Continuous (fun t : ℝ => |t - (a : ℝ) / (q : ℝ)|) by fun_prop).measurable
        measurable_const
    convert hmeas using 1
    ext t
    exact ⟨fun h => h.2.2.2.2, fun h => ⟨h₁, h₂, h₃, h₄, h⟩⟩
  · convert MeasurableSet.empty (α := ℝ) using 1
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h₁, h₂, h₃, h₄, _⟩
    exact h ⟨h₁, h₂, h₃, h₄⟩

lemma continuous_integrand (n : ℕ) (a b : ℕ → ℝ) :
    Continuous (fun u : ℝ => S n a u * S n b u * E (-(n : ℝ) * u)) := by
  exact ((continuous_S n a).mul (continuous_S n b)).mul (continuous_E.comp (by fun_prop))

lemma intervalIntegrable_bilin (n : ℕ) (a b : ℕ → ℝ) :
    IntervalIntegrable
      (fun t => (arcs n)ᶜ.indicator (fun u => S n a u * S n b u * E (-(n : ℝ) * u)) t)
      volume (0 : ℝ) 1 := by
  have h := (continuous_integrand n a b).intervalIntegrable (μ := volume) (0 : ℝ) 1
  exact ⟨h.1.indicator (measurable_arcs (Q n) n).compl, h.2.indicator (measurable_arcs (Q n) n).compl⟩

lemma parseval (n : ℕ) (u : ℕ → ℝ) :
    intervalIntegral (fun t => ‖S n u t‖ ^ 2) (0 : ℝ) 1 volume =
      Finset.sum (Finset.range (n + 1)) (fun k => (u k) ^ 2) := by
  simpa [S, E] using (Conjectures.Goldbach.ContinuousParseval n u)

lemma norm_bilin_le_l1 (n : ℕ) (a b : ℕ → ℝ) :
    ‖bilin n a b‖ ≤ (Finset.sum (Finset.range (n + 1)) (fun k => |a k|)) *
      (Finset.sum (Finset.range (n + 1)) (fun k => |b k|)) := by
  unfold bilin
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := (Finset.sum (Finset.range (n + 1)) (fun k => |a k|)) *
      (Finset.sum (Finset.range (n + 1)) (fun k => |b k|)))
    (f := fun t => (arcs n)ᶜ.indicator (fun u => S n a u * S n b u * E (-(n : ℝ) * u)) t) ?_).trans_eq ?_
  · intro t _
    by_cases hmem : t ∈ (arcs n)ᶜ
    · rw [Set.indicator_of_mem hmem, norm_mul, norm_mul, norm_E, mul_one]
      exact mul_le_mul (norm_S_le n a t) (norm_S_le n b t) (norm_nonneg _)
        (Finset.sum_nonneg (fun k _ => abs_nonneg (a k)))
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact mul_nonneg (Finset.sum_nonneg (fun k _ => abs_nonneg (a k)))
        (Finset.sum_nonneg (fun k _ => abs_nonneg (b k)))
  · simp

lemma memLp_S (n : ℕ) (u : ℕ → ℝ) :
    MemLp (fun t : ℝ => S n u t) (ENNReal.ofReal 2) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  refine MemLp.of_bound (continuous_S n u).aestronglyMeasurable
    (Finset.sum (Finset.range (n + 1)) (fun k => |u k|)) ?_
  filter_upwards with t
  exact norm_S_le n u t

set_option maxHeartbeats 800000 in
lemma norm_bilin_le_l2 (n : ℕ) (a b : ℕ → ℝ) :
    ‖bilin n a b‖ ≤ Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (a k) ^ 2)) *
      Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (b k) ^ 2)) := by
  have hstep1 : ‖bilin n a b‖ ≤ ∫ t in (0 : ℝ)..1, ‖S n a t‖ * ‖S n b t‖ := by
    calc ‖bilin n a b‖
        ≤ ∫ t in (0 : ℝ)..1,
            ‖(arcs n)ᶜ.indicator (fun u => S n a u * S n b u * E (-(n : ℝ) * u)) t‖ := by
          unfold bilin
          exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, ‖S n a t‖ * ‖S n b t‖ := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (intervalIntegrable_bilin n a b).norm ?_ ?_
          · exact (((continuous_S n a).norm).mul ((continuous_S n b).norm)).intervalIntegrable
              (μ := volume) 0 1
          · intro t _
            by_cases hmem : t ∈ (arcs n)ᶜ
            · rw [Set.indicator_of_mem hmem, norm_mul, norm_mul, norm_E, mul_one]
            · rw [Set.indicator_of_notMem hmem, norm_zero]
              exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hstep2 : (∫ t in (0 : ℝ)..1, ‖S n a t‖ * ‖S n b t‖) ≤
      (∫ t in (0 : ℝ)..1, ‖S n a t‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∫ t in (0 : ℝ)..1, ‖S n b t‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    exact integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2)
      (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
      (f := fun t : ℝ => S n a t) (g := fun t : ℝ => S n b t)
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) (memLp_S n a) (memLp_S n b)
  have hpa : (∫ t in (0 : ℝ)..1, ‖S n a t‖ ^ (2 : ℝ)) =
      Finset.sum (Finset.range (n + 1)) (fun k => (a k) ^ 2) := by
    simpa only [Real.rpow_two] using parseval n a
  have hpb : (∫ t in (0 : ℝ)..1, ‖S n b t‖ ^ (2 : ℝ)) =
      Finset.sum (Finset.range (n + 1)) (fun k => (b k) ^ 2) := by
    simpa only [Real.rpow_two] using parseval n b
  rw [hpa, hpb] at hstep2
  calc ‖bilin n a b‖ ≤ ∫ t in (0 : ℝ)..1, ‖S n a t‖ * ‖S n b t‖ := hstep1
    _ ≤ (Finset.sum (Finset.range (n + 1)) (fun k => (a k) ^ 2)) ^ (1 / 2 : ℝ) *
        (Finset.sum (Finset.range (n + 1)) (fun k => (b k) ^ 2)) ^ (1 / 2 : ℝ) := hstep2
    _ = Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (a k) ^ 2)) *
        Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (b k) ^ 2)) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

lemma S_add (n : ℕ) (u₁ u₂ : ℕ → ℝ) (t : ℝ) :
    S n (fun k => u₁ k + u₂ k) t = S n u₁ t + S n u₂ t := by
  unfold S
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  push_cast
  ring

lemma bilin_add_left (n : ℕ) (a₁ a₂ b : ℕ → ℝ) :
    bilin n (fun k => a₁ k + a₂ k) b = bilin n a₁ b + bilin n a₂ b := by
  unfold bilin
  have hpt : ∀ t : ℝ,
      (arcs n)ᶜ.indicator (fun u => S n (fun k => a₁ k + a₂ k) u * S n b u * E (-(n : ℝ) * u)) t =
        (arcs n)ᶜ.indicator (fun u => S n a₁ u * S n b u * E (-(n : ℝ) * u)) t +
          (arcs n)ᶜ.indicator (fun u => S n a₂ u * S n b u * E (-(n : ℝ) * u)) t := by
    intro t
    by_cases ht : t ∈ (arcs n)ᶜ
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Set.indicator_of_mem ht, S_add]
      ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
      ring
  simp_rw [hpt]
  exact intervalIntegral.integral_add (intervalIntegrable_bilin n a₁ b) (intervalIntegrable_bilin n a₂ b)

lemma bilin_add_right (n : ℕ) (a b₁ b₂ : ℕ → ℝ) :
    bilin n a (fun k => b₁ k + b₂ k) = bilin n a b₁ + bilin n a b₂ := by
  unfold bilin
  have hpt : ∀ t : ℝ,
      (arcs n)ᶜ.indicator (fun u => S n a u * S n (fun k => b₁ k + b₂ k) u * E (-(n : ℝ) * u)) t =
        (arcs n)ᶜ.indicator (fun u => S n a u * S n b₁ u * E (-(n : ℝ) * u)) t +
          (arcs n)ᶜ.indicator (fun u => S n a u * S n b₂ u * E (-(n : ℝ) * u)) t := by
    intro t
    by_cases ht : t ∈ (arcs n)ᶜ
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Set.indicator_of_mem ht, S_add]
      ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
      ring
  simp_rw [hpt]
  exact intervalIntegral.integral_add (intervalIntegrable_bilin n a b₁) (intervalIntegrable_bilin n a b₂)

lemma bilin_comm (n : ℕ) (a b : ℕ → ℝ) : bilin n a b = bilin n b a := by
  unfold bilin
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  by_cases ht : t ∈ (arcs n)ᶜ
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    ring
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]

lemma bilin_split (n : ℕ) (lo hi : ℕ → ℝ) (h : ∀ k, lo k + hi k = w k) :
    bilin n w w = bilin n lo lo + 2 * bilin n lo hi + bilin n hi hi := by
  have hw : (fun k => lo k + hi k) = w := funext h
  calc bilin n w w = bilin n (fun k => lo k + hi k) (fun k => lo k + hi k) := by rw [hw]
    _ = bilin n lo (fun k => lo k + hi k) + bilin n hi (fun k => lo k + hi k) :=
      bilin_add_left n lo hi _
    _ = (bilin n lo lo + bilin n lo hi) + (bilin n hi lo + bilin n hi hi) := by
      rw [bilin_add_right, bilin_add_right]
    _ = bilin n lo lo + 2 * bilin n lo hi + bilin n hi hi := by
      rw [bilin_comm n hi lo]
      ring

lemma cut_add_rest (K : ℕ) (k : ℕ) : cut K k + rest K k = w k := by
  unfold rest
  ring

lemma abs_w_le_log (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) : |w k| ≤ Real.log (n : ℝ) := by
  unfold w
  split_ifs with hp
  · rw [abs_of_pos (Real.log_pos (by exact_mod_cast hp.one_lt))]
    exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hk)
  · rw [abs_zero]
    exact Real.log_nonneg (by exact_mod_cast hn)

lemma abs_cut_le_log (n K k : ℕ) (hn : 1 ≤ n) (hK : K ≤ n) (hk : k ≤ K) :
    |cut K k| ≤ Real.log (n : ℝ) := by
  unfold cut
  rw [if_pos hk]
  exact abs_w_le_log n k hn (le_trans hk hK)

lemma sum_abs_cut_le (n K : ℕ) (hn : 1 ≤ n) (hK : K ≤ n) :
    Finset.sum (Finset.range (n + 1)) (fun k => |cut K k|) ≤ (K + 1 : ℝ) * Real.log (n : ℝ) := by
  have hsplit : Finset.sum (Finset.range (n + 1)) (fun k => |cut K k|) =
      Finset.sum (Finset.range (K + 1)) (fun k => |cut K k|) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro k hk2 hk1
    have hk1' : K + 1 ≤ k := by simpa [Finset.mem_range] using hk1
    have hz : cut K k = 0 := by
      unfold cut
      rw [if_neg (by omega)]
    rw [hz, abs_zero]
  rw [hsplit]
  calc Finset.sum (Finset.range (K + 1)) (fun k => |cut K k|)
      ≤ Finset.sum (Finset.range (K + 1)) (fun _ => Real.log (n : ℝ)) :=
        Finset.sum_le_sum (fun k hk =>
          abs_cut_le_log n K k hn hK (by have := Finset.mem_range.mp hk; omega))
    _ = (K + 1 : ℝ) * Real.log (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

lemma sum_sq_cut_le (n K : ℕ) (hn : 1 ≤ n) (hK : K ≤ n) :
    Finset.sum (Finset.range (n + 1)) (fun k => (cut K k) ^ 2) ≤
      (K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  have hsplit : Finset.sum (Finset.range (n + 1)) (fun k => (cut K k) ^ 2) =
      Finset.sum (Finset.range (K + 1)) (fun k => (cut K k) ^ 2) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro k hk2 hk1
    have hk1' : K + 1 ≤ k := by simpa [Finset.mem_range] using hk1
    have hz : cut K k = 0 := by
      unfold cut
      rw [if_neg (by omega)]
    rw [hz]
    ring
  rw [hsplit]
  calc Finset.sum (Finset.range (K + 1)) (fun k => (cut K k) ^ 2)
      ≤ Finset.sum (Finset.range (K + 1)) (fun _ => (Real.log (n : ℝ)) ^ 2) := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        have hkK : k ≤ K := by have := Finset.mem_range.mp hk; omega
        have h1 := abs_cut_le_log n K k hn hK hkK
        have h2 : |cut K k| ^ 2 = (cut K k) ^ 2 := sq_abs _
        nlinarith [abs_nonneg (cut K k), Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
    _ = (K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

lemma sum_sq_rest_le (n K : ℕ) :
    Finset.sum (Finset.range (n + 1)) (fun k => (rest K k) ^ 2) ≤
      Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2) := by
  refine Finset.sum_le_sum (fun k _ => ?_)
  by_cases hk : k ≤ K
  · have hz : rest K k = 0 := by
      unfold rest cut
      rw [if_pos hk]
      ring
    have hz2 : (rest K k) ^ 2 = 0 := by
      rw [hz]
      ring
    rw [hz2]
    exact sq_nonneg _
  · have heq : rest K k = w k := by
      unfold rest cut
      rw [if_neg hk]
      ring
    rw [heq]

lemma sum_sq_w_le (n : ℕ) (hn : 1 ≤ n) :
    Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2) ≤
      (n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  calc Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2)
      ≤ Finset.sum (Finset.range (n + 1)) (fun _ => (Real.log (n : ℝ)) ^ 2) := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
        have h1 := abs_w_le_log n k hn hkn
        have h2 : |w k| ^ 2 = (w k) ^ 2 := sq_abs _
        nlinarith [abs_nonneg (w k), Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
    _ = (n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

lemma norm_bilin_cut_cut (n K : ℕ) (hn : 1 ≤ n) (hK : K ≤ n) :
    ‖bilin n (cut K) (cut K)‖ ≤ ((K + 1 : ℝ) * Real.log (n : ℝ)) ^ 2 := by
  have h := norm_bilin_le_l1 n (cut K) (cut K)
  have h1 := sum_abs_cut_le n K hn hK
  have hnonneg : 0 ≤ Finset.sum (Finset.range (n + 1)) (fun k => |cut K k|) :=
    Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  nlinarith

lemma norm_bilin_cut_rest (n K : ℕ) (hn : 1 ≤ n) (hK : K ≤ n) :
    ‖bilin n (cut K) (rest K)‖ ≤
      Real.sqrt ((K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) *
        Real.sqrt ((n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
  have h := norm_bilin_le_l2 n (cut K) (rest K)
  have h1 := sum_sq_cut_le n K hn hK
  have h2 := sum_sq_rest_le n K
  have h3 := sum_sq_w_le n hn
  have hA : 0 ≤ Finset.sum (Finset.range (n + 1)) (fun k => (cut K k) ^ 2) :=
    Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hB : 0 ≤ Finset.sum (Finset.range (n + 1)) (fun k => (rest K k) ^ 2) :=
    Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hK1 : (0 : ℝ) ≤ (K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by positivity
  have hn1 : (0 : ℝ) ≤ (n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by positivity
  have hA' : Finset.sum (Finset.range (n + 1)) (fun k => (cut K k) ^ 2) ≤
      (K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2 := h1
  have hB' : Finset.sum (Finset.range (n + 1)) (fun k => (rest K k) ^ 2) ≤
      (n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2 := le_trans h2 h3
  have hsq1 : Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (cut K k) ^ 2)) ≤
      Real.sqrt ((K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hA'
  have hsq2 : Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (rest K k) ^ 2)) ≤
      Real.sqrt ((n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hB'
  have hnn : 0 ≤ Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (cut K k) ^ 2)) :=
    Real.sqrt_nonneg _
  calc ‖bilin n (cut K) (rest K)‖
      ≤ Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (cut K k) ^ 2)) *
        Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (rest K k) ^ 2)) := h
    _ ≤ Real.sqrt ((K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) *
        Real.sqrt ((n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) :=
      mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (le_trans hnn hsq1)

/-- Explicit reduction of the signed minor arc to its high-high part: for every cutoff `K` the
minor arc at `n` is bounded below by the real part of the high-high term minus the explicit
low-low and low-high budgets. -/
lemma re_bilin_self_ge (n K : ℕ) (hn : 1 ≤ n) (hK : K ≤ n) :
    (bilin n (rest K) (rest K)).re - ((K + 1 : ℝ) * Real.log (n : ℝ)) ^ 2 -
      2 * (Real.sqrt ((K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) *
        Real.sqrt ((n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2)) ≤ (bilin n w w).re := by
  have hsplit := bilin_split n (cut K) (rest K) (cut_add_rest K)
  have hLL := norm_bilin_cut_cut n K hn hK
  have hLH := norm_bilin_cut_rest n K hn hK
  have hre : ∀ z : ℂ, -(‖z‖) ≤ z.re := fun z => neg_le_of_abs_le (Complex.abs_re_le_norm z)
  have h1 : -(‖bilin n (cut K) (cut K)‖) ≤ (bilin n (cut K) (cut K)).re := hre _
  have h2 : -(‖bilin n (cut K) (rest K)‖) ≤ (bilin n (cut K) (rest K)).re := hre _
  have h3 : (2 : ℂ) * bilin n (cut K) (rest K) =
      bilin n (cut K) (rest K) + bilin n (cut K) (rest K) := by ring
  rw [hsplit]
  simp only [Complex.add_re, h3, Complex.add_re]
  linarith

end Conjectures.Goldbach.MinorBilinearSupport_aux

theorem Conjectures.Goldbach.MinorBilinearSupport :
    ∀ (n K : ℕ), 1 ≤ n → K ≤ n →
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) =>
        Finset.sum (Finset.range (n + 1)) (fun k => (u k : ℂ) * E ((k : ℝ) * t))
      let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
      let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}
      let I := fun (n : ℕ) (a b : ℕ → ℝ) =>
        intervalIntegral (fun t => (arcs n)ᶜ.indicator
          (fun u => S n a u * S n b u * E (-(n : ℝ) * u)) t) (0 : ℝ) 1 MeasureTheory.volume
      let cut := fun (K k : ℕ) => if k ≤ K then w k else 0
      let rest := fun (K k : ℕ) => w k - cut K k
      ‖I n (cut K) (cut K)‖ ≤ ((K + 1 : ℝ) * Real.log (n : ℝ)) ^ 2 ∧
      ‖I n (cut K) (rest K)‖ ≤
        Real.sqrt ((K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) *
          Real.sqrt ((n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) ∧
      I n w w = I n (cut K) (cut K) + 2 * I n (cut K) (rest K) + I n (rest K) (rest K) := by
  intro n K hn hK
  dsimp only
  change ‖Conjectures.Goldbach.MinorBilinearSupport_aux.bilin n
      (Conjectures.Goldbach.MinorBilinearSupport_aux.cut K)
      (Conjectures.Goldbach.MinorBilinearSupport_aux.cut K)‖ ≤
      ((K + 1 : ℝ) * Real.log (n : ℝ)) ^ 2 ∧
    ‖Conjectures.Goldbach.MinorBilinearSupport_aux.bilin n
      (Conjectures.Goldbach.MinorBilinearSupport_aux.cut K)
      (Conjectures.Goldbach.MinorBilinearSupport_aux.rest K)‖ ≤
      Real.sqrt ((K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) *
        Real.sqrt ((n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) ∧
    Conjectures.Goldbach.MinorBilinearSupport_aux.bilin n
      Conjectures.Goldbach.MinorBilinearSupport_aux.w
      Conjectures.Goldbach.MinorBilinearSupport_aux.w =
      Conjectures.Goldbach.MinorBilinearSupport_aux.bilin n
        (Conjectures.Goldbach.MinorBilinearSupport_aux.cut K)
        (Conjectures.Goldbach.MinorBilinearSupport_aux.cut K) +
      2 * Conjectures.Goldbach.MinorBilinearSupport_aux.bilin n
        (Conjectures.Goldbach.MinorBilinearSupport_aux.cut K)
        (Conjectures.Goldbach.MinorBilinearSupport_aux.rest K) +
      Conjectures.Goldbach.MinorBilinearSupport_aux.bilin n
        (Conjectures.Goldbach.MinorBilinearSupport_aux.rest K)
        (Conjectures.Goldbach.MinorBilinearSupport_aux.rest K)
  exact ⟨Conjectures.Goldbach.MinorBilinearSupport_aux.norm_bilin_cut_cut n K hn hK,
    Conjectures.Goldbach.MinorBilinearSupport_aux.norm_bilin_cut_rest n K hn hK,
    Conjectures.Goldbach.MinorBilinearSupport_aux.bilin_split n
      (Conjectures.Goldbach.MinorBilinearSupport_aux.cut K)
      (Conjectures.Goldbach.MinorBilinearSupport_aux.rest K)
      (Conjectures.Goldbach.MinorBilinearSupport_aux.cut_add_rest K)⟩
