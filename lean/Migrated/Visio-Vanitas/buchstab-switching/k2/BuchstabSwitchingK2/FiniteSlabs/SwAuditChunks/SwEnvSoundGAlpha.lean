import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvSoundBounds
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundArith
import BuchstabSwitchingK2.FiniteSlabs.MellinSpectral
import BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of `clampedGAlphaHi18` (`SwEnvSoundGAlpha.lean`)

Pure-real Dirichlet convolution `(∑' n, n^{-σ}) * dirichletLogDeriv σ ≤ ∑' k, (log k) / k^σ`
plus 64-term integral tail bounds proving `clampedGAlpha α.val ≤ clampedGAlphaHi18 α / SW18`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
open MeasureTheory Set Filter
open scoped ArithmeticFunction.vonMangoldt

private lemma logPosHi18_le_5_small :
    (List.range 66).all (fun n => bltInt (logPosHi18 n 1) (5 * SW18)) = true := by
  decide +kernel

private lemma logPosHi18_lt_5_of_le_65 {n : ℕ} (hn : n ≤ 65) :
    logPosHi18 n 1 < 5 * SW18 := by
  have h := List.all_eq_true.mp logPosHi18_le_5_small n (List.mem_range.mpr (by lia))
  exact of_decide_eq_true ((bltInt_eq _ _).symm.trans h)

private lemma log_le_rpow_half_tail {σ : ℝ} (hσ : 1 < σ) {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (2 / (σ - 1)) * (n : ℝ) ^ ((σ - 1) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ((σ - 1) / 2))
  rw [Real.log_rpow hn_pos] at h1
  have h2 : ((σ - 1) / 2) * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((σ - 1) / 2) := by linarith
  calc Real.log (n : ℝ) = (2 / (σ - 1)) * (((σ - 1) / 2) * Real.log (n : ℝ)) := by
        field_simp [(show σ - 1 ≠ 0 by linarith)]
    _ ≤ (2 / (σ - 1)) * (n : ℝ) ^ ((σ - 1) / 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma summable_zeta_terms {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
  have h := Real.summable_nat_rpow_inv.mpr hσ
  refine h.congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [Real.zero_rpow (by linarith : σ ≠ 0)]
  · simp [hn, Real.rpow_neg (Nat.cast_nonneg n)]

private lemma summable_log_zeta_terms {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else Real.log (n : ℝ) / (n : ℝ) ^ σ) := by
  have hhalf : 1 < (σ + 1) / 2 := by linarith
  have hdom : Summable (fun n : ℕ => (2 / (σ - 1)) * ((n : ℝ) ^ ((σ + 1) / 2))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hhalf).mul_left (2 / (σ - 1))
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hdom
  · by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      exact div_nonneg (Real.log_nonneg hn1) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · by_cases hn : n = 0
    · simp [hn, Real.zero_rpow (by linarith : (σ + 1) / 2 ≠ 0)]
    · simp only [hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      have hlog := log_le_rpow_half_tail hσ (Nat.pos_of_ne_zero hn)
      calc Real.log (n : ℝ) / (n : ℝ) ^ σ
          ≤ ((2 / (σ - 1)) * (n : ℝ) ^ ((σ - 1) / 2)) / (n : ℝ) ^ σ :=
            div_le_div_of_nonneg_right hlog (Real.rpow_nonneg hn_pos.le _)
        _ = (2 / (σ - 1)) * ((n : ℝ) ^ ((σ - 1) / 2) / (n : ℝ) ^ σ) := by ring
        _ = (2 / (σ - 1)) * ((n : ℝ) ^ ((σ + 1) / 2))⁻¹ := by
            congr 1
            rw [← Real.rpow_sub hn_pos, ← Real.rpow_neg hn_pos.le]
            congr 1; ring

private lemma summable_vonMangoldt_terms {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => Λ n / (n : ℝ) ^ σ) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (summable_log_zeta_terms hσ)
  · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte]
      exact div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)

private lemma tsum_zeta_mul_dirichletLogDeriv_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) * dirichletLogDeriv σ ≤
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else Real.log (n : ℝ) / (n : ℝ) ^ σ := by
  set fz : ℕ → ℝ := fun n => if n = 0 then 0 else (n : ℝ) ^ (-σ)
  set fL : ℕ → ℝ := fun n => Λ n / (n : ℝ) ^ σ
  set fd : ℕ → ℝ := fun n => if n = 0 then 0 else Real.log (n : ℝ) / (n : ℝ) ^ σ
  have hfin : ∀ M : ℕ,
      (∑ a ∈ Finset.range (M + 1), fz a) * (∑ b ∈ Finset.range (M + 1), fL b) ≤
        ∑ k ∈ Finset.range (M * M + 1), fd k := by
    intro M
    have hIcc_eq : ∀ (N : ℕ) (g : ℕ → ℝ), g 0 = 0 →
        ∑ n ∈ Finset.range (N + 1), g n = ∑ n ∈ Finset.Icc 1 N, g n := fun N g hg0 => by
      have hsp : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; lia
      rw [hsp, Finset.sum_insert (by simp), hg0, zero_add]
    rw [hIcc_eq M fz rfl, hIcc_eq M fL (by simp [fL]), hIcc_eq (M * M) fd rfl]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hprod_eq :
        ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, fz p.1 * fL p.2 =
          ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, Λ p.2 / ((p.1 * p.2 : ℕ) : ℝ) ^ σ := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
      have hp1_ne : p.1 ≠ 0 := by lia
      dsimp only [fz, fL]
      simp only [hp1_ne, ↓reduceIte, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg p.1) (Nat.cast_nonneg p.2)]
      rw [Real.rpow_neg (Nat.cast_nonneg p.1)]
      ring
    rw [hprod_eq]
    have hmaps : ∀ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, p.1 * p.2 ∈ Finset.Icc 1 (M * M) := by
      intro p hp
      have h1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos h1.1 h2.1, Nat.mul_le_mul h1.2 h2.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_ne : k ≠ 0 := by lia
    set fib := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.1 * p.2 = k)
    have hfib_eq : ∑ p ∈ fib, Λ p.2 / ((p.1 * p.2 : ℕ) : ℝ) ^ σ =
        (∑ p ∈ fib, Λ p.2) / (k : ℝ) ^ σ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hfib_eq]
    dsimp only [fd]
    simp only [hk_ne, ↓reduceIte]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    rw [← ArithmeticFunction.vonMangoldt_sum (n := k)]
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2) (fib : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      have hb_pos : 0 < p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).2).1
      have ha_eq : p.1 = q.1 := Nat.eq_of_mul_eq_mul_right hb_pos (hp'.2.trans (hq'.2.symm.trans (by dsimp only at heq; rw [heq])))
      exact Prod.ext ha_eq heq
    rw [← Finset.sum_image (f := fun d : ℕ => Λ d) (g := fun p : ℕ × ℕ => p.2) (fun p hp q hq h => hinj hp hq h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
    have hp' := Finset.mem_filter.mp hp
    exact Nat.mem_divisors.mpr ⟨⟨p.1, by rw [mul_comm, hp'.2]⟩, hk_ne⟩
  have htz : Tendsto (fun M : ℕ => ∑ a ∈ Finset.range (M + 1), fz a) atTop (nhds (∑' n, fz n)) :=
    (summable_zeta_terms hσ).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have htL : Tendsto (fun M : ℕ => ∑ b ∈ Finset.range (M + 1), fL b) atTop (nhds (∑' n, fL n)) :=
    (summable_vonMangoldt_terms hσ).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hsq : Tendsto (fun M : ℕ => M * M + 1) atTop atTop :=
    tendsto_atTop_mono (fun M : ℕ => show M ≤ M * M + 1 by nlinarith) tendsto_id
  have htd : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (M * M + 1), fd k) atTop (nhds (∑' n, fd n)) :=
    (summable_log_zeta_terms hσ).hasSum.tendsto_sum_nat.comp hsq
  exact le_of_tendsto_of_tendsto (htz.mul htL) htd (Eventually.of_forall hfin)

private lemma zeta_tail_lower_65 {σ : ℝ} (hσ : 1 < σ) :
    (∑ n ∈ Finset.Icc (1 : ℕ) 64, (n : ℝ) ^ (-σ)) + (65 : ℝ) ^ (-(σ - 1)) / (σ - 1) ≤
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
  set fz : ℕ → ℝ := fun n => if n = 0 then 0 else (n : ℝ) ^ (-σ)
  have hsum := summable_zeta_terms hσ
  have hδ : 0 < σ - 1 := by linarith
  have hstep : ∀ k : ℕ, 65 ≤ k →
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-σ) ≤ (k : ℝ) ^ (-σ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by lia)
    have hcont : ContinuousOn (fun x : ℝ => x ^ (-σ)) (uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      rw [uIcc_of_le (by exact_mod_cast (Nat.le_succ k))]
      intro x hx
      exact (Real.continuousAt_rpow_const x (-σ) (Or.inl (lt_of_lt_of_le hk_pos hx.1).ne')).continuousWithinAt
    calc ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-σ)
        ≤ ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), (k : ℝ) ^ (-σ) := by
          refine intervalIntegral.integral_mono_on (by exact_mod_cast (Nat.le_succ k))
            hcont.intervalIntegrable intervalIntegrable_const fun x hx => ?_
          exact Real.rpow_le_rpow_of_nonpos hk_pos hx.1 (by linarith)
      _ = (k : ℝ) ^ (-σ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  have hpart : ∀ K : ℕ,
      (∑ n ∈ Finset.Icc (1 : ℕ) 64, (n : ℝ) ^ (-σ)) +
        ((65 : ℝ) ^ (-(σ - 1)) - ((K + 65 : ℕ) : ℝ) ^ (-(σ - 1))) / (σ - 1) ≤
        ∑ n ∈ Finset.range (K + 65), fz n := by
    intro K
    have hsplit : ∑ n ∈ Finset.range (K + 65), fz n =
        (∑ n ∈ Finset.Icc (1 : ℕ) 64, (n : ℝ) ^ (-σ)) +
          ∑ m ∈ Finset.range K, ((65 + m : ℕ) : ℝ) ^ (-σ) := by
      have hsp1 : Finset.range (K + 65) = Finset.range 65 ∪ (Finset.range K).image (fun m => 65 + m) := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
        constructor
        · intro h
          by_cases h65 : n < 65
          · exact Or.inl h65
          · exact Or.inr ⟨n - 65, by lia, by lia⟩
        · rintro (h | ⟨m, hm, rfl⟩) <;> lia
      have hdisj : Disjoint (Finset.range 65) ((Finset.range K).image (fun m => 65 + m)) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [Finset.mem_range, Finset.mem_image] at h1 h2
        rcases h2 with ⟨m, _, rfl⟩; lia
      rw [hsp1, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => by lia)]
      have h64 : ∑ n ∈ Finset.range 65, fz n = ∑ n ∈ Finset.Icc (1 : ℕ) 64, (n : ℝ) ^ (-σ) := by
        have hsp0 : Finset.range 65 = insert 0 (Finset.Icc 1 64) := by
          ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; lia
        rw [hsp0, Finset.sum_insert (by simp), show fz 0 = 0 from rfl, zero_add]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; lia
        simp [fz, hn0]
      rw [h64]; congr 1
      refine Finset.sum_congr rfl fun m _ => by simp [fz]
    rw [hsplit]
    have hint_eq : ∀ n : ℕ,
        ∫ x in (65 : ℝ)..((65 + n : ℕ) : ℝ), x ^ (-σ) =
          ((65 : ℝ) ^ (-(σ - 1)) - ((65 + n : ℕ) : ℝ) ^ (-(σ - 1))) / (σ - 1) := by
      intro n
      have hle : (65 : ℝ) ≤ ((65 + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 65 n
      have hcont : ContinuousOn (fun x : ℝ => x ^ (-σ)) (uIcc (65 : ℝ) ((65 + n : ℕ) : ℝ)) := by
        rw [uIcc_of_le hle]
        intro x hx
        exact (Real.continuousAt_rpow_const x (-σ) (Or.inl (by linarith [hx.1]))).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => -(x ^ (-(σ - 1)) / (σ - 1)))
        (f' := fun x : ℝ => x ^ (-σ))
        (fun x hx => by
          rw [uIcc_of_le hle] at hx
          have hx_pos : 0 < x := by linarith [hx.1]
          have hd0 : HasDerivAt (fun u : ℝ => u ^ (-(σ - 1))) (-(σ - 1) * x ^ (-(σ - 1) - 1)) x :=
            Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
          exact (hd0.div_const (σ - 1)).neg.congr_deriv (by
            have hne : σ - 1 ≠ 0 := hδ.ne'
            have hexp : -(σ - 1) - 1 = -σ := by ring
            rw [hexp]; field_simp [hne]))
        hcont.intervalIntegrable
      rw [hftc]; ring
    have hind : ∀ n : ℕ,
        ∫ x in (65 : ℝ)..((65 + n : ℕ) : ℝ), x ^ (-σ) ≤
          ∑ m ∈ Finset.range n, ((65 + m : ℕ) : ℝ) ^ (-σ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hcont1 : ContinuousOn (fun x : ℝ => x ^ (-σ)) (uIcc (65 : ℝ) ((65 + n : ℕ) : ℝ)) := by
          rw [uIcc_of_le (by exact_mod_cast Nat.le_add_right 65 n)]
          intro x hx; exact (Real.continuousAt_rpow_const x (-σ) (Or.inl (by linarith [hx.1]))).continuousWithinAt
        have hcont2 : ContinuousOn (fun x : ℝ => x ^ (-σ)) (uIcc ((65 + n : ℕ) : ℝ) ((65 + n + 1 : ℕ) : ℝ)) := by
          rw [uIcc_of_le (by exact_mod_cast Nat.le_succ (65 + n))]
          intro x hx
          have h65 : (65 : ℝ) ≤ ((65 + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 65 n
          exact (Real.continuousAt_rpow_const x (-σ) (Or.inl (by linarith [hx.1]))).continuousWithinAt
        rw [← Nat.add_assoc, ← intervalIntegral.integral_add_adjacent_intervals hcont1.intervalIntegrable hcont2.intervalIntegrable]
        exact add_le_add ih (hstep (65 + n) (Nat.le_add_right 65 n))
    have hK := hind K
    rw [hint_eq K, Nat.add_comm 65 K] at hK
    linarith
  have ht_zero : Tendsto (fun K : ℕ => ((K + 65 : ℕ) : ℝ) ^ (-(σ - 1))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hδ).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 65))
  have ht_lhs : Tendsto (fun K : ℕ =>
      (∑ n ∈ Finset.Icc (1 : ℕ) 64, (n : ℝ) ^ (-σ)) +
        ((65 : ℝ) ^ (-(σ - 1)) - ((K + 65 : ℕ) : ℝ) ^ (-(σ - 1))) / (σ - 1))
      atTop (nhds ((∑ n ∈ Finset.Icc (1 : ℕ) 64, (n : ℝ) ^ (-σ)) + (65 : ℝ) ^ (-(σ - 1)) / (σ - 1))) := by
    simpa [sub_zero] using ((tendsto_const_nhds.sub ht_zero).div_const (σ - 1)).const_add
      (∑ n ∈ Finset.Icc (1 : ℕ) 64, (n : ℝ) ^ (-σ))
  have ht_rhs : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (K + 65), fz n) atTop (nhds (∑' n, fz n)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 65)
  exact le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall hpart)

private lemma log_zeta_tail_upper_64 {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, if n = 0 then (0 : ℝ) else Real.log (n : ℝ) / (n : ℝ) ^ σ) ≤
      (∑ n ∈ Finset.Icc (1 : ℕ) 64, Real.log (n : ℝ) / (n : ℝ) ^ σ) +
        (64 : ℝ) ^ (-(σ - 1)) * (Real.log 64 / (σ - 1) + 1 / (σ - 1) ^ 2) := by
  set fd : ℕ → ℝ := fun n => if n = 0 then 0 else Real.log (n : ℝ) / (n : ℝ) ^ σ
  have hsum := summable_log_zeta_terms hσ
  have hδ : 0 < σ - 1 := by linarith
  have hanti : AntitoneOn (fun x : ℝ => Real.log x / x ^ σ) (Ici (64 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 64) ?_ ?_ ?_
    · intro x hx
      have hx_pos : 0 < x := by linarith [Set.mem_Ici.mp hx]
      exact ((Real.continuousAt_log hx_pos.ne').div
        (Real.continuousAt_rpow_const x σ (Or.inl hx_pos.ne'))
        (Real.rpow_pos_of_pos hx_pos σ).ne').continuousWithinAt
    · intro x hx
      have hx_pos : 0 < x := by
        have : 64 < x := by simpa [interior_Ici] using hx
        linarith
      exact ((Real.hasDerivAt_log hx_pos.ne').div
        (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne'))
        (Real.rpow_pos_of_pos hx_pos σ).ne').differentiableAt.differentiableWithinAt
    · intro x hx
      have hx64 : 64 < x := by simpa [interior_Ici] using hx
      have hx_pos : 0 < x := by linarith
      have hd : HasDerivAt (fun u : ℝ => Real.log u / u ^ σ)
          ((x⁻¹ * x ^ σ - Real.log x * (σ * x ^ (σ - 1))) / (x ^ σ) ^ 2) x :=
        (Real.hasDerivAt_log hx_pos.ne').div
          (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne'))
          (Real.rpow_pos_of_pos hx_pos σ).ne'
      rw [hd.deriv]
      have hlog1 : 1 < Real.log x := by
        have he : Real.exp 1 < x := lt_trans Real.exp_one_lt_d9 (by linarith)
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) he
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have hrp : x ^ σ = x * x ^ (σ - 1) := by
        rw [← Real.rpow_one_add' hx_pos.le (by linarith)]; congr 1; ring
      have hrp_pos : 0 < x ^ (σ - 1) := Real.rpow_pos_of_pos hx_pos _
      rw [hrp]
      have h1 : x⁻¹ * (x * x ^ (σ - 1)) = x ^ (σ - 1) := by field_simp [hx_pos.ne']
      rw [h1]; have hls : 1 < Real.log x * σ := by nlinarith
      nlinarith
  have hstep : ∀ k : ℕ, 64 ≤ k →
      Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ σ ≤
        ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log x / x ^ σ := by
    intro k hk
    have hk64 : (64 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hcont : ContinuousOn (fun x : ℝ => Real.log x / x ^ σ) (uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      rw [uIcc_of_le hle]
      intro x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      exact ((Real.continuousAt_log hx_pos.ne').div
        (Real.continuousAt_rpow_const x σ (Or.inl hx_pos.ne'))
        (Real.rpow_pos_of_pos hx_pos σ).ne').continuousWithinAt
    calc Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ σ
        = ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ σ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      _ ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log x / x ^ σ := by
          refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hcont.intervalIntegrable fun x hx => ?_
          exact hanti (Set.mem_Ici.mpr (hk64.trans hx.1)) (Set.mem_Ici.mpr (hk64.trans hle)) hx.2
  have hint_le : ∀ K : ℕ,
      ∫ x in (64 : ℝ)..((64 + K : ℕ) : ℝ), Real.log x / x ^ σ ≤
        (64 : ℝ) ^ (-(σ - 1)) * (Real.log 64 / (σ - 1) + 1 / (σ - 1) ^ 2) := by
    intro K
    have hle : (64 : ℝ) ≤ ((64 + K : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 64 K
    have hcont : ContinuousOn (fun x : ℝ => Real.log x / x ^ σ) (uIcc (64 : ℝ) ((64 + K : ℕ) : ℝ)) := by
      rw [uIcc_of_le hle]
      intro x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      exact ((Real.continuousAt_log hx_pos.ne').div
        (Real.continuousAt_rpow_const x σ (Or.inl hx_pos.ne'))
        (Real.rpow_pos_of_pos hx_pos σ).ne').continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => -(x ^ (-(σ - 1)) * (Real.log x / (σ - 1) + 1 / (σ - 1) ^ 2)))
      (f' := fun x : ℝ => Real.log x / x ^ σ)
      (fun x hx => by
        rw [uIcc_of_le hle] at hx
        have hx_pos : 0 < x := by linarith [hx.1]
        have hd1 : HasDerivAt (fun u : ℝ => u ^ (-(σ - 1))) (-(σ - 1) * x ^ (-(σ - 1) - 1)) x :=
          Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
        have hd2 : HasDerivAt (fun u : ℝ => Real.log u / (σ - 1) + 1 / (σ - 1) ^ 2) (x⁻¹ / (σ - 1)) x :=
          ((Real.hasDerivAt_log hx_pos.ne').div_const (σ - 1)).add_const _
        exact (hd1.mul hd2).neg.congr_deriv (by
          have hne : σ - 1 ≠ 0 := hδ.ne'
          have hexp1 : x ^ (-(σ - 1) - 1) = (x ^ σ)⁻¹ := by
            rw [show -(σ - 1) - 1 = -σ by ring, Real.rpow_neg hx_pos.le]
          have hexp2 : x ^ (-(σ - 1)) * x⁻¹ = (x ^ σ)⁻¹ := by
            rw [← Real.rpow_neg_one x, ← Real.rpow_add hx_pos, show -(σ - 1) + -1 = -σ by ring,
                Real.rpow_neg hx_pos.le]
          have hxp : x ^ σ ≠ 0 := (Real.rpow_pos_of_pos hx_pos σ).ne'
          rw [hexp1]
          calc -(-(σ - 1) * (x ^ σ)⁻¹ * (Real.log x / (σ - 1) + 1 / (σ - 1) ^ 2) +
                x ^ (-(σ - 1)) * (x⁻¹ / (σ - 1)))
              = -(-(σ - 1) * (x ^ σ)⁻¹ * (Real.log x / (σ - 1) + 1 / (σ - 1) ^ 2) +
                (x ^ (-(σ - 1)) * x⁻¹) / (σ - 1)) := by ring
            _ = Real.log x / x ^ σ := by rw [hexp2]; field_simp [hne, hxp]; ring))
      hcont.intervalIntegrable
    rw [hftc]
    have hnn : 0 ≤ ((64 + K : ℕ) : ℝ) ^ (-(σ - 1)) *
        (Real.log ((64 + K : ℕ) : ℝ) / (σ - 1) + 1 / (σ - 1) ^ 2) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (add_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hδ.le) (by positivity))
    linarith
  have hpart : ∀ K : ℕ,
      ∑ n ∈ Finset.range (K + 65), fd n ≤
        (∑ n ∈ Finset.Icc (1 : ℕ) 64, Real.log (n : ℝ) / (n : ℝ) ^ σ) +
          (64 : ℝ) ^ (-(σ - 1)) * (Real.log 64 / (σ - 1) + 1 / (σ - 1) ^ 2) := by
    intro K
    have hsplit : ∑ n ∈ Finset.range (K + 65), fd n =
        (∑ n ∈ Finset.Icc (1 : ℕ) 64, Real.log (n : ℝ) / (n : ℝ) ^ σ) +
          ∑ m ∈ Finset.range K, Real.log ((64 + m + 1 : ℕ) : ℝ) / ((64 + m + 1 : ℕ) : ℝ) ^ σ := by
      have hsp1 : Finset.range (K + 65) = Finset.range 65 ∪ (Finset.range K).image (fun m => 64 + m + 1) := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
        constructor
        · intro h
          by_cases h65 : n < 65
          · exact Or.inl h65
          · exact Or.inr ⟨n - 65, by lia, by lia⟩
        · rintro (h | ⟨m, hm, rfl⟩) <;> lia
      have hdisj : Disjoint (Finset.range 65) ((Finset.range K).image (fun m => 64 + m + 1)) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [Finset.mem_range, Finset.mem_image] at h1 h2
        rcases h2 with ⟨m, _, rfl⟩; lia
      rw [hsp1, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => by lia)]
      have h64 : ∑ n ∈ Finset.range 65, fd n = ∑ n ∈ Finset.Icc (1 : ℕ) 64, Real.log (n : ℝ) / (n : ℝ) ^ σ := by
        have hsp0 : Finset.range 65 = insert 0 (Finset.Icc 1 64) := by
          ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; lia
        rw [hsp0, Finset.sum_insert (by simp), show fd 0 = 0 from rfl, zero_add]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; lia
        simp [fd, hn0]
      rw [h64]; congr 1
    rw [hsplit]
    have hind : ∀ n : ℕ,
        ∑ m ∈ Finset.range n, Real.log ((64 + m + 1 : ℕ) : ℝ) / ((64 + m + 1 : ℕ) : ℝ) ^ σ ≤
          ∫ x in (64 : ℝ)..((64 + n : ℕ) : ℝ), Real.log x / x ^ σ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hcont1 : ContinuousOn (fun x : ℝ => Real.log x / x ^ σ) (uIcc (64 : ℝ) ((64 + n : ℕ) : ℝ)) := by
          rw [uIcc_of_le (by exact_mod_cast Nat.le_add_right 64 n)]
          intro x hx
          have hx_pos : 0 < x := by linarith [hx.1]
          exact ((Real.continuousAt_log hx_pos.ne').div
            (Real.continuousAt_rpow_const x σ (Or.inl hx_pos.ne'))
            (Real.rpow_pos_of_pos hx_pos σ).ne').continuousWithinAt
        have hcont2 : ContinuousOn (fun x : ℝ => Real.log x / x ^ σ) (uIcc ((64 + n : ℕ) : ℝ) ((64 + n + 1 : ℕ) : ℝ)) := by
          rw [uIcc_of_le (by exact_mod_cast Nat.le_succ (64 + n))]
          intro x hx
          have h64 : (64 : ℝ) ≤ ((64 + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 64 n
          have hx_pos : 0 < x := by linarith [hx.1]
          exact ((Real.continuousAt_log hx_pos.ne').div
            (Real.continuousAt_rpow_const x σ (Or.inl hx_pos.ne'))
            (Real.rpow_pos_of_pos hx_pos σ).ne').continuousWithinAt
        rw [← Nat.add_assoc, ← intervalIntegral.integral_add_adjacent_intervals hcont1.intervalIntegrable hcont2.intervalIntegrable]
        exact add_le_add ih (hstep (64 + n) (Nat.le_add_right 64 n))
    linarith [hind K, hint_le K]
  have ht : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (K + 65), fd n) atTop (nhds (∑' n, fd n)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 65)
  exact le_of_tendsto ht (Eventually.of_forall hpart)

private lemma clampedGAlphaHi18_sumLoop_sound {σ : RatQ}
    (hσ_wf : σ.WF) (hσ_num : 0 < σ.num) (hσ_nat_le : σ.num.toNat ≤ 3 * σ.den) :
    ∀ (f n : ℕ) (zLo mdHi : ℤ),
      2 ≤ n → n + f ≤ 65 → SW18 ≤ zLo →
      (zLo : ℝ) / (SW18 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℝ) ^ (-σ.val) →
      ∑ k ∈ Finset.Icc 1 (n - 1), Real.log (k : ℝ) / (k : ℝ) ^ σ.val ≤ (mdHi : ℝ) / (SW18 : ℝ) →
      let r := clampedGAlphaHi18.sumLoop σ f n zLo mdHi
      SW18 ≤ r.1 ∧
      (r.1 : ℝ) / (SW18 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (n + f - 1), (k : ℝ) ^ (-σ.val) ∧
      ∑ k ∈ Finset.Icc 1 (n + f - 1), Real.log (k : ℝ) / (k : ℝ) ^ σ.val ≤ (r.2 : ℝ) / (SW18 : ℝ) := by
  have hsw_nat_pos : 0 < SW18_NAT := by unfold SW18_NAT; norm_num
  have htoNat_real : ∀ z : ℤ, 0 ≤ z → (z.toNat : ℝ) = (z : ℝ) := fun z hz => by
    exact_mod_cast Int.toNat_of_nonneg hz
  intro f
  induction f with
  | zero =>
    intro n zLo mdHi _ _ hz0 hz hm
    rw [clampedGAlphaHi18.sumLoop.eq_1]
    simpa using ⟨hz0, hz, hm⟩
  | succ f ih =>
    intro n zLo mdHi hn2 hnf hz0 hz hm
    rw [clampedGAlphaHi18.sumLoop.eq_2]
    have hn65 : n ≤ 65 := by lia
    have hn1 : 1 ≤ n := by lia
    have hn_lt : n < 1 * 2 ^ 200 := by
      have h65 : 65 < 2 ^ 200 := by norm_num
      lia
    have hlnLo := logPosLo18_sound (num := n) (den := 1) Nat.one_pos hn1 hn_lt
    have hlnHi := logPosHi18_sound (num := n) (den := 1) Nat.one_pos hn1 hn_lt
    simp only [Nat.cast_one, div_one] at hlnLo hlnHi
    have hlnLo_nn : 0 ≤ logPosLo18 n 1 := logPosLo18_nonneg n 1
    have hlnHi_nn : 0 ≤ logPosHi18 n 1 := logPosHi18_nonneg n 1
    have hlnHi_lt5 : logPosHi18 n 1 < 5 * SW18 := logPosHi18_lt_5_of_le_65 hn65
    have hlnHi_nat : (logPosHi18 n 1).toNat ≤ 5 * SW18_NAT := by
      have h1 : (logPosHi18 n 1 : ℤ) ≤ 5 * SW18 := hlnHi_lt5.le
      have hsw : (SW18 : ℤ) = (SW18_NAT : ℤ) := rfl
      lia
    have hsmall : 16 * (σ.num.toNat * (logPosHi18 n 1).toNat) ≤ (σ.den * SW18_NAT) * 2 ^ 64 := by
      have h1 : σ.num.toNat * (logPosHi18 n 1).toNat ≤ (3 * σ.den) * (5 * SW18_NAT) :=
        Nat.mul_le_mul hσ_nat_le hlnHi_nat
      have h240 : 16 * 3 * 5 ≤ 2 ^ 64 := by norm_num
      nlinarith
    have hσ_pos_real : (0 : ℝ) < σ.val := by
      unfold RatQ.val
      exact div_pos (by exact_mod_cast hσ_num) (Nat.cast_pos.mpr hσ_wf)
    have ht1 := expNegLo18_sound (num := σ.num.toNat * (logPosHi18 n 1).toNat)
      (den := σ.den * SW18_NAT) (Nat.mul_pos hσ_wf hsw_nat_pos) hsmall
    have ht2 := expNegHi18_sound (σ.num.toNat * (logPosLo18 n 1).toNat)
      (den := σ.den * SW18_NAT) (Nat.mul_pos hσ_wf hsw_nat_pos)
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by lia)
    have ht1_le : (expNegLo18 (σ.num.toNat * (logPosHi18 n 1).toNat) (σ.den * SW18_NAT) : ℝ) / (SW18 : ℝ) ≤
        (n : ℝ) ^ (-σ.val) := by
      refine ht1.2.trans ?_
      rw [Real.rpow_def_of_pos hnR_pos]
      apply Real.exp_le_exp.mpr
      have harg : -(((σ.num.toNat * (logPosHi18 n 1).toNat : ℕ) : ℝ) / ((σ.den * SW18_NAT : ℕ) : ℝ)) =
          -σ.val * ((logPosHi18 n 1 : ℝ) / (SW18 : ℝ)) := by
        push_cast
        rw [htoNat_real _ hlnHi_nn, show (SW18_NAT : ℝ) = (SW18 : ℝ) by rfl,
            ← RatQ.toNat_num_div_den hσ_num.le]; ring
      rw [harg]
      have hmul := mul_le_mul_of_nonneg_left hlnHi hσ_pos_real.le
      linarith
    have ht2_ge : (n : ℝ) ^ (-σ.val) ≤
        (expNegHi18 (σ.num.toNat * (logPosLo18 n 1).toNat) (σ.den * SW18_NAT) : ℝ) / (SW18 : ℝ) := by
      refine le_trans ?_ ht2
      rw [Real.rpow_def_of_pos hnR_pos]
      apply Real.exp_le_exp.mpr
      have harg : -(((σ.num.toNat * (logPosLo18 n 1).toNat : ℕ) : ℝ) / ((σ.den * SW18_NAT : ℕ) : ℝ)) =
          -σ.val * ((logPosLo18 n 1 : ℝ) / (SW18 : ℝ)) := by
        push_cast
        rw [htoNat_real _ hlnLo_nn, show (SW18_NAT : ℝ) = (SW18 : ℝ) by rfl,
            ← RatQ.toNat_num_div_den hσ_num.le]; ring
      rw [harg]
      have hmul := mul_le_mul_of_nonneg_left hlnLo hσ_pos_real.le
      linarith
    have hmd_step : Real.log (n : ℝ) / (n : ℝ) ^ σ.val ≤
        (mulHi18 (expNegHi18 (σ.num.toNat * (logPosLo18 n 1).toNat) (σ.den * SW18_NAT))
          (logPosHi18 n 1) : ℝ) / (SW18 : ℝ) := by
      have hrew : Real.log (n : ℝ) / (n : ℝ) ^ σ.val = (n : ℝ) ^ (-σ.val) * Real.log (n : ℝ) := by
        rw [Real.rpow_neg hnR_pos.le, div_eq_mul_inv, mul_comm]
      rw [hrew]
      exact mulHi18_sound (Real.rpow_nonneg hnR_pos.le _)
        (Real.log_nonneg (by exact_mod_cast hn1)) ht2_ge hlnHi
    have hIcc_split : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; lia
    have hz' : ((zLo + expNegLo18 (σ.num.toNat * (logPosHi18 n 1).toNat) (σ.den * SW18_NAT) : ℤ) : ℝ) / (SW18 : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 ((n + 1) - 1), (k : ℝ) ^ (-σ.val) := by
      simp only [Nat.add_sub_cancel]
      rw [hIcc_split, Finset.sum_insert hnotmem, Int.cast_add, add_div]; linarith
    have hm' : ∑ k ∈ Finset.Icc 1 ((n + 1) - 1), Real.log (k : ℝ) / (k : ℝ) ^ σ.val ≤
        ((mdHi + mulHi18 (expNegHi18 (σ.num.toNat * (logPosLo18 n 1).toNat) (σ.den * SW18_NAT))
          (logPosHi18 n 1) : ℤ) : ℝ) / (SW18 : ℝ) := by
      simp only [Nat.add_sub_cancel]
      rw [hIcc_split, Finset.sum_insert hnotmem, Int.cast_add, add_div]; linarith
    have hrec := ih (n + 1)
      (zLo + expNegLo18 (σ.num.toNat * (logPosHi18 n 1).toNat) (σ.den * SW18_NAT))
      (mdHi + mulHi18 (expNegHi18 (σ.num.toNat * (logPosLo18 n 1).toNat) (σ.den * SW18_NAT)) (logPosHi18 n 1))
      (by lia) (by lia) (by linarith [ht1.1]) hz' hm'
    have heq_idx : n + 1 + f - 1 = n + (f + 1) - 1 := by lia
    simpa [heq_idx] using hrec

theorem clampedGAlphaHi18_sound {α : RatQ}
    (hα_wf : α.WF) (hα_lo : (6 / 10 : ℝ) ≤ α.val) (hα_hi : α.val ≤ (5 / 2 : ℝ)) :
    clampedGAlpha α.val ≤ (clampedGAlphaHi18 α : ℝ) / (SW18 : ℝ) := by
  unfold clampedGAlphaHi18
  dsimp only
  set σ := α.add { num := 1, den := 2 }
  set δ := σ.sub (RatQ.ofNat 1)
  have hhalf_wf : ({ num := 1, den := 2 } : RatQ).WF := by unfold RatQ.WF; norm_num
  have hσ_wf : σ.WF := RatQ.add_wf α { num := 1, den := 2 }
  have hσ_val : σ.val = α.val + 1 / 2 := by
    have h := RatQ.add_val hα_wf hhalf_wf
    simpa [σ, RatQ.val] using h
  have hσ_gt1 : 1 < σ.val := by linarith
  have hσ_le3 : σ.val ≤ 3 := by linarith
  have hδ_wf : δ.WF := RatQ.sub_wf σ (RatQ.ofNat 1)
  have hδ_val : δ.val = σ.val - 1 := by
    simpa [δ, RatQ.ofNat_val] using RatQ.sub_val hσ_wf (RatQ.ofNat_wf 1)
  have hδ_lo : (1 / 10 : ℝ) ≤ δ.val := by linarith
  have hδ_hi : δ.val ≤ 2 := by linarith
  have hδ_pos : δ.isPos = true := (RatQ.isPos_iff).mpr ⟨by
    unfold RatQ.val at hδ_lo
    have hd : (0 : ℝ) < (δ.den : ℝ) := Nat.cast_pos.mpr hδ_wf
    exact_mod_cast (show (0 : ℝ) < (δ.num : ℝ) by nlinarith [div_mul_cancel₀ (δ.num : ℝ) hd.ne']), hδ_wf⟩
  have hσ_pos : σ.isPos = true := (RatQ.isPos_iff).mpr ⟨by
    unfold RatQ.val at hσ_gt1
    have hd : (0 : ℝ) < (σ.den : ℝ) := Nat.cast_pos.mpr hσ_wf
    exact_mod_cast (show (0 : ℝ) < (σ.num : ℝ) by nlinarith [div_mul_cancel₀ (σ.num : ℝ) hd.ne']), hσ_wf⟩
  simp only [hδ_pos, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hσ_num : 0 < σ.num := RatQ.num_pos_of_isPos hσ_pos
  have hδ_num : 0 < δ.num := RatQ.num_pos_of_isPos hδ_pos
  have hσ_nat_le : σ.num.toNat ≤ 3 * σ.den := by
    have hval := RatQ.toNat_num_div_den hσ_num.le
    have hle : (σ.num.toNat : ℝ) / (σ.den : ℝ) ≤ 3 := hval.symm ▸ hσ_le3
    have hd : (0 : ℝ) < (σ.den : ℝ) := Nat.cast_pos.mpr hσ_wf
    exact_mod_cast (show (σ.num.toNat : ℝ) ≤ 3 * (σ.den : ℝ) by have := (div_le_iff₀ hd).mp hle; linarith)
  have hδ_nat_le : δ.num.toNat ≤ 2 * δ.den := by
    have hval := RatQ.toNat_num_div_den hδ_num.le
    have hle : (δ.num.toNat : ℝ) / (δ.den : ℝ) ≤ 2 := hval.symm ▸ hδ_hi
    have hd : (0 : ℝ) < (δ.den : ℝ) := Nat.cast_pos.mpr hδ_wf
    exact_mod_cast (show (δ.num.toNat : ℝ) ≤ 2 * (δ.den : ℝ) by have := (div_le_iff₀ hd).mp hle; linarith)
  have hsw_nat_pos : 0 < SW18_NAT := by unfold SW18_NAT; norm_num
  have htoNat_real : ∀ z : ℤ, 0 ≤ z → (z.toNat : ℝ) = (z : ℝ) := fun z hz => by
    exact_mod_cast Int.toNat_of_nonneg hz
  have hpart := clampedGAlphaHi18_sumLoop_sound hσ_wf hσ_num hσ_nat_le 63 2 SW18 0
    (by decide) (by decide) le_rfl
    (by simp [div_self SW18_real_pos.ne'])
    (by simp)
  generalize hpair : clampedGAlphaHi18.sumLoop σ 63 2 SW18 0 = pr at hpart ⊢
  rcases pr with ⟨zPart, mdPart⟩
  dsimp only at hpart ⊢
  obtain ⟨hzPart_ge, hzPart_le, hmdPart_ge⟩ := hpart
  have h64_eq : (2 + 63 - 1 : ℕ) = 64 := rfl
  rw [h64_eq] at hzPart_le hmdPart_ge
  have hln65Hi := logPosHi18_sound (num := 65) (den := 1) Nat.one_pos (by norm_num) (by norm_num)
  have hln64Lo := logPosLo18_sound (num := 64) (den := 1) Nat.one_pos (by norm_num) (by norm_num)
  have hln64Hi := logPosHi18_sound (num := 64) (den := 1) Nat.one_pos (by norm_num) (by norm_num)
  have h628 : (logPosLo18 628 100 : ℝ) / (SW18 : ℝ) ≤ Real.log ((628 : ℝ) / 100) := by
    simpa using logPosLo18_sound (num := 628) (den := 100) (by norm_num) (by norm_num) (by norm_num)
  simp only [Nat.cast_one, div_one] at hln65Hi hln64Lo hln64Hi
  have hln65Hi_nn : 0 ≤ logPosHi18 65 1 := logPosHi18_nonneg 65 1
  have hln64Lo_nn : 0 ≤ logPosLo18 64 1 := logPosLo18_nonneg 64 1
  have hln65_nat : (logPosHi18 65 1).toNat ≤ 5 * SW18_NAT := by
    have h1 : (logPosHi18 65 1 : ℤ) ≤ 5 * SW18 := (logPosHi18_lt_5_of_le_65 le_rfl).le
    have hsw : (SW18 : ℤ) = (SW18_NAT : ℤ) := rfl
    lia
  generalize logPosHi18 65 1 = L65Hi at hln65Hi hln65Hi_nn hln65_nat ⊢
  generalize logPosLo18 64 1 = L64Lo at hln64Lo hln64Lo_nn ⊢
  generalize logPosHi18 64 1 = L64Hi at hln64Hi ⊢
  generalize logPosLo18 628 100 = L628Lo at h628 ⊢
  have hsmall65 : 16 * (δ.num.toNat * L65Hi.toNat) ≤ (δ.den * SW18_NAT) * 2 ^ 64 := by
    have h1 : δ.num.toNat * L65Hi.toNat ≤ (2 * δ.den) * (5 * SW18_NAT) :=
      Nat.mul_le_mul hδ_nat_le hln65_nat
    have h160 : 16 * 2 * 5 ≤ 2 ^ 64 := by norm_num
    nlinarith
  have he65 := expNegLo18_sound (num := δ.num.toNat * L65Hi.toNat)
    (den := δ.den * SW18_NAT) (Nat.mul_pos hδ_wf hsw_nat_pos) hsmall65
  have hδHi_pos : 0 < δ.to18Hi := by
    have h1 := RatQ.le_to18Hi hδ_wf
    have h2 : (0 : ℝ) < (δ.to18Hi : ℝ) / (SW18 : ℝ) := lt_of_lt_of_le (by linarith) h1
    exact_mod_cast (div_pos_iff_of_pos_right SW18_real_pos).mp h2
  have hδLo_ge : SW18 / 10 ≤ δ.to18Lo := by
    unfold RatQ.to18Lo
    simp only [beq_false_of_ne hδ_wf.ne', Bool.false_eq_true, ↓reduceIte]
    have hd_pos : (0 : ℤ) < (δ.den : ℤ) := Int.natCast_pos.mpr hδ_wf
    have hmul : (SW18 / 10 : ℤ) * (δ.den : ℤ) ≤ δ.num * SW18 := by
      have hdR : (0 : ℝ) < (δ.den : ℝ) := Nat.cast_pos.mpr hδ_wf
      have h1 : (δ.den : ℝ) / 10 ≤ (δ.num : ℝ) := by
        unfold RatQ.val at hδ_lo; have := (le_div_iff₀ hdR).mp hδ_lo; linarith
      have hsw : ((SW18 / 10 : ℤ) : ℝ) = (SW18 : ℝ) / 10 := by unfold SW18; norm_num
      have hR : ((SW18 / 10 : ℤ) : ℝ) * (δ.den : ℝ) ≤ (δ.num : ℝ) * (SW18 : ℝ) := by
        rw [hsw]; nlinarith [SW18_real_pos]
      exact_mod_cast hR
    exact Int.le_ediv_of_mul_le hd_pos hmul
  have hδLo_pos : 0 < δ.to18Lo := lt_of_lt_of_le (by unfold SW18; norm_num : (0 : ℤ) < SW18 / 10) hδLo_ge
  have hδ2Lo_pos : 0 < mulLo18 δ.to18Lo δ.to18Lo := by
    unfold mulLo18
    have h1 : (SW18 / 10) * (SW18 / 10) ≤ δ.to18Lo * δ.to18Lo :=
      mul_le_mul hδLo_ge hδLo_ge (by unfold SW18; norm_num) hδLo_pos.le
    have h2 : SW18 ≤ (SW18 / 10) * (SW18 / 10) := by unfold SW18; norm_num
    have h3 : (1 : ℤ) * SW18 ≤ δ.to18Lo * δ.to18Lo := by linarith
    have h4 := Int.le_ediv_of_mul_le SW18_pos h3
    linarith
  set zTailLo := divLo18 (expNegLo18 (δ.num.toNat * L65Hi.toNat) (δ.den * SW18_NAT)) δ.to18Hi
  have hzTail_nn : 0 ≤ zTailLo := Int.ediv_nonneg (mul_nonneg he65.1 SW18_pos.le) hδHi_pos.le
  have hzTail_le : (zTailLo : ℝ) / (SW18 : ℝ) ≤ (65 : ℝ) ^ (-δ.val) / δ.val := by
    refine divLo18_sound he65.1 hδHi_pos ?_ (RatQ.le_to18Hi hδ_wf) (by linarith)
    refine he65.2.trans ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 65)]
    apply Real.exp_le_exp.mpr
    have harg : -(((δ.num.toNat * L65Hi.toNat : ℕ) : ℝ) / ((δ.den * SW18_NAT : ℕ) : ℝ)) =
        -δ.val * ((L65Hi : ℝ) / (SW18 : ℝ)) := by
      push_cast
      rw [htoNat_real _ hln65Hi_nn, show (SW18_NAT : ℝ) = (SW18 : ℝ) by rfl,
          ← RatQ.toNat_num_div_den hδ_num.le]; ring
    rw [harg]
    have hmul := mul_le_mul_of_nonneg_left hln65Hi (by linarith : 0 ≤ δ.val)
    linarith
  set zetaLo := zPart + zTailLo
  have hzetaLo_pos : 0 < zetaLo := lt_of_lt_of_le SW18_pos (by linarith)
  have hnot_zeta : ¬ (zetaLo ≤ 0) := by lia
  simp only [bleInt_eq, decide_eq_false hnot_zeta, Bool.false_eq_true, ↓reduceIte]
  have he64 := expNegHi18_sound (δ.num.toNat * L64Lo.toNat)
    (den := δ.den * SW18_NAT) (Nat.mul_pos hδ_wf hsw_nat_pos)
  have he64_ge : (64 : ℝ) ^ (-δ.val) ≤
      (expNegHi18 (δ.num.toNat * L64Lo.toNat) (δ.den * SW18_NAT) : ℝ) / (SW18 : ℝ) := by
    refine le_trans ?_ he64
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 64)]
    apply Real.exp_le_exp.mpr
    have harg : -(((δ.num.toNat * L64Lo.toNat : ℕ) : ℝ) / ((δ.den * SW18_NAT : ℕ) : ℝ)) =
        -δ.val * ((L64Lo : ℝ) / (SW18 : ℝ)) := by
      push_cast
      rw [htoNat_real _ hln64Lo_nn, show (SW18_NAT : ℝ) = (SW18 : ℝ) by rfl,
          ← RatQ.toNat_num_div_den hδ_num.le]; ring
    rw [harg]
    have hmul := mul_le_mul_of_nonneg_left hln64Lo (by linarith : 0 ≤ δ.val)
    linarith
  have hfac1 : Real.log 64 / δ.val ≤ (divHi18 L64Hi δ.to18Lo : ℝ) / (SW18 : ℝ) :=
    divHi18_sound (Real.log_nonneg (by norm_num)) hδLo_pos hln64Hi (RatQ.to18Lo_le hδ_wf)
  have hfac2 : 1 / δ.val ^ 2 ≤ (divHi18 SW18 (mulLo18 δ.to18Lo δ.to18Lo) : ℝ) / (SW18 : ℝ) := by
    refine divHi18_sound zero_le_one hδ2Lo_pos (by rw [div_self SW18_real_pos.ne']) ?_
    rw [sq]; exact mulLo18_sound hδLo_pos.le hδLo_pos.le (RatQ.to18Lo_le hδ_wf) (RatQ.to18Lo_le hδ_wf)
  set mdTailFac := divHi18 L64Hi δ.to18Lo + divHi18 SW18 (mulLo18 δ.to18Lo δ.to18Lo)
  have hfac_ge : Real.log 64 / δ.val + 1 / δ.val ^ 2 ≤ (mdTailFac : ℝ) / (SW18 : ℝ) := by
    dsimp [mdTailFac]; rw [Int.cast_add, add_div]; linarith
  set mdTailHi := mulHi18 (expNegHi18 (δ.num.toNat * L64Lo.toNat) (δ.den * SW18_NAT)) mdTailFac
  have hmdTail_ge : (64 : ℝ) ^ (-δ.val) * (Real.log 64 / δ.val + 1 / δ.val ^ 2) ≤ (mdTailHi : ℝ) / (SW18 : ℝ) :=
    mulHi18_sound (Real.rpow_nonneg (by norm_num) _)
      (add_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (by linarith)) (by positivity))
      he64_ge hfac_ge
  have hZ_lo : (zetaLo : ℝ) / (SW18 : ℝ) ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ.val) := by
    have h1 := zeta_tail_lower_65 hσ_gt1
    rw [← hδ_val] at h1
    dsimp [zetaLo]; rw [Int.cast_add, add_div]; linarith
  have hD_hi : (∑' n : ℕ, if n = 0 then (0 : ℝ) else Real.log (n : ℝ) / (n : ℝ) ^ σ.val) ≤
      ((mdPart + mdTailHi : ℤ) : ℝ) / (SW18 : ℝ) := by
    have h1 := log_zeta_tail_upper_64 hσ_gt1
    rw [← hδ_val] at h1
    rw [Int.cast_add, add_div]; linarith
  have hZ_pos : (0 : ℝ) < ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ.val) :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hzetaLo_pos) SW18_real_pos) hZ_lo
  have hdir_le : dirichletLogDeriv σ.val ≤
      (∑' n : ℕ, if n = 0 then (0 : ℝ) else Real.log (n : ℝ) / (n : ℝ) ^ σ.val) /
        (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ.val)) := by
    rw [le_div_iff₀ hZ_pos, mul_comm]
    exact tsum_zeta_mul_dirichletLogDeriv_le hσ_gt1
  have hdirHi : dirichletLogDeriv σ.val ≤
      (divHi18 (mdPart + mdTailHi) zetaLo : ℝ) / (SW18 : ℝ) := by
    refine hdir_le.trans ?_
    have hnum_nn : 0 ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else Real.log (n : ℝ) / (n : ℝ) ^ σ.val := by
      refine tsum_nonneg fun n => ?_
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn))
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    exact divHi18_sound hnum_nn hzetaLo_pos hD_hi hZ_lo
  have hdigHi : 1 / (6 * σ.val ^ 2) ≤
      (ceilDiv (SW18 * (σ.den : ℤ) * (σ.den : ℤ)) (6 * σ.num * σ.num) : ℝ) / (SW18 : ℝ) := by
    have hden_pos : (0 : ℤ) < 6 * σ.num * σ.num := by nlinarith
    have hcd := le_ceilDiv_real (SW18 * (σ.den : ℤ) * (σ.den : ℤ)) hden_pos
    push_cast at hcd
    rw [le_div_iff₀ SW18_real_pos]
    refine (le_of_eq ?_).trans hcd
    unfold RatQ.val
    have hdn : (σ.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hσ_wf.ne'
    have hnm : (σ.num : ℝ) ≠ 0 := by exact_mod_cast hσ_num.ne'
    field_simp [hdn, hnm]
  set rawHi := 2 * (divHi18 (mdPart + mdTailHi) zetaLo +
    ceilDiv (SW18 * (σ.den : ℤ) * (σ.den : ℤ)) (6 * σ.num * σ.num)) - L628Lo
  have hraw : 2 * dirichletLogDeriv (1 / 2 + α.val) + 1 / (3 * (1 / 2 + α.val) ^ 2) -
      Real.log (628 / 100) ≤ (rawHi : ℝ) / (SW18 : ℝ) := by
    have hσ_comm : 1 / 2 + α.val = σ.val := by linarith
    rw [hσ_comm]
    have h13 : 1 / (3 * σ.val ^ 2) = 2 * (1 / (6 * σ.val ^ 2)) := by ring
    dsimp [rawHi]; push_cast; rw [sub_div, mul_div_assoc, add_div]; linarith
  unfold clampedGAlpha
  by_cases h0 : 0 ≤ rawHi
  · simp only [decide_eq_true h0, ↓reduceIte]
    exact max_le (div_nonneg (by exact_mod_cast h0) SW18_real_pos.le) hraw
  · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_div]
    have hraw_le0 : (rawHi : ℝ) / (SW18 : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (show rawHi ≤ 0 by lia)) SW18_real_pos.le
    exact max_le le_rfl (hraw.trans hraw_le0)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
