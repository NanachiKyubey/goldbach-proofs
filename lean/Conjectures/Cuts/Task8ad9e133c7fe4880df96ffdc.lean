import Mathlib
import Conjectures.Goldbach.CosetApMass

open scoped BigOperators
open Finset

namespace Conjectures.Cuts.Task8ad9e133c7fe4880df96ffdc_aux

private lemma not_dvd_pow_two (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 2 ^ k := by
  intro hd
  have hp_dvd_2 : p ∣ 2 := hp.dvd_of_dvd_pow hd
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd_2
  have h2le : 2 ≤ p := hp.two_le
  exact hp2 (by omega)

private lemma mod6_pow_two (k : ℕ) (hk : 1 ≤ k) :
    2 ^ k % 6 = 2 ∨ 2 ^ k % 6 = 4 := by
  have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have h3 : ¬ 3 ∣ 2 ^ k := not_dvd_pow_two 3 k (by decide) (by decide)
  omega

private lemma coprime_mod30_of_mod6_mod5 (r6 r5 : ℕ) (hr6 : r6 = 1 ∨ r6 = 5)
    (hr5 : 1 ≤ r5 ∧ r5 ≤ 4) :
    Nat.Coprime ((25 * r6 + 6 * r5) % 30) 30 := by
  rcases hr6 with rfl | rfl <;> rcases hr5 with ⟨h1, h4⟩ <;> interval_cases r5 <;> decide

private lemma ap_card_lower (a b r : ℕ) (hr : r < 30) (hab : 30 ≤ b - a) :
    (b - a) / 30 - 1 ≤ ((Finset.Icc a b).filter (fun m => m % 30 = r)).card := by
  let off : ℕ := (r + 30 - a % 30) % 30
  let K : ℕ := (b - a) / 30 - 1
  let f : ℕ → ℕ := fun j => a + off + 30 * j
  have hoff : off < 30 := Nat.mod_lt _ (by decide)
  have hsub : (Finset.range K).image f ⊆ (Finset.Icc a b).filter (fun m => m % 30 = r) := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    have hjK : j < K := Finset.mem_range.mp hj
    have hmul : 30 * (j + 1) ≤ (b - a) - 30 := by
      have hk1 : j + 1 ≤ K := hjK
      have h30 : 30 * K ≤ 30 * ((b - a) / 30) - 30 := by
        dsimp [K]
        omega
      have hdiv : 30 * ((b - a) / 30) ≤ b - a := Nat.mul_div_le (b - a) 30
      omega
    have hmem : f j ∈ Finset.Icc a b := by
      refine Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, ?_⟩
      dsimp [f]
      omega
    have hmod : f j % 30 = r := by
      dsimp [f, off]
      omega
    exact Finset.mem_filter.mpr ⟨hmem, hmod⟩
  have hinj : Set.InjOn f (Finset.range K) := by
    intro x _ y _ hxy
    dsimp [f] at hxy
    omega
  have hcard : ((Finset.range K).image f).card = K := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  exact hcard.symm.trans_le (Finset.card_le_card hsub)

private lemma sum_vonMangoldt_sub_prime_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (N + 1),
      (ArithmeticFunction.vonMangoldt k - if Nat.Prime k then Real.log (k : ℝ) else 0) ≤
      2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have hpsi : ∑ k ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt k =
      Chebyshev.psi (N : ℝ) := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero,
      ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
  have htheta : ∑ k ∈ Finset.range (N + 1),
      (if Nat.Prime k then Real.log (k : ℝ) else 0) = Chebyshev.theta (N : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Finset.sum_filter,
      Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
  rw [Finset.sum_sub_distrib, hpsi, htheta]
  exact (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by exact_mod_cast hN))

private lemma sum_prime_log_dvd5_le (S : Finset ℕ) (h5 : ∀ m ∈ S, 5 ∣ m) :
    ∑ m ∈ S, (if Nat.Prime m then Real.log (m : ℝ) else 0) ≤ Real.log 5 := by
  let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
  have hzero : ∀ m ∈ S, m ≠ 5 → w m = 0 := by
    intro m hm hne
    dsimp [w]
    split_ifs with hp
    · have heq : 5 = m := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (h5 m hm)
      exact absurd heq.symm hne
    · rfl
  by_cases hm5 : 5 ∈ S
  · rw [← Finset.add_sum_erase S w hm5]
    have hrest : ∑ x ∈ S.erase 5, w x = 0 :=
      Finset.sum_eq_zero fun x hx => hzero x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
    rw [hrest, add_zero]
    simp [w, (by decide : Nat.Prime 5)]
  · have hrest : ∑ x ∈ S, w x = 0 :=
      Finset.sum_eq_zero fun x hx => hzero x hx (fun he => hm5 (he ▸ hx))
    rw [hrest]
    exact Real.log_nonneg (by norm_num)

private lemma sum_prime_log_range_diff (a b r N : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (hdiff : 3 * (b - (a - 1)) ≤ N + 9)
    (X₀ : ℕ) (hX₀ : X₀ ≤ a - 1)
    (hcoset : ∀ n ≥ X₀, ∀ r' < 30, r'.Coprime 30 →
      |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % 30 = r'),
          (if Nat.Prime k then Real.log (k : ℝ) else 0)) / (n : ℝ) -
        1 / ((Nat.totient 30 : ℕ) : ℝ)| ≤ (1 / 500 : ℝ))
    (hr : r < 30) (hrcop : r.Coprime 30) :
    ∑ k ∈ (Finset.Icc a b).filter (fun k => k % 30 = r),
        (if Nat.Prime k then Real.log (k : ℝ) else 0) ≤
      ((N : ℝ) / 24 + (N : ℝ) / 250 + 1 / 2) := by
  let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
  let B (n : ℕ) : ℝ := ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % 30 = r), w k
  have htot : ((Nat.totient 30 : ℕ) : ℝ) = 8 := by
    have ht : Nat.totient 30 = 8 := by decide
    rw [ht]
    norm_num
  have hIcc_eq : (Finset.Icc a b).filter (fun k => k % 30 = r) =
      (Finset.range (b + 1)).filter (fun k => k % 30 = r) \
        (Finset.range ((a - 1) + 1)).filter (fun k => k % 30 = r) := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    omega
  have hs : (Finset.range ((a - 1) + 1)).filter (fun k => k % 30 = r) ⊆
      (Finset.range (b + 1)).filter (fun k => k % 30 = r) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, hk.2⟩
  have hsum_eq : ∑ k ∈ (Finset.Icc a b).filter (fun k => k % 30 = r), w k =
      B b - B (a - 1) := by
    rw [hIcc_eq, Finset.sum_sdiff_eq_sub hs]
  have hb_ge : X₀ ≤ b := le_trans hX₀ (by omega)
  have hcb := hcoset b hb_ge r hr hrcop
  have hca := hcoset (a - 1) hX₀ r hr hrcop
  rw [htot] at hcb hca
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have ha_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
  have hub : B b ≤ (1 / 8 + 1 / 500) * (b : ℝ) := by
    have h1 := (abs_le.mp hcb).2
    have h2 : B b / (b : ℝ) ≤ 1 / 8 + 1 / 500 := by linarith
    exact (div_le_iff₀ hb_pos).mp h2
  have hlb : (1 / 8 - 1 / 500) * ((a - 1 : ℕ) : ℝ) ≤ B (a - 1) := by
    have h1 := (abs_le.mp hca).1
    have h2 : 1 / 8 - 1 / 500 ≤ B (a - 1) / ((a - 1 : ℕ) : ℝ) := by linarith
    exact (le_div_iff₀ ha_pos).mp h2
  have hba_R : (b : ℝ) - ((a - 1 : ℕ) : ℝ) ≤ ((N : ℝ) + 9) / 3 := by
    have ha_le : a - 1 ≤ b := by omega
    rw [← Nat.cast_sub ha_le]
    have hcast : (3 : ℝ) * ((b - (a - 1) : ℕ) : ℝ) ≤ (N : ℝ) + 9 := by exact_mod_cast hdiff
    linarith
  have hadd_R : (b : ℝ) + ((a - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have hbN : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hb
    have haN : ((a - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show a - 1 ≤ N by omega)
    linarith
  rw [hsum_eq]
  have hcalc : B b - B (a - 1) ≤ (1 / 8) * ((b : ℝ) - ((a - 1 : ℕ) : ℝ)) +
      (1 / 500) * ((b : ℝ) + ((a - 1 : ℕ) : ℝ)) := by linarith
  linarith

end Conjectures.Cuts.Task8ad9e133c7fe4880df96ffdc_aux

theorem Conjectures.Cuts.Task8ad9e133c7fe4880df96ffdc : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | x1 ≤ (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 ≤ (2 : ℕ) * x1}; have x2 : ℕ → ℕ → Finset ℕ := fun (x2 x3 : ℕ) => {x4 ∈ x1 x2 | x4 % (6 : ℕ) = x3}; have x3 : ℕ → ℕ := fun (x3 : ℕ) => if x3 % (6 : ℕ) = (2 : ℕ) then (1 : ℕ) else (5 : ℕ); have x4 : ℕ → ℝ := fun (x4 : ℕ) => ArithmeticFunction.vonMangoldt x4; have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => if (5 : ℕ) ∣ x6 ∨ (5 : ℕ) ∣ x5 - x6 then (3 : ℝ) * (x4 x6 + x4 (x5 - x6)) - (9 : ℝ) else (0 : ℝ); ∃ (x6 : ℕ),   ∀ x7 ≥ x6,     have x9 : ℕ := (2 : ℕ) ^ x7;     ∑ x10 ∈ x2 x9 (x3 x9), x5 x9 x10 ≤ ↑x9 / (8 : ℝ)) := by
  intro x1 x2 x3 x4 x5
  obtain ⟨X₀, hcoset⟩ := Conjectures.Goldbach.CosetApMass 30 (by decide) (1 / 500) (by norm_num)
  have hcoset' : ∀ n ≥ X₀, ∀ r' < 30, r'.Coprime 30 →
      |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % 30 = r'),
          (if Nat.Prime k then Real.log (k : ℝ) else 0)) / (n : ℝ) -
        1 / ((Nat.totient 30 : ℕ) : ℝ)| ≤ (1 / 500 : ℝ) := hcoset
  have hlog_ev : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) ≤ (1 / 1000 : ℝ) * Real.sqrt (n : ℝ) := by
    have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (by norm_num : (0 : ℝ) < 1 / 1000)
    have h := tendsto_natCast_atTop_atTop.eventually h0
    filter_upwards [h, Filter.eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have hrpow : (n : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (n : ℝ) := (Real.sqrt_eq_rpow (n : ℝ)).symm
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlog0, hrpow,
      abs_of_nonneg (Real.sqrt_nonneg (n : ℝ))] using hn
  obtain ⟨Nlog, hNlog⟩ := Filter.eventually_atTop.mp hlog_ev
  let Nmin : ℕ := max (max (3 * X₀ + 9) Nlog) 20000
  refine ⟨max Nmin 1, ?_⟩
  intro k hk
  have hkN : Nmin ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hN_ge : Nmin ≤ 2 ^ k := le_trans hkN (Nat.lt_pow_self (by decide : 1 < 2)).le
  let N : ℕ := 2 ^ k
  have hN3X : 3 * X₀ + 9 ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge
  have hNNlog : Nlog ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_ge
  have hN20k : 20000 ≤ N := le_trans (le_max_right _ _) hN_ge
  have hno5 : ¬ 5 ∣ N := Conjectures.Cuts.Task8ad9e133c7fe4880df96ffdc_aux.not_dvd_pow_two 5 k
    (by decide) (by decide)
  have hmod6N := Conjectures.Cuts.Task8ad9e133c7fe4880df96ffdc_aux.mod6_pow_two k hk1
  have hr6 : x3 N = 1 ∨ x3 N = 5 := by
    dsimp [x3]
    split_ifs <;> [left; right] <;> rfl
  have hr5 : 1 ≤ N % 5 ∧ N % 5 ≤ 4 := by
    have h0 : N % 5 ≠ 0 := fun hz => hno5 (Nat.dvd_of_mod_eq_zero hz)
    have hlt : N % 5 < 5 := Nat.mod_lt N (by decide)
    omega
  let r₁ : ℕ := (25 * x3 N) % 30
  let r₂ : ℕ := (25 * x3 N + 6 * (N % 5)) % 30
  have hr₁_lt : r₁ < 30 := Nat.mod_lt _ (by decide)
  have hr₂_lt : r₂ < 30 := Nat.mod_lt _ (by decide)
  have hr₂_cop : r₂.Coprime 30 :=
    Conjectures.Cuts.Task8ad9e133c7fe4880df96ffdc_aux.coprime_mod30_of_mod6_mod5
      (x3 N) (N % 5) hr6 hr5
  let S : Finset ℕ := x2 N (x3 N)
  let A₁ : Finset ℕ := S.filter (fun m => 5 ∣ m)
  let A₂ : Finset ℕ := S.filter (fun m => 5 ∣ N - m)
  let A : Finset ℕ := S.filter (fun m => 5 ∣ m ∨ 5 ∣ N - m)
  have hA_eq : A = A₁ ∪ A₂ := by
    ext m
    simp only [A, A₁, A₂, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have hmS : m ∈ S := (Finset.mem_filter.mp hm1).1
    have hmle : m ≤ N := by
      have hm1' : m ∈ x1 N := (Finset.mem_filter.mp hmS).1
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm1').1)
    have hd1 : 5 ∣ m := (Finset.mem_filter.mp hm1).2
    have hd2 : 5 ∣ N - m := (Finset.mem_filter.mp hm2).2
    have hdN : 5 ∣ m + (N - m) := Nat.dvd_add hd1 hd2
    rw [Nat.add_sub_of_le hmle] at hdN
    exact hno5 hdN
  have hsum_A : ∑ m ∈ S, x5 N m =
      3 * (∑ m ∈ A, x4 m) + 3 * (∑ m ∈ A, x4 (N - m)) - 9 * (A.card : ℝ) := by
    have hsplit : ∑ m ∈ S, x5 N m = ∑ m ∈ A, x5 N m := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun m => 5 ∣ m ∨ 5 ∣ N - m)]
      have hz : ∑ m ∈ S.filter (fun m => ¬ (5 ∣ m ∨ 5 ∣ N - m)), x5 N m = 0 :=
        Finset.sum_eq_zero fun m hm => by
          have hnot := (Finset.mem_filter.mp hm).2
          simp [x5, hnot]
      rw [hz, add_zero]
    rw [hsplit]
    have hcongr : ∑ m ∈ A, x5 N m = ∑ m ∈ A, (3 * (x4 m + x4 (N - m)) - 9) :=
      Finset.sum_congr rfl fun m hm => by
        have hcond := (Finset.mem_filter.mp hm).2
        simp [x5, hcond]
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hadd : ∑ m ∈ A, 3 * (x4 m + x4 (N - m)) =
        3 * ∑ m ∈ A, x4 m + 3 * ∑ m ∈ A, x4 (N - m) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    rw [hadd]
    ring
  let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
  let g : ℕ → ℝ := fun k => x4 k - w k
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k => by
    dsimp [g, x4, w]
    by_cases hp : Nat.Prime k
    · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp, ArithmeticFunction.vonMangoldt_nonneg]
  have hw_nonneg : ∀ k, 0 ≤ w k := fun m => by
    dsimp [w]
    by_cases hp : Nat.Prime m
    · simp [hp]
      exact Real.log_nonneg (Nat.one_le_cast.mpr hp.one_le)
    · simp [hp]
  have hA_le_N : ∀ m ∈ A, m ≤ N := fun m hm =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1)
  have hg1 : ∑ m ∈ A, g m ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    have hsub : A ⊆ Finset.range (N + 1) := fun m hm => Finset.mem_range.mpr (Nat.lt_succ_of_le (hA_le_N m hm))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hg_nonneg k)).trans
      (Conjectures.Cuts.Task8ad9e133c7fe4880df96ffdc_aux.sum_vonMangoldt_sub_prime_le N (by omega))
  have hg2 : ∑ m ∈ A, g (N - m) ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    have hinj : Set.InjOn (fun m => N - m) A := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hxN := hA_le_N x hx
      have hyN := hA_le_N y hy
      omega
    have himg : A.image (fun m => N - m) ⊆ Finset.range (N + 1) := by
      intro k hk
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (by omega)
    calc ∑ m ∈ A, g (N - m)
        = ∑ k ∈ A.image (fun m => N - m), g k := (Finset.sum_image hinj).symm
      _ ≤ ∑ k ∈ Finset.range (N + 1), g k :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun k _ _ => hg_nonneg k)
      _ ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) :=
          Conjectures.Cuts.Task8ad9e133c7fe4880df96ffdc_aux.sum_vonMangoldt_sub_prime_le N (by omega)
  let a : ℕ := (N + 2) / 3
  let b : ℕ := (2 * N) / 3
  have ha2 : 2 ≤ a := by dsimp [a]; omega
  have hab : a ≤ b := by dsimp [a, b]; omega
  have hbN : b ≤ N := by dsimp [b]; omega
  have hdiff : 3 * (b - (a - 1)) ≤ N + 9 := by dsimp [a, b]; omega
  have haX₀ : X₀ ≤ a - 1 := by dsimp [a]; omega
  have hIcc_iff : ∀ m, m ∈ Finset.Icc a b ↔ m ∈ Finset.range (N + 1) ∧ N ≤ 3 * m ∧ 3 * m ≤ 2 * N := by
    intro m
    simp only [Finset.mem_Icc, Finset.mem_range]
    dsimp [a, b]
    omega
  have hS_iff : ∀ m, m ∈ S ↔ m ∈ Finset.Icc a b ∧ m % 6 = x3 N := by
    intro m
    simp only [S, x2, x1, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    dsimp [a, b]
    omega
  have hA1_iff : ∀ m, m ∈ A₁ ↔ m ∈ Finset.Icc a b ∧ m % 30 = r₁ := by
    intro m
    rw [Finset.mem_filter, hS_iff]
    dsimp [r₁]
    rcases hr6 with hr6' | hr6'
    · rw [hr6']
      constructor
      · rintro ⟨⟨hm, hm6⟩, hm5⟩
        exact ⟨hm, by omega⟩
      · rintro ⟨hm, hm30⟩
        exact ⟨⟨hm, by omega⟩, by omega⟩
    · rw [hr6']
      constructor
      · rintro ⟨⟨hm, hm6⟩, hm5⟩
        exact ⟨hm, by omega⟩
      · rintro ⟨hm, hm30⟩
        exact ⟨⟨hm, by omega⟩, by omega⟩
  have hA2_iff : ∀ m, m ∈ A₂ ↔ m ∈ Finset.Icc a b ∧ m % 30 = r₂ := by
    intro m
    rw [Finset.mem_filter, hS_iff]
    dsimp [r₂]
    have hcon : ∀ m, m ∈ Finset.Icc a b → m ≤ N := fun m hm => le_trans (Finset.mem_Icc.mp hm).2 hbN
    rcases hr6 with hr6' | hr6'
    · rw [hr6']
      constructor
      · rintro ⟨⟨hm, hm6⟩, hm5⟩
        have hmN := hcon m hm
        exact ⟨hm, by omega⟩
      · rintro ⟨hm, hm30⟩
        have hmN := hcon m hm
        exact ⟨⟨hm, by omega⟩, by omega⟩
    · rw [hr6']
      constructor
      · rintro ⟨⟨hm, hm6⟩, hm5⟩
        have hmN := hcon m hm
        exact ⟨hm, by omega⟩
      · rintro ⟨hm, hm30⟩
        have hmN := hcon m hm
        exact ⟨⟨hm, by omega⟩, by omega⟩
  have hw_A1 : ∑ m ∈ A₁, w m ≤ Real.log 5 :=
    Conjectures.Cuts.Task8ad9e133c7fe4880df96ffdc_aux.sum_prime_log_dvd5_le A₁
      (fun m hm => (Finset.mem_filter.mp hm).2)
  have hw_A2_refl : ∑ m ∈ A₂, w (N - m) ≤ Real.log 5 := by
    have hinj : Set.InjOn (fun m => N - m) A₂ := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hxN := (Finset.mem_Icc.mp (hA2_iff x |>.mp hx).1).2.trans hbN
      have hyN := (Finset.mem_Icc.mp (hA2_iff y |>.mp hy).1).2.trans hbN
      omega
    rw [← Finset.sum_image hinj]
    refine Conjectures.Cuts.Task8ad9e133c7fe4880df96ffdc_aux.sum_prime_log_dvd5_le _ ?_
    intro z hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hm).2
  have hw_A2 : ∑ m ∈ A₂, w m ≤ (N : ℝ) / 24 + (N : ℝ) / 250 + 1 / 2 := by
    have hsub : A₂ ⊆ (Finset.Icc a b).filter (fun k => k % 30 = r₂) := by
      intro m hm
      rw [Finset.mem_filter]
      exact (hA2_iff m).mp hm
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hw_nonneg k)).trans
      (Conjectures.Cuts.Task8ad9e133c7fe4880df96ffdc_aux.sum_prime_log_range_diff a b r₂ N
        ha2 hab hbN hdiff X₀ haX₀ hcoset' hr₂_lt hr₂_cop)
  have hw_A1_refl : ∑ m ∈ A₁, w (N - m) ≤ (N : ℝ) / 24 + (N : ℝ) / 250 + 1 / 2 := by
    have hinj : Set.InjOn (fun m => N - m) A₁ := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hxN := (Finset.mem_Icc.mp (hA1_iff x |>.mp hx).1).2.trans hbN
      have hyN := (Finset.mem_Icc.mp (hA1_iff y |>.mp hy).1).2.trans hbN
      omega
    have himg : A₁.image (fun m => N - m) ⊆
        (Finset.Icc a b).filter (fun k => k % 30 = r₂) := by
      intro z hz
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_filter]
      have hmS := (Finset.mem_filter.mp hm).1
      have hm_x1 := (Finset.mem_filter.mp hmS).1
      have hm_range := (Finset.mem_filter.mp hm_x1).1
      have hm_bounds := (Finset.mem_filter.mp hm_x1).2
      have hm_leN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_range)
      have hm_mod6 : m % 6 = x3 N := (Finset.mem_filter.mp hmS).2
      have hm5 : 5 ∣ m := (Finset.mem_filter.mp hm).2
      have hNm_Icc : N - m ∈ Finset.Icc a b := by
        rw [hIcc_iff, Finset.mem_range]
        omega
      have hNm_mod6 : (N - m) % 6 = x3 N := by
        dsimp [x3] at hm_mod6 ⊢
        rcases hmod6N with hN6 | hN6 <;> split_ifs at hm_mod6 ⊢ <;> omega
      have hNm_mod30 : (N - m) % 30 = r₂ := by
        dsimp [r₂]
        rcases hr6 with hr6' | hr6'
        · rw [hr6'] at hNm_mod6 ⊢
          omega
        · rw [hr6'] at hNm_mod6 ⊢
          omega
      exact ⟨hNm_Icc, hNm_mod30⟩
    rw [← Finset.sum_image hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg himg (fun k _ _ => hw_nonneg k)).trans
      (Conjectures.Cuts.Task8ad9e133c7fe4880df96ffdc_aux.sum_prime_log_range_diff a b r₂ N
        ha2 hab hbN hdiff X₀ haX₀ hcoset' hr₂_lt hr₂_cop)
  have hsum_w1 : ∑ m ∈ A, w m ≤ Real.log 5 + ((N : ℝ) / 24 + (N : ℝ) / 250 + 1 / 2) := by
    rw [hA_eq, Finset.sum_union hdisj]
    exact add_le_add hw_A1 hw_A2
  have hsum_w2 : ∑ m ∈ A, w (N - m) ≤ ((N : ℝ) / 24 + (N : ℝ) / 250 + 1 / 2) + Real.log 5 := by
    rw [hA_eq, Finset.sum_union hdisj]
    exact add_le_add hw_A1_refl hw_A2_refl
  have hx4_1 : ∑ m ∈ A, x4 m = ∑ m ∈ A, w m + ∑ m ∈ A, g m := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by dsimp [g]; ring
  have hx4_2 : ∑ m ∈ A, x4 (N - m) = ∑ m ∈ A, w (N - m) + ∑ m ∈ A, g (N - m) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by dsimp [g]; ring
  have hA1_eq_fil : A₁ = (Finset.Icc a b).filter (fun m => m % 30 = r₁) := by
    ext m; simp only [Finset.mem_filter]; exact hA1_iff m
  have hA2_eq_fil : A₂ = (Finset.Icc a b).filter (fun m => m % 30 = r₂) := by
    ext m; simp only [Finset.mem_filter]; exact hA2_iff m
  have h30_ba : 30 ≤ b - a := by dsimp [a, b]; omega
  have hcard1 : (b - a) / 30 - 1 ≤ A₁.card := by
    rw [hA1_eq_fil]
    exact Conjectures.Cuts.Task8ad9e133c7fe4880df96ffdc_aux.ap_card_lower a b r₁ hr₁_lt h30_ba
  have hcard2 : (b - a) / 30 - 1 ≤ A₂.card := by
    rw [hA2_eq_fil]
    exact Conjectures.Cuts.Task8ad9e133c7fe4880df96ffdc_aux.ap_card_lower a b r₂ hr₂_lt h30_ba
  have hA_card : A.card = A₁.card + A₂.card := by
    rw [hA_eq, Finset.card_union_of_disjoint hdisj]
  have hcard_N : (N : ℝ) / 45 - 4 ≤ (A.card : ℝ) := by
    have hba_div : b - a ≤ 30 * ((b - a) / 30) + 29 := by omega
    have hN_ba : N - 5 ≤ 3 * (b - a) := by dsimp [a, b]; omega
    have hnat : 2 * ((b - a) / 30 - 1) ≤ A.card := by omega
    have hnat2 : N ≤ 90 * ((b - a) / 30 - 1) + 180 := by omega
    have hr1 : (N : ℝ) ≤ 90 * (((b - a) / 30 - 1 : ℕ) : ℝ) + 180 := by exact_mod_cast hnat2
    have hr2 : 2 * (((b - a) / 30 - 1 : ℕ) : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hlog_bound : Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (1 / 1000 : ℝ) * (N : ℝ) := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h1 := hNlog N hNNlog
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (N : ℝ))
    rw [← mul_assoc, mul_comm (Real.sqrt (N : ℝ)) (1 / 1000 : ℝ), mul_assoc,
      Real.mul_self_sqrt hN0] at hmul
    exact hmul
  have hlog5 : Real.log (5 : ℝ) ≤ 2 := by
    have hlt : (5 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2.718 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      nlinarith
    calc Real.log (5 : ℝ) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) hlt
      _ = 2 := Real.log_exp 2
  have hN_R : (20000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20k
  change ∑ x10 ∈ S, x5 N x10 ≤ (N : ℝ) / 8
  rw [hsum_A, hx4_1, hx4_2]
  linarith
