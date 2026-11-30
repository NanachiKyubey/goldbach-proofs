import Mathlib
import Conjectures.Goldbach.FareyInitialSieveLower

section AbelAndEuler

open Finset

private lemma small_primes_11_100 :
    (Finset.Icc 11 100).filter Nat.Prime =
      {11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} := by
  decide

private lemma small_prime_recip_sum_11_100 :
    ∑ p ∈ (Finset.Icc 11 100).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 63 / 100 := by
  rw [small_primes_11_100]
  norm_num

private lemma theta_nat_diff (k : ℕ) (hk : 2 ≤ k) :
    Chebyshev.theta (k : ℝ) - Chebyshev.theta ((k - 1 : ℕ) : ℝ) =
      if k.Prime then Real.log (k : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc,
    Nat.floor_natCast, Nat.floor_natCast]
  have hsub : Finset.Icc 0 k = insert k (Finset.Icc 0 (k - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hknot : k ∉ Finset.Icc 0 (k - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [Finset.sum_filter, Finset.sum_filter, hsub, Finset.sum_insert hknot]
  ring

private lemma abel_sum_identity (f w : ℕ → ℝ) (a b : ℕ) (hab : a < b) :
    ∑ k ∈ Finset.Ioc a b, (f k - f (k - 1)) * w k =
      f b * w b - f a * w (a + 1) +
        ∑ k ∈ Finset.Ioc a (b - 1), f k * (w k - w (k + 1)) := by
  have hgen : ∀ d b : ℕ, b = a + 1 + d →
      ∑ k ∈ Finset.Ioc a b, (f k - f (k - 1)) * w k =
        f b * w b - f a * w (a + 1) +
          ∑ k ∈ Finset.Ioc a (b - 1), f k * (w k - w (k + 1)) := by
    intro d
    induction d with
    | zero =>
      intro b hb
      subst hb
      have h1 : Finset.Ioc a (a + 1 + 0) = {a + 1} := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      have h2 : Finset.Ioc a (a + 1 + 0 - 1) = ∅ :=
        Finset.Ioc_eq_empty (by omega)
      rw [h1, h2, Finset.sum_singleton, Finset.sum_empty]
      simp only [add_zero, Nat.add_sub_cancel]
      ring
    | succ d ih =>
      intro b hb
      have hb' : b = (a + 1 + d) + 1 := by omega
      rw [hb']
      have h1 : Finset.Ioc a (a + 1 + d + 1) = insert (a + 1 + d + 1) (Finset.Ioc a (a + 1 + d)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot1 : a + 1 + d + 1 ∉ Finset.Ioc a (a + 1 + d) := by
        simp only [Finset.mem_Ioc]; omega
      have h2 : Finset.Ioc a (a + 1 + d) = insert (a + 1 + d) (Finset.Ioc a (a + 1 + d - 1)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot2 : a + 1 + d ∉ Finset.Ioc a (a + 1 + d - 1) := by
        simp only [Finset.mem_Ioc]; omega
      rw [h1, Finset.sum_insert hnot1, ih (a + 1 + d) rfl, Nat.add_sub_cancel, h2,
        Finset.sum_insert hnot2]
      ring
  exact hgen (b - (a + 1)) b (by omega)

private lemma inv_mul_log_succ_le_log_log_diff (k : ℕ) (hk : 2 ≤ k) :
    (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hlk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
  have step1 : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
      Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
    have hpos : 0 < ((k + 1 : ℕ) : ℝ) / (k : ℝ) := div_pos hk1_pos hk_pos
    have hlog := Real.one_sub_inv_le_log_of_pos hpos
    rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
    have heq : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ =
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    linarith
  have step2 : 1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) ≤
      Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
    have hpos : 0 < Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ) :=
      div_pos hlk1_pos hlk_pos
    have hlog := Real.one_sub_inv_le_log_of_pos hpos
    rw [Real.log_div hlk1_pos.ne' hlk_pos.ne'] at hlog
    have heq : 1 - (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ))⁻¹ =
        1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
      field_simp
    linarith
  have step3 : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ≤
      1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right step1 hlk1_pos.le
    have hL : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) =
        (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
      field_simp
    have hR : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) =
        1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
      field_simp
    linarith
  exact step3.trans step2

private lemma sum_Ioc_telescope (g : ℕ → ℝ) (a b : ℕ) (hab : a < b) :
    ∑ k ∈ Finset.Ioc a (b - 1), (g (k + 1) - g k) = g b - g (a + 1) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Finset.Ioc_self, Finset.sum_empty, sub_self]
  | succ b hab ih =>
    have hset : Finset.Ioc a b = insert b (Finset.Ioc a (b - 1)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnot : b ∉ Finset.Ioc a (b - 1) := by
      simp only [Finset.mem_Ioc]
      omega
    rw [Nat.add_sub_cancel, hset, Finset.sum_insert hnot, ih]
    ring

private lemma primeRecipSum_le_abel (a b : ℕ) (ha : 2 ≤ a) (hab : a < b) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log 4 * (1 / Real.log ((a + 1 : ℕ) : ℝ) +
        Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))) := by
  let w : ℕ → ℝ := fun k => 1 / ((k : ℝ) * Real.log (k : ℝ))
  have hw_nonneg (k : ℕ) (hk : 2 ≤ k) : 0 ≤ w k := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    dsimp [w]
    positivity
  have hw_anti (k : ℕ) (hk : 2 ≤ k) : w (k + 1) ≤ w k := by
    dsimp [w]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hlk1 : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log hk_pos (by exact_mod_cast (by omega : k ≤ k + 1))
    refine one_div_le_one_div_of_le (mul_pos hk_pos hlk_pos) ?_
    exact mul_le_mul (by exact_mod_cast (by omega : k ≤ k + 1)) hlk1 hlk_pos.le hk1_pos.le
  have hrew :
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        ∑ k ∈ Finset.Ioc a b,
          (Chebyshev.theta (k : ℝ) - Chebyshev.theta ((k - 1 : ℕ) : ℝ)) * w k := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    rw [theta_nat_diff k hk2]
    by_cases hp : k.Prime
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlk_ne : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      simp only [hp, ite_true, w]
      field_simp [hk_pos.ne', hlk_ne]
    · simp [hp]
  rw [hrew, abel_sum_identity (fun k => Chebyshev.theta (k : ℝ)) w a b hab]
  have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hfa : 0 ≤ Chebyshev.theta (a : ℝ) * w (a + 1) :=
    mul_nonneg (Chebyshev.theta_nonneg _) (hw_nonneg (a + 1) (by omega))
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hfb : Chebyshev.theta (b : ℝ) * w b ≤ Real.log 4 * (1 / Real.log (b : ℝ)) := by
    have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg b)
    have hm := mul_le_mul_of_nonneg_right hth (hw_nonneg b (by omega))
    have heq : Real.log 4 * (b : ℝ) * w b = Real.log 4 * (1 / Real.log (b : ℝ)) := by
      dsimp [w]
      field_simp [hb_pos.ne', hlb_pos.ne']
    linarith
  have hsum_bound :
      ∑ k ∈ Finset.Ioc a (b - 1), Chebyshev.theta (k : ℝ) * (w k - w (k + 1)) ≤
        Real.log 4 * (1 / Real.log ((a + 1 : ℕ) : ℝ) - 1 / Real.log (b : ℝ) +
          Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))) := by
    calc
      ∑ k ∈ Finset.Ioc a (b - 1), Chebyshev.theta (k : ℝ) * (w k - w (k + 1))
        ≤ ∑ k ∈ Finset.Ioc a (b - 1), (Real.log 4 * (k : ℝ)) * (w k - w (k + 1)) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
          exact mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg k))
            (sub_nonneg.mpr (hw_anti k hk2))
      _ = Real.log 4 * ∑ k ∈ Finset.Ioc a (b - 1),
            ((1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) +
              (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
          have hlk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
          dsimp [w]
          field_simp [hk_pos.ne', hk1_pos.ne', hlk_pos.ne', hlk1_pos.ne']
          push_cast
          ring
      _ ≤ Real.log 4 * (1 / Real.log ((a + 1 : ℕ) : ℝ) - 1 / Real.log (b : ℝ) +
            Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hlog4_pos
          rw [Finset.sum_add_distrib]
          have htel1 : ∑ k ∈ Finset.Ioc a (b - 1),
              (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
              1 / Real.log ((a + 1 : ℕ) : ℝ) - 1 / Real.log (b : ℝ) := by
            have he := sum_Ioc_telescope (fun k => -(1 / Real.log (k : ℝ))) a b hab
            simp only [neg_sub_neg] at he
            exact he
          have htel2 : ∑ k ∈ Finset.Ioc a (b - 1),
              (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ≤
              Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) := by
            calc
              _ ≤ ∑ k ∈ Finset.Ioc a (b - 1),
                    (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) := by
                  apply Finset.sum_le_sum
                  intro k hk
                  have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
                  exact inv_mul_log_succ_le_log_log_diff k hk2
              _ = Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ)) :=
                  sum_Ioc_telescope (fun k => Real.log (Real.log (k : ℝ))) a b hab
              _ ≤ Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) := by
                  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
                  have hla_pos : 0 < Real.log (a : ℝ) :=
                    Real.log_pos (by exact_mod_cast (by omega : 1 < a))
                  have hla1 : Real.log (a : ℝ) ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
                    Real.log_le_log ha_pos (by exact_mod_cast (by omega : a ≤ a + 1))
                  linarith [Real.log_le_log hla_pos hla1]
              _ = Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) := by
                  have hla_ne : Real.log (a : ℝ) ≠ 0 :=
                    (Real.log_pos (by exact_mod_cast (by omega : 1 < a))).ne'
                  rw [Real.log_div hlb_pos.ne' hla_ne]
          linarith
  linarith

private lemma log_four_lt : Real.log 4 < 1.3863 := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, Real.log_pow]
  norm_num
  linarith [Real.log_two_lt_d9]

private lemma log_ten_gt : (2.287 : ℝ) < Real.log 10 := by
  have hpow : (2 : ℝ) ^ 33 < (10 : ℝ) ^ 10 := by norm_num
  have hlog : Real.log ((2 : ℝ) ^ 33) < Real.log ((10 : ℝ) ^ 10) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  nlinarith [Real.log_two_gt_d9]

private lemma block_weight_sum_le (s : Finset ℕ) (y : ℝ)
    (hs : ∀ p ∈ s, p.Prime ∧ 11 ≤ p ∧ (p : ℝ) ≤ y ∧ Real.sqrt y < (p : ℝ)) :
    ∑ p ∈ s, (4 : ℝ) / (p : ℝ) ≤ 65 / 10 := by
  by_cases hne : s.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    norm_num
  obtain ⟨p₀, hp₀⟩ := hne
  have hy : (11 : ℝ) ≤ y :=
    (by exact_mod_cast (hs p₀ hp₀).2.1 : (11 : ℝ) ≤ (p₀ : ℝ)).trans (hs p₀ hp₀).2.2.1
  have hfour (u : Finset ℕ) : ∑ p ∈ u, (4 : ℝ) / (p : ℝ) = 4 * ∑ p ∈ u, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hfour]
  by_cases hy1000 : y ≤ 1000
  · have hsub : s ⊆ (Finset.Icc 11 100).filter Nat.Prime ∪ (Finset.Ioc 100 1000).filter Nat.Prime := by
      intro p hp
      obtain ⟨hprime, hp11, hpy, _⟩ := hs p hp
      have hp1000 : p ≤ 1000 := Nat.cast_le.mp (hpy.trans hy1000)
      by_cases hp100 : p ≤ 100
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp11, hp100⟩, hprime⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hp1000⟩, hprime⟩)
    have hsum_le : ∑ p ∈ s, (1 : ℝ) / (p : ℝ) ≤
        (∑ p ∈ (Finset.Icc 11 100).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ (Finset.Ioc 100 1000).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      let A1 := (Finset.Icc 11 100).filter Nat.Prime
      let A2 := (Finset.Ioc 100 1000).filter Nat.Prime
      have hdisj : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have hle : p ≤ 100 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
        have hgt : 100 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
        omega
      calc
        ∑ p ∈ s, (1 : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ A1 ∪ A2, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (∑ p ∈ A1, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ A2, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_union hdisj
    have h2 := primeRecipSum_le_abel 100 1000 (by norm_num) (by norm_num)
    have hlog100 : (4.574 : ℝ) < Real.log ((100 + 1 : ℕ) : ℝ) := by
      have h1 : (10 : ℝ) ^ 2 < ((100 + 1 : ℕ) : ℝ) := by norm_num
      have hl : Real.log ((10 : ℝ) ^ 2) < Real.log ((100 + 1 : ℕ) : ℝ) :=
        Real.log_lt_log (by positivity) h1
      rw [Real.log_pow] at hl
      norm_num at hl
      linarith [log_ten_gt]
    have hdiv1 : 1 / Real.log ((100 + 1 : ℕ) : ℝ) < 0.219 := by
      have hpos : 0 < Real.log ((100 + 1 : ℕ) : ℝ) := lt_trans (by norm_num) hlog100
      rw [div_lt_iff₀ hpos]
      nlinarith [hlog100]
    have hratio : Real.log ((1000 : ℕ) : ℝ) / Real.log ((100 : ℕ) : ℝ) = (3 : ℝ) / 2 := by
      have h1000 : ((1000 : ℕ) : ℝ) = (10 : ℝ) ^ 3 := by norm_num
      have h100 : ((100 : ℕ) : ℝ) = (10 : ℝ) ^ 2 := by norm_num
      rw [h1000, h100, Real.log_pow, Real.log_pow]
      have hne : Real.log 10 ≠ 0 := (by linarith [log_ten_gt] : 0 < Real.log 10).ne'
      field_simp [hne]
      norm_num
    have hlog32 : Real.log (3 / 2 : ℝ) ≤ 0.41 := by
      have hsq : Real.log ((3 / 2 : ℝ) ^ 2) = 2 * Real.log (3 / 2 : ℝ) := Real.log_pow (3 / 2 : ℝ) 2
      have hmul : Real.log ((3 / 2 : ℝ) ^ 2) = Real.log 2 + Real.log (9 / 8 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have h98 : Real.log (9 / 8 : ℝ) ≤ 1 / 8 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
        linarith
      norm_num at hsq
      linarith [Real.log_two_lt_d9]
    have hlog4 := log_four_lt
    have h2_num : ∑ p ∈ (Finset.Ioc 100 1000).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 0.875 := by
      rw [hratio] at h2
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    linarith [small_prime_recip_sum_11_100]
  · push Not at hy1000
    let a : ℕ := ⌊Real.sqrt y⌋₊
    let b : ℕ := ⌊y⌋₊
    have ha31 : 31 ≤ a := by
      apply Nat.le_floor
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      norm_num
      linarith
    have hb1000 : 1000 ≤ b := by
      apply Nat.le_floor
      norm_num
      linarith
    have hab : a < b := by
      have hsq31 : (31 : ℝ) < Real.sqrt y := by
        rw [Real.lt_sqrt (by norm_num)]
        linarith
      have hsq_sq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (by linarith)
      have h1 : (a : ℝ) ≤ Real.sqrt y := Nat.floor_le (Real.sqrt_nonneg y)
      have h2 : y - 1 < (b : ℝ) := by
        have := Nat.lt_floor_add_one y
        linarith
      have : (a : ℝ) < (b : ℝ) := by nlinarith
      exact_mod_cast this
    have hsub : s ⊆ (Finset.Ioc a b).filter Nat.Prime := by
      intro p hp
      obtain ⟨hprime, _, hpy, hpsqrt⟩ := hs p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor hpy⟩, hprime⟩
      have hpa : (a : ℝ) < (p : ℝ) := (Nat.floor_le (Real.sqrt_nonneg y)).trans_lt hpsqrt
      exact_mod_cast hpa
    have hsum_le : ∑ p ∈ s, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have habel := primeRecipSum_le_abel a b (by omega) hab
    have h32_pos : 0 < Real.log ((32 : ℕ) : ℝ) := Real.log_pos (by norm_num)
    have h32_gt : (3.465 : ℝ) < Real.log ((32 : ℕ) : ℝ) := by
      have h32 : ((32 : ℕ) : ℝ) = (2 : ℝ) ^ 5 := by norm_num
      rw [h32, Real.log_pow]
      norm_num
      nlinarith [Real.log_two_gt_d9]
    have ha1_gt : Real.log ((32 : ℕ) : ℝ) ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 32 ≤ a + 1))
    have hdiv1 : 1 / Real.log ((a + 1 : ℕ) : ℝ) < 0.289 := by
      have hla1_gt : (3.465 : ℝ) < Real.log ((a + 1 : ℕ) : ℝ) := h32_gt.trans_le ha1_gt
      have hpos : 0 < Real.log ((a + 1 : ℕ) : ℝ) := lt_trans (by norm_num) hla1_gt
      rw [div_lt_iff₀ hpos]
      nlinarith [hla1_gt]
    have hb_lt : (b : ℝ) < ((a + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (b : ℝ) ≤ y := Nat.floor_le (by linarith)
      have h2 : Real.sqrt y < ((a + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_floor_add_one (Real.sqrt y)
      have h3 : y = (Real.sqrt y) ^ 2 := (Real.sq_sqrt (by linarith)).symm
      nlinarith [Real.sqrt_nonneg y]
    have hlogb_lt : Real.log (b : ℝ) < 2 * Real.log ((a + 1 : ℕ) : ℝ) := by
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hl := Real.log_lt_log hb_pos hb_lt
      rwa [Real.log_pow, Nat.cast_ofNat] at hl
    have hla_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
    have ha_ge : (3.11 : ℝ) < Real.log (a : ℝ) := by
      have h31 : (31 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha31
      have h961 : (2 : ℝ) ^ 9 < (a : ℝ) ^ 2 := by
        have : (31 : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h31 2
        nlinarith
      have hl2 : Real.log ((2 : ℝ) ^ 9) < Real.log ((a : ℝ) ^ 2) :=
        Real.log_lt_log (by positivity) h961
      rw [Real.log_pow, Real.log_pow] at hl2
      norm_num at hl2
      nlinarith [Real.log_two_gt_d9]
    have ha1_sub : Real.log ((a + 1 : ℕ) : ℝ) ≤ Real.log (a : ℝ) + 1 / 31 := by
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
      have hdiv : ((a + 1 : ℕ) : ℝ) / (a : ℝ) ≤ 1 + 1 / 31 := by
        have h31 : (31 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha31
        rw [div_le_iff₀ ha_pos]
        push_cast
        nlinarith
      have hl := Real.log_le_log (div_pos ha1_pos ha_pos) hdiv
      rw [Real.log_div ha1_pos.ne' ha_pos.ne'] at hl
      have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 31)
      linarith
    have hratio : Real.log (b : ℝ) / Real.log (a : ℝ) ≤ 203 / 100 := by
      rw [div_le_iff₀ hla_pos]
      nlinarith
    have hlog_ratio : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) ≤ 709 / 1000 := by
      have hr_pos : 0 < Real.log (b : ℝ) / Real.log (a : ℝ) := by
        have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
        exact div_pos (Real.log_pos hb1) hla_pos
      have hle : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) ≤ Real.log (203 / 100 : ℝ) :=
        Real.log_le_log hr_pos hratio
      have h203 : Real.log (203 / 100 : ℝ) = Real.log 2 + Real.log (203 / 200 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have h203' : Real.log (203 / 200 : ℝ) ≤ 3 / 200 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 203 / 200)
        linarith
      linarith [Real.log_two_lt_d9]
    have hlog4 := log_four_lt
    have hsum_num : ∑ p ∈ s, (1 : ℝ) / (p : ℝ) ≤ 14 / 10 := by
      have hh := hsum_le.trans habel
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    linarith

private lemma one_sub_ge_exp_neg_thirteen_tenths {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 4 / 11) :
    Real.exp (-(13 / 10 : ℝ) * t) ≤ 1 - t := by
  let u : ℝ := (13 / 10 : ℝ) * t
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hsum : ∑ i ∈ Finset.range 3, u ^ i / (i.factorial : ℝ) ≤ Real.exp u :=
    Real.sum_le_exp_of_nonneg hu0 3
  have hpoly : ∑ i ∈ Finset.range 3, u ^ i / (i.factorial : ℝ) =
      1 + u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hpoly] at hsum
  have h1t : 0 < 1 - t := by linarith
  have hsq : t ^ 2 ≤ (4 / 11 : ℝ) ^ 2 := by nlinarith
  have hmul : 1 ≤ (1 - t) * (1 + u + u ^ 2 / 2) := by
    have hpoly2 : (1 - t) * (1 + u + u ^ 2 / 2) - 1 =
        t * ((3 / 10 : ℝ) - (91 / 200 : ℝ) * t - (169 / 200 : ℝ) * t ^ 2) := by
      dsimp [u]
      ring
    have hquad : 0 ≤ (3 / 10 : ℝ) - (91 / 200 : ℝ) * t - (169 / 200 : ℝ) * t ^ 2 := by
      nlinarith
    nlinarith
  have hexp : 1 ≤ (1 - t) * Real.exp u := hmul.trans (mul_le_mul_of_nonneg_left hsum h1t.le)
  rw [show -(13 / 10 : ℝ) * t = -u by ring, Real.exp_neg, inv_eq_one_div,
    div_le_iff₀ (Real.exp_pos u)]
  linarith

private lemma euler_prod_block_lower (s : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p ∧ w p ≤ 4 / 11) (hsum : ∑ p ∈ s, w p ≤ 65 / 10) :
    Real.exp (-(17 / 2 : ℝ)) ≤ ∏ p ∈ s, (1 - w p) := by
  have hpoint : ∀ p ∈ s, Real.exp (-(13 / 10 : ℝ) * w p) ≤ 1 - w p :=
    fun p hp => one_sub_ge_exp_neg_thirteen_tenths (hw p hp).1 (hw p hp).2
  calc
    Real.exp (-(17 / 2 : ℝ)) ≤ Real.exp (∑ p ∈ s, -(13 / 10 : ℝ) * w p) := by
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      linarith
    _ = ∏ p ∈ s, Real.exp (-(13 / 10 : ℝ) * w p) := Real.exp_sum _ _
    _ ≤ ∏ p ∈ s, (1 - w p) :=
      fareyProdLe (fun p _ => (Real.exp_pos _).le) hpoint

private lemma harmonic_sum_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot]
    have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hl := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
      rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hl
      have heq : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

private lemma euler_prod_full_lower (z : ℕ) (hz : 11 ≤ z) (good : Finset ℕ) (w : ℕ → ℝ)
    (hgood : ∀ p ∈ good, 11 ≤ p ∧ p ≤ z)
    (hw : ∀ p ∈ good, 0 ≤ w p ∧ w p ≤ 4 / (p : ℝ)) :
    Real.exp (-6) * (z : ℝ) ^ (-6 : ℝ) ≤ ∏ p ∈ good, (1 - w p) := by
  have hsub : good ⊆ Finset.Icc 1 z := fun p hp =>
    Finset.mem_Icc.mpr ⟨by have := (hgood p hp).1; omega, (hgood p hp).2⟩
  have hsum_w : ∑ p ∈ good, w p ≤ 4 * (1 + Real.log (z : ℝ)) := by
    calc
      ∑ p ∈ good, w p ≤ ∑ p ∈ good, (4 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum (fun p hp => (hw p hp).2)
      _ ≤ ∑ p ∈ Finset.Icc 1 z, (4 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 4 * ∑ p ∈ Finset.Icc 1 z, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ 4 * (1 + Real.log (z : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log z (by omega)) (by norm_num)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hpoint : ∀ p ∈ good, Real.exp (-(13 / 10 : ℝ) * w p) ≤ 1 - w p := by
    intro p hp
    have hp11 : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hgood p hp).1
    have h4p : (4 : ℝ) / (p : ℝ) ≤ 4 / 11 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp11
    exact one_sub_ge_exp_neg_thirteen_tenths (hw p hp).1 ((hw p hp).2.trans h4p)
  have hrpow : Real.exp (-6) * (z : ℝ) ^ (-6 : ℝ) ≤
      Real.exp (-(13 / 10 : ℝ) * (4 * (1 + Real.log (z : ℝ)))) := by
    rw [Real.rpow_def_of_pos hz_pos, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlogz : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z))
    linarith
  calc
    Real.exp (-6) * (z : ℝ) ^ (-6 : ℝ)
      ≤ Real.exp (-(13 / 10 : ℝ) * (4 * (1 + Real.log (z : ℝ)))) := hrpow
    _ ≤ Real.exp (∑ p ∈ good, -(13 / 10 : ℝ) * w p) := by
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      linarith
    _ = ∏ p ∈ good, Real.exp (-(13 / 10 : ℝ) * w p) := Real.exp_sum _ _
    _ ≤ ∏ p ∈ good, (1 - w p) :=
      fareyProdLe (fun p _ => (Real.exp_pos _).le) hpoint

end AbelAndEuler

section CRTAndCounting

open Finset
open scoped Classical

private lemma int_dvd_of_modEq {p a b : ℕ} (hab : Nat.ModEq p a b) :
    (p : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hz : (a : ZMod p) = (b : ZMod p) := (ZMod.natCast_eq_natCast_iff a b p).mpr hab
  rw [hz, sub_self]

private lemma crt_avoid_mod_210 (n : ℕ) (hn : Even n) (h k : ℤ)
    (hh : Even h) (hk : Even k) (h3 : (3 : ℤ) ∣ h) (k3 : (3 : ℤ) ∣ k) :
    ∃ r₀ : ℕ, r₀ < 210 ∧ ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ),
      ¬ ((p : ℤ) ∣ (r₀ : ℤ)) ∧
      ¬ ((p : ℤ) ∣ (r₀ : ℤ) + h) ∧
      ¬ ((p : ℤ) ∣ (n : ℤ) - (r₀ : ℤ)) ∧
      ¬ ((p : ℤ) ∣ (n : ℤ) - (r₀ : ℤ) + k) := by
  let r2 : ℕ := 1
  let r3 : ℕ := if (3 : ℤ) ∣ (n : ℤ) - 1 then 2 else 1
  let S5 : Finset (ZMod 5) :=
    {0, ((-h : ℤ) : ZMod 5), ((n : ℤ) : ZMod 5), ((n : ℤ) + k : ZMod 5)}
  have hS5 : S5.card < (Finset.univ : Finset (ZMod 5)).card := by
    have h1 : S5.card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      simp
    have h2 : (Finset.univ : Finset (ZMod 5)).card = 5 := by simp
    omega
  have hne5 : (Finset.univ \ S5).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (ZMod 5)) ⊆ S5 := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨x5, hx5⟩ := hne5
  let r5 : ℕ := x5.val
  let S7 : Finset (ZMod 7) :=
    {0, ((-h : ℤ) : ZMod 7), ((n : ℤ) : ZMod 7), ((n : ℤ) + k : ZMod 7)}
  have hS7 : S7.card < (Finset.univ : Finset (ZMod 7)).card := by
    have h1 : S7.card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      simp
    have h2 : (Finset.univ : Finset (ZMod 7)).card = 7 := by simp
    omega
  have hne7 : (Finset.univ \ S7).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (ZMod 7)) ⊆ S7 := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨x7, hx7⟩ := hne7
  let r7 : ℕ := x7.val
  let c23 := Nat.chineseRemainder (by decide : Nat.Coprime 2 3) r2 r3
  let c57 := Nat.chineseRemainder (by decide : Nat.Coprime 5 7) r5 r7
  let c210 := Nat.chineseRemainder (by decide : Nat.Coprime 6 35) c23.1 c57.1
  let r₀ : ℕ := c210.1
  have hr₀_lt : r₀ < 210 :=
    Nat.chineseRemainder_lt_mul (by decide : Nat.Coprime 6 35) c23.1 c57.1 (by norm_num) (by norm_num)
  have hm2 : Nat.ModEq 2 r₀ r2 := (c210.2.1.of_dvd (by norm_num : 2 ∣ 6)).trans c23.2.1
  have hm3 : Nat.ModEq 3 r₀ r3 := (c210.2.1.of_dvd (by norm_num : 3 ∣ 6)).trans c23.2.2
  have hm5 : Nat.ModEq 5 r₀ r5 := (c210.2.2.of_dvd (by norm_num : 5 ∣ 35)).trans c57.2.1
  have hm7 : Nat.ModEq 7 r₀ r7 := (c210.2.2.of_dvd (by norm_num : 7 ∣ 35)).trans c57.2.2
  refine ⟨r₀, hr₀_lt, fun p hp => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · obtain ⟨hn', rfl⟩ := even_iff_two_dvd.mp hn
    obtain ⟨hh', hheq⟩ := even_iff_two_dvd.mp hh
    obtain ⟨hk', hkeq⟩ := even_iff_two_dvd.mp hk
    have hd := int_dvd_of_modEq hm2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hdiv
    · have : (2 : ℤ) ∣ (r2 : ℤ) := (dvd_sub_right hdiv).mp hd |> fun t => by omega
      omega
    · have h2r : (2 : ℤ) ∣ (r2 : ℤ) := by
        obtain ⟨q1, hq1⟩ := hd
        obtain ⟨q2, hq2⟩ := hdiv
        dsimp [r2] at *; omega
      dsimp [r2] at h2r; omega
    · obtain ⟨q1, hq1⟩ := hd
      obtain ⟨q2, hq2⟩ := hdiv
      dsimp [r2] at *; omega
    · obtain ⟨q1, hq1⟩ := hd
      obtain ⟨q2, hq2⟩ := hdiv
      dsimp [r2] at *; omega
  · have hd := int_dvd_of_modEq hm3
    obtain ⟨q3h, hhq⟩ := h3
    obtain ⟨q3k, hkq⟩ := k3
    have hnot : ¬ (3 : ℤ) ∣ (r3 : ℤ) ∧ ¬ (3 : ℤ) ∣ (n : ℤ) - (r3 : ℤ) := by
      dsimp [r3]
      split_ifs with hcond <;> constructor <;> intro hbad
      · omega
      · obtain ⟨q1, hq1⟩ := hcond
        obtain ⟨q2, hq2⟩ := hbad
        omega
      · omega
      · exact hcond hbad
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hdiv
    · exact hnot.1 (by obtain ⟨q1, hq1⟩ := hd; obtain ⟨q2, hq2⟩ := hdiv; refine ⟨q2 - q1, by norm_num at hq1 hq2; linarith⟩)
    · exact hnot.1 (by obtain ⟨q1, hq1⟩ := hd; obtain ⟨q2, hq2⟩ := hdiv; refine ⟨q2 - q1 - q3h, by norm_num at hq1 hq2; linarith⟩)
    · exact hnot.2 (by obtain ⟨q1, hq1⟩ := hd; obtain ⟨q2, hq2⟩ := hdiv; refine ⟨q2 + q1, by norm_num at hq1 hq2; linarith⟩)
    · exact hnot.2 (by obtain ⟨q1, hq1⟩ := hd; obtain ⟨q2, hq2⟩ := hdiv; refine ⟨q2 + q1 - q3k, by norm_num at hq1 hq2; linarith⟩)
  · have hnot5 : x5 ∉ S5 := (Finset.mem_sdiff.mp hx5).2
    have hcast : (r₀ : ZMod 5) = x5 := by
      have hz : ((r₀ : ℕ) : ZMod 5) = ((r5 : ℕ) : ZMod 5) :=
        (ZMod.natCast_eq_natCast_iff r₀ r5 5).mpr hm5
      simpa [r5, ZMod.natCast_zmod_val] using hz
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hdiv <;>
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiv <;>
      push_cast at hdiv <;>
      rw [hcast] at hdiv
    · exact hnot5 (by simp [S5, hdiv])
    · exact hnot5 (by
        have heq : x5 = ((-h : ℤ) : ZMod 5) := by
          have : x5 + (h : ZMod 5) = 0 := hdiv
          push_cast; linear_combination this
        simp [S5, heq])
    · exact hnot5 (by
        have heq : x5 = ((n : ℤ) : ZMod 5) := by
          have : (n : ZMod 5) - x5 = 0 := hdiv
          push_cast; linear_combination -this
        simp [S5, heq])
    · exact hnot5 (by
        have heq : x5 = ((n : ℤ) + k : ZMod 5) := by
          have : (n : ZMod 5) - x5 + (k : ZMod 5) = 0 := hdiv
          push_cast; linear_combination -this
        simp [S5, heq])
  · have hnot7 : x7 ∉ S7 := (Finset.mem_sdiff.mp hx7).2
    have hcast : (r₀ : ZMod 7) = x7 := by
      have hz : ((r₀ : ℕ) : ZMod 7) = ((r7 : ℕ) : ZMod 7) :=
        (ZMod.natCast_eq_natCast_iff r₀ r7 7).mpr hm7
      simpa [r7, ZMod.natCast_zmod_val] using hz
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hdiv <;>
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiv <;>
      push_cast at hdiv <;>
      rw [hcast] at hdiv
    · exact hnot7 (by simp [S7, hdiv])
    · exact hnot7 (by
        have heq : x7 = ((-h : ℤ) : ZMod 7) := by
          have : x7 + (h : ZMod 7) = 0 := hdiv
          push_cast; linear_combination this
        simp [S7, heq])
    · exact hnot7 (by
        have heq : x7 = ((n : ℤ) : ZMod 7) := by
          have : (n : ZMod 7) - x7 = 0 := hdiv
          push_cast; linear_combination -this
        simp [S7, heq])
    · exact hnot7 (by
        have heq : x7 = ((n : ℤ) + k : ZMod 7) := by
          have : (n : ZMod 7) - x7 + (k : ZMod 7) = 0 := hdiv
          push_cast; linear_combination -this
        simp [S7, heq])

private def hitCond (n : ℕ) (h k : ℤ) (r₀ p t : ℕ) : Prop :=
  (p : ℤ) ∣ ((r₀ + 210 * t : ℕ) : ℤ) ∨
  (p : ℤ) ∣ ((r₀ + 210 * t : ℕ) : ℤ) + h ∨
  (p : ℤ) ∣ ((n : ℤ) - ((r₀ + 210 * t : ℕ) : ℤ)) ∨
  (p : ℤ) ∣ ((n : ℤ) - ((r₀ + 210 * t : ℕ) : ℤ)) + k

private lemma hitCond_of_modEq (n : ℕ) (h k : ℤ) (r₀ p t₁ t₂ : ℕ)
    (hm : Nat.ModEq p t₁ t₂) :
    hitCond n h k r₀ p t₁ ↔ hitCond n h k r₀ p t₂ := by
  have hd : (p : ℤ) ∣ (210 : ℤ) * ((t₁ : ℤ) - (t₂ : ℤ)) :=
    dvd_mul_of_dvd_right (int_dvd_of_modEq hm) 210
  have hsub : ((r₀ + 210 * t₁ : ℕ) : ℤ) - ((r₀ + 210 * t₂ : ℕ) : ℤ) =
      210 * ((t₁ : ℤ) - (t₂ : ℤ)) := by
    push_cast; ring
  have step (c : ℤ) :
      ((p : ℤ) ∣ ((r₀ + 210 * t₁ : ℕ) : ℤ) + c) ↔
        ((p : ℤ) ∣ ((r₀ + 210 * t₂ : ℕ) : ℤ) + c) := by
    obtain ⟨q, hq⟩ := hd
    constructor <;> rintro ⟨s, hs⟩
    · refine ⟨s - q, ?_⟩
      have hsub2 : ((r₀ + 210 * t₁ : ℕ) : ℤ) + c - (((r₀ + 210 * t₂ : ℕ) : ℤ) + c) =
          210 * ((t₁ : ℤ) - (t₂ : ℤ)) := by push_cast; ring
      linarith
    · refine ⟨s + q, ?_⟩
      have hsub2 : ((r₀ + 210 * t₁ : ℕ) : ℤ) + c - (((r₀ + 210 * t₂ : ℕ) : ℤ) + c) =
          210 * ((t₁ : ℤ) - (t₂ : ℤ)) := by push_cast; ring
      linarith
  have stepN (c : ℤ) :
      ((p : ℤ) ∣ ((n : ℤ) - ((r₀ + 210 * t₁ : ℕ) : ℤ)) + c) ↔
        ((p : ℤ) ∣ ((n : ℤ) - ((r₀ + 210 * t₂ : ℕ) : ℤ)) + c) := by
    obtain ⟨q, hq⟩ := hd
    constructor <;> rintro ⟨s, hs⟩
    · refine ⟨s + q, ?_⟩
      have hsub2 : ((n : ℤ) - ((r₀ + 210 * t₁ : ℕ) : ℤ) + c) -
          ((n : ℤ) - ((r₀ + 210 * t₂ : ℕ) : ℤ) + c) = -(210 * ((t₁ : ℤ) - (t₂ : ℤ))) := by
        push_cast; ring
      linarith
    · refine ⟨s - q, ?_⟩
      have hsub2 : ((n : ℤ) - ((r₀ + 210 * t₁ : ℕ) : ℤ) + c) -
          ((n : ℤ) - ((r₀ + 210 * t₂ : ℕ) : ℤ) + c) = -(210 * ((t₁ : ℤ) - (t₂ : ℤ))) := by
        push_cast; ring
      linarith
  simp only [hitCond]
  have s0 := step 0
  have sh := step h
  have sn := stepN 0
  have sk := stepN k
  simp only [add_zero] at s0 sn
  tauto

private noncomputable def badNatSet (n : ℕ) (h k : ℤ) (r₀ p : ℕ) : Finset ℕ :=
  (Finset.range p).filter (fun c => hitCond n h k r₀ p c)

private lemma prime_ge_11_not_dvd_210 {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) : ¬ p ∣ 210 := by
  intro hd
  have hfact : 210 = 2 * (3 * (5 * 7)) := by norm_num
  rw [hfact] at hd
  rcases hp.dvd_mul.mp hd with h2 | h357
  · exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
  · rcases hp.dvd_mul.mp h357 with h3 | h57
    · exact absurd (Nat.le_of_dvd (by norm_num) h3) (by omega)
    · rcases hp.dvd_mul.mp h57 with h5 | h7
      · exact absurd (Nat.le_of_dvd (by norm_num) h5) (by omega)
      · exact absurd (Nat.le_of_dvd (by norm_num) h7) (by omega)

private lemma card_badNatSet_le_four (n : ℕ) (h k : ℤ) (r₀ p : ℕ)
    (hp : p.Prime) (hp11 : 11 ≤ p) :
    (badNatSet n h k r₀ p).card ≤ 4 := by
  have : Fact p.Prime := ⟨hp⟩
  have h210_ne : ((210 : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact prime_ge_11_not_dvd_210 hp hp11 h0
  let u : ZMod p := (210 : ZMod p)⁻¹
  let badZ : Finset (ZMod p) :=
    ({0, -h, (n : ℤ), (n : ℤ) + k} : Finset ℤ).image
      (fun c => ((c - (r₀ : ℤ) : ℤ) : ZMod p) * u)
  have hcardZ : badZ.card ≤ 4 := by
    refine Finset.card_image_le.trans ?_
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    simp
  have hsub : (badNatSet n h k r₀ p).image (fun c : ℕ => (c : ZMod p)) ⊆ badZ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    have hhit : hitCond n h k r₀ p t := (Finset.mem_filter.mp ht).2
    have hmul : (210 : ZMod p) * u = 1 := mul_inv_cancel₀ h210_ne
    have solve (c : ℤ) (hc : (r₀ : ZMod p) + 210 * (t : ZMod p) = (c : ZMod p)) :
        (t : ZMod p) = ((c - (r₀ : ℤ) : ℤ) : ZMod p) * u := by
      have h1 : 210 * (t : ZMod p) = ((c - (r₀ : ℤ) : ℤ) : ZMod p) := by
        push_cast; linear_combination hc
      calc
        (t : ZMod p) = (210 * u) * (t : ZMod p) := by rw [hmul, one_mul]
        _ = (210 * (t : ZMod p)) * u := by ring
        _ = ((c - (r₀ : ℤ) : ℤ) : ZMod p) * u := by rw [h1]
    simp only [hitCond] at hhit
    rcases hhit with h1 | h2 | h3 | h4
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
      push_cast at h1
      refine Finset.mem_image.mpr ⟨0, by simp, (solve 0 (by simpa using h1)).symm⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
      push_cast at h2
      refine Finset.mem_image.mpr ⟨-h, by simp, (solve (-h) (by push_cast; linear_combination h2)).symm⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
      push_cast at h3
      refine Finset.mem_image.mpr ⟨(n : ℤ), by simp, (solve (n : ℤ) (by push_cast; linear_combination -h3)).symm⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
      push_cast at h4
      refine Finset.mem_image.mpr ⟨(n : ℤ) + k, by simp, (solve ((n : ℤ) + k) (by push_cast; linear_combination -h4)).symm⟩
  have hinj : Set.InjOn (fun c : ℕ => (c : ZMod p)) (badNatSet n h k r₀ p : Set ℕ) := by
    intro a ha b hb hab
    have ha_lt : a < p := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb_lt : b < p := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    exact ((ZMod.natCast_eq_natCast_iff a b p).mp hab).eq_of_lt_of_lt ha_lt hb_lt
  calc
    (badNatSet n h k r₀ p).card
      = ((badNatSet n h k r₀ p).image (fun c : ℕ => (c : ZMod p))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ badZ.card := Finset.card_le_card hsub
    _ ≤ 4 := hcardZ

private noncomputable def badModSet (n : ℕ) (h k : ℤ) (r₀ : ℕ) (u : Finset ℕ) : Finset ℕ :=
  (Finset.range (∏ p ∈ u, p)).filter (fun c => ∀ p ∈ u, hitCond n h k r₀ p c)

private lemma card_badModSet (n : ℕ) (h k : ℤ) (r₀ : ℕ) (u : Finset ℕ)
    (hu : ∀ p ∈ u, p.Prime ∧ 11 ≤ p) :
    (badModSet n h k r₀ u).card = ∏ p ∈ u, (badNatSet n h k r₀ p).card := by
  induction u using Finset.induction_on with
  | empty =>
    simp [badModSet]
  | insert p u hpu ih =>
    have hp : p.Prime ∧ 11 ≤ p := hu p (Finset.mem_insert_self p u)
    have hu' : ∀ q ∈ u, q.Prime ∧ 11 ≤ q := fun q hq => hu q (Finset.mem_insert_of_mem hq)
    let d : ℕ := ∏ q ∈ u, q
    have hd_pos : 0 < d := Finset.prod_pos (fun q hq => (hu' q hq).1.pos)
    have hcop : Nat.Coprime p d := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      have hne : p ≠ q := fun heq => hpu (heq ▸ hq)
      exact (Nat.coprime_primes hp.1 (hu' q hq).1).mpr hne
    have hprod : ∏ q ∈ insert p u, q = p * d := Finset.prod_insert hpu
    have hcard_prod : ∏ q ∈ insert p u, (badNatSet n h k r₀ q).card =
        (badNatSet n h k r₀ p).card * ∏ q ∈ u, (badNatSet n h k r₀ q).card :=
      Finset.prod_insert hpu
    rw [hcard_prod, ← ih hu']
    have hbij : (badModSet n h k r₀ (insert p u)).card =
        ((badNatSet n h k r₀ p) ×ˢ (badModSet n h k r₀ u)).card := by
      refine Finset.card_bij'
        (fun c _ => (Nat.mod c p, Nat.mod c d))
        (fun ab _ => (Nat.chineseRemainder hcop ab.1 ab.2).1)
        ?_ ?_ ?_ ?_
      · intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcR, hcHit⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_range.mpr (Nat.mod_lt c hp.1.pos)
        · exact (hitCond_of_modEq n h k r₀ p c (Nat.mod c p)
            (Nat.mod_modEq c p).symm).mp (hcHit p (Finset.mem_insert_self p u))
        · exact Finset.mem_range.mpr (Nat.mod_lt c hd_pos)
        · intro q hq
          have hqm : Nat.ModEq q c (Nat.mod c d) :=
            ((Nat.mod_modEq c d).symm).of_dvd (Finset.dvd_prod_of_mem _ hq)
          exact (hitCond_of_modEq n h k r₀ q c (Nat.mod c d) hqm).mp
            (hcHit q (Finset.mem_insert_of_mem hq))
      · intro ab hab
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        rcases Finset.mem_filter.mp ha with ⟨haR, haHit⟩
        rcases Finset.mem_filter.mp hb with ⟨hbR, hbHit⟩
        let c := Nat.chineseRemainder hcop ab.1 ab.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, fun q hq => ?_⟩
        · rw [hprod]
          exact Nat.chineseRemainder_lt_mul hcop ab.1 ab.2 hp.1.ne_zero hd_pos.ne'
        · rcases Finset.mem_insert.mp hq with rfl | hqu
          · exact (hitCond_of_modEq n h k r₀ q c.1 ab.1 c.2.1).mpr haHit
          · have hqm : Nat.ModEq q c.1 ab.2 :=
              c.2.2.of_dvd (Finset.dvd_prod_of_mem _ hqu)
            exact (hitCond_of_modEq n h k r₀ q c.1 ab.2 hqm).mpr (hbHit q hqu)
      · intro c hc
        have hc_lt : c < p * d := hprod ▸ Finset.mem_range.mp (Finset.mem_filter.mp hc).1
        have huniq := Nat.chineseRemainder_modEq_unique hcop
          (Nat.mod_modEq c p).symm (Nat.mod_modEq c d).symm
        exact huniq.symm.eq_of_lt_of_lt
          (Nat.chineseRemainder_lt_mul hcop _ _ hp.1.ne_zero hd_pos.ne') hc_lt
      · intro ab hab
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        have ha_lt : ab.1 < p := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb_lt : ab.2 < d := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        let c := Nat.chineseRemainder hcop ab.1 ab.2
        ext1
        · exact ((Nat.mod_modEq c.1 p).trans c.2.1).eq_of_lt_of_lt (Nat.mod_lt c.1 hp.1.pos) ha_lt
        · exact ((Nat.mod_modEq c.1 d).trans c.2.2).eq_of_lt_of_lt (Nat.mod_lt c.1 hd_pos) hb_lt
    rw [hbij, Finset.card_product]

private lemma card_Ico_mod_eq_one (m d c : ℕ) (hd : 0 < d) (hc : c < d) :
    ((Finset.Ico m (m + d)).filter (fun t => Nat.mod t d = c)).card = 1 := by
  let r : ℕ := Nat.mod (c + d - Nat.mod m d) d
  have hmlt : Nat.mod m d < d := Nat.mod_lt m hd
  have hrlt : r < d := Nat.mod_lt _ hd
  let t0 : ℕ := m + r
  have ht0_mem : t0 ∈ Finset.Ico m (m + d) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have ht0_mod : Nat.mod t0 d = c := by
    have hdm : m = d * (m / d) + Nat.mod m d := (Nat.div_add_mod m d).symm
    have h1 : t0 = d * (m / d) + (Nat.mod m d + r) := by dsimp [t0]; omega
    have hmod_add : Nat.ModEq d (Nat.mod m d + r) (Nat.mod m d + (c + d - Nat.mod m d)) :=
      Nat.ModEq.add_left (Nat.mod m d) (Nat.mod_modEq (c + d - Nat.mod m d) d)
    have h2 : Nat.mod m d + (c + d - Nat.mod m d) = c + d := by omega
    rw [h2] at hmod_add
    have hmod_c : Nat.ModEq d (c + d) c := by
      rw [Nat.modEq_iff_dvd]
      exact ⟨-1, by push_cast; ring⟩
    have hmod_t0 : Nat.ModEq d t0 (Nat.mod m d + r) := by
      rw [Nat.modEq_iff_dvd, h1]
      exact ⟨-((m / d : ℕ) : ℤ), by push_cast; ring⟩
    have hfin : Nat.ModEq d t0 c := (hmod_t0.trans hmod_add).trans hmod_c
    change Nat.mod t0 d = Nat.mod c d at hfin
    have hc_eq : Nat.mod c d = c := Nat.mod_eq_of_lt hc
    rw [hc_eq] at hfin
    exact hfin
  have hset : (Finset.Ico m (m + d)).filter (fun t => Nat.mod t d = c) = {t0} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨htm, htd⟩, htc⟩
      have hmeq : Nat.ModEq d t t0 := htc.trans ht0_mod.symm
      have hdvd : d ∣ (if t ≤ t0 then t0 - t else t - t0) := by
        by_cases hle : t ≤ t0
        · simp only [hle, ite_true]
          exact (Nat.modEq_iff_dvd' hle).mp hmeq
        · simp only [hle, ite_false]
          exact (Nat.modEq_iff_dvd' (by omega)).mp hmeq.symm
      have hsmall : (if t ≤ t0 then t0 - t else t - t0) < d := by
        rcases Finset.mem_Ico.mp ht0_mem with ⟨ht0m, ht0d⟩
        split_ifs <;> omega
      have hzero : (if t ≤ t0 then t0 - t else t - t0) = 0 := by
        by_contra hnz
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hdvd
        omega
      split_ifs at hzero <;> omega
    · rintro rfl
      exact ⟨Finset.mem_Ico.mp ht0_mem, ht0_mod⟩
  rw [hset, Finset.card_singleton]

private lemma card_Ico_mod_blocks (t₀ d c q : ℕ) (hd : 0 < d) (hc : c < d) :
    ((Finset.Ico t₀ (t₀ + d * q)).filter (fun t => Nat.mod t d = c)).card = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Ico t₀ (t₀ + d * (q + 1)) =
        Finset.Ico t₀ (t₀ + d * q) ∪ Finset.Ico (t₀ + d * q) (t₀ + d * q + d) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_union]
      rw [Nat.mul_succ]
      omega
    have hdisj : Disjoint (Finset.Ico t₀ (t₀ + d * q))
        (Finset.Ico (t₀ + d * q) (t₀ + d * q + d)) := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      simp only [Finset.mem_Ico] at h1 h2
      omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, card_Ico_mod_eq_one (t₀ + d * q) d c hd hc]

private lemma card_Ico_mod_approx (t₀ L d c : ℕ) (hd : 0 < d) (hc : c < d) :
    |(((Finset.Ico t₀ (t₀ + L)).filter (fun t => Nat.mod t d = c)).card : ℝ) -
      (L : ℝ) / (d : ℝ)| ≤ 1 := by
  let q := L / d
  let r := Nat.mod L d
  have hL : L = d * q + r := (Nat.div_add_mod L d).symm
  have hr : r < d := Nat.mod_lt L hd
  have hsplit : Finset.Ico t₀ (t₀ + L) =
      Finset.Ico t₀ (t₀ + d * q) ∪ Finset.Ico (t₀ + d * q) (t₀ + L) := by
    ext t
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ico t₀ (t₀ + d * q)) (Finset.Ico (t₀ + d * q) (t₀ + L)) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_Ico] at h1 h2
    omega
  have htail_sub : (Finset.Ico (t₀ + d * q) (t₀ + L)).filter (fun t => Nat.mod t d = c) ⊆
      (Finset.Ico (t₀ + d * q) (t₀ + d * q + d)).filter (fun t => Nat.mod t d = c) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htI, htc⟩
    rcases Finset.mem_Ico.mp htI with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, by omega⟩, htc⟩
  have htail_le : ((Finset.Ico (t₀ + d * q) (t₀ + L)).filter (fun t => Nat.mod t d = c)).card ≤ 1 :=
    (Finset.card_le_card htail_sub).trans (card_Ico_mod_eq_one (t₀ + d * q) d c hd hc).le
  have hcard_eq : ((Finset.Ico t₀ (t₀ + L)).filter (fun t => Nat.mod t d = c)).card =
      q + ((Finset.Ico (t₀ + d * q) (t₀ + L)).filter (fun t => Nat.mod t d = c)).card := by
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      card_Ico_mod_blocks t₀ d c q hd hc]
  have hlo : (q : ℝ) ≤ ((Finset.Ico t₀ (t₀ + L)).filter (fun t => Nat.mod t d = c)).card := by
    exact_mod_cast (by omega : q ≤ ((Finset.Ico t₀ (t₀ + L)).filter (fun t => Nat.mod t d = c)).card)
  have hhi : (((Finset.Ico t₀ (t₀ + L)).filter (fun t => Nat.mod t d = c)).card : ℝ) ≤ (q : ℝ) + 1 := by
    exact_mod_cast (by omega : ((Finset.Ico t₀ (t₀ + L)).filter (fun t => Nat.mod t d = c)).card ≤ q + 1)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdiv_lo : (q : ℝ) ≤ (L : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    have hqd : q * d ≤ L := by dsimp [q] at hL ⊢; linarith
    exact_mod_cast hqd
  have hdiv_hi : (L : ℝ) / (d : ℝ) ≤ (q : ℝ) + 1 := by
    rw [div_le_iff₀ hd_pos]
    have hqd : L ≤ (q + 1) * d := by dsimp [q, r] at hL hr ⊢; linarith
    exact_mod_cast hqd
  rw [abs_le]
  constructor <;> linarith

private lemma intersectionCount_rounding (n : ℕ) (h k : ℤ) (r₀ t₀ L : ℕ)
    (u : Finset ℕ) (hu : ∀ p ∈ u, p.Prime ∧ 11 ≤ p) :
    let A := Finset.Ico t₀ (t₀ + L)
    let w : ℕ → ℝ := fun p => ((badNatSet n h k r₀ p).card : ℝ) / (p : ℝ)
    |ErdosStraus.RoughEstimates.intersectionCount A (hitCond n h k r₀) u -
      (L : ℝ) * ∏ p ∈ u, w p| ≤ (4 : ℝ) ^ u.card := by
  intro A w
  let d : ℕ := ∏ p ∈ u, p
  have hd_pos : 0 < d := Finset.prod_pos (fun p hp => (hu p hp).1.pos)
  let F := A.filter (fun t => ∀ p ∈ u, hitCond n h k r₀ p t)
  have hmaps : Set.MapsTo (fun t => Nat.mod t d) (F : Set ℕ) (badModSet n h k r₀ u : Set ℕ) := by
    intro t ht
    have hhit := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt t hd_pos), fun p hp => ?_⟩
    have hpm : Nat.ModEq p t (Nat.mod t d) :=
      ((Nat.mod_modEq t d).symm).of_dvd (Finset.dvd_prod_of_mem _ hp)
    exact (hitCond_of_modEq n h k r₀ p t (Nat.mod t d) hpm).mp (hhit p hp)
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun t => Nat.mod t d) hmaps
  have hfib_eq (c : ℕ) (hc : c ∈ badModSet n h k r₀ u) :
      (F.filter (fun t => Nat.mod t d = c)).card =
        (A.filter (fun t => Nat.mod t d = c)).card := by
    congr 1
    ext t
    simp only [F, Finset.mem_filter]
    constructor
    · rintro ⟨⟨htA, _⟩, htc⟩
      exact ⟨htA, htc⟩
    · rintro ⟨htA, htc⟩
      refine ⟨⟨htA, fun p hp => ?_⟩, htc⟩
      have hpm : Nat.ModEq p t c :=
        htc ▸ ((Nat.mod_modEq t d).symm).of_dvd (Finset.dvd_prod_of_mem _ hp)
      exact (hitCond_of_modEq n h k r₀ p t c hpm).mpr ((Finset.mem_filter.mp hc).2 p hp)
  have hcount_sum :
      ErdosStraus.RoughEstimates.intersectionCount A (hitCond n h k r₀) u =
        ∑ c ∈ badModSet n h k r₀ u, ((A.filter (fun t => Nat.mod t d = c)).card : ℝ) := by
    unfold ErdosStraus.RoughEstimates.intersectionCount
    change (F.card : ℝ) = _
    rw [hfib]
    push_cast
    apply Finset.sum_congr rfl
    intro c hc
    exact congrArg Nat.cast (hfib_eq c hc)
  have hmain_eq : (L : ℝ) * ∏ p ∈ u, w p =
      ∑ _c ∈ badModSet n h k r₀ u, (L : ℝ) / (d : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, card_badModSet n h k r₀ u hu]
    have hprod_w : ∏ p ∈ u, w p = (∏ p ∈ u, ((badNatSet n h k r₀ p).card : ℝ)) / (d : ℝ) := by
      simp only [w, Finset.prod_div_distrib]
      congr 1
      dsimp [d]
      push_cast
      rfl
    rw [hprod_w]
    push_cast
    ring
  rw [hcount_sum, hmain_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ c ∈ badModSet n h k r₀ u, (((A.filter (fun t => Nat.mod t d = c)).card : ℝ) - (L : ℝ) / (d : ℝ))|
      ≤ ∑ c ∈ badModSet n h k r₀ u,
          |(((A.filter (fun t => Nat.mod t d = c)).card : ℝ) - (L : ℝ) / (d : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ badModSet n h k r₀ u, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro c hc
        have hclt : c < d := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
        exact card_Ico_mod_approx t₀ L d c hd_pos hclt
    _ = ((badModSet n h k r₀ u).card : ℝ) := by simp
    _ = ∏ p ∈ u, ((badNatSet n h k r₀ p).card : ℝ) := by
        rw [card_badModSet n h k r₀ u hu]
        push_cast
        rfl
    _ ≤ ∏ _p ∈ u, (4 : ℝ) := by
        apply fareyProdLe (fun _ _ => by positivity)
        intro p hp
        exact_mod_cast card_badNatSet_le_four n h k r₀ p (hu p hp).1 (hu p hp).2
    _ = (4 : ℝ) ^ u.card := by simp

private lemma prod_rpow_eq_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma four_pow_card_le_prod_rpow (u : Finset ℕ) (hu : ∀ p ∈ u, p.Prime ∧ 11 ≤ p) :
    (4 : ℝ) ^ u.card ≤ ((∏ p ∈ u, p : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
  have hsingle (p : ℕ) (hp : p ∈ u) : (4 : ℝ) ≤ (p : ℝ) ^ (2 / 3 : ℝ) := by
    have hp11 : 11 ≤ p := (hu p hp).2
    have h64 : (4 : ℝ) ^ 3 ≤ ((p : ℝ) ^ 2) := by
      have hpR : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
      nlinarith
    have hpow3 : (4 : ℝ) ^ 3 ≤ ((p : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      rw [← Real.rpow_natCast ((p : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hp0,
        show (2 / 3 : ℝ) * (3 : ℕ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact h64
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg p) _) hpow3
  calc
    (4 : ℝ) ^ u.card = ∏ _p ∈ u, (4 : ℝ) := by simp
    _ ≤ ∏ p ∈ u, (p : ℝ) ^ (2 / 3 : ℝ) := fareyProdLe (fun _ _ => by positivity) hsingle
    _ = (∏ p ∈ u, (p : ℝ)) ^ (2 / 3 : ℝ) :=
      (prod_rpow_eq_finset u (fun p => (p : ℝ)) (fun p _ => Nat.cast_nonneg p) (2 / 3 : ℝ)).symm
    _ = ((∏ p ∈ u, p : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by push_cast; rfl

end CRTAndCounting

section SieveAndMain

open Finset
open scoped Classical

private lemma exp_seventeen_halves_lt : Real.exp (17 / 2 : ℝ) < 5000 := by
  have he : Real.exp 1 < 2.7183 := Real.exp_one_lt_d9.trans (by norm_num)
  have he8 : Real.exp 8 < (2.7183 : ℝ) ^ 8 := by
    have hmul : Real.exp 8 = (Real.exp 1) ^ 8 := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [hmul]
    exact pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have hehalf : Real.exp (1 / 2 : ℝ) < 1.65 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [show (17 / 2 : ℝ) = 8 + 1 / 2 by norm_num, Real.exp_add]
  have h8_pos : 0 < Real.exp 8 := Real.exp_pos 8
  have h_half_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos (1 / 2 : ℝ)
  have hm : Real.exp 8 * Real.exp (1 / 2 : ℝ) < (2.7183 : ℝ) ^ 8 * 1.65 :=
    mul_lt_mul he8 hehalf.le h_half_pos (by positivity)
  linarith [show (2.7183 : ℝ) ^ 8 * 1.65 < 5000 by norm_num]

private lemma tail_term_le_ratio (j : ℕ) :
    (65 / 10 : ℝ) ^ (25 + 2 * j) / ((25 + 2 * j).factorial : ℝ) ≤
      (1 / 16 : ℝ) ^ j * ((65 / 10 : ℝ) ^ 25 / (Nat.factorial 25 : ℝ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hden : (16 : ℝ) * (65 / 10 : ℝ) ^ 2 ≤
        ((25 + 2 * j + 2 : ℕ) : ℝ) * ((25 + 2 * j + 1 : ℕ) : ℝ) := by
      have h1 : (26 : ℝ) ≤ ((25 + 2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 26 ≤ 25 + 2 * j + 1)
      have h2 : (27 : ℝ) ≤ ((25 + 2 * j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 27 ≤ 25 + 2 * j + 2)
      nlinarith
    have hstep : (65 / 10 : ℝ) ^ (25 + 2 * (j + 1)) / ((25 + 2 * (j + 1)).factorial : ℝ) ≤
        (1 / 16 : ℝ) * ((65 / 10 : ℝ) ^ (25 + 2 * j) / ((25 + 2 * j).factorial : ℝ)) := by
      rw [show 25 + 2 * (j + 1) = (25 + 2 * j) + 2 by omega, pow_add]
      have hfac_eq : (25 + 2 * j + 2).factorial =
          (25 + 2 * j + 2) * (25 + 2 * j + 1) * (25 + 2 * j).factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        ring
      rw [hfac_eq]
      push_cast
      have hfp : (0 : ℝ) < ((25 + 2 * j).factorial : ℝ) := by positivity
      have hd1 : (0 : ℝ) < ((25 + 2 * j + 2 : ℕ) : ℝ) := by positivity
      have hd2 : (0 : ℝ) < ((25 + 2 * j + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ (by positivity)]
      calc
        (65 / 10 : ℝ) ^ (25 + 2 * j) * (65 / 10 : ℝ) ^ 2 ≤
            (65 / 10 : ℝ) ^ (25 + 2 * j) *
              ((25 + 2 * (j : ℝ) + 2) * (25 + 2 * (j : ℝ) + 1) / 16) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [le_div_iff₀ (by norm_num)]
          push_cast at hden
          linarith
        _ = (1 / 16 : ℝ) * ((65 / 10 : ℝ) ^ (25 + 2 * j) / ((25 + 2 * j).factorial : ℝ)) *
              ((25 + 2 * (j : ℝ) + 2) * (25 + 2 * (j : ℝ) + 1) * ((25 + 2 * j).factorial : ℝ)) := by
          field_simp [hfp.ne']
    calc
      (65 / 10 : ℝ) ^ (25 + 2 * (j + 1)) / ((25 + 2 * (j + 1)).factorial : ℝ)
        ≤ (1 / 16 : ℝ) * ((65 / 10 : ℝ) ^ (25 + 2 * j) / ((25 + 2 * j).factorial : ℝ)) := hstep
      _ ≤ (1 / 16 : ℝ) * ((1 / 16 : ℝ) ^ j * ((65 / 10 : ℝ) ^ 25 / (Nat.factorial 25 : ℝ))) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (1 / 16 : ℝ) ^ (j + 1) * ((65 / 10 : ℝ) ^ 25 / (Nat.factorial 25 : ℝ)) := by
        rw [pow_succ']; ring

private lemma geom_one_sixteenth_sum (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / 16 : ℝ) ^ j ≤ 16 / 15 := by
  have heq : ∑ j ∈ Finset.range m, (1 / 16 : ℝ) ^ j =
      16 / 15 - (16 / 15 : ℝ) * (1 / 16 : ℝ) ^ m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [heq]
  exact sub_le_self _ (by positivity)

private lemma tail_series_bound (m : ℕ) :
    ∑ j : Fin m, ((65 / 10 : ℝ) ^ (25 + 2 * j.val) / ((25 + 2 * j.val).factorial : ℝ)) /
      Real.exp (-(17 / 2 : ℝ)) ≤ 1 / 4 := by
  have hbase : (16 / 15 : ℝ) * ((65 / 10 : ℝ) ^ 25 / (Nat.factorial 25 : ℝ)) *
      Real.exp (17 / 2 : ℝ) ≤ 1 / 4 := by
    have hfac25 : (Nat.factorial 25 : ℝ) = 15511210043330985984000000 := by
      exact_mod_cast (by decide : Nat.factorial 25 = 15511210043330985984000000)
    have h1 : (65 / 10 : ℝ) ^ 25 / (Nat.factorial 25 : ℝ) ≤ 1 / 50000 := by
      rw [hfac25, div_le_iff₀ (by norm_num)]
      norm_num
    have he := exp_seventeen_halves_lt
    nlinarith
  calc
    ∑ j : Fin m, ((65 / 10 : ℝ) ^ (25 + 2 * j.val) / ((25 + 2 * j.val).factorial : ℝ)) /
        Real.exp (-(17 / 2 : ℝ))
      = Real.exp (17 / 2 : ℝ) * ∑ j ∈ Finset.range m,
          ((65 / 10 : ℝ) ^ (25 + 2 * j) / ((25 + 2 * j).factorial : ℝ)) := by
        rw [Fin.sum_univ_eq_sum_range (fun j =>
          ((65 / 10 : ℝ) ^ (25 + 2 * j) / ((25 + 2 * j).factorial : ℝ)) /
            Real.exp (-(17 / 2 : ℝ)))]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Real.exp_neg, div_inv_eq_mul, mul_comm]
    _ ≤ Real.exp (17 / 2 : ℝ) * ∑ j ∈ Finset.range m,
          ((1 / 16 : ℝ) ^ j * ((65 / 10 : ℝ) ^ 25 / (Nat.factorial 25 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact Finset.sum_le_sum (fun j _ => tail_term_le_ratio j)
    _ = Real.exp (17 / 2 : ℝ) * (((65 / 10 : ℝ) ^ 25 / (Nat.factorial 25 : ℝ)) *
          ∑ j ∈ Finset.range m, (1 / 16 : ℝ) ^ j) := by
        rw [← Finset.sum_mul, mul_comm (∑ j ∈ Finset.range m, (1 / 16 : ℝ) ^ j)]
    _ ≤ Real.exp (17 / 2 : ℝ) * (((65 / 10 : ℝ) ^ 25 / (Nat.factorial 25 : ℝ)) * (16 / 15)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left (geom_one_sixteenth_sum m) (by positivity)
    _ ≤ 1 / 4 := by linarith

private lemma rank_geometric_budget_54 (m : ℕ) :
    ∑ j ∈ Finset.range m, ((25 + 2 * (j : ℝ)) / 2 ^ j) ≤ 54 := by
  have heq : ∑ j ∈ Finset.range m, ((25 + 2 * (j : ℝ)) / 2 ^ j) =
      54 - (54 + 4 * (m : ℝ)) / 2 ^ m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      field_simp
      ring
  rw [heq]
  exact sub_le_self 54 (by positivity)

private lemma exp_quarter_le_two : Real.exp (1 / 4 : ℝ) ≤ 2 := by
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hpow : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hlt : (Real.exp (1 / 4 : ℝ)) ^ 4 < (2 : ℝ) ^ 4 := by
    linarith [show (3 : ℝ) < (2 : ℝ) ^ 4 by norm_num]
  have hle : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ (2 : ℝ) ^ 4 := hlt.le
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hle

private noncomputable def asympCond (X z : ℕ) : Prop :=
  (1 + 2 * ((Nat.log 2 z + 1 : ℕ) : ℝ)) * ((z ^ 90 : ℕ) : ℝ) <
    ((X / 500 : ℕ) : ℝ) * (Real.exp (-6) * ((z : ℝ) ^ (-6 : ℝ)) * (1 / 2))

private lemma eventually_threshold_exists (A : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 100) :
    ∃ X₀ : ℕ, 10000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      (1000 ≤ ⌊(X : ℝ) ^ η⌋₊) ∧
      (Real.log (X : ℝ)) ^ A < (X : ℝ) / 8 ∧
      asympCond X ⌊(X : ℝ) ^ η⌋₊ := by
  have h1 : ∀ᶠ X : ℕ in Filter.atTop, 10000 ≤ X := Filter.eventually_ge_atTop 10000
  have h2 : ∀ᶠ X : ℕ in Filter.atTop, 1000 ≤ ⌊(X : ℝ) ^ η⌋₊ := by
    have ht : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ η) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hη0).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop 1000] with X hX
    exact Nat.le_floor hX
  have h3 : ∀ᶠ X : ℕ in Filter.atTop, (Real.log (X : ℝ)) ^ A < (X : ℝ) / 8 := by
    let α : ℝ := 1 / (2 * ((A + 1 : ℕ) : ℝ))
    have hα : 0 < α := by positivity
    let C₁ : ℝ := (1 / α) ^ A
    have hC₁ : 0 < C₁ := by positivity
    have ht : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 2, ht.eventually_gt_atTop (8 * C₁)] with X hX2 hXsq
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    have hlog := Real.log_le_rpow_div (Nat.cast_nonneg X) hα
    have hpow : (Real.log (X : ℝ)) ^ A ≤ C₁ * ((X : ℝ) ^ α) ^ A := by
      have hh : Real.log (X : ℝ) ≤ (1 / α) * (X : ℝ) ^ α := by
        simpa [div_eq_inv_mul, mul_comm] using hlog
      calc
        (Real.log (X : ℝ)) ^ A ≤ ((1 / α) * (X : ℝ) ^ α) ^ A :=
          pow_le_pow_left₀ (Real.log_nonneg hX1) hh A
        _ = C₁ * ((X : ℝ) ^ α) ^ A := by rw [mul_pow]
    have hαA : ((X : ℝ) ^ α) ^ A ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ α) A, ← Real.rpow_mul (Nat.cast_nonneg X)]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      dsimp [α]
      have hApos : (0 : ℝ) < ((A + 1 : ℕ) : ℝ) := by positivity
      calc
        1 / (2 * ((A + 1 : ℕ) : ℝ)) * (A : ℝ)
          = (A : ℝ) / (2 * ((A + 1 : ℕ) : ℝ)) := by ring
        _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          push_cast
          linarith
    have hsq : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < (X : ℝ))]
      norm_num
    have hmul : C₁ * (X : ℝ) ^ (1 / 2 : ℝ) < ((X : ℝ) ^ (1 / 2 : ℝ) / 8) * (X : ℝ) ^ (1 / 2 : ℝ) := by
      nlinarith
    calc
      (Real.log (X : ℝ)) ^ A ≤ C₁ * (X : ℝ) ^ (1 / 2 : ℝ) :=
        hpow.trans (mul_le_mul_of_nonneg_left hαA hC₁.le)
      _ < (X : ℝ) / 8 := by linarith
  have h4 : ∀ᶠ X : ℕ in Filter.atTop, asympCond X ⌊(X : ℝ) ^ η⌋₊ := by
    let δ : ℝ := (1 - 96 * η) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hgap : 0 < 1 - 96 * η - δ := by dsimp [δ]; linarith
    let c2 : ℝ := 3 + 2 / (δ * Real.log 2)
    let c3 : ℝ := 1000 * 2 * Real.exp 6 * c2
    have ht : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - 96 * η - δ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
    filter_upwards [h1, h2, ht.eventually_gt_atTop c3] with X hX10000 hXz1000 hXgap
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    set z : ℕ := ⌊(X : ℝ) ^ η⌋₊
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hz_le : (z : ℝ) ≤ (X : ℝ) ^ η := Nat.floor_le (Real.rpow_nonneg hX_pos.le η)
    have hXη_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ η := Real.one_le_rpow hX1 hη0.le
    have hz90 : ((z ^ 90 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((90 : ℝ) * η) := by
      calc
        ((z ^ 90 : ℕ) : ℝ) = (z : ℝ) ^ (90 : ℝ) := by
          rw [Nat.cast_pow, show (90 : ℝ) = ((90 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ ≤ ((X : ℝ) ^ η) ^ (90 : ℝ) :=
          Real.rpow_le_rpow hz_pos.le hz_le (by norm_num)
        _ = (X : ℝ) ^ ((90 : ℝ) * η) := by
          rw [← Real.rpow_mul hX_pos.le]
          ring_nf
    have hz6 : ((X : ℝ) ^ η) ^ (-6 : ℝ) ≤ (z : ℝ) ^ (-6 : ℝ) := by
      have heq1 : ((X : ℝ) ^ η) ^ (-6 : ℝ) = (1 / ((X : ℝ) ^ η)) ^ 6 := by
        rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Real.rpow_nonneg hX_pos.le η),
          Real.rpow_natCast, one_div, inv_pow]
      have heq2 : (z : ℝ) ^ (-6 : ℝ) = (1 / (z : ℝ)) ^ 6 := by
        rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz_pos.le,
          Real.rpow_natCast, one_div, inv_pow]
      rw [heq1, heq2]
      apply pow_le_pow_left₀ (by positivity)
      exact one_div_le_one_div_of_le hz_pos hz_le
    have hz6_eq : ((X : ℝ) ^ η) ^ (-6 : ℝ) = (X : ℝ) ^ (-((6 : ℝ) * η)) := by
      rw [← Real.rpow_mul hX_pos.le]
      ring_nf
    have hlog2z : ((Nat.log 2 z : ℕ) : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
      have h2pow : ((2 ^ Nat.log 2 z : ℕ) : ℝ) ≤ (z : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : z ≠ 0)
      have hpow_le : (2 : ℝ) ^ ((Nat.log 2 z : ℕ) : ℝ) ≤ (X : ℝ) := by
        calc
          (2 : ℝ) ^ ((Nat.log 2 z : ℕ) : ℝ) = ((2 ^ Nat.log 2 z : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; push_cast; rfl
          _ ≤ (z : ℝ) := h2pow
          _ ≤ (X : ℝ) ^ η := hz_le
          _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
          _ = (X : ℝ) := Real.rpow_one _
      have hl := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_rpow (by norm_num)] at hl
      exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hl
    have hlogX_le : Real.log (X : ℝ) ≤ (X : ℝ) ^ δ / δ := Real.log_le_rpow_div hX_pos.le hδ
    have hXδ_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ δ := Real.one_le_rpow hX1 hδ.le
    have hpref : 1 + 2 * ((Nat.log 2 z + 1 : ℕ) : ℝ) ≤ c2 * (X : ℝ) ^ δ := by
      have h1' : ((Nat.log 2 z : ℕ) : ℝ) ≤ (X : ℝ) ^ δ / (δ * Real.log 2) := by
        calc
          ((Nat.log 2 z : ℕ) : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := hlog2z
          _ ≤ ((X : ℝ) ^ δ / δ) / Real.log 2 :=
            div_le_div_of_nonneg_right hlogX_le (Real.log_pos (by norm_num)).le
          _ = (X : ℝ) ^ δ / (δ * Real.log 2) := by ring
      have hc2_eq : c2 * (X : ℝ) ^ δ = 3 * (X : ℝ) ^ δ + 2 * ((X : ℝ) ^ δ / (δ * Real.log 2)) := by
        dsimp [c2]; ring
      rw [hc2_eq]
      push_cast
      linarith [hXδ_ge1, h1']
    have hL_ge : (X : ℝ) / 1000 ≤ ((X / 500 : ℕ) : ℝ) := by
      have : X ≤ 2 * 500 * (X / 500) := by omega
      have hR : (X : ℝ) ≤ 1000 * ((X / 500 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hLHS : (1 + 2 * ((Nat.log 2 z + 1 : ℕ) : ℝ)) * ((z ^ 90 : ℕ) : ℝ) ≤
        c2 * (X : ℝ) ^ (δ + 90 * η) := by
      calc
        _ ≤ (c2 * (X : ℝ) ^ δ) * (X : ℝ) ^ ((90 : ℝ) * η) :=
          mul_le_mul hpref hz90 (by positivity) (by dsimp [c2]; positivity)
        _ = c2 * ((X : ℝ) ^ δ * (X : ℝ) ^ ((90 : ℝ) * η)) := by ring
        _ = c2 * (X : ℝ) ^ (δ + 90 * η) := by rw [← Real.rpow_add hX_pos]
    have hRHS : ((X : ℝ) / 1000) * (Real.exp (-6) * (X : ℝ) ^ (-((6 : ℝ) * η)) * (1 / 2)) ≤
        ((X / 500 : ℕ) : ℝ) * (Real.exp (-6) * ((z : ℝ) ^ (-6 : ℝ)) * (1 / 2)) := by
      apply mul_le_mul hL_ge _ (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [← hz6_eq]
      exact hz6
    have hexp_split : ((X : ℝ) / 1000) * (Real.exp (-6) * (X : ℝ) ^ (-((6 : ℝ) * η)) * (1 / 2)) =
        ((X : ℝ) ^ (1 - 96 * η - δ) / (1000 * 2 * Real.exp 6)) * (X : ℝ) ^ (δ + 90 * η) := by
      rw [Real.exp_neg]
      have hpow_comb : (X : ℝ) ^ (1 - 96 * η - δ) * (X : ℝ) ^ (δ + 90 * η) =
          (X : ℝ) * (X : ℝ) ^ (-((6 : ℝ) * η)) := by
        rw [← Real.rpow_add hX_pos]
        calc
          (X : ℝ) ^ (1 - 96 * η - δ + (δ + 90 * η))
            = (X : ℝ) ^ ((1 : ℝ) + -((6 : ℝ) * η)) := by ring_nf
          _ = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-((6 : ℝ) * η)) := Real.rpow_add hX_pos _ _
          _ = (X : ℝ) * (X : ℝ) ^ (-((6 : ℝ) * η)) := by rw [Real.rpow_one]
      calc
        ((X : ℝ) / 1000) * ((Real.exp 6)⁻¹ * (X : ℝ) ^ (-((6 : ℝ) * η)) * (1 / 2))
          = ((X : ℝ) * (X : ℝ) ^ (-((6 : ℝ) * η))) / (1000 * 2 * Real.exp 6) := by ring
        _ = ((X : ℝ) ^ (1 - 96 * η - δ) * (X : ℝ) ^ (δ + 90 * η)) / (1000 * 2 * Real.exp 6) := by
          rw [hpow_comb]
        _ = ((X : ℝ) ^ (1 - 96 * η - δ) / (1000 * 2 * Real.exp 6)) * (X : ℝ) ^ (δ + 90 * η) := by
          ring
    have hc_lt : c2 < (X : ℝ) ^ (1 - 96 * η - δ) / (1000 * 2 * Real.exp 6) := by
      rw [lt_div_iff₀ (by positivity)]
      have hc3_eq : c3 = 1000 * 2 * Real.exp 6 * c2 := rfl
      linarith [hXgap]
    have hmul_lt : c2 * (X : ℝ) ^ (δ + 90 * η) <
        ((X : ℝ) ^ (1 - 96 * η - δ) / (1000 * 2 * Real.exp 6)) * (X : ℝ) ^ (δ + 90 * η) :=
      mul_lt_mul_of_pos_right hc_lt (Real.rpow_pos_of_pos hX_pos _)
    dsimp only [asympCond]
    change (1 + 2 * ((Nat.log 2 z + 1 : ℕ) : ℝ)) * ((z ^ 90 : ℕ) : ℝ) <
        ((X / 500 : ℕ) : ℝ) * (Real.exp (-6) * ((z : ℝ) ^ (-6 : ℝ)) * (1 / 2))
    calc
      (1 + 2 * ((Nat.log 2 z + 1 : ℕ) : ℝ)) * ((z ^ 90 : ℕ) : ℝ)
        ≤ c2 * (X : ℝ) ^ (δ + 90 * η) := hLHS
      _ < ((X : ℝ) ^ (1 - 96 * η - δ) / (1000 * 2 * Real.exp 6)) * (X : ℝ) ^ (δ + 90 * η) := hmul_lt
      _ = ((X : ℝ) / 1000) * (Real.exp (-6) * (X : ℝ) ^ (-((6 : ℝ) * η)) * (1 / 2)) := hexp_split.symm
      _ ≤ ((X / 500 : ℕ) : ℝ) * (Real.exp (-6) * ((z : ℝ) ^ (-6 : ℝ)) * (1 / 2)) := hRHS
  obtain ⟨X₀, hX₀⟩ := (h1.and (h2.and (h3.and h4))).exists_forall_of_atTop
  exact ⟨X₀, (hX₀ X₀ le_rfl).1, fun X hX => (hX₀ X hX).2⟩

private noncomputable def sieveGood (z : ℕ) : Finset ℕ :=
  (Finset.range z).filter (fun p => p.Prime ∧ 11 ≤ p)

private noncomputable def sieveBlocks (z m : ℕ) (j : Fin m) : Finset ℕ :=
  (sieveGood z).filter (fun p =>
    FareyBrun.edge (z : ℝ) (j.val + 1) < (p : ℝ) ∧ (p : ℝ) ≤ FareyBrun.edge (z : ℝ) j.val)

private noncomputable def sieveWeight (n : ℕ) (h k : ℤ) (r₀ p : ℕ) : ℝ :=
  ((badNatSet n h k r₀ p).card : ℝ) / (p : ℝ)

private lemma edge_anti {x : ℝ} (hx : 1 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    FareyBrun.edge x b ≤ FareyBrun.edge x a := by
  dsimp [FareyBrun.edge]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg hx)
  exact inv_anti₀ (pow_pos (by norm_num : (0 : ℝ) < 2) a)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hab)

private lemma sqrt_edge_eq (z : ℝ) (j : ℕ) :
    Real.sqrt (FareyBrun.edge z j) = FareyBrun.edge z (j + 1) := by
  dsimp [FareyBrun.edge]
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
  apply congrArg Real.exp
  rw [pow_succ]
  have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [h2j]

private lemma edge_pow_eq (z : ℝ) (j k : ℕ) :
    (FareyBrun.edge z j) ^ k = Real.exp (Real.log z * ((k : ℝ) / (2 : ℝ) ^ j)) := by
  dsimp [FareyBrun.edge]
  rw [← Real.exp_nat_mul]
  apply congrArg Real.exp
  ring

private lemma block_sieve_witness (X n z r₀ : ℕ) (h k : ℤ)
    (hX10000 : 10000 ≤ X) (hnlo : X ≤ n) (hnhi : n ≤ 2 * X)
    (hz1000 : 1000 ≤ z)
    (hhabs : h.natAbs ≤ X / 8) (hkabs : k.natAbs ≤ X / 8)
    (hr₀_lt : r₀ < 210)
    (hr₀_avoid : ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ),
      ¬ ((p : ℤ) ∣ (r₀ : ℤ)) ∧ ¬ ((p : ℤ) ∣ (r₀ : ℤ) + h) ∧
      ¬ ((p : ℤ) ∣ (n : ℤ) - (r₀ : ℤ)) ∧ ¬ ((p : ℤ) ∣ (n : ℤ) - (r₀ : ℤ) + k))
    (hasymp : asympCond X z) :
    ∃ a ∈ Finset.range (n + 1),
      (X / 4 < a ∧ a ≤ 7 * X / 4 ∧ z ≤ a.minFac ∧ (1 : ℤ) < (a : ℤ) + h ∧
        z ≤ ((a : ℤ) + h).toNat.minFac) ∧
      (X / 4 < n - a ∧ n - a ≤ 7 * X / 4 ∧ z ≤ (n - a).minFac ∧
        (1 : ℤ) < ((n - a : ℕ) : ℤ) + k ∧ z ≤ (((n - a : ℕ) : ℤ) + k).toNat.minFac) := by
  let t₀ : ℕ := X / 840 + 2
  let L : ℕ := X / 500
  let Aset : Finset ℕ := Finset.Ico t₀ (t₀ + L)
  let m : ℕ := Nat.log 2 z + 1
  let good : Finset ℕ := sieveGood z
  let P : Fin m → Finset ℕ := sieveBlocks z m
  let r : Fin m → ℕ := fun j => 12 + j.val
  let w : ℕ → ℝ := sieveWeight n h k r₀
  let hit := hitCond n h k r₀
  have hdisj : Pairwise (fun i j : Fin m => Disjoint (P i) (P j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hpi' := (Finset.mem_filter.mp hpi).2
    have hpj' := (Finset.mem_filter.mp hpj).2
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact absurd (hpi'.1.trans_le (hpj'.2.trans (edge_anti hz1 hlt))) (lt_irrefl _)
    · exact absurd (hpj'.1.trans_le (hpi'.2.trans (edge_anti hz1 hgt))) (lt_irrefl _)
  have hP_sub (j : Fin m) : P j ⊆ good := Finset.filter_subset _ _
  have hP_prime : ∀ j p, p ∈ P j → p.Prime := fun j p hp =>
    (Finset.mem_filter.mp (hP_sub j hp)).2.1
  have hP_11 : ∀ j p, p ∈ P j → 11 ≤ p := fun j p hp =>
    (Finset.mem_filter.mp (hP_sub j hp)).2.2
  have hcover : Finset.univ.biUnion P = good := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P, sieveBlocks, Finset.mem_filter]
    constructor
    · rintro ⟨j, hj, _⟩
      exact hj
    · intro hpg
      have hpg_mem := Finset.mem_filter.mp hpg
      have hpz : p < z := Finset.mem_range.mp hpg_mem.1
      have hp11 : 11 ≤ p := hpg_mem.2.2
      have hpR : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
      have hzm : FareyBrun.edge (z : ℝ) m < (p : ℝ) := by
        dsimp [FareyBrun.edge, m]
        have hlt : Real.log (z : ℝ) < (2 : ℝ) ^ (Nat.log 2 z + 1) := by
          have hlog_le : Real.log (z : ℝ) ≤ (z : ℝ) :=
            (Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < z))).trans (by linarith)
          have hpow_gt : z < 2 ^ (Nat.log 2 z + 1) := Nat.lt_pow_succ_log_self (by norm_num) z
          have hpow_R : (z : ℝ) < (2 : ℝ) ^ (Nat.log 2 z + 1) := by exact_mod_cast hpow_gt
          linarith
        have hdiv : Real.log (z : ℝ) / (2 : ℝ) ^ (Nat.log 2 z + 1) < 1 :=
          (div_lt_one (by positivity)).mpr hlt
        have hexp : Real.exp (Real.log (z : ℝ) / (2 : ℝ) ^ (Nat.log 2 z + 1)) < Real.exp 1 :=
          Real.exp_lt_exp.mpr hdiv
        linarith [Real.exp_one_lt_d9]
      let T : Finset ℕ := (Finset.range (m + 1)).filter (fun t => (p : ℝ) ≤ FareyBrun.edge (z : ℝ) t)
      have h0mem : 0 ∈ T := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        dsimp [FareyBrun.edge]
        rw [pow_zero, div_one, Real.exp_log (by exact_mod_cast (by omega : 0 < z))]
        exact_mod_cast hpz.le
      let j₀ := T.max' ⟨0, h0mem⟩
      have hj₀_mem := T.max'_mem ⟨0, h0mem⟩
      have hj₀_lt : j₀ < m := by
        by_contra hge
        have hm_le : j₀ ≤ m := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hj₀_mem).1
          omega
        have hm_eq : j₀ = m := by omega
        have hp_le := (Finset.mem_filter.mp hj₀_mem).2
        change (p : ℝ) ≤ FareyBrun.edge (z : ℝ) j₀ at hp_le
        rw [hm_eq] at hp_le
        linarith
      refine ⟨⟨j₀, hj₀_lt⟩, hpg, ?_, (Finset.mem_filter.mp hj₀_mem).2⟩
      by_contra hle
      push Not at hle
      have hmem1 : j₀ + 1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
      have := Finset.le_max' T (j₀ + 1) hmem1
      omega
  have hw_block (j : Fin m) : ∑ p ∈ P j, w p ≤ 65 / 10 := by
    let y : ℝ := FareyBrun.edge (z : ℝ) j.val
    have hw_le : ∀ p ∈ P j, w p ≤ (4 : ℝ) / (p : ℝ) := by
      intro p hp
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast card_badNatSet_le_four n h k r₀ p (hP_prime j p hp) (hP_11 j p hp))
        (Nat.cast_nonneg p)
    have hsqrt_eq (p : ℕ) (hp : p ∈ P j) : Real.sqrt y < (p : ℝ) := by
      have hlt : FareyBrun.edge (z : ℝ) (j.val + 1) < (p : ℝ) := (Finset.mem_filter.mp hp).2.1
      change Real.sqrt (FareyBrun.edge (z : ℝ) j.val) < (p : ℝ)
      rw [sqrt_edge_eq]
      exact hlt
    calc
      ∑ p ∈ P j, w p ≤ ∑ p ∈ P j, (4 : ℝ) / (p : ℝ) := Finset.sum_le_sum hw_le
      _ ≤ 65 / 10 := block_weight_sum_le (P j) y
          (fun p hp => ⟨hP_prime j p hp, hP_11 j p hp, (Finset.mem_filter.mp hp).2.2, hsqrt_eq p hp⟩)
  have hw_bounds (j : Fin m) (p : ℕ) (hp : p ∈ P j) : 0 ≤ w p ∧ w p < 1 := by
    have h11 : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP_11 j p hp
    have h4 : ((badNatSet n h k r₀ p).card : ℝ) ≤ 4 := by
      exact_mod_cast card_badNatSet_le_four n h k r₀ p (hP_prime j p hp) (hP_11 j p hp)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    refine ⟨div_nonneg (Nat.cast_nonneg _) hp_pos.le, ?_⟩
    rw [show w p = ((badNatSet n h k r₀ p).card : ℝ) / (p : ℝ) from rfl, div_lt_one hp_pos]
    linarith
  have hw_bounds_411 (j : Fin m) (p : ℕ) (hp : p ∈ P j) : 0 ≤ w p ∧ w p ≤ 4 / 11 := by
    have h11 : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP_11 j p hp
    have h4 : ((badNatSet n h k r₀ p).card : ℝ) ≤ 4 := by
      exact_mod_cast card_badNatSet_le_four n h k r₀ p (hP_prime j p hp) (hP_11 j p hp)
    exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_div₀ (by positivity) h4 (by norm_num) h11⟩
  have htail :
      (∑ j : Fin m, ((∑ p ∈ P j, w p) ^ (2 * r j + 1) / ((2 * r j + 1).factorial : ℝ)) /
        (∏ p ∈ P j, (1 - w p))) ≤ 1 / 4 := by
    calc
      ∑ j : Fin m, ((∑ p ∈ P j, w p) ^ (2 * r j + 1) / ((2 * r j + 1).factorial : ℝ)) /
          (∏ p ∈ P j, (1 - w p))
        ≤ ∑ j : Fin m, ((65 / 10 : ℝ) ^ (25 + 2 * j.val) / ((25 + 2 * j.val).factorial : ℝ)) /
            Real.exp (-(17 / 2 : ℝ)) := by
          apply Finset.sum_le_sum
          intro j _
          have hrj : 2 * r j + 1 = 25 + 2 * j.val := by dsimp [r]; omega
          rw [hrj]
          apply div_le_div₀ (by positivity) _ (Real.exp_pos _) (euler_prod_block_lower (P j) w (hw_bounds_411 j) (hw_block j))
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Finset.sum_nonneg (fun p hp => (hw_bounds j p hp).1)) (hw_block j) _)
            (by positivity)
      _ ≤ 1 / 4 := tail_series_bound m
  have hsup_bound : ∀ (kv : Fin m → ℕ), (∀ j, kv j ≤ 2 * r j + 1) →
      ∀ f ∈ ErdosStraus.BrunHooley.choices P kv,
        ErdosStraus.BrunHooley.selectedProduct f ≤ z ^ 54 := by
    intro kv hkv f hf
    have hb := ErdosStraus.BrunHooley.selectedProduct_le_block_budget P hdisj kv
      (fun j => FareyBrun.edge (z : ℝ) j.val)
      (fun j => by
        dsimp [FareyBrun.edge]
        exact Real.one_le_exp (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z))) (by positivity)))
      (fun j p hp => (Finset.mem_filter.mp hp).2.2) hf
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hlogz : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z))
    have hp (j : Fin m) : (FareyBrun.edge (z : ℝ) j.val) ^ kv j =
        Real.exp (Real.log (z : ℝ) * ((kv j : ℝ) / (2 : ℝ) ^ j.val)) :=
      edge_pow_eq (z : ℝ) j.val (kv j)
    have hsum_kv : ∑ j : Fin m, ((kv j : ℝ) / 2 ^ j.val) ≤ 54 := by
      calc
        _ ≤ ∑ j : Fin m, (((25 + 2 * j.val : ℕ) : ℝ) / 2 ^ j.val) := by
            apply Finset.sum_le_sum; intro j _
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast (hkv j).trans (by dsimp [r]; omega)
        _ = ∑ j ∈ Finset.range m, ((25 + 2 * (j : ℝ)) / 2 ^ j) := by
            rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((25 + 2 * j : ℕ) : ℝ) / 2 ^ j) m]
            apply Finset.sum_congr rfl; intro j _; push_cast; rfl
        _ ≤ 54 := rank_geometric_budget_54 m
    have hR : (ErdosStraus.BrunHooley.selectedProduct f : ℝ) ≤ ((z ^ 54 : ℕ) : ℝ) := by
      calc
        (ErdosStraus.BrunHooley.selectedProduct f : ℝ)
          ≤ ∏ j : Fin m, Real.exp (Real.log (z : ℝ) * ((kv j : ℝ) / 2 ^ j.val)) := by
            simpa only [hp] using hb
        _ = Real.exp (Real.log (z : ℝ) * ∑ j : Fin m, ((kv j : ℝ) / 2 ^ j.val)) := by
            rw [← Real.exp_sum, ← Finset.mul_sum]
        _ ≤ Real.exp (Real.log (z : ℝ) * 54) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_kv hlogz)
        _ = (z : ℝ) ^ (54 : ℝ) := by
            rw [Real.exp_mul, Real.exp_log hz_pos]
        _ = ((z ^ 54 : ℕ) : ℝ) := by
            rw [show (54 : ℝ) = ((54 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← Nat.cast_pow]
    exact_mod_cast hR
  have hround : ∀ kv : Fin m → ℕ, (∀ j, kv j ≤ 2 * r j + 1) →
      ∃ E : ℝ, (ErdosStraus.BrunHooley.choices P kv).card * E ≤ ((z ^ 90 : ℕ) : ℝ) ∧
        ∀ f ∈ ErdosStraus.BrunHooley.choices P kv,
          |ErdosStraus.RoughEstimates.intersectionCount Aset hit (ErdosStraus.BrunHooley.selected f) -
            (L : ℝ) * ∏ j, ∏ p ∈ f j, w p| ≤ E := by
    intro kv hkv
    refine ⟨((z ^ 36 : ℕ) : ℝ), ?_, ?_⟩
    · have hcard_le : (ErdosStraus.BrunHooley.choices P kv).card ≤ z ^ 54 :=
        ErdosStraus.BrunHooley.choices_card_le_of_product_le P hP_prime hdisj kv (z ^ 54) (hsup_bound kv hkv)
      have hcard_R : ((ErdosStraus.BrunHooley.choices P kv).card : ℝ) ≤ ((z ^ 54 : ℕ) : ℝ) := by
        exact_mod_cast hcard_le
      calc
        ((ErdosStraus.BrunHooley.choices P kv).card : ℝ) * ((z ^ 36 : ℕ) : ℝ)
          ≤ ((z ^ 54 : ℕ) : ℝ) * ((z ^ 36 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hcard_R (Nat.cast_nonneg _)
        _ = ((z ^ 90 : ℕ) : ℝ) := by rw [← Nat.cast_mul, ← pow_add]
    · intro f hf
      have hsf_prime : ∀ p ∈ ErdosStraus.BrunHooley.selected f, p.Prime ∧ 11 ≤ p := by
        intro p hp
        obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
        have hpP := (ErdosStraus.BrunHooley.mem_choices.mp hf j).1 hpj
        exact ⟨hP_prime j p hpP, hP_11 j p hpP⟩
      have hprod_eq : ∏ j : Fin m, ∏ p ∈ f j, w p =
          ∏ p ∈ ErdosStraus.BrunHooley.selected f, w p := by
        symm
        apply Finset.prod_biUnion
        intro j _ k _ hjk
        exact Finset.disjoint_left.mpr fun p hpj hpk =>
          Finset.disjoint_left.mp (hdisj hjk)
            ((ErdosStraus.BrunHooley.mem_choices.mp hf j).1 hpj)
            ((ErdosStraus.BrunHooley.mem_choices.mp hf k).1 hpk)
      rw [hprod_eq]
      have hround1 := intersectionCount_rounding n h k r₀ t₀ L
        (ErdosStraus.BrunHooley.selected f) hsf_prime
      have h4le := four_pow_card_le_prod_rpow (ErdosStraus.BrunHooley.selected f) hsf_prime
      have hprod_le : (∏ p ∈ ErdosStraus.BrunHooley.selected f, p : ℕ) ≤ z ^ 54 :=
        hsup_bound kv hkv f hf
      have hpow23 : ((∏ p ∈ ErdosStraus.BrunHooley.selected f, p : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤
          ((z ^ 36 : ℕ) : ℝ) := by
        calc
          ((∏ p ∈ ErdosStraus.BrunHooley.selected f, p : ℕ) : ℝ) ^ (2 / 3 : ℝ)
            ≤ ((z ^ 54 : ℕ) : ℝ) ^ (2 / 3 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hprod_le) (by norm_num)
          _ = ((z ^ 36 : ℕ) : ℝ) := by
              rw [Nat.cast_pow, ← Real.rpow_natCast (z : ℝ) 54, ← Real.rpow_mul (Nat.cast_nonneg z),
                show ((54 : ℕ) : ℝ) * (2 / 3 : ℝ) = ((36 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                ← Nat.cast_pow]
      exact hround1.trans (h4le.trans hpow23)
  have hsieve := FareyBrun.finite_block_lower Aset P hit r w (L : ℝ) ((z ^ 90 : ℕ) : ℝ) (1 / 4)
    (Nat.cast_nonneg L) hw_bounds htail hround
  have hprod_blocks : ∏ j : Fin m, ∏ p ∈ P j, (1 - w p) = ∏ p ∈ good, (1 - w p) := by
    rw [← hcover]
    exact (Finset.prod_biUnion (fun i _ j _ hij => hdisj hij)).symm
  have hgood_bounds : ∀ p ∈ good, 11 ≤ p ∧ p ≤ z := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2.2, (Finset.mem_range.mp (Finset.mem_filter.mp hp).1).le⟩
  have hgood_w : ∀ p ∈ good, 0 ≤ w p ∧ w p ≤ 4 / (p : ℝ) := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_div_of_nonneg_right
        (by exact_mod_cast card_badNatSet_le_four n h k r₀ p hmem.2.1 hmem.2.2)
        (Nat.cast_nonneg p)⟩
  have hfull_low := euler_prod_full_lower z (by omega) good w hgood_bounds hgood_w
  have he_low : (1 / 2 : ℝ) ≤ 1 - (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) := by
    linarith [exp_quarter_le_two]
  have hprod_nonneg : 0 ≤ ∏ p ∈ good, (1 - w p) :=
    Finset.prod_nonneg fun p hp => by
      have h11 : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hgood_bounds p hp).1
      have hw1 : w p ≤ 1 := (hgood_w p hp).2.trans
        ((div_le_one (by linarith)).mpr (by linarith))
      linarith
  have h1 : (L : ℝ) * (Real.exp (-6) * (z : ℝ) ^ (-6 : ℝ) * (1 / 2)) ≤
      (L : ℝ) * ((∏ j : Fin m, ∏ p ∈ P j, (1 - w p)) * (1 - (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ))) := by
    rw [hprod_blocks]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg L)
    exact mul_le_mul hfull_low he_low (by norm_num) hprod_nonneg
  have hcard_eq : Fintype.card (Fin m) = m := Fintype.card_fin m
  rw [hcard_eq] at hsieve
  have hmain_pos : 0 < ((Aset.filter (fun u => ∀ j p, p ∈ P j → ¬ hit p u)).card : ℝ) := by
    have hm_eq : (m : ℝ) = ((Nat.log 2 z + 1 : ℕ) : ℝ) := rfl
    have hL_eq : (L : ℝ) = ((X / 500 : ℕ) : ℝ) := rfl
    have hdiff_pos : 0 < (L : ℝ) * (Real.exp (-6) * (z : ℝ) ^ (-6 : ℝ) * (1 / 2)) -
        (1 + 2 * (m : ℝ)) * ((z ^ 90 : ℕ) : ℝ) := by
      dsimp only [asympCond] at hasymp
      rw [hm_eq, hL_eq]
      exact sub_pos.mpr hasymp
    have h1_sub : (L : ℝ) * (Real.exp (-6) * (z : ℝ) ^ (-6 : ℝ) * (1 / 2)) -
          (1 + 2 * (m : ℝ)) * ((z ^ 90 : ℕ) : ℝ) ≤
        (L : ℝ) * ((∏ j : Fin m, ∏ p ∈ P j, (1 - w p)) * (1 - (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ))) -
          (1 + 2 * (m : ℝ)) * ((z ^ 90 : ℕ) : ℝ) :=
      sub_le_sub_right h1 _
    have hsieve' : (L : ℝ) * ((∏ j : Fin m, ∏ p ∈ P j, (1 - w p)) *
          (1 - (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ))) -
        (1 + 2 * (m : ℝ)) * ((z ^ 90 : ℕ) : ℝ) ≤
        ((Aset.filter (fun u => ∀ j p, p ∈ P j → ¬ hit p u)).card : ℝ) := by
      convert hsieve
    exact hdiff_pos.trans_le (h1_sub.trans hsieve')
  have hcard_pos : 0 < (Aset.filter (fun u => ∀ j p, p ∈ P j → ¬ hit p u)).card := by
    exact_mod_cast hmain_pos
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hcard_pos
  rcases Finset.mem_filter.mp ht with ⟨htA, htNotHit⟩
  rcases Finset.mem_Ico.mp htA with ⟨htlo, hthi⟩
  let a : ℕ := r₀ + 210 * t
  have ha_lo : X / 4 < a := by
    have h1 : X < 4 * (210 * (X / 840 + 2)) := by omega
    have : 210 * (X / 840 + 2) ≤ a := by dsimp [a, t₀] at *; omega
    omega
  have ha_hi : a < 3 * X / 4 := by
    have h1 : a < 210 + 210 * (X / 840 + 2 + X / 500) := by dsimp [a, t₀, L] at *; omega
    have h2 : 210 * (X / 840) ≤ X / 4 := by omega
    have h3 : 210 * (X / 500) ≤ 21 * X / 50 := by omega
    omega
  have ha_le_n : a ≤ n := by omega
  have ha_hi74 : a ≤ 7 * X / 4 := by omega
  have hb_lo : X / 4 < n - a := by omega
  have hb_hi74 : n - a ≤ 7 * X / 4 := by omega
  have hah_gt1 : (1 : ℤ) < (a : ℤ) + h := by omega
  have hbk_gt1 : (1 : ℤ) < ((n - a : ℕ) : ℤ) + k := by omega
  have not_dvd_shifted (p : ℕ) (hp : p.Prime) (hpz : p < z) :
      ¬ (p : ℤ) ∣ (a : ℤ) ∧ ¬ (p : ℤ) ∣ (a : ℤ) + h ∧
      ¬ (p : ℤ) ∣ ((n - a : ℕ) : ℤ) ∧ ¬ (p : ℤ) ∣ ((n - a : ℕ) : ℤ) + k := by
    have hna : ((n - a : ℕ) : ℤ) = (n : ℤ) - (a : ℤ) := by omega
    rw [hna]
    by_cases hp11 : 11 ≤ p
    · have hpg : p ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpz, hp, hp11⟩
      rw [← hcover, Finset.mem_biUnion] at hpg
      obtain ⟨j, _, hpj⟩ := hpg
      have hnh := htNotHit j p hpj
      change ¬ hitCond n h k r₀ p t at hnh
      simp only [hitCond] at hnh
      push Not at hnh
      exact hnh
    · have hmem210 : p ∈ ({2, 3, 5, 7} : Finset ℕ) := by
        have hlt11 : p < 11 := by omega
        have hp2 : 2 ≤ p := hp.two_le
        have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by
          omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact absurd hp (by decide)
        · simp
        · exact absurd hp (by decide)
        · simp
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
      obtain ⟨h1', h2', h3', h4'⟩ := hr₀_avoid p hmem210
      have hp210 : (p : ℤ) ∣ (210 : ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem210
        rcases hmem210 with rfl | rfl | rfl | rfl <;> norm_num
      have h210t : (p : ℤ) ∣ (210 : ℤ) * (t : ℤ) := dvd_mul_of_dvd_left hp210 (t : ℤ)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hdvd
      · exact h1' (by obtain ⟨q1, hq1⟩ := hdvd; obtain ⟨q2, hq2⟩ := h210t; dsimp [a] at hq1; refine ⟨q1 - q2, by linarith⟩)
      · exact h2' (by obtain ⟨q1, hq1⟩ := hdvd; obtain ⟨q2, hq2⟩ := h210t; dsimp [a] at hq1; refine ⟨q1 - q2, by linarith⟩)
      · exact h3' (by obtain ⟨q1, hq1⟩ := hdvd; obtain ⟨q2, hq2⟩ := h210t; dsimp [a] at hq1; refine ⟨q1 + q2, by linarith⟩)
      · exact h4' (by obtain ⟨q1, hq1⟩ := hdvd; obtain ⟨q2, hq2⟩ := h210t; dsimp [a] at hq1; refine ⟨q1 + q2, by linarith⟩)
  have z_le_minFac_of (mval : ℕ) (hm2 : 2 ≤ mval)
      (hnd : ∀ p : ℕ, p.Prime → p < z → ¬ (p : ℤ) ∣ (mval : ℤ)) :
      z ≤ mval.minFac := by
    by_contra hlt
    push Not at hlt
    have hm_prime : mval.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : mval.minFac ∣ mval := Nat.minFac_dvd mval
    exact hnd mval.minFac hm_prime hlt (Int.natCast_dvd_natCast.mpr hm_dvd)
  refine ⟨a, Finset.mem_range.mpr (by omega), ⟨ha_lo, ha_hi74, ?_, hah_gt1, ?_⟩,
      ⟨hb_lo, hb_hi74, ?_, hbk_gt1, ?_⟩⟩
  · exact z_le_minFac_of a (by omega) (fun p hp hpz => (not_dvd_shifted p hp hpz).1)
  · apply z_le_minFac_of ((a : ℤ) + h).toNat (by omega)
    intro p hp hpz
    have hcast : (((((a : ℤ) + h).toNat : ℕ) : ℤ)) = (a : ℤ) + h :=
      Int.toNat_of_nonneg (by omega)
    rw [hcast]
    exact (not_dvd_shifted p hp hpz).2.1
  · exact z_le_minFac_of (n - a) (by omega) (fun p hp hpz => (not_dvd_shifted p hp hpz).2.2.1)
  · apply z_le_minFac_of (((n - a : ℕ) : ℤ) + k).toNat (by omega)
    intro p hp hpz
    have hcast : ((((((n - a : ℕ) : ℤ) + k).toNat : ℕ) : ℤ)) = ((n - a : ℕ) : ℤ) + k :=
      Int.toNat_of_nonneg (by omega)
    rw [hcast]
    exact (not_dvd_shifted p hp hpz).2.2.2

theorem Conjectures.Cuts.Task0c2da70467019821ddb048ef : (∀ (x1 : ℕ) (x2 : ℝ),   (0 : ℝ) < x2 →     x2 < (1 / 100 : ℝ) →       ∃ (x5 : ℕ),         ∀ (x6 : ℕ),           x5 ≤ x6 →             ∀ (x8 x9 : ℤ),               x8 ≠ (0 : ℤ) →                 x9 ≠ (0 : ℤ) →                   Even x8 →                     Even x9 →                       (↑x8.natAbs : ℝ) ≤ Real.log (↑x6 : ℝ) ^ x1 →                         (↑x9.natAbs : ℝ) ≤ Real.log (↑x6 : ℝ) ^ x1 →                           (3 : ℤ) ∣ x8 →                             (3 : ℤ) ∣ x9 →                               ∀ x18 ∈ Finset.Icc x6 ((2 : ℕ) * x6),                                 Even x18 →                                   have x21 : ℕ := ⌊(↑x6 : ℝ) ^ x2⌋₊;                                   have x22 : ℤ → ℕ → Prop := fun (x22 : ℤ) (x23 : ℕ) => x6 / (4 : ℕ) < x23 ∧ x23 ≤ (7 : ℕ) * x6 / (4 : ℕ) ∧ x21 ≤ x23.minFac ∧ (1 : ℤ) < (↑x23 : ℤ) + x22 ∧ x21 ≤ ((↑x23 : ℤ) + x22).toNat.minFac;                                   ∃ x23 ∈ Finset.range (x18 + (1 : ℕ)), x22 x8 x23 ∧ x22 x9 (x18 - x23)) := by
  intro A η hη0 hη1
  obtain ⟨X₀, hX₀10000, hX₀⟩ := eventually_threshold_exists A η hη0 hη1
  refine ⟨X₀, fun X hX h k _h0 _k0 hh hk hhlog hklog hh3 hk3 n hn hneven => ?_⟩
  have hX10000 : 10000 ≤ X := le_trans hX₀10000 hX
  obtain ⟨hz1000, hlogX, hasymp⟩ := hX₀ X hX
  obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hn
  obtain ⟨r₀, hr₀_lt, hr₀_avoid⟩ := crt_avoid_mod_210 n hneven h k hh hk hh3 hk3
  have hhabs : h.natAbs ≤ X / 8 := by
    have hR : (h.natAbs : ℝ) < (X : ℝ) / 8 := hhlog.trans_lt hlogX
    have h8 : (h.natAbs : ℝ) * 8 < (X : ℝ) := by linarith
    have hnat : h.natAbs * 8 < X := by exact_mod_cast h8
    omega
  have hkabs : k.natAbs ≤ X / 8 := by
    have hR : (k.natAbs : ℝ) < (X : ℝ) / 8 := hklog.trans_lt hlogX
    have h8 : (k.natAbs : ℝ) * 8 < (X : ℝ) := by linarith
    have hnat : k.natAbs * 8 < X := by exact_mod_cast h8
    omega
  exact block_sieve_witness X n ⌊(X : ℝ) ^ η⌋₊ r₀ h k hX10000 hnlo hnhi hz1000
    hhabs hkabs hr₀_lt hr₀_avoid hasymp

end SieveAndMain
