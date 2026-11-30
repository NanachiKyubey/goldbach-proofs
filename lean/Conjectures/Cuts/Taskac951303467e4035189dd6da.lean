import Mathlib

open Finset Filter
open scoped Topology

theorem Conjectures.Cuts.Taskac951303467e4035189dd6da : (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ x3 ≥ x2,         have x5 : ℕ := (2 : ℕ) ^ x3;         have x6 : Finset ℕ := {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x5 ≤ (3 : ℕ) * x6 ∧ (2 : ℕ) * x6 ≤ x5 ∧ Nat.Prime x6};         x1 * ↑x5 ≤ ↑x3 * ↑x6.card) := by
  classical
  have hlim : Tendsto (fun n : ℕ => Chebyshev.theta n / (n:ℝ)) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ n ≥ K,
      (9/10 : ℝ)*n ≤ Chebyshev.theta n ∧ Chebyshev.theta n ≤ (11/10:ℝ)*n := by
    apply eventually_atTop.mp
    filter_upwards [hlim.eventually_const_lt (show (9/10:ℝ) < 1 by norm_num),
      hlim.eventually_lt_const (show (1:ℝ) < 11/10 by norm_num),
      eventually_ge_atTop (1:ℕ)] with n h₁ h₂ hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact ⟨((lt_div_iff₀ hn').mp h₁).le, ((div_lt_iff₀ hn').mp h₂).le⟩
  refine ⟨1/16, by norm_num, 3*K+60, ?_⟩
  intro k hk
  let n := (2:ℕ)^k
  let r := n/3
  let s := n/2
  let P := (range (n+1)).filter (fun p => n ≤ 3*p ∧ 2*p ≤ n ∧ p.Prime)
  let W := (Ioc r s).filter Nat.Prime
  change (1/16:ℝ)*(n:ℝ) ≤ (k:ℝ) * P.card
  have hnk : k ≤ n := Nat.lt_two_pow_self.le
  have hK' : K ≤ r := by dsimp [r]; omega
  have hrs : r ≤ s := by dsimp [r,s]; omega
  have hθr := (hK r hK').2
  have hθs := (hK s (hK'.trans hrs)).1
  have hr : (3:ℝ)*r ≤ n := by exact_mod_cast (show 3*r ≤ n by dsimp [r]; omega)
  have hs : (n:ℝ) ≤ 2*s+1 := by exact_mod_cast (show n ≤ 2*s+1 by dsimp [s]; omega)
  have hn : (60:ℝ) ≤ n := by exact_mod_cast (by omega : 60 ≤ n)
  have lower : (1/16:ℝ)*n ≤ Chebyshev.theta s - Chebyshev.theta r := by linarith
  let weight := fun p : ℕ => if p.Prime then Real.log (p:ℝ) else 0
  have expand (t : ℕ) : Chebyshev.theta t = ∑ p ∈ Ioc 0 t, weight p := by
    simp [Chebyshev.theta, weight, sum_filter]
  have split := Finset.sum_union (f := weight)
    (Ioc_disjoint_Ioc_of_le (a:=0) (b:=r) (c:=r) (d:=s) le_rfl)
  rw [Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hrs] at split
  have ident : Chebyshev.theta s - Chebyshev.theta r = ∑ p ∈ W, Real.log (p:ℝ) := by
    simp only [W, expand, split, sum_filter, weight, add_sub_cancel_left]
  have incl : W ⊆ P := by
    intro p hp
    obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
    obtain ⟨hp₁,hp₂⟩ := mem_Ioc.mp hmem
    dsimp [r] at hp₁
    dsimp [s] at hp₂
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega, hprime⟩
  have bound (p : ℕ) (hp : p ∈ P) : Real.log (p:ℝ) ≤ k := by
    have h := mem_range.mp (mem_filter.mp hp).1
    have hp₀ : (0:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2.2.pos
    have hp₁ : (p:ℝ) ≤ (2:ℝ)^k := by
      exact_mod_cast (show p ≤ n by omega)
    have hl := Real.log_le_log hp₀ hp₁
    rw [Real.log_pow] at hl
    have hlog : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      linarith
    exact hl.trans (mul_le_of_le_one_right (by positivity) hlog)
  calc
    (1/16:ℝ)*n ≤ _ := lower
    _ = _ := ident
    _ ≤ ∑ p ∈ W, (k:ℝ) := sum_le_sum fun p hp => bound p (incl hp)
    _ = (k:ℝ)*W.card := by simp [mul_comm]
    _ ≤ (k:ℝ)*P.card := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast card_le_card incl
