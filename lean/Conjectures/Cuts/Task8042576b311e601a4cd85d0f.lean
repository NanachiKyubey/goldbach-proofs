import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-
Exact evaluation of the major arc model integral (W = 30 model chain for
L-goldbach-beaumont-three-target-window).

The model Fs is a finite sum over arcs, so the integral over [0, 1] splits arc by arc. An arc around
a/q with 1 ≤ a < q lies inside [0, 1] once Q ≤ n, and the shift β = α - a/q turns K(α) into
Σ_j e(-(n + 2j - 2) a/q) e(-(n + 2j - 2) β). For q = 1 the arcs at 0 and 1 are half arcs, joined into
one by the periodicity e(k) = 1 for integers k. Summing over a gives the Ramanujan sums.
-/

namespace Task8042Aux

open MeasureTheory

theorem ite_eq_ind (c δ : ℝ) (f : ℝ → ℂ) :
    (fun α : ℝ => if |α - c| ≤ δ then f α else 0) = Set.indicator {α : ℝ | |α - c| ≤ δ} f := by
  funext α
  simp only [Set.indicator, Set.mem_ofPred_eq]

theorem ite_int (c δ a b : ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    IntervalIntegrable (fun α : ℝ => if |α - c| ≤ δ then f α else 0) volume a b := by
  rw [ite_eq_ind]
  have hm : MeasurableSet {α : ℝ | |α - c| ≤ δ} :=
    measurableSet_le (f := fun α : ℝ => |α - c|) (by fun_prop) measurable_const
  have hI := hf.intervalIntegrable (μ := volume) a b
  exact ⟨hI.1.indicator hm, hI.2.indicator hm⟩

theorem arc_mid (c δ : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (h0 : 0 ≤ c - δ) (h1 : c + δ ≤ 1)
    (hδ : 0 ≤ δ) :
    (∫ α in (0 : ℝ)..1, (if |α - c| ≤ δ then f α else 0)) = ∫ α in (c - δ)..(c + δ), f α := by
  have i1 := ite_int c δ 0 (c - δ) f hf
  have i2 := ite_int c δ (c - δ) (c + δ) f hf
  have i3 := ite_int c δ (c + δ) 1 f hf
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have hA : (∫ α in (0 : ℝ)..(c - δ), (if |α - c| ≤ δ then f α else 0)) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℂ))]
    · simp
    · filter_upwards [(Set.countable_singleton (c - δ)).ae_notMem volume] with α hne hα
      rw [Set.uIoc_of_le h0] at hα
      have hne' : α ≠ c - δ := by simpa using hne
      have hlt : α < c - δ := lt_of_le_of_ne hα.2 hne'
      have : ¬ |α - c| ≤ δ := by
        rw [abs_le]; intro h2; linarith [h2.1]
      simp [this]
  have hB : (∫ α in (c - δ)..(c + δ), (if |α - c| ≤ δ then f α else 0)) =
      ∫ α in (c - δ)..(c + δ), f α := by
    apply intervalIntegral.integral_congr
    intro α hα
    rw [Set.uIcc_of_le (by linarith)] at hα
    have : |α - c| ≤ δ := by rw [abs_le]; constructor <;> linarith [hα.1, hα.2]
    simp [this]
  have hC : (∫ α in (c + δ)..1, (if |α - c| ≤ δ then f α else 0)) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℂ))]
    · simp
    · refine Filter.Eventually.of_forall (fun α hα => ?_)
      rw [Set.uIoc_of_le h1] at hα
      have : ¬ |α - c| ≤ δ := by
        rw [abs_le]; intro h2; linarith [hα.1, h2.2]
      simp [this]
  rw [hA, hB, hC]
  simp

theorem arc_left (δ : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (∫ α in (0 : ℝ)..1, (if |α - 0| ≤ δ then f α else 0)) = ∫ α in (0 : ℝ)..δ, f α := by
  have i1 := ite_int 0 δ 0 δ f hf
  have i2 := ite_int 0 δ δ 1 f hf
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have hB : (∫ α in (0 : ℝ)..δ, (if |α - 0| ≤ δ then f α else 0)) = ∫ α in (0 : ℝ)..δ, f α := by
    apply intervalIntegral.integral_congr
    intro α hα
    rw [Set.uIcc_of_le hδ0] at hα
    have : |α - 0| ≤ δ := by rw [abs_le]; constructor <;> linarith [hα.1, hα.2]
    dsimp only
    rw [if_pos this]
  have hC : (∫ α in δ..(1 : ℝ), (if |α - 0| ≤ δ then f α else 0)) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℂ))]
    · simp
    · refine Filter.Eventually.of_forall (fun α hα => ?_)
      rw [Set.uIoc_of_le hδ1] at hα
      have : ¬ |α - 0| ≤ δ := by
        rw [abs_le]; intro h2; linarith [hα.1, h2.2]
      show (if |α - 0| ≤ δ then f α else 0) = 0
      rw [if_neg this]
  rw [hB, hC, add_zero]

theorem arc_right (δ : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (∫ α in (0 : ℝ)..1, (if |α - 1| ≤ δ then f α else 0)) = ∫ α in (1 - δ)..(1 : ℝ), f α := by
  have i1 := ite_int 1 δ 0 (1 - δ) f hf
  have i2 := ite_int 1 δ (1 - δ) 1 f hf
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have hA : (∫ α in (0 : ℝ)..(1 - δ), (if |α - 1| ≤ δ then f α else 0)) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℂ))]
    · simp
    · filter_upwards [(Set.countable_singleton (1 - δ)).ae_notMem volume] with α hne hα
      rw [Set.uIoc_of_le (by linarith)] at hα
      have hne' : α ≠ 1 - δ := by simpa using hne
      have hlt : α < 1 - δ := lt_of_le_of_ne hα.2 hne'
      have : ¬ |α - 1| ≤ δ := by
        rw [abs_le]; intro h2; linarith [h2.1]
      simp [this]
  have hB : (∫ α in (1 - δ)..(1 : ℝ), (if |α - 1| ≤ δ then f α else 0)) =
      ∫ α in (1 - δ)..(1 : ℝ), f α := by
    apply intervalIntegral.integral_congr
    intro α hα
    rw [Set.uIcc_of_le (by linarith)] at hα
    have : |α - 1| ≤ δ := by rw [abs_le]; constructor <;> linarith [hα.1, hα.2]
    dsimp only
    rw [if_pos this]
  rw [hA, hB, zero_add]

theorem K_shift (e : ℝ → ℂ) (hadd : ∀ x y, e (x + y) = e x * e y) (m : ℕ → ℕ) (β c : ℝ) :
    (∑ j ∈ Finset.range 3, e (-((m j : ℝ) * (β + c)))) =
      ∑ j ∈ Finset.range 3, e (-((m j : ℝ) * c)) * e (-((m j : ℝ) * β)) := by
  apply Finset.sum_congr rfl
  intro j _
  rw [← hadd]
  congr 1
  ring

theorem K_cont (e : ℝ → ℂ) (he : Continuous e) (m : ℕ → ℕ) :
    Continuous (fun t : ℝ => ∑ j ∈ Finset.range 3, e (-((m j : ℝ) * t))) := by
  apply continuous_finsetSum
  intro j _
  exact he.comp (by fun_prop)

theorem inner_eval (e : ℝ → ℂ) (he : Continuous e) (hadd : ∀ x y, e (x + y) = e x * e y)
    (m : ℕ → ℕ) (c δ : ℝ) (G : ℝ → ℂ) (hG : Continuous G) :
    (∫ β in (-δ)..δ, G β * ∑ j ∈ Finset.range 3, e (-((m j : ℝ) * (β + c)))) =
      ∑ j ∈ Finset.range 3, e (-((m j : ℝ) * c)) * ∫ β in (-δ)..δ, G β * e (-((m j : ℝ) * β)) := by
  simp_rw [K_shift e hadd m, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext β
    ring
  · intro j _
    exact (hG.mul (continuous_const.mul (he.comp (by fun_prop)))).intervalIntegrable _ _

theorem per_q (e : ℝ → ℂ) (he : Continuous e) (hadd : ∀ x y, e (x + y) = e x * e y)
    (hint : ∀ k : ℤ, e k = 1) (m : ℕ → ℕ) (q : ℕ) (hq : 1 ≤ q) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδq : δ * q ≤ 1) (G : ℝ → ℂ) (hG : Continuous G) :
    (∑ a ∈ Finset.range (q + 1) with a.Coprime q, ∫ α in (0 : ℝ)..1,
        (if |α - (a : ℝ) / q| ≤ δ then G (α - (a : ℝ) / q) *
          ∑ j ∈ Finset.range 3, e (-((m j : ℝ) * α)) else 0)) =
      ∑ j ∈ Finset.range 3, (∑ a ∈ Finset.range q with a.Coprime q, e (-((m j : ℝ) * a / q))) *
        ∫ β in (-δ)..δ, G β * e (-((m j : ℝ) * β)) := by
  have hK := K_cont e he m
  have hGK : Continuous (fun α : ℝ => G α * ∑ j ∈ Finset.range 3, e (-((m j : ℝ) * α))) :=
    hG.mul hK
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · -- q = 1
    have hq1' : q = 1 := by omega
    subst hq1'
    have hδ1 : δ ≤ 1 := by simpa using hδq
    have hs1 : (Finset.range (1 + 1)).filter (fun a => a.Coprime 1) = {0, 1} := by decide
    have hs0 : (Finset.range 1).filter (fun a => a.Coprime 1) = {0} := by decide
    rw [hs1, hs0, Finset.sum_pair (by norm_num)]
    simp only [Finset.sum_singleton, Nat.cast_zero, Nat.cast_one, div_one, mul_zero,
      neg_zero]
    have t0 : (∫ α in (0 : ℝ)..1, (if |α - 0| ≤ δ then G (α - 0) *
        ∑ j ∈ Finset.range 3, e (-((m j : ℝ) * α)) else 0)) =
        ∫ α in (0 : ℝ)..δ, G α * ∑ j ∈ Finset.range 3, e (-((m j : ℝ) * α)) := by
      have := arc_left δ (fun α => G α * ∑ j ∈ Finset.range 3, e (-((m j : ℝ) * α)))
        hGK hδ0 hδ1
      simpa using this
    have t1 : (∫ α in (0 : ℝ)..1, (if |α - 1| ≤ δ then G (α - 1) *
        ∑ j ∈ Finset.range 3, e (-((m j : ℝ) * α)) else 0)) =
        ∫ β in (-δ)..0, G β * ∑ j ∈ Finset.range 3, e (-((m j : ℝ) * β)) := by
      have hGK1 : Continuous (fun α : ℝ => G (α - 1) *
          ∑ j ∈ Finset.range 3, e (-((m j : ℝ) * α))) :=
        (hG.comp (continuous_id.sub continuous_const)).mul hK
      rw [arc_right δ _ hGK1 hδ0 hδ1]
      have hc := intervalIntegral.integral_comp_add_right
        (fun α => G (α - 1) * ∑ j ∈ Finset.range 3, e (-((m j : ℝ) * α))) (1 : ℝ) (a := -δ) (b := 0)
      simp only [neg_add_eq_sub, zero_add, add_sub_cancel_right] at hc
      rw [← hc]
      apply intervalIntegral.integral_congr
      intro β _
      simp only
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have : -((m j : ℝ) * (β + 1)) = -((m j : ℝ) * β) + ((-(m j : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [this, hadd, hint, mul_one]
    rw [t0, t1, add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hGK.intervalIntegrable _ _) (hGK.intervalIntegrable _ _)]
    have := inner_eval e he hadd m 0 δ G hG
    simp only [add_zero, mul_zero, neg_zero] at this
    rw [this]
  · -- q ≥ 2
    have hset : (Finset.range (q + 1)).filter (fun a => a.Coprime q) =
        (Finset.range q).filter (fun a => a.Coprime q) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        rcases Nat.lt_or_ge a q with h | h
        · exact h
        · have : a = q := by omega
          subst this
          rw [Nat.coprime_self] at h2
          omega
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
    rw [hset]
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hterm : ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        (∫ α in (0 : ℝ)..1, (if |α - (a : ℝ) / q| ≤ δ then G (α - (a : ℝ) / q) *
          ∑ j ∈ Finset.range 3, e (-((m j : ℝ) * α)) else 0)) =
        ∑ j ∈ Finset.range 3, e (-((m j : ℝ) * a / q)) *
          ∫ β in (-δ)..δ, G β * e (-((m j : ℝ) * β)) := by
      intro a ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
      have haq : a < q := Finset.mem_range.mp ha1
      have ha0 : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with h | h
        · subst h
          rw [Nat.coprime_zero_left] at ha2
          omega
        · exact h
      have hδ' : δ ≤ 1 / q := by rw [le_div_iff₀ hqpos]; exact hδq
      have hc0 : 1 / (q : ℝ) ≤ a / q := by
        apply div_le_div_of_nonneg_right _ hqpos.le
        exact_mod_cast ha0
      have hc1 : (a : ℝ) / q + 1 / q ≤ 1 := by
        rw [← add_div, div_le_one hqpos]
        exact_mod_cast (by omega : a + 1 ≤ q)
      have hGKc : Continuous (fun α : ℝ => G (α - (a : ℝ) / q) *
          ∑ j ∈ Finset.range 3, e (-((m j : ℝ) * α))) :=
        (hG.comp (continuous_id.sub continuous_const)).mul hK
      rw [arc_mid ((a : ℝ) / q) δ _ hGKc (by linarith) (by linarith) hδ0]
      have hc := intervalIntegral.integral_comp_add_right
        (fun α => G (α - (a : ℝ) / q) * ∑ j ∈ Finset.range 3, e (-((m j : ℝ) * α)))
        ((a : ℝ) / q) (a := -δ) (b := δ)
      rw [show (a : ℝ) / q - δ = -δ + (a : ℝ) / q by ring,
        show (a : ℝ) / q + δ = δ + (a : ℝ) / q by ring, ← hc]
      simp only [add_sub_cancel_right]
      rw [inner_eval e he hadd m ((a : ℝ) / q) δ G hG]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_div_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]

theorem E1_general (e : ℝ → ℂ) (he : Continuous e) (hadd : ∀ x y, e (x + y) = e x * e y)
    (hint : ∀ k : ℤ, e k = 1) (n : ℕ) (I : Finset ℕ) (Q : ℕ) (C : ℕ → ℂ) (hQ : Q ≤ n)
    (hn : 0 < n) :
    (∫ α in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ Finset.range (q + 1) with a.Coprime q,
        if |α - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * n) then
          ((C q * ∑ x ∈ I, e ((x : ℝ) * (α - (a : ℝ) / q))) *
            ∑ y ∈ Finset.range (n + 3), e ((y : ℝ) * (α - (a : ℝ) / q))) *
            ∑ j ∈ Finset.range 3, e (-(((n + 2 * j - 2 : ℕ) : ℝ) * α))
        else 0) =
      ∑ q ∈ Finset.Icc 1 Q, C q * ∑ j ∈ Finset.range 3,
        (∑ a ∈ Finset.range q with a.Coprime q, e (-(((n + 2 * j - 2 : ℕ) : ℝ) * a / q))) *
        ∫ β in (-((Q : ℝ) / ((q : ℝ) * n)))..((Q : ℝ) / ((q : ℝ) * n)),
          (∑ x ∈ I, e ((x : ℝ) * β)) * (∑ y ∈ Finset.range (n + 3), e ((y : ℝ) * β)) *
            e (-(((n + 2 * j - 2 : ℕ) : ℝ) * β)) := by
  have hV : ∀ (S : Finset ℕ), Continuous (fun t : ℝ => ∑ x ∈ S, e ((x : ℝ) * t)) := by
    intro S
    exact continuous_finsetSum _ (fun x _ => he.comp (continuous_const.mul continuous_id))
  have hK := K_cont e he (fun j => n + 2 * j - 2)
  have hterm : ∀ (q a : ℕ), Continuous (fun α : ℝ =>
      ((C q * ∑ x ∈ I, e ((x : ℝ) * (α - (a : ℝ) / q))) *
        ∑ y ∈ Finset.range (n + 3), e ((y : ℝ) * (α - (a : ℝ) / q))) *
        ∑ j ∈ Finset.range 3, e (-(((n + 2 * j - 2 : ℕ) : ℝ) * α))) := by
    intro q a
    exact ((continuous_const.mul ((hV I).comp (continuous_id.sub continuous_const))).mul
      ((hV _).comp (continuous_id.sub continuous_const))).mul hK
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    rw [intervalIntegral.integral_finsetSum]
    · set δ : ℝ := (Q : ℝ) / ((q : ℝ) * n) with hδ
      have hδ0 : 0 ≤ δ := by positivity
      have hδq : δ * q ≤ 1 := by
        rw [hδ, div_mul_eq_mul_div, div_le_one (by positivity)]
        have : (Q : ℝ) ≤ n := by exact_mod_cast hQ
        nlinarith
      have hG : Continuous (fun β : ℝ => (C q * ∑ x ∈ I, e ((x : ℝ) * β)) *
          ∑ y ∈ Finset.range (n + 3), e ((y : ℝ) * β)) :=
        (continuous_const.mul (hV I)).mul (hV _)
      have hp := per_q e he hadd hint (fun j => n + 2 * j - 2) q hq1 δ hδ0 hδq _ hG
      beta_reduce at hp
      rw [hp, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have h1 : (∫ β in (-δ)..δ, ((C q * ∑ x ∈ I, e ((x : ℝ) * β)) *
          ∑ y ∈ Finset.range (n + 3), e ((y : ℝ) * β)) * e (-(((n + 2 * j - 2 : ℕ) : ℝ) * β))) =
          C q * ∫ β in (-δ)..δ, (∑ x ∈ I, e ((x : ℝ) * β)) *
            (∑ y ∈ Finset.range (n + 3), e ((y : ℝ) * β)) * e (-(((n + 2 * j - 2 : ℕ) : ℝ) * β)) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext β
        ring
      rw [h1]
      ring
    · intro a _
      exact ite_int _ _ _ _ _ (hterm q a)
  · intro q _
    have := IntervalIntegrable.sum ((Finset.range (q + 1)).filter (fun a => a.Coprime q))
      (fun a _ => ite_int ((a : ℝ) / q) ((Q : ℝ) / ((q : ℝ) * n)) 0 1 _ (hterm q a))
    convert this using 1
    funext α
    simp [Finset.sum_apply]

theorem sq_add_two_le_pow (k : ℕ) (hk : 5 ≤ k) : k ^ 2 + 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    rw [h2]
    nlinarith

theorem Q_le (n : ℕ) (hn : 16 ≤ n) : Nat.log 2 (n + 2) ^ 2 ≤ n := by
  set k := Nat.log 2 (n + 2) with hk
  have h2k : 2 ^ k ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  rcases Nat.lt_or_ge k 5 with h | h
  · have : k ^ 2 ≤ 16 := by
      have : k ≤ 4 := by omega
      calc k ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left this 2
        _ = 16 := by norm_num
    omega
  · have := sq_add_two_le_pow k h
    omega

theorem cexp_cont : Continuous (fun x : ℝ => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I)) := by
  fun_prop

theorem cexp_add (x y : ℝ) :
    Complex.exp (↑((2 : ℝ) * Real.pi * (x + y)) * Complex.I) =
      Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I) *
        Complex.exp (↑((2 : ℝ) * Real.pi * y) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem cexp_int (k : ℤ) : Complex.exp (↑((2 : ℝ) * Real.pi * (k : ℝ)) * Complex.I) = 1 := by
  have : (↑((2 : ℝ) * Real.pi * (k : ℝ)) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

end Task8042Aux

open Task8042Aux in
theorem Conjectures.Cuts.Task8042576b311e601a4cd85d0f : (∃ (x1 : ℕ),   ∀ (x2 : ℕ),     x1 ≤ x2 →       have x4 : ℝ → ℂ := fun (x4 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x4) * Complex.I);       have x5 : Finset ℕ := {x5 ∈ Finset.range (x2 + (1 : ℕ)) | (3 : ℕ) * x5 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x5};       have x6 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);       have x7 : ℝ → ℂ := fun (x7 : ℝ) => ∑ x8 ∈ Finset.Icc (1 : ℕ) x6, ∑ x9 ∈ Finset.range (x8 + (1 : ℕ)) with x9.Coprime x8, if |x7 - ↑x9 / ↑x8| ≤ ↑x6 / (↑x8 * ↑x2) then ((↑(ArithmeticFunction.moebius x8) ^ (2 : ℕ) / ↑x8.totient ^ (2 : ℕ) * ∑ x10 ∈ x5, x4 (↑x10 * (x7 - ↑x9 / ↑x8))) * ∑ x10 ∈ Finset.range (x2 + (3 : ℕ)), x4 (↑x10 * (x7 - ↑x9 / ↑x8))) * ∑ x10 ∈ Finset.range (3 : ℕ), x4 (-(↑(x2 + (2 : ℕ) * x10 - (2 : ℕ)) * x7)) else (0 : ℂ);       have x8 : ℂ := ∑ x8 ∈ Finset.Icc (1 : ℕ) x6, ↑(ArithmeticFunction.moebius x8) ^ (2 : ℕ) / ↑x8.totient ^ (2 : ℕ) * ∑ x9 ∈ Finset.range (3 : ℕ), (∑ x10 ∈ Finset.range x8 with x10.Coprime x8, x4 (-(↑(x2 + (2 : ℕ) * x9 - (2 : ℕ)) * ↑x10 / ↑x8))) * ∫ (x10 : ℝ) in -(↑x6 / (↑x8 * ↑x2))..↑x6 / (↑x8 * ↑x2), ((∑ x11 ∈ x5, x4 (↑x11 * x10)) * ∑ x11 ∈ Finset.range (x2 + (3 : ℕ)), x4 (↑x11 * x10)) * x4 (-(↑(x2 + (2 : ℕ) * x9 - (2 : ℕ)) * x10));       ∫ (x9 : ℝ) in (0 : ℝ)..(1 : ℝ), x7 x9 = x8) := by
  refine ⟨16, ?_⟩
  intro n hn
  dsimp only
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℂ, e = fun x : ℝ => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I) :=
    ⟨_, rfl⟩
  have hc : Continuous e := by rw [he]; exact cexp_cont
  have ha : ∀ x y, e (x + y) = e x * e y := by intro x y; rw [he]; exact cexp_add x y
  have hi : ∀ k : ℤ, e k = 1 := by intro k; rw [he]; exact cexp_int k
  have h := E1_general e hc ha hi n
    ({p ∈ Finset.range (n + 1) | 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p} : Finset ℕ)
    (Nat.log 2 (n + 2) ^ 2)
    (fun q => (↑(ArithmeticFunction.moebius q) : ℂ) ^ 2 / (↑q.totient : ℂ) ^ 2)
    (Q_le n hn) (by omega)
  subst he
  beta_reduce at h
  exact h
