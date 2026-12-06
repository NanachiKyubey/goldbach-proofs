import ShortPrimeIntervals

namespace GoldbachBridge.GRHTransfer

open Finset ArithmeticFunction
open scoped Classical

noncomputable def mellinCentralPrimes (X : ℕ) : Finset ℕ :=
  Nat.primesLE ⌊(1/2:ℝ)*X⌋₊ \ Nat.primesLE ⌊(1/4:ℝ)*X⌋₊

theorem mellin_central_primes_lower :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, (X:ℝ)/16 ≤ (mellinCentralPrimes X).card * Real.log X := by
  obtain ⟨X₀,h⟩ := RoughReflection.prime_proportional_interval_count_lower_four
    (a := (1/4:ℝ)) (b := (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨X₀,fun X hX => ?_⟩
  change _ ≤ ((Nat.primesLE _ \ Nat.primesLE _).card : ℝ)*_
  convert h X hX using 1
  ring

theorem mellin_mem_central_primes {X p : ℕ} (hp : p ∈ mellinCentralPrimes X) :
    p.Prime ∧ (X:ℝ)/4 < p ∧ (p:ℝ) ≤ (X:ℝ)/2 := by
  obtain ⟨hr,hl⟩ := mem_sdiff.mp hp
  obtain ⟨hpr,hpi⟩ := Nat.mem_primesLE.mp hr
  have hleft : ¬ p ≤ ⌊(1/4:ℝ)*X⌋₊ := fun h => hl (Nat.mem_primesLE.mpr ⟨h,hpi⟩)
  have hr' := (Nat.le_floor_iff (by positivity : 0 ≤ (1/2:ℝ)*X)).mp hpr
  have hl' := lt_of_not_ge (fun h : (p:ℝ) ≤ (1/4:ℝ)*X => hleft (Nat.le_floor h))
  exact ⟨hpi,by linarith,by linarith⟩

noncomputable def mellinCompositeWeight (q : ℕ) : ℝ :=
  vonMangoldt q - if q.Prime then Real.log q else 0

theorem mellin_composite_weight_nonneg (q : ℕ) : 0 ≤ mellinCompositeWeight q := by
  by_cases hp : q.Prime <;> simp [mellinCompositeWeight,hp,vonMangoldt_apply_prime,vonMangoldt_nonneg]

theorem mellin_composite_weight_total (M : ℕ) :
    ∑ q ∈ Icc 0 M, mellinCompositeWeight q = Chebyshev.psi M - Chebyshev.theta M := by
  simp [mellinCompositeWeight,Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,
    sum_filter,sum_sub_distrib]

theorem mellin_psi_difference {a b : ℝ} (hab : a ≤ b) :
    Chebyshev.psi b - Chebyshev.psi a = ∑ q ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, vonMangoldt q := by
  have hs : Icc 0 ⌊a⌋₊ ⊆ Icc 0 ⌊b⌋₊ := Icc_subset_Icc_right (Nat.floor_mono hab)
  have he : Icc 0 ⌊b⌋₊ \ Icc 0 ⌊a⌋₊ = Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    ext q
    simp only [mem_sdiff,mem_Icc,zero_le,true_and,mem_Ioc,not_le]
    exact and_comm
  rw [Chebyshev.psi_eq_sum_Icc,Chebyshev.psi_eq_sum_Icc,← sum_sdiff_eq_sub hs,he]

/-- Translate the entire interval of possible partners into the target interval. -/
theorem mellin_translate_row (f : ℕ → ℝ) {X p H : ℕ} (hp : p ≤ X) :
    ∑ q ∈ Ioc (X-p) (X-p+H), f q = ∑ Y ∈ Ioc X (X+H), f (Y-p) := by
  apply sum_nbij' (fun q => q+p) (fun Y => Y-p)
  · intro q hq
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hq
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro Y hY
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hY
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro q _; omega
  · intro Y hY
    have := (mem_Ioc.mp hY).1
    omega
  · intro q _; simp

/-- For each target, different first summands see different nonprime prime powers. -/
theorem mellin_composite_row_bound (P : Finset ℕ) {Y M : ℕ} (hY : Y ≤ M)
    (hP : ∀ p ∈ P, p ≤ Y) :
    ∑ p ∈ P, mellinCompositeWeight (Y-p) ≤ Chebyshev.psi M - Chebyshev.theta M := by
  have hinj : Set.InjOn (fun p : ℕ => Y-p) (P : Set ℕ) := by
    intro p hp r hr he
    have := hP p hp
    have := hP r hr
    dsimp at he
    omega
  have sub : P.image (fun p => Y-p) ⊆ Icc 0 M := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := mem_image.mp hq
    exact mem_Icc.mpr ⟨Nat.zero_le _,(Nat.sub_le ..).trans hY⟩
  rw [← mellin_composite_weight_total,← sum_image hinj]
  exact sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => mellin_composite_weight_nonneg q)

/-- Aggregate prime-power mass in moving partner intervals converts to distinct genuine
prime representations at the respective targets, with one global prime-power error per target. -/
theorem mellin_rows_to_prime_pairs (P : Finset ℕ) {X H : ℕ} (hH : H ≤ X)
    (hP : ∀ p ∈ P, p ≤ X) :
    ∑ p ∈ P, ∑ q ∈ Ioc (X-p) (X-p+H), vonMangoldt q ≤
      (∑ Y ∈ Ioc X (X+H), ((P.filter fun p => (Y-p).Prime).card:ℝ))*Real.log (2*X) +
      (H:ℝ)*(Chebyshev.psi ((2*X:ℕ):ℝ) - Chebyshev.theta ((2*X:ℕ):ℝ)) := by
  have ht : ∀ Y ∈ Ioc X (X+H), ∑ p ∈ P, vonMangoldt (Y-p) ≤
      ((P.filter fun p => (Y-p).Prime).card:ℝ)*Real.log (2*X) +
      (Chebyshev.psi ((2*X:ℕ):ℝ) - Chebyshev.theta ((2*X:ℕ):ℝ)) := by
    intro Y hY
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hY
    have hYM : Y ≤ 2*X := by omega
    have herr := mellin_composite_row_bound P hYM (fun p hp => (hP p hp).trans hl.le)
    have hlog : (∑ p ∈ P, if (Y-p).Prime then Real.log (Y-p:ℕ) else 0) ≤
        ((P.filter fun p => (Y-p).Prime).card:ℝ)*Real.log (2*X) := by
      rw [← sum_filter]
      apply (sum_le_sum (g := fun _ => Real.log (2*X)) (fun p hp => ?_)).trans (by simp)
      have hp' := (mem_filter.mp hp).2
      apply Real.log_le_log (Nat.cast_pos.mpr hp'.pos)
      exact_mod_cast (Nat.sub_le Y p).trans hYM
    simp only [mellinCompositeWeight,sum_sub_distrib] at herr
    linarith
  calc
    _ = ∑ p ∈ P, ∑ Y ∈ Ioc X (X+H), vonMangoldt (Y-p) :=
      sum_congr rfl (fun p hp => mellin_translate_row _ (hP p hp))
    _ = ∑ Y ∈ Ioc X (X+H), ∑ p ∈ P, vonMangoldt (Y-p) := sum_comm
    _ ≤ _ := (sum_le_sum ht).trans_eq (by simp [sum_add_distrib,← sum_mul,Nat.card_Ioc,mul_sub])

end GoldbachBridge.GRHTransfer
