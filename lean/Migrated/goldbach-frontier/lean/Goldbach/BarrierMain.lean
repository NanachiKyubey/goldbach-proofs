import Goldbach.BarrierDefs

/-!
# B4: the union bound for the dilution barrier

Assuming the three inputs `barrier_weight_basic` (every `barrierWeight N σ` is an admissible mimic
with no pair at `N`), `barrier_tail` (one complex test fails for at most `4 · 6^N / N^6` choice
functions) and `barrier_char_count` (at most `M²` Dirichlet characters to moduli `1 ≤ q ≤ M`), this
file proves `BarrierStatement` (Plan, "Proof of Theorem B").

The tests are the `(q, χ, y)` with `1 ≤ q ≤ N²`, `χ` a character mod `q`, `y ≤ N` (at most
`N⁴ (N+1)` of them) and the `(k, y)` with `k ≤ N³`, `y ≤ N` (`(N³+1)(N+1)` of them).  Each fails for
at most `4 · 6^N / N^6` choice functions, so at most `4 (N+1)(N⁴+N³+1) · 6^N / N^6 < 6^N` choice
functions are bad for some test (`N ≥ 17`), and a good one exists.
-/

namespace Goldbach

open Finset
open scoped Classical

namespace BarrierMain

/-! ## Elementary facts about the tests and the numerics -/

/-- `‖e x‖ = 1`. -/
lemma norm_e_eq_one (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : (2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- A Dirichlet-character test is bounded by `1`. -/
lemma norm_charTest_le_one (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖charTest q χ n‖ ≤ 1 :=
  DirichletCharacter.norm_le_one χ _

/-- An additive test is bounded by `1`. -/
lemma norm_expTest_le_one (N k n : ℕ) : ‖expTest N k n‖ ≤ 1 := by
  unfold expTest
  exact (norm_e_eq_one _).le

/-- `4 (N+1)(N⁴+N³+1) < N⁶` for `N ≥ 17`. -/
lemma poly_lt (N : ℕ) (hN : 17 ≤ N) :
    4 * (((N : ℝ) + 1) * ((N : ℝ) ^ 4 + (N : ℝ) ^ 3 + 1)) < (N : ℝ) ^ 6 := by
  have hx : (17 : ℝ) ≤ N := by exact_mod_cast hN
  generalize (N : ℝ) = x at hx ⊢
  have h1 : 0 < x := by linarith
  have h2 : x ^ 3 ≤ x ^ 4 := by
    have h : x ^ 4 = x ^ 3 * x := by ring
    nlinarith [pow_pos h1 3]
  have h3 : 1 ≤ x ^ 4 := one_le_pow₀ (by linarith)
  have h4 : x ^ 4 + x ^ 3 + 1 ≤ 3 * x ^ 4 := by linarith
  have h5 : 12 * (x + 1) < x ^ 2 := by nlinarith [mul_nonneg h1.le (sub_nonneg.2 hx)]
  have h6 : 0 < x ^ 4 := pow_pos h1 4
  calc 4 * ((x + 1) * (x ^ 4 + x ^ 3 + 1)) ≤ 4 * ((x + 1) * (3 * x ^ 4)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left h4 (by linarith)
    _ = (12 * (x + 1)) * x ^ 4 := by ring
    _ < x ^ 2 * x ^ 4 := mul_lt_mul_of_pos_right h5 h6
    _ = x ^ 6 := by ring

/-- Union bound for a finite union with a family of bounds. -/
lemma card_biUnion_le_sum {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : ι → Finset κ)
    (ε : ι → ℝ) (h : ∀ i ∈ s, ((t i).card : ℝ) ≤ ε i) :
    ((s.biUnion t).card : ℝ) ≤ ∑ i ∈ s, ε i := by
  calc ((s.biUnion t).card : ℝ) ≤ ((∑ i ∈ s, (t i).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ i ∈ s, ((t i).card : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ i ∈ s, ε i := Finset.sum_le_sum h

/-! ## The bad sets -/

noncomputable section

/-- The choice functions failing the test `c` at height `y`. -/
def bad (N : ℕ) (c : ℕ → ℂ) (y : ℕ) : Finset (Fin N → Fin 6) :=
  univ.filter fun σ : Fin N → Fin 6 => barrierBound N y < ‖barrierDev (barrierWeight N σ) c y‖

lemma mem_bad {N : ℕ} {c : ℕ → ℂ} {y : ℕ} {σ : Fin N → Fin 6} :
    σ ∈ bad N c y ↔ barrierBound N y < ‖barrierDev (barrierWeight N σ) c y‖ := by
  simp [bad]

/-- All Dirichlet characters mod `q`, as a `Finset` (`∅` in the infinite case `q = 0`). -/
def chars (q : ℕ) : Finset (DirichletCharacter ℂ q) :=
  if h : Finite (DirichletCharacter ℂ q) then @Finset.univ _ (@Fintype.ofFinite _ h) else ∅

lemma finite_chars {q : ℕ} (hq : 1 ≤ q) : Finite (DirichletCharacter ℂ q) := by
  have : NeZero q := ⟨Nat.one_le_iff_ne_zero.1 hq⟩
  infer_instance

lemma mem_chars {q : ℕ} (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) : χ ∈ chars q := by
  unfold chars
  rw [dif_pos (finite_chars hq)]
  exact Finset.mem_univ _

lemma card_chars {q : ℕ} (hq : 1 ≤ q) :
    (chars q).card = Nat.card (DirichletCharacter ℂ q) := by
  have h := finite_chars hq
  unfold chars
  rw [dif_pos h]
  rw [@Nat.card_eq_fintype_card _ (@Fintype.ofFinite _ h)]
  exact Finset.card_univ

/-- The choice functions failing some character test (`1 ≤ q ≤ N²`, `χ` mod `q`, `y ≤ N`). -/
def charBad (N : ℕ) : Finset (Fin N → Fin 6) :=
  (Icc 1 (N ^ 2)).biUnion fun q =>
    (chars q).biUnion fun χ => (range (N + 1)).biUnion fun y => bad N (charTest q χ) y

/-- The choice functions failing some additive test (`k ≤ N³`, `y ≤ N`). -/
def expBad (N : ℕ) : Finset (Fin N → Fin 6) :=
  (range (N ^ 3 + 1)).biUnion fun k =>
    (range (N + 1)).biUnion fun y => bad N (expTest N k) y

/-! ## Counting the bad choice functions -/

/-- For one test, all heights `y ≤ N` together. -/
lemma card_inner (N : ℕ) (c : ℕ → ℂ) (ε : ℝ) (h : ∀ y ≤ N, ((bad N c y).card : ℝ) ≤ ε) :
    (((range (N + 1)).biUnion fun y => bad N c y).card : ℝ) ≤ ((N : ℝ) + 1) * ε := by
  have := card_biUnion_le_sum (range (N + 1)) (fun y => bad N c y) (fun _ => ε)
    (fun y hy => h y (Nat.lt_succ_iff.1 (Finset.mem_range.1 hy)))
  refine this.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

lemma card_charBad (hT : barrier_tail) (hC : barrier_char_count) (N : ℕ) (hN : 2 ≤ N) :
    ((charBad N).card : ℝ) ≤
      ((N : ℝ) ^ 2) ^ 2 * (((N : ℝ) + 1) * (4 * (6 : ℝ) ^ N / (N : ℝ) ^ 6)) := by
  have hε0 : (0 : ℝ) ≤ 4 * (6 : ℝ) ^ N / (N : ℝ) ^ 6 := by positivity
  have hbad : ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q, ∀ y ≤ N,
      ((bad N (charTest q χ) y).card : ℝ) ≤ 4 * (6 : ℝ) ^ N / (N : ℝ) ^ 6 := fun q χ y hy =>
    hT N hN (charTest q χ) (norm_charTest_le_one q χ) y hy
  calc ((charBad N).card : ℝ)
      ≤ ∑ q ∈ Icc 1 (N ^ 2),
          ((chars q).card : ℝ) * (((N : ℝ) + 1) * (4 * (6 : ℝ) ^ N / (N : ℝ) ^ 6)) := by
        unfold charBad
        refine card_biUnion_le_sum (Icc 1 (N ^ 2)) _ _ ?_
        intro q _
        have := card_biUnion_le_sum (chars q)
          (fun χ => (range (N + 1)).biUnion fun y => bad N (charTest q χ) y)
          (fun _ => ((N : ℝ) + 1) * (4 * (6 : ℝ) ^ N / (N : ℝ) ^ 6))
          (fun χ _ => card_inner N (charTest q χ) _ (hbad q χ))
        refine this.trans (le_of_eq ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (∑ q ∈ Icc 1 (N ^ 2), ((chars q).card : ℝ)) *
          (((N : ℝ) + 1) * (4 * (6 : ℝ) ^ N / (N : ℝ) ^ 6)) := by rw [Finset.sum_mul]
    _ ≤ ((N : ℝ) ^ 2) ^ 2 * (((N : ℝ) + 1) * (4 * (6 : ℝ) ^ N / (N : ℝ) ^ 6)) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) hε0)
        have h1 : ∑ q ∈ Icc 1 (N ^ 2), (chars q).card ≤ (N ^ 2) ^ 2 := by
          calc ∑ q ∈ Icc 1 (N ^ 2), (chars q).card
              = ∑ q ∈ Icc 1 (N ^ 2), Nat.card (DirichletCharacter ℂ q) :=
                Finset.sum_congr rfl (fun q hq => card_chars (Finset.mem_Icc.1 hq).1)
            _ ≤ (N ^ 2) ^ 2 := hC (N ^ 2)
        exact_mod_cast h1

lemma card_expBad (hT : barrier_tail) (N : ℕ) (hN : 2 ≤ N) :
    ((expBad N).card : ℝ) ≤
      ((N : ℝ) ^ 3 + 1) * (((N : ℝ) + 1) * (4 * (6 : ℝ) ^ N / (N : ℝ) ^ 6)) := by
  have := card_biUnion_le_sum (range (N ^ 3 + 1))
    (fun k => (range (N + 1)).biUnion fun y => bad N (expTest N k) y)
    (fun _ => ((N : ℝ) + 1) * (4 * (6 : ℝ) ^ N / (N : ℝ) ^ 6))
    (fun k _ => card_inner N (expTest N k) _
      (fun y hy => hT N hN (expTest N k) (norm_expTest_le_one N k) y hy))
  unfold expBad
  refine this.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

end

end BarrierMain

/-! ## The union bound -/

/-- **B4.** The union bound: fewer than `6^N` choice functions are bad for some test, so a good one
exists, and its weight is the required `w`. -/
theorem barrier_main_of (hW : barrier_weight_basic) (hT : barrier_tail)
    (hC : barrier_char_count) : BarrierStatement := by
  unfold BarrierStatement
  intro N hN
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h6 : (0 : ℝ) < (6 : ℝ) ^ N := by positivity
  have hN6 : (0 : ℝ) < (N : ℝ) ^ 6 := by positivity
  -- the number of choice functions bad for some test is less than `6 ^ N`
  have hcard : (((BarrierMain.charBad N) ∪ (BarrierMain.expBad N)).card : ℝ) < (6 : ℝ) ^ N := by
    have h1 := BarrierMain.card_charBad hT hC N hN2
    have h2 := BarrierMain.card_expBad hT N hN2
    have h3 : (((BarrierMain.charBad N) ∪ (BarrierMain.expBad N)).card : ℝ) ≤
        (BarrierMain.charBad N).card + (BarrierMain.expBad N).card := by
      exact_mod_cast Finset.card_union_le _ _
    have hpoly := BarrierMain.poly_lt N hN
    calc (((BarrierMain.charBad N) ∪ (BarrierMain.expBad N)).card : ℝ)
        ≤ ((N : ℝ) ^ 2) ^ 2 * (((N : ℝ) + 1) * (4 * (6 : ℝ) ^ N / (N : ℝ) ^ 6)) +
          ((N : ℝ) ^ 3 + 1) * (((N : ℝ) + 1) * (4 * (6 : ℝ) ^ N / (N : ℝ) ^ 6)) := by
          linarith
      _ = (4 * (((N : ℝ) + 1) * ((N : ℝ) ^ 4 + (N : ℝ) ^ 3 + 1)) / (N : ℝ) ^ 6) *
            (6 : ℝ) ^ N := by ring
      _ < 1 * (6 : ℝ) ^ N := by
          apply mul_lt_mul_of_pos_right _ h6
          rw [div_lt_one hN6]
          exact hpoly
      _ = (6 : ℝ) ^ N := one_mul _
  -- a good choice function
  obtain ⟨σ, -, hσ⟩ : ∃ σ : Fin N → Fin 6, σ ∈ (univ : Finset (Fin N → Fin 6)) ∧
      σ ∉ BarrierMain.charBad N ∪ BarrierMain.expBad N := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    have hΩ : Fintype.card (Fin N → Fin 6) = 6 ^ N := by simp
    rw [Finset.card_univ, hΩ]
    exact_mod_cast hcard
  refine ⟨barrierWeight N σ, hW N σ, ?_, ?_⟩
  · intro q hq1 hq2 χ y hy
    by_contra hlt
    have hlt' := not_le.1 hlt
    apply hσ
    apply Finset.mem_union_left
    unfold BarrierMain.charBad
    rw [Finset.mem_biUnion]
    refine ⟨q, Finset.mem_Icc.2 ⟨hq1, hq2⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨χ, BarrierMain.mem_chars hq1 χ, ?_⟩
    rw [Finset.mem_biUnion]
    exact ⟨y, Finset.mem_range.2 (Nat.lt_succ_of_le hy), BarrierMain.mem_bad.2 hlt'⟩
  · intro k hk y hy
    by_contra hlt
    have hlt' := not_le.1 hlt
    apply hσ
    apply Finset.mem_union_right
    unfold BarrierMain.expBad
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), ?_⟩
    rw [Finset.mem_biUnion]
    exact ⟨y, Finset.mem_range.2 (Nat.lt_succ_of_le hy), BarrierMain.mem_bad.2 hlt'⟩

end Goldbach
