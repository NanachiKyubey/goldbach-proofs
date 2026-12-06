import Goldbach.Linnik4Defs
import Goldbach.LinnikAssemblyAuxExpansion

/-!
# Module 4H, part 2: the positive part of the design is dominated by the four-power count

For `v ≥ 0` the ordered four-tuples of exponents split by the parities of their entries:
`Σ_t v(N - Σ 2^{tᵢ}) = P₀₄ + 4 P₁₃ + 6 P₂₂ + 4 P₃₁ + P₄₀`, where `P_{j,4-j}` is the pattern count
with `j` even and `4 - j` odd exponents (multilinearity in the four exponent sets and symmetry
of the sum). The five positive coefficients of `designK4` are at most `C(4, j)` (also after
the mirror), the subtracted patterns are nonnegative counts, and `0 ≤ W ≤ 6/5` gives
`Λ_W ∗ Λ_W ≤ (36/25) Λ ∗ Λ` at every target `n ≤ N`.
-/

namespace Goldbach

open Finset Linnik Linnik4

noncomputable section

namespace Linnik4Assembly

/-! ## Peeling one exponent off a tuple -/

lemma sum_cons_fun {β M : Type*} [Fintype β] [AddCommMonoid M] (k : ℕ)
    (H : (Fin (k + 1) → β) → M) :
    ∑ p, H p = ∑ x, ∑ p : Fin k → β, H (Fin.cons x p) := by
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => β).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_fin_zero_fun {β M : Type*} [Fintype β] [AddCommMonoid M] (H : (Fin 0 → β) → M) :
    ∑ p, H p = H Fin.elim0 := by
  rw [Fintype.sum_unique]
  congr 1

lemma powS_cons {k : ℕ} {s : Finset ℕ} (x : s) (p : Fin k → s) :
    powS (Fin.cons x p : Fin (k + 1) → s) = 2 ^ (x : ℕ) + powS p := by
  unfold powS
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma powS_zero {s : Finset ℕ} (p : Fin 0 → s) : powS p = 0 := by
  simp [powS]

/-- Four nested sums over the subtypes of four exponent sets. -/
def Q4 (F : ℕ → ℝ) (s₁ s₂ s₃ s₄ : Finset ℕ) : ℝ :=
  ∑ a : s₁, ∑ b : s₂, ∑ c : s₃, ∑ d : s₄,
    F (2 ^ (a : ℕ) + (2 ^ (b : ℕ) + (2 ^ (c : ℕ) + 2 ^ (d : ℕ))))

lemma tuple_sum_eq_Q4 (F : ℕ → ℝ) (s₁ s₂ : Finset ℕ) (j : ℕ) :
    (j = 0 → ∑ pe : Fin 0 → s₁, ∑ po : Fin 4 → s₂, F (powS pe + powS po) = Q4 F s₂ s₂ s₂ s₂) ∧
    (j = 1 → ∑ pe : Fin 1 → s₁, ∑ po : Fin 3 → s₂, F (powS pe + powS po) = Q4 F s₁ s₂ s₂ s₂) ∧
    (j = 2 → ∑ pe : Fin 2 → s₁, ∑ po : Fin 2 → s₂, F (powS pe + powS po) = Q4 F s₁ s₁ s₂ s₂) ∧
    (j = 3 → ∑ pe : Fin 3 → s₁, ∑ po : Fin 1 → s₂, F (powS pe + powS po) = Q4 F s₁ s₁ s₁ s₂) ∧
    (j = 4 → ∑ pe : Fin 4 → s₁, ∑ po : Fin 0 → s₂, F (powS pe + powS po) = Q4 F s₁ s₁ s₁ s₁) := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
  · simp only [sum_cons_fun, sum_fin_zero_fun, powS_cons, powS_zero, add_zero, zero_add,
      add_assoc]
    rfl

/-! ## Splitting an exponent set by parity -/

lemma sum_sub_EO (l : ℕ) (f : ℕ → ℝ) :
    ∑ a : Icc 1 l, f a = ∑ a : evens l, f a + ∑ a : odds l, f a := by
  rw [Finset.sum_coe_sort (Icc 1 l) f, Finset.sum_coe_sort (evens l) f,
    Finset.sum_coe_sort (odds l) f]
  unfold evens odds
  have h := Finset.sum_filter_add_sum_filter_not (Icc 1 l) (fun ν => Even ν) f
  simp only [Nat.not_even_iff_odd] at h
  exact h.symm

lemma Q4_split1 (F : ℕ → ℝ) (l : ℕ) (s₂ s₃ s₄ : Finset ℕ) :
    Q4 F (Icc 1 l) s₂ s₃ s₄ = Q4 F (evens l) s₂ s₃ s₄ + Q4 F (odds l) s₂ s₃ s₄ :=
  sum_sub_EO l (fun x => ∑ b : s₂, ∑ c : s₃, ∑ d : s₄,
    F (2 ^ x + (2 ^ (b : ℕ) + (2 ^ (c : ℕ) + 2 ^ (d : ℕ)))))

lemma Q4_split2 (F : ℕ → ℝ) (l : ℕ) (s₁ s₃ s₄ : Finset ℕ) :
    Q4 F s₁ (Icc 1 l) s₃ s₄ = Q4 F s₁ (evens l) s₃ s₄ + Q4 F s₁ (odds l) s₃ s₄ := by
  unfold Q4
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  exact sum_sub_EO l (fun x => ∑ c : s₃, ∑ d : s₄,
    F (2 ^ (a : ℕ) + (2 ^ x + (2 ^ (c : ℕ) + 2 ^ (d : ℕ)))))

lemma Q4_split3 (F : ℕ → ℝ) (l : ℕ) (s₁ s₂ s₄ : Finset ℕ) :
    Q4 F s₁ s₂ (Icc 1 l) s₄ = Q4 F s₁ s₂ (evens l) s₄ + Q4 F s₁ s₂ (odds l) s₄ := by
  unfold Q4
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  exact sum_sub_EO l (fun x => ∑ d : s₄,
    F (2 ^ (a : ℕ) + (2 ^ (b : ℕ) + (2 ^ x + 2 ^ (d : ℕ)))))

lemma Q4_split4 (F : ℕ → ℝ) (l : ℕ) (s₁ s₂ s₃ : Finset ℕ) :
    Q4 F s₁ s₂ s₃ (Icc 1 l) = Q4 F s₁ s₂ s₃ (evens l) + Q4 F s₁ s₂ s₃ (odds l) := by
  unfold Q4
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  exact sum_sub_EO l (fun x => F (2 ^ (a : ℕ) + (2 ^ (b : ℕ) + (2 ^ (c : ℕ) + 2 ^ x))))

/-! ## Symmetry -/

lemma Q4_swap12 (F : ℕ → ℝ) (s₁ s₂ s₃ s₄ : Finset ℕ) :
    Q4 F s₁ s₂ s₃ s₄ = Q4 F s₂ s₁ s₃ s₄ := by
  unfold Q4
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => ?_
  congr 1
  ring

lemma Q4_swap23 (F : ℕ → ℝ) (s₁ s₂ s₃ s₄ : Finset ℕ) :
    Q4 F s₁ s₂ s₃ s₄ = Q4 F s₁ s₃ s₂ s₄ := by
  unfold Q4
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  congr 1
  ring

lemma Q4_swap34 (F : ℕ → ℝ) (s₁ s₂ s₃ s₄ : Finset ℕ) :
    Q4 F s₁ s₂ s₃ s₄ = Q4 F s₁ s₂ s₄ s₃ := by
  unfold Q4
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
  congr 1
  ring

/-- The multinomial identity for one parity split of four ordered exponents. -/
lemma Q4_expand (F : ℕ → ℝ) (l : ℕ) :
    Q4 F (Icc 1 l) (Icc 1 l) (Icc 1 l) (Icc 1 l) =
      Q4 F (odds l) (odds l) (odds l) (odds l) +
      4 * Q4 F (evens l) (odds l) (odds l) (odds l) +
      6 * Q4 F (evens l) (evens l) (odds l) (odds l) +
      4 * Q4 F (evens l) (evens l) (evens l) (odds l) +
      Q4 F (evens l) (evens l) (evens l) (evens l) := by
  set E := evens l
  set O := odds l
  rw [Q4_split1, Q4_split2, Q4_split2, Q4_split3, Q4_split3, Q4_split3, Q4_split3,
    Q4_split4, Q4_split4, Q4_split4, Q4_split4, Q4_split4, Q4_split4, Q4_split4, Q4_split4]
  have h1 := Q4_swap34 F E E O E
  have h2 := Q4_swap34 F E O O E
  have h3 := Q4_swap34 F O O O E
  have h4 := Q4_swap34 F O E O E
  have h5 := Q4_swap23 F E O E E
  have h6 := Q4_swap23 F E O E O
  have h7 := Q4_swap23 F O O E O
  have h8 := Q4_swap23 F O O E E
  have h9 := Q4_swap12 F O E E E
  have h10 := Q4_swap12 F O E E O
  have h11 := Q4_swap12 F O E O O
  have h12 := Q4_swap12 F O E O E
  linarith

/-! ## The four-power count as a `Q4` -/

/-- `x ↦ x + 1` from `Fin l` onto the exponents `[1, l]`. -/
def finIcc (l : ℕ) : Fin l ≃ (Icc 1 l : Finset ℕ) where
  toFun x := ⟨x.val + 1, by simp only [mem_Icc]; omega⟩
  invFun a := ⟨a.val - 1, by have := (mem_Icc.mp a.2); omega⟩
  left_inv x := by ext; simp
  right_inv a := by ext; have := (mem_Icc.mp a.2); simp only; omega

lemma tuples_eq_Q4 (F : ℕ → ℝ) (l : ℕ) :
    ∑ t : Fin 4 → Fin l, F (powSum t) = Q4 F (Icc 1 l) (Icc 1 l) (Icc 1 l) (Icc 1 l) := by
  have h : ∑ t : Fin 4 → Fin l, F (powSum t) =
      ∑ p : Fin 4 → (Icc 1 l : Finset ℕ), F (powS p) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin 4)) (finIcc l)) _ _
      (fun t => ?_)
    congr 1
  rw [h]
  have h2 := (tuple_sum_eq_Q4 F (Icc 1 l) (Icc 1 l) 4).2.2.2.2 rfl
  rw [← h2]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_fin_zero_fun, powS_zero, add_zero]

/-! ## Positivity and the weights -/

lemma wt_le {κ : ℝ} (hκ : |κ| ≤ 1 / 5) (n : ℕ) : 0 ≤ wt κ n ∧ wt κ n ≤ 6 / 5 := by
  have h := abs_le.mp hκ
  unfold wt
  split_ifs <;> constructor <;> linarith

lemma pat_vMW_eq (κ : ℝ) (N n : ℕ) :
    pat (vMW κ) (vMW κ) N n = ∑ m ∈ (Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N),
      wt κ m * wt κ (n - m) * (ArithmeticFunction.vonMangoldt m *
        ArithmeticFunction.vonMangoldt (n - m)) := by
  unfold pat addCount
  rw [Complex.re_sum]
  refine sum_congr rfl fun m _ => ?_
  unfold vMW vM
  rw [show (wt κ m : ℂ) * ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
      ((wt κ (n - m) : ℂ) * ((ArithmeticFunction.vonMangoldt (n - m) : ℝ) : ℂ)) =
      ((wt κ m * wt κ (n - m) * (ArithmeticFunction.vonMangoldt m *
        ArithmeticFunction.vonMangoldt (n - m)) : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

lemma pat_vMW_nonneg {κ : ℝ} (hκ : |κ| ≤ 1 / 5) (N n : ℕ) : 0 ≤ pat (vMW κ) (vMW κ) N n := by
  rw [pat_vMW_eq]
  refine sum_nonneg fun m _ => ?_
  exact mul_nonneg (mul_nonneg (wt_le hκ m).1 (wt_le hκ _).1)
    (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)

lemma pat_vMW_le {κ : ℝ} (hκ : |κ| ≤ 1 / 5) {N n : ℕ} (hn : n ≤ N) :
    pat (vMW κ) (vMW κ) N n ≤ 36 / 25 * goldbachR n := by
  rw [pat_vMW_eq]
  have hset : (Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N) = Icc 1 (n - 1) := by
    ext m
    simp only [mem_filter, mem_Icc]
    omega
  rw [hset]
  unfold goldbachR
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  have h1 := wt_le hκ m
  have h2 := wt_le hκ (n - m)
  have hΛ := mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := m))
    (ArithmeticFunction.vonMangoldt_nonneg (n := n - m))
  have hw : wt κ m * wt κ (n - m) ≤ 36 / 25 := by nlinarith
  exact mul_le_mul_of_nonneg_right hw hΛ

lemma patCount_nonneg {N : ℕ} {m : Mono} {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) :
    0 ≤ patCount N m v := by
  unfold patCount
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => hv _

/-- A pattern without added powers. -/
lemma patCount_sub (N a b : ℕ) (v : ℕ → ℝ) :
    patCount N ⟨a, b, 0, 0⟩ v = ∑ pe : Fin a → evens (ell N), ∑ po : Fin b → odds (ell N),
      v (N - (powS pe + powS po)) := by
  unfold patCount
  dsimp only
  refine sum_congr rfl fun pe _ => sum_congr rfl fun po _ => ?_
  rw [sum_fin_zero_fun, sum_fin_zero_fun, powS_zero, powS_zero, add_zero, add_zero]

/-- The five positive patterns with coefficients at most `C(4, j)`. -/
lemma positive_le {N : ℕ} {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) {c₀ c₁ c₂ c₃ c₄ : ℝ}
    (h₀ : c₀ ≤ 1) (h₁ : c₁ ≤ 4) (h₂ : c₂ ≤ 6) (h₃ : c₃ ≤ 4) (h₄ : c₄ ≤ 1) :
    c₀ * patCount N ⟨0, 4, 0, 0⟩ v + c₁ * patCount N ⟨1, 3, 0, 0⟩ v +
      c₂ * patCount N ⟨2, 2, 0, 0⟩ v + c₃ * patCount N ⟨3, 1, 0, 0⟩ v +
      c₄ * patCount N ⟨4, 0, 0, 0⟩ v ≤ ∑ t : Fin 4 → Fin (ell N), v (N - powSum t) := by
  set F : ℕ → ℝ := fun s => v (N - s) with hF
  have hF0 : ∀ s, 0 ≤ F s := fun s => hv _
  have hQ0 : ∀ s₁ s₂ s₃ s₄, 0 ≤ Q4 F s₁ s₂ s₃ s₄ := fun _ _ _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hF0 _
  have e := tuple_sum_eq_Q4 F (evens (ell N)) (odds (ell N))
  have p0 : patCount N ⟨0, 4, 0, 0⟩ v = Q4 F (odds (ell N)) (odds (ell N)) (odds (ell N))
      (odds (ell N)) := by rw [patCount_sub, ← (e 0).1 rfl]
  have p1 : patCount N ⟨1, 3, 0, 0⟩ v = Q4 F (evens (ell N)) (odds (ell N)) (odds (ell N))
      (odds (ell N)) := by rw [patCount_sub, ← (e 1).2.1 rfl]
  have p2 : patCount N ⟨2, 2, 0, 0⟩ v = Q4 F (evens (ell N)) (evens (ell N)) (odds (ell N))
      (odds (ell N)) := by rw [patCount_sub, ← (e 2).2.2.1 rfl]
  have p3 : patCount N ⟨3, 1, 0, 0⟩ v = Q4 F (evens (ell N)) (evens (ell N)) (evens (ell N))
      (odds (ell N)) := by rw [patCount_sub, ← (e 3).2.2.2.1 rfl]
  have p4 : patCount N ⟨4, 0, 0, 0⟩ v = Q4 F (evens (ell N)) (evens (ell N)) (evens (ell N))
      (evens (ell N)) := by rw [patCount_sub, ← (e 4).2.2.2.2 rfl]
  have htot : ∑ t : Fin 4 → Fin (ell N), v (N - powSum t) =
      Q4 F (Icc 1 (ell N)) (Icc 1 (ell N)) (Icc 1 (ell N)) (Icc 1 (ell N)) :=
    tuples_eq_Q4 F (ell N)
  rw [p0, p1, p2, p3, p4, htot, Q4_expand]
  have a0 := hQ0 (odds (ell N)) (odds (ell N)) (odds (ell N)) (odds (ell N))
  have a1 := hQ0 (evens (ell N)) (odds (ell N)) (odds (ell N)) (odds (ell N))
  have a2 := hQ0 (evens (ell N)) (evens (ell N)) (odds (ell N)) (odds (ell N))
  have a3 := hQ0 (evens (ell N)) (evens (ell N)) (evens (ell N)) (odds (ell N))
  have a4 := hQ0 (evens (ell N)) (evens (ell N)) (evens (ell N)) (evens (ell N))
  nlinarith [mul_le_mul_of_nonneg_right h₀ a0, mul_le_mul_of_nonneg_right h₁ a1,
    mul_le_mul_of_nonneg_right h₂ a2, mul_le_mul_of_nonneg_right h₃ a3,
    mul_le_mul_of_nonneg_right h₄ a4]

lemma signedPat_append (A B : Design) (N : ℕ) (v : ℕ → ℝ) :
    signedPat (A ++ B) N v = signedPat A N v + signedPat B N v := by
  unfold signedPat
  rw [List.map_append, List.sum_append]

lemma signedPat_nonpos {N : ℕ} {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) (B : Design)
    (hB : ∀ mc ∈ B, mc.2 ≤ 0) : signedPat B N v ≤ 0 := by
  induction B with
  | nil => simp [signedPat]
  | cons mc B ih =>
    have h1 : mc.2 ≤ 0 := hB mc List.mem_cons_self
    have h2 := ih (fun mc' h => hB mc' (List.mem_cons_of_mem _ h))
    simp only [signedPat, List.map_cons, List.sum_cons] at h2 ⊢
    have h3 : mc.2 * (ell N : ℝ) ^ (4 - mc.1.deg) * patCount N mc.1 v ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 (by positivity))
        (patCount_nonneg hv)
    linarith

def posK4 : Design :=
  [(⟨0, 4, 0, 0⟩, 1), (⟨1, 3, 0, 0⟩, 529031/250000), (⟨2, 2, 0, 0⟩, 219937/50000),
   (⟨3, 1, 0, 0⟩, 191671/50000), (⟨4, 0, 0, 0⟩, 140199/200000)]

def negK4 : Design :=
  [(⟨3, 0, 0, 0⟩, -(152351/1000000)), (⟨2, 1, 0, 0⟩, -(41547/100000)),
   (⟨1, 2, 0, 0⟩, -(5529/12500)), (⟨0, 3, 0, 0⟩, -(144383/1000000)),
   (⟨2, 0, 0, 0⟩, -(27197/1000000)), (⟨1, 1, 0, 0⟩, -(30407/1000000)),
   (⟨0, 2, 0, 0⟩, -(6171/1000000)), (⟨1, 0, 1, 0⟩, -(1571/500000)),
   (⟨1, 0, 0, 1⟩, -(5017/1000000)), (⟨0, 1, 0, 1⟩, -(103/50000))]

lemma designK4_split : designK4 = posK4 ++ negK4 := rfl

lemma mirror_append (A B : Design) : mirror (A ++ B) = mirror A ++ mirror B := by
  unfold mirror
  rw [List.map_append]

lemma negK4_nonpos : ∀ mc ∈ negK4, mc.2 ≤ 0 := by
  intro mc h
  simp only [negK4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma mirror_negK4_nonpos : ∀ mc ∈ mirror negK4, mc.2 ≤ 0 := by
  intro mc h
  unfold mirror at h
  obtain ⟨mc', hmc', rfl⟩ := List.mem_map.mp h
  exact negK4_nonpos mc' hmc'

/-- The signed count of the frozen design and of its mirror is at most the full count of
ordered four-tuples. -/
lemma signedPat_le_tuples {N : ℕ} {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) (D : Design)
    (hD : D = designK4 ∨ D = mirror designK4) :
    signedPat D N v ≤ ∑ t : Fin 4 → Fin (ell N), v (N - powSum t) := by
  rcases hD with rfl | rfl
  · rw [designK4_split, signedPat_append]
    have hneg := signedPat_nonpos (N := N) hv negK4 negK4_nonpos
    have hpos := positive_le (N := N) hv (c₀ := 1) (c₁ := 529031/250000) (c₂ := 219937/50000)
      (c₃ := 191671/50000) (c₄ := 140199/200000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hP : signedPat posK4 N v = 1 * patCount N ⟨0, 4, 0, 0⟩ v +
        529031/250000 * patCount N ⟨1, 3, 0, 0⟩ v + 219937/50000 * patCount N ⟨2, 2, 0, 0⟩ v +
        191671/50000 * patCount N ⟨3, 1, 0, 0⟩ v + 140199/200000 * patCount N ⟨4, 0, 0, 0⟩ v := by
      simp only [signedPat, posK4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Mono.deg, Nat.reduceAdd, Nat.sub_self, pow_zero, mul_one]
      ring
    linarith
  · rw [designK4_split, mirror_append, signedPat_append]
    have hneg := signedPat_nonpos (N := N) hv (mirror negK4) mirror_negK4_nonpos
    have hpos := positive_le (N := N) hv (c₀ := 140199/200000) (c₁ := 191671/50000)
      (c₂ := 219937/50000) (c₃ := 529031/250000) (c₄ := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have hP : signedPat (mirror posK4) N v = 1 * patCount N ⟨4, 0, 0, 0⟩ v +
        529031/250000 * patCount N ⟨3, 1, 0, 0⟩ v + 219937/50000 * patCount N ⟨2, 2, 0, 0⟩ v +
        191671/50000 * patCount N ⟨1, 3, 0, 0⟩ v + 140199/200000 * patCount N ⟨0, 4, 0, 0⟩ v := by
      simp only [signedPat, mirror, posK4, Mono.swap, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Mono.deg, Nat.reduceAdd, Nat.sub_self, pow_zero, mul_one]
      ring
    linarith

lemma kapOf_abs (N : ℕ) : |kapOf N| ≤ 1 / 5 := by
  unfold kapOf kap
  split_ifs <;> norm_num [abs_of_pos, abs_of_neg]

end Linnik4Assembly

open Linnik4Assembly

/-- The weighted signed count is at most `36/25` times the four-power Mangoldt count. -/
theorem lk4_count_le_of : lk4_count_le := by
  intro N _
  have hκ := kapOf_abs N
  have hv : ∀ n, 0 ≤ pat (vMW (kapOf N)) (vMW (kapOf N)) N n := pat_vMW_nonneg hκ N
  have hD : designOf N = designK4 ∨ designOf N = mirror designK4 := by
    unfold designOf
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  unfold TW
  refine (signedPat_le_tuples hv _ hD).trans ?_
  unfold mangoldtCount tuples
  rw [mul_sum]
  exact sum_le_sum fun t _ => pat_vMW_le hκ (Nat.sub_le _ _)

end
end Goldbach
