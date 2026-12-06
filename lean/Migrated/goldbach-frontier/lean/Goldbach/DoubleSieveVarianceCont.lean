import Goldbach.DoubleSieveBoxCount
import Goldbach.DoubleSieveVarianceLabels

/-! # Double sieve · V: the continuous side as a combination of box integrals

A five-fold nested integral of `1[∏ t ≤ y] · Ψ(labels) / ∏ log t`, where each coordinate has its own
cut points and a label function that is constant on the open pieces, is the sum over the label
tuples of `Ψ` times the chain `DSBox.cont` of the pieces (`nest5`). Two uses:

* `dsBoxCont lo hi y = cont [(lo 0, hi 0), …, (lo 4, hi 4)] y` (one piece per coordinate);
* `dsCont τ X y = ∑_κ Psi0 τ κ · dsBoxCont (loK X κ) (hiK X κ) y` (600 pieces per coordinate). -/

namespace Goldbach.DsV

open Finset MeasureTheory
open Goldbach.DSBox (cont cont_cons cont_nil intervalIntegrable_cont)
open scoped Classical

noncomputable section

/-- Cut points of one coordinate, above `1`, with a label function that is constant on the open
pieces. -/
structure Cuts (c : ℕ → ℝ) (n : ℕ) (lb : ℝ → ℕ) : Prop where
  mono : Monotone c
  one_lt : 1 < c 0
  lab : ∀ k < n, ∀ t ∈ Set.Ioo (c k) (c (k + 1)), lb t = k

/-- Chains of intervals above `1`. -/
def Valid (l : List (ℝ × ℝ)) : Prop := ∀ e ∈ l, 1 < e.1 ∧ e.1 ≤ e.2

lemma valid_nil : Valid [] := by
  intro e he
  simp at he

lemma Valid.cons {e : ℝ × ℝ} {l : List (ℝ × ℝ)} (he : 1 < e.1 ∧ e.1 ≤ e.2) (hl : Valid l) :
    Valid (e :: l) := by
  intro e' he'
  rcases List.mem_cons.mp he' with rfl | h
  · exact he
  · exact hl e' h

section Level

variable {c : ℕ → ℝ} {n : ℕ} {lb : ℝ → ℕ}

lemma Cuts.valid (C : Cuts c n lb) (k : ℕ) : 1 < (c k, c (k + 1)).1 ∧ (c k, c (k + 1)).1 ≤
    (c k, c (k + 1)).2 :=
  ⟨lt_of_lt_of_le C.one_lt (C.mono (Nat.zero_le k)), C.mono (Nat.le_succ k)⟩

lemma Cuts.pos_of_mem (C : Cuts c n lb) {t : ℝ} (ht : t ∈ Set.uIcc (c 0) (c n)) : 0 < t := by
  rw [Set.uIcc_of_le (C.mono (Nat.zero_le n))] at ht
  linarith [C.one_lt, ht.1]

/-- One coordinate: the integral over `[c 0, c n]` of a combination of chains whose coefficients
depend on the label is the sum over the pieces. -/
lemma level' (C : Cuts c n lb) {ι : Type*} (s : Finset ι) (w : ℕ → ι → ℝ)
    (L : ι → List (ℝ × ℝ)) (hL : ∀ i ∈ s, Valid (L i)) (y : ℝ) :
    ∫ t in c 0..c n, (∑ i ∈ s, w (lb t) i * cont (L i) (y / t)) / Real.log t =
      ∑ k ∈ range n, ∑ i ∈ s, w k i * cont ((c k, c (k + 1)) :: L i) y := by
  have e : ∀ k : ℕ, (fun t => (∑ i ∈ s, w k i * cont (L i) (y / t)) / Real.log t) =
      fun t => ∑ i ∈ s, w k i * (cont (L i) (y / t) / Real.log t) := by
    intro k
    funext t
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hterm : ∀ (k j : ℕ), ∀ i ∈ s, IntervalIntegrable
      (fun t => w k i * (cont (L i) (y / t) / Real.log t)) volume (c j) (c (j + 1)) :=
    fun k j i hi => (intervalIntegrable_cont (hL i hi) (C.valid j).1 (C.valid j).2 y).const_mul _
  have hfix : ∀ (k j : ℕ), IntervalIntegrable
      (fun t => (∑ i ∈ s, w k i * cont (L i) (y / t)) / Real.log t) volume (c j) (c (j + 1)) := by
    intro k j
    rw [e k]
    have := IntervalIntegrable.sum s (hterm k j)
    simpa only [Finset.sum_fn] using this
  have heq : ∀ k < n, Set.EqOn (fun t => (∑ i ∈ s, w k i * cont (L i) (y / t)) / Real.log t)
      (fun t => (∑ i ∈ s, w (lb t) i * cont (L i) (y / t)) / Real.log t)
      (Set.uIoo (c k) (c (k + 1))) := by
    intro k hk t ht
    rw [Set.uIoo_of_le (C.mono (Nat.le_succ k))] at ht
    simp only [C.lab k hk t ht]
  have hii : ∀ k < n, IntervalIntegrable
      (fun t => (∑ i ∈ s, w (lb t) i * cont (L i) (y / t)) / Real.log t) volume (c k)
        (c (k + 1)) :=
    fun k hk => (hfix k k).congr_uIoo (heq k hk)
  rw [← intervalIntegral.sum_integral_adjacent_intervals hii]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← intervalIntegral.integral_congr_uIoo (heq k (Finset.mem_range.mp hk)), e k,
    intervalIntegral.integral_finsetSum (hterm k k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, cont_cons]

lemma level (C : Cuts c n lb) {ι : Type*} (s : Finset ι) (w : ℕ → ι → ℝ)
    (L : ι → List (ℝ × ℝ)) (hL : ∀ i ∈ s, Valid (L i)) (y : ℝ) :
    ∫ t in c 0..c n, (∑ i ∈ s, w (lb t) i * cont (L i) (y / t)) / Real.log t =
      ∑ p ∈ range n ×ˢ s, w p.1 p.2 * cont ((c p.1, c (p.1 + 1)) :: L p.2) y := by
  rw [level' C s w L hL y, Finset.sum_product]

/-- The same with a prefactor `1 / D` and the argument `y / (T t)`. -/
lemma stepG (C : Cuts c n lb) {ι : Type*} (s : Finset ι) (Φ : ℕ → ι → ℝ)
    (L : ι → List (ℝ × ℝ)) (hL : ∀ i ∈ s, Valid (L i)) (D T y : ℝ) :
    ∫ t in c 0..c n, (∑ i ∈ s, Φ (lb t) i / (D * Real.log t) * cont (L i) (y / (T * t))) =
      ∑ p ∈ range n ×ˢ s, Φ p.1 p.2 / D * cont ((c p.1, c (p.1 + 1)) :: L p.2) (y / T) := by
  rw [← level C s (fun k i => Φ k i / D) L hL (y / T)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_mul_eq_div_div y T t]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The innermost coordinate. -/
lemma step5 (C : Cuts c n lb) (Φ : ℕ → ℝ) (D T y : ℝ) (hT : 0 < T) :
    ∫ t in c 0..c n, (if T * t ≤ y then Φ (lb t) / (D * Real.log t) else 0) =
      ∑ k ∈ range n, Φ k / D * cont [(c k, c (k + 1))] (y / T) := by
  have h := level' C ({()} : Finset Unit) (fun k _ => Φ k / D) (fun _ => [])
    (fun _ _ => valid_nil) (y / T)
  simp only [Finset.sum_singleton] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have ht0 : 0 < t := C.pos_of_mem ht
  rw [cont_nil]
  have hiff : (1 ≤ y / T / t) ↔ T * t ≤ y := by
    rw [le_div_iff₀ ht0, le_div_iff₀ hT, one_mul, mul_comm]
  by_cases hc : T * t ≤ y
  · rw [if_pos hc, if_pos (hiff.mpr hc)]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · rw [if_neg hc, if_neg (fun h' => hc (hiff.mp h'))]
    simp

end Level

section Nest

variable {c₁ c₂ c₃ c₄ c₅ : ℕ → ℝ} {n₁ n₂ n₃ n₄ n₅ : ℕ} {l₁ l₂ l₃ l₄ l₅ : ℝ → ℕ}

lemma nest2 (C₄ : Cuts c₄ n₄ l₄) (C₅ : Cuts c₅ n₅ l₅) (Φ : ℕ → ℕ → ℝ) (D T y : ℝ)
    (hT : 0 < T) :
    ∫ t₄ in c₄ 0..c₄ n₄, ∫ t₅ in c₅ 0..c₅ n₅,
      (if T * t₄ * t₅ ≤ y then Φ (l₄ t₄) (l₅ t₅) / (D * Real.log t₄ * Real.log t₅) else 0) =
      ∑ p ∈ range n₄ ×ˢ range n₅, Φ p.1 p.2 / D *
        cont [(c₄ p.1, c₄ (p.1 + 1)), (c₅ p.2, c₅ (p.2 + 1))] (y / T) := by
  rw [← stepG C₄ (range n₅) Φ (fun k => [(c₅ k, c₅ (k + 1))])
    (fun k _ => valid_nil.cons (C₅.valid k)) D T y]
  refine intervalIntegral.integral_congr fun t₄ ht₄ => ?_
  have ht0 : 0 < t₄ := C₄.pos_of_mem ht₄
  exact step5 C₅ (Φ (l₄ t₄)) (D * Real.log t₄) (T * t₄) y (mul_pos hT ht0)

lemma nest3 (C₃ : Cuts c₃ n₃ l₃) (C₄ : Cuts c₄ n₄ l₄) (C₅ : Cuts c₅ n₅ l₅)
    (Φ : ℕ → ℕ → ℕ → ℝ) (D T y : ℝ) (hT : 0 < T) :
    ∫ t₃ in c₃ 0..c₃ n₃, ∫ t₄ in c₄ 0..c₄ n₄, ∫ t₅ in c₅ 0..c₅ n₅,
      (if T * t₃ * t₄ * t₅ ≤ y then
        Φ (l₃ t₃) (l₄ t₄) (l₅ t₅) / (D * Real.log t₃ * Real.log t₄ * Real.log t₅) else 0) =
      ∑ p ∈ range n₃ ×ˢ range n₄ ×ˢ range n₅, Φ p.1 p.2.1 p.2.2 / D *
        cont [(c₃ p.1, c₃ (p.1 + 1)), (c₄ p.2.1, c₄ (p.2.1 + 1)), (c₅ p.2.2, c₅ (p.2.2 + 1))]
          (y / T) := by
  rw [← stepG C₃ (range n₄ ×ˢ range n₅) (fun k q => Φ k q.1 q.2)
    (fun q => [(c₄ q.1, c₄ (q.1 + 1)), (c₅ q.2, c₅ (q.2 + 1))])
    (fun q _ => (valid_nil.cons (C₅.valid q.2)).cons (C₄.valid q.1)) D T y]
  refine intervalIntegral.integral_congr fun t₃ ht₃ => ?_
  have ht0 : 0 < t₃ := C₃.pos_of_mem ht₃
  exact nest2 C₄ C₅ (Φ (l₃ t₃)) (D * Real.log t₃) (T * t₃) y (mul_pos hT ht0)

lemma nest4 (C₂ : Cuts c₂ n₂ l₂) (C₃ : Cuts c₃ n₃ l₃) (C₄ : Cuts c₄ n₄ l₄) (C₅ : Cuts c₅ n₅ l₅)
    (Φ : ℕ → ℕ → ℕ → ℕ → ℝ) (D T y : ℝ) (hT : 0 < T) :
    ∫ t₂ in c₂ 0..c₂ n₂, ∫ t₃ in c₃ 0..c₃ n₃, ∫ t₄ in c₄ 0..c₄ n₄, ∫ t₅ in c₅ 0..c₅ n₅,
      (if T * t₂ * t₃ * t₄ * t₅ ≤ y then
        Φ (l₂ t₂) (l₃ t₃) (l₄ t₄) (l₅ t₅) /
          (D * Real.log t₂ * Real.log t₃ * Real.log t₄ * Real.log t₅) else 0) =
      ∑ p ∈ range n₂ ×ˢ range n₃ ×ˢ range n₄ ×ˢ range n₅, Φ p.1 p.2.1 p.2.2.1 p.2.2.2 / D *
        cont [(c₂ p.1, c₂ (p.1 + 1)), (c₃ p.2.1, c₃ (p.2.1 + 1)),
          (c₄ p.2.2.1, c₄ (p.2.2.1 + 1)), (c₅ p.2.2.2, c₅ (p.2.2.2 + 1))] (y / T) := by
  rw [← stepG C₂ (range n₃ ×ˢ range n₄ ×ˢ range n₅) (fun k q => Φ k q.1 q.2.1 q.2.2)
    (fun q => [(c₃ q.1, c₃ (q.1 + 1)), (c₄ q.2.1, c₄ (q.2.1 + 1)), (c₅ q.2.2, c₅ (q.2.2 + 1))])
    (fun q _ => ((valid_nil.cons (C₅.valid q.2.2)).cons (C₄.valid q.2.1)).cons (C₃.valid q.1))
    D T y]
  refine intervalIntegral.integral_congr fun t₂ ht₂ => ?_
  have ht0 : 0 < t₂ := C₂.pos_of_mem ht₂
  exact nest3 C₃ C₄ C₅ (Φ (l₂ t₂)) (D * Real.log t₂) (T * t₂) y (mul_pos hT ht0)

/-- Five coordinates. -/
theorem nest5 (C₁ : Cuts c₁ n₁ l₁) (C₂ : Cuts c₂ n₂ l₂) (C₃ : Cuts c₃ n₃ l₃)
    (C₄ : Cuts c₄ n₄ l₄) (C₅ : Cuts c₅ n₅ l₅) (Φ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (y : ℝ) :
    ∫ t₁ in c₁ 0..c₁ n₁, ∫ t₂ in c₂ 0..c₂ n₂, ∫ t₃ in c₃ 0..c₃ n₃, ∫ t₄ in c₄ 0..c₄ n₄,
      ∫ t₅ in c₅ 0..c₅ n₅,
        (if t₁ * t₂ * t₃ * t₄ * t₅ ≤ y then
          Φ (l₁ t₁) (l₂ t₂) (l₃ t₃) (l₄ t₄) (l₅ t₅) /
            (Real.log t₁ * Real.log t₂ * Real.log t₃ * Real.log t₄ * Real.log t₅) else 0) =
      ∑ p ∈ range n₁ ×ˢ range n₂ ×ˢ range n₃ ×ˢ range n₄ ×ˢ range n₅,
        Φ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 *
          cont [(c₁ p.1, c₁ (p.1 + 1)), (c₂ p.2.1, c₂ (p.2.1 + 1)),
            (c₃ p.2.2.1, c₃ (p.2.2.1 + 1)), (c₄ p.2.2.2.1, c₄ (p.2.2.2.1 + 1)),
            (c₅ p.2.2.2.2, c₅ (p.2.2.2.2 + 1))] y := by
  rw [← level C₁ (range n₂ ×ˢ range n₃ ×ˢ range n₄ ×ˢ range n₅)
    (fun k q => Φ k q.1 q.2.1 q.2.2.1 q.2.2.2)
    (fun q => [(c₂ q.1, c₂ (q.1 + 1)), (c₃ q.2.1, c₃ (q.2.1 + 1)),
      (c₄ q.2.2.1, c₄ (q.2.2.1 + 1)), (c₅ q.2.2.2, c₅ (q.2.2.2 + 1))])
    (fun q _ => (((valid_nil.cons (C₅.valid q.2.2.2)).cons (C₄.valid q.2.2.1)).cons
      (C₃.valid q.2.1)).cons (C₂.valid q.1)) y]
  refine intervalIntegral.integral_congr fun t₁ ht₁ => ?_
  have ht0 : 0 < t₁ := C₁.pos_of_mem ht₁
  have h := nest4 C₂ C₃ C₄ C₅ (Φ (l₁ t₁)) (Real.log t₁) t₁ y ht0
  rw [h, Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [div_mul_eq_mul_div]

end Nest

/-! ### Boxes -/

/-- Cut points of a single interval. -/
def twoCut (a b : ℝ) (k : ℕ) : ℝ := if k = 0 then a else b

lemma twoCut_cuts {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) : Cuts (twoCut a b) 1 (fun _ => 0) where
  mono := by
    apply monotone_nat_of_le_succ
    intro k
    unfold twoCut
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hab
    · rw [if_neg (by omega), if_neg (by omega)]
  one_lt := by simpa [twoCut] using ha
  lab := by
    intro k hk t _
    omega

/-- The continuous counting function of a box is the chain of its intervals. -/
theorem dsBoxCont_eq_cont (lo hi : Fin 5 → ℝ) (h : ∀ i, 1 < lo i ∧ lo i ≤ hi i) (y : ℝ) :
    dsBoxCont lo hi y =
      cont [(lo 0, hi 0), (lo 1, hi 1), (lo 2, hi 2), (lo 3, hi 3), (lo 4, hi 4)] y := by
  have key := nest5 (twoCut_cuts (h 0).1 (h 0).2) (twoCut_cuts (h 1).1 (h 1).2)
    (twoCut_cuts (h 2).1 (h 2).2) (twoCut_cuts (h 3).1 (h 3).2) (twoCut_cuts (h 4).1 (h 4).2)
    (fun _ _ _ _ _ => 1) y
  simp only [Finset.range_one, Finset.singleton_product_singleton, Finset.sum_singleton,
    one_mul] at key
  simpa [twoCut, dsBoxCont] using key

/-- The label tuples: `600` labels per coordinate. -/
def K5 : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  range 600 ×ˢ range 600 ×ˢ range 600 ×ˢ range 600 ×ˢ range 600

/-- `Psi0` on a label tuple. -/
def PsiK (τ : DSTable) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) : ℝ :=
  Psi0 τ κ.1 κ.2.1 κ.2.2.1 κ.2.2.2.1 κ.2.2.2.2

/-- Lower and upper endpoints of the label box `κ` (real endpoints). -/
def loK (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 5 → ℝ :=
  ![cut X κ.1, cut X κ.2.1, cut X κ.2.2.1, cut X κ.2.2.2.1, cut X κ.2.2.2.2]

def hiK (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 5 → ℝ :=
  ![cut X (κ.1 + 1), cut X (κ.2.1 + 1), cut X (κ.2.2.1 + 1), cut X (κ.2.2.2.1 + 1),
    cut X (κ.2.2.2.2 + 1)]

lemma cut_cuts {X : ℕ} (hX : 3 ≤ X) : Cuts (cut X) 600 (lab X) where
  mono := cut_mono (zR_facts hX).2.2.le
  one_lt := one_lt_cut hX 0
  lab := by
    intro k _ t ht
    obtain ⟨hZ, hZx, hx⟩ := zR_facts hX
    exact ((label_spec hx (by linarith) hZx k t).mp ⟨ht.1.le, ht.2⟩).2.2

/-- The continuous counting function of the overshoot weight is the `Psi0`-combination of the
continuous counting functions of the label boxes. -/
theorem dsCont_eq_sum (τ : DSTable) {X : ℕ} (hX : 3 ≤ X) (y : ℝ) :
    dsCont τ X y = ∑ κ ∈ K5, PsiK τ κ * dsBoxCont (loK X κ) (hiK X κ) y := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts hX
  have C := cut_cuts hX
  have hc0 : (sr2Z X dsTheta : ℝ) = cut X 0 := (cut_zero hx.le (by linarith)).symm
  have hc1 : x X = cut X 600 := (cut_600 hZx).symm
  have key := nest5 C C C C C (Psi0 τ) y
  have hbox : ∀ κ : ℕ × ℕ × ℕ × ℕ × ℕ, dsBoxCont (loK X κ) (hiK X κ) y =
      cont [(cut X κ.1, cut X (κ.1 + 1)), (cut X κ.2.1, cut X (κ.2.1 + 1)),
        (cut X κ.2.2.1, cut X (κ.2.2.1 + 1)), (cut X κ.2.2.2.1, cut X (κ.2.2.2.1 + 1)),
        (cut X κ.2.2.2.2, cut X (κ.2.2.2.2 + 1))] y := by
    intro κ
    rw [dsBoxCont_eq_cont]
    · rfl
    · intro i
      fin_cases i <;> exact C.valid _
  simp only [hbox, PsiK, K5]
  rw [← key]
  unfold dsCont
  simp only [dsPsi_eq]
  rw [hc0]
  conv_lhs => rw [hc1]

end

end Goldbach.DsV
