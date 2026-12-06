import Goldbach.DoubleSieveVarianceCont
import Goldbach.DoubleSieve4VarianceLabels

/-! # Double sieve 4 · V2: the continuous sides as combinations of box integrals

With the generic nesting lemmas of `DoubleSieveVarianceCont` (`DsV.nest5`, `DsV.nest2`,
`DsV.twoCut_cuts`, `DsV.dsBoxCont_eq_cont`, imported):

* `ds4Cont5 τ X y = ∑_κ PsiK5 τ κ · dsBoxCont (loK5 X κ) (hiK5 X κ) y` (`1282` labels per coordinate);
* `ds4BoxCont2 lo hi y = cont [(lo 0, hi 0), (lo 1, hi 1)] y`;
* `ds4Cont2 τ X y = ∑_κ PsiK2 τ κ · ds4BoxCont2 (loK2 X κ) (hiK2 X κ) y`. -/

namespace Goldbach.Ds4V

open Finset MeasureTheory
open Goldbach.DSBox (cont)
open scoped Classical

noncomputable section

lemma cut_cuts {X : ℕ} (hX : 3 ≤ X) : DsV.Cuts (cut X) 1282 (lab X) where
  mono := cut_mono (zR_facts hX).2.2.le
  one_lt := one_lt_cut hX 0
  lab := by
    intro k _ t ht
    obtain ⟨hZ, hZx, hx⟩ := zR_facts hX
    exact ((label_spec hx (by linarith) hZx k t).mp ⟨ht.1.le, ht.2⟩).2.2

/-! ### Five factors -/

/-- The five-fold label tuples: `1282` labels per coordinate. -/
def K5 : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  range 1282 ×ˢ range 1282 ×ˢ range 1282 ×ˢ range 1282 ×ˢ range 1282

/-- `Psi5` on a label tuple. -/
def PsiK5 (τ : DSTable) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) : ℝ :=
  Psi5 τ κ.1 κ.2.1 κ.2.2.1 κ.2.2.2.1 κ.2.2.2.2

/-- Lower and upper endpoints of the label box `κ` (real endpoints). -/
def loK5 (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 5 → ℝ :=
  ![cut X κ.1, cut X κ.2.1, cut X κ.2.2.1, cut X κ.2.2.2.1, cut X κ.2.2.2.2]

def hiK5 (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 5 → ℝ :=
  ![cut X (κ.1 + 1), cut X (κ.2.1 + 1), cut X (κ.2.2.1 + 1), cut X (κ.2.2.2.1 + 1),
    cut X (κ.2.2.2.2 + 1)]

/-- The continuous counting function of `R₅` is the `Psi5`-combination of the continuous counting
functions of the label boxes. -/
theorem ds4Cont5_eq_sum (τ : DSTable) {X : ℕ} (hX : 3 ≤ X) (y : ℝ) :
    ds4Cont5 τ X y = ∑ κ ∈ K5, PsiK5 τ κ * dsBoxCont (loK5 X κ) (hiK5 X κ) y := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts hX
  have C := cut_cuts hX
  have hc0 : (sr2Z X ds4Theta : ℝ) = cut X 0 := (cut_zero hx.le (by linarith)).symm
  have hc1 : x X = cut X 1282 := (cut_1282 hZx).symm
  have key := DsV.nest5 C C C C C (Psi5 τ) y
  have hbox : ∀ κ : ℕ × ℕ × ℕ × ℕ × ℕ, dsBoxCont (loK5 X κ) (hiK5 X κ) y =
      cont [(cut X κ.1, cut X (κ.1 + 1)), (cut X κ.2.1, cut X (κ.2.1 + 1)),
        (cut X κ.2.2.1, cut X (κ.2.2.1 + 1)), (cut X κ.2.2.2.1, cut X (κ.2.2.2.1 + 1)),
        (cut X κ.2.2.2.2, cut X (κ.2.2.2.2 + 1))] y := by
    intro κ
    rw [DsV.dsBoxCont_eq_cont]
    · rfl
    · intro i
      fin_cases i <;> exact C.valid _
  simp only [hbox, PsiK5, K5]
  rw [← key]
  unfold ds4Cont5
  simp only [ds4Psi_eq5]
  rw [hc0]
  conv_lhs => rw [hc1]

/-! ### Two factors -/

/-- Two coordinates without prefactor. -/
lemma nest2' {c₁ c₂ : ℕ → ℝ} {n₁ n₂ : ℕ} {l₁ l₂ : ℝ → ℕ} (C₁ : DsV.Cuts c₁ n₁ l₁)
    (C₂ : DsV.Cuts c₂ n₂ l₂) (Φ : ℕ → ℕ → ℝ) (y : ℝ) :
    ∫ t₁ in c₁ 0..c₁ n₁, ∫ t₂ in c₂ 0..c₂ n₂,
      (if t₁ * t₂ ≤ y then Φ (l₁ t₁) (l₂ t₂) / (Real.log t₁ * Real.log t₂) else 0) =
      ∑ p ∈ range n₁ ×ˢ range n₂,
        Φ p.1 p.2 * cont [(c₁ p.1, c₁ (p.1 + 1)), (c₂ p.2, c₂ (p.2 + 1))] y := by
  have h := DsV.nest2 C₁ C₂ Φ 1 1 y one_pos
  simp only [one_mul, div_one] at h
  exact h

/-- The continuous counting function of a two-fold box is the chain of its intervals. -/
theorem ds4BoxCont2_eq_cont (lo hi : Fin 2 → ℝ) (h : ∀ i, 1 < lo i ∧ lo i ≤ hi i) (y : ℝ) :
    ds4BoxCont2 lo hi y = cont [(lo 0, hi 0), (lo 1, hi 1)] y := by
  have key := nest2' (DsV.twoCut_cuts (h 0).1 (h 0).2) (DsV.twoCut_cuts (h 1).1 (h 1).2)
    (fun _ _ => 1) y
  simp only [Finset.range_one, Finset.singleton_product_singleton, Finset.sum_singleton,
    one_mul] at key
  simpa [DsV.twoCut, ds4BoxCont2] using key

/-- The two-fold label pairs. -/
def K2 : Finset (ℕ × ℕ) := range 1282 ×ˢ range 1282

/-- `Psi2` on a label pair. -/
def PsiK2 (τ : DSTable) (κ : ℕ × ℕ) : ℝ := Psi2 τ κ.1 κ.2

def loK2 (X : ℕ) (κ : ℕ × ℕ) : Fin 2 → ℝ := ![cut X κ.1, cut X κ.2]

def hiK2 (X : ℕ) (κ : ℕ × ℕ) : Fin 2 → ℝ := ![cut X (κ.1 + 1), cut X (κ.2 + 1)]

/-- The continuous counting function of `R₂` is the `Psi2`-combination of the continuous counting
functions of the label boxes. -/
theorem ds4Cont2_eq_sum (τ : DSTable) {X : ℕ} (hX : 3 ≤ X) (y : ℝ) :
    ds4Cont2 τ X y = ∑ κ ∈ K2, PsiK2 τ κ * ds4BoxCont2 (loK2 X κ) (hiK2 X κ) y := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts hX
  have C := cut_cuts hX
  have hc0 : (sr2Z X ds4Theta : ℝ) = cut X 0 := (cut_zero hx.le (by linarith)).symm
  have hc1 : x X = cut X 1282 := (cut_1282 hZx).symm
  have key := nest2' C C (Psi2 τ) y
  have hbox : ∀ κ : ℕ × ℕ, ds4BoxCont2 (loK2 X κ) (hiK2 X κ) y =
      cont [(cut X κ.1, cut X (κ.1 + 1)), (cut X κ.2, cut X (κ.2 + 1))] y := by
    intro κ
    rw [ds4BoxCont2_eq_cont]
    · rfl
    · intro i
      fin_cases i <;> exact C.valid _
  simp only [hbox, PsiK2, K2]
  rw [← key]
  unfold ds4Cont2
  simp only [ds4Psi_eq2]
  rw [hc0]
  conv_lhs => rw [hc1]

end

end Goldbach.Ds4V
