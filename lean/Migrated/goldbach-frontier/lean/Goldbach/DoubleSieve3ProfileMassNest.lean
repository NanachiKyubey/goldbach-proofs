import Goldbach.DoubleSieve3ProfileMassSym

/-! # Double sieve 3 · A2m: iterated interval integrals as monotone linear functionals

`Lvl D J`: the functional `J` is monotone, additive and homogeneous on functions that are measurable
and bounded on `D` (`Bd D`). Integrating out one more coordinate over `[A, B]` keeps this
(`Lvl.next`). `J2`, `J5` are the two- and five-fold iterated integrals over `[A, B]`. -/

namespace Goldbach

open MeasureTheory Set

noncomputable section

namespace Ds3Am

open DsA1

section Level

variable {β : Type*} [MeasurableSpace β]

/-- Measurable, and bounded on `D`. -/
def Bd (D : Set β) (f : β → ℝ) : Prop := Measurable f ∧ ∃ M : ℝ, ∀ b ∈ D, |f b| ≤ M

structure Lvl (D : Set β) (J : (β → ℝ) → ℝ) : Prop where
  mono : ∀ f g, Bd D f → Bd D g → (∀ b ∈ D, f b ≤ g b) → J f ≤ J g
  add : ∀ f g, Bd D f → Bd D g → J (fun b => f b + g b) = J f + J g
  smul : ∀ (r : ℝ) f, Bd D f → J (fun b => r * f b) = r * J f

variable {D : Set β} {J : (β → ℝ) → ℝ}

lemma Bd.add {f g : β → ℝ} (hf : Bd D f) (hg : Bd D g) : Bd D (fun b => f b + g b) := by
  obtain ⟨hm, M, hM⟩ := hf
  obtain ⟨hm', M', hM'⟩ := hg
  exact ⟨hm.add hm', M + M', fun b hb => (abs_add_le _ _).trans (add_le_add (hM b hb) (hM' b hb))⟩

lemma Bd.const_mul {f : β → ℝ} (hf : Bd D f) (r : ℝ) : Bd D (fun b => r * f b) := by
  obtain ⟨hm, M, hM⟩ := hf
  refine ⟨measurable_const.mul hm, |r| * M, fun b hb => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM b hb) (abs_nonneg _)

lemma bd_zero : Bd D (fun _ : β => (0 : ℝ)) := ⟨measurable_const, 0, fun _ _ => by simp⟩

lemma Bd.sum {ι : Type*} (s : Finset ι) {f : ι → β → ℝ} (hf : ∀ i ∈ s, Bd D (f i)) :
    Bd D (fun b => ∑ i ∈ s, f i b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (bd_zero (D := D))
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma Lvl.congr (h : Lvl D J) {f g : β → ℝ} (hf : Bd D f) (hg : Bd D g)
    (heq : ∀ b ∈ D, f b = g b) : J f = J g :=
  le_antisymm (h.mono f g hf hg fun b hb => (heq b hb).le)
    (h.mono g f hg hf fun b hb => (heq b hb).ge)

lemma Lvl.zero (h : Lvl D J) : J (fun _ => 0) = 0 := by
  have := h.smul 0 (fun _ => 0) bd_zero
  simpa using this

lemma Lvl.sum (h : Lvl D J) {ι : Type*} (s : Finset ι) {f : ι → β → ℝ}
    (hf : ∀ i ∈ s, Bd D (f i)) : J (fun b => ∑ i ∈ s, f i b) = ∑ i ∈ s, J (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [h.add _ _ (hf j (Finset.mem_insert_self _ _))
      (Bd.sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma Lvl.nonneg (h : Lvl D J) {f : β → ℝ} (hf : Bd D f) (h0 : ∀ b ∈ D, 0 ≤ f b) : 0 ≤ J f := by
  have := h.mono _ _ bd_zero hf h0
  rwa [h.zero] at this

variable {A B : ℝ}

lemma Bd.good {F : β × ℝ → ℝ} (hF : Bd (D ×ˢ Icc A B) F) : Good A B D F := by
  obtain ⟨hm, M, hM⟩ := hF
  exact ⟨hm, M, fun b hb t ht => hM (b, t) ⟨hb, ht⟩⟩

lemma Bd.iLast {F : β × ℝ → ℝ} (hF : Bd (D ×ˢ Icc A B) F) (hAB : A ≤ B) :
    Bd D (iLast A B F) := by
  obtain ⟨hm, M, hM⟩ := hF
  exact ⟨measurable_iLast hm, M * (B - A), fun b hb =>
    iLast_bound hAB fun t ht => hM (b, t) ⟨hb, ht⟩⟩

/-- Integrating out one more coordinate. -/
lemma Lvl.next (h : Lvl D J) (hAB : A ≤ B) :
    Lvl (D ×ˢ Icc A B) (fun F : β × ℝ → ℝ => J (iLast A B F)) where
  mono := fun F G hF hG hle =>
    h.mono _ _ (hF.iLast hAB) (hG.iLast hAB) fun b hb =>
      iLast_mono hF.good hG.good hAB hb fun t ht => hle (b, t) ⟨hb, ht⟩
  add := fun F G hF hG => by
    rw [← h.add _ _ (hF.iLast hAB) (hG.iLast hAB)]
    exact h.congr ((hF.add hG).iLast hAB) ((hF.iLast hAB).add (hG.iLast hAB)) fun b hb =>
      iLast_add hF.good hG.good hAB hb
  smul := fun r F hF => by
    rw [← h.smul r _ (hF.iLast hAB)]
    congr 1
    funext b
    exact intervalIntegral.integral_const_mul _ _

end Level

/-! ### Two- and five-fold iterated integrals -/

abbrev P1 := Unit × ℝ
abbrev P2 := P1 × ℝ
abbrev P3 := P2 × ℝ
abbrev P4 := P3 × ℝ
abbrev P5 := P4 × ℝ

lemma lvl0 : Lvl (univ : Set Unit) (fun f : Unit → ℝ => f ()) where
  mono := fun _ _ _ _ h => h () trivial
  add := fun _ _ _ _ => rfl
  smul := fun _ _ _ => rfl

def J1 (A B : ℝ) (F : P1 → ℝ) : ℝ := iLast A B F ()
def J2 (A B : ℝ) (F : P2 → ℝ) : ℝ := J1 A B (iLast A B F)
def J3 (A B : ℝ) (F : P3 → ℝ) : ℝ := J2 A B (iLast A B F)
def J4 (A B : ℝ) (F : P4 → ℝ) : ℝ := J3 A B (iLast A B F)
def J5 (A B : ℝ) (F : P5 → ℝ) : ℝ := J4 A B (iLast A B F)

def E1 (A B : ℝ) : Set P1 := univ ×ˢ Icc A B
def E2 (A B : ℝ) : Set P2 := E1 A B ×ˢ Icc A B
def E3 (A B : ℝ) : Set P3 := E2 A B ×ˢ Icc A B
def E4 (A B : ℝ) : Set P4 := E3 A B ×ˢ Icc A B
def E5 (A B : ℝ) : Set P5 := E4 A B ×ˢ Icc A B

variable {A B : ℝ}

lemma lvl1 (hAB : A ≤ B) : Lvl (E1 A B) (J1 A B) := lvl0.next hAB
lemma lvl2 (hAB : A ≤ B) : Lvl (E2 A B) (J2 A B) := (lvl1 hAB).next hAB
lemma lvl3 (hAB : A ≤ B) : Lvl (E3 A B) (J3 A B) := (lvl2 hAB).next hAB
lemma lvl4 (hAB : A ≤ B) : Lvl (E4 A B) (J4 A B) := (lvl3 hAB).next hAB
lemma lvl5 (hAB : A ≤ B) : Lvl (E5 A B) (J5 A B) := (lvl4 hAB).next hAB

lemma J2_eq (A B : ℝ) (F : P2 → ℝ) :
    J2 A B F = ∫ t₁ in A..B, ∫ t₂ in A..B, F (((), t₁), t₂) := rfl

lemma J5_eq (A B : ℝ) (F : P5 → ℝ) :
    J5 A B F = ∫ t₁ in A..B, ∫ t₂ in A..B, ∫ t₃ in A..B, ∫ t₄ in A..B, ∫ t₅ in A..B,
      F (((((((), t₁), t₂), t₃), t₄), t₅)) := rfl

lemma mem_E2 {p : P2} : p ∈ E2 A B ↔ p.1.2 ∈ Icc A B ∧ p.2 ∈ Icc A B := by
  simp [E2, E1]

lemma mem_E5 {p : P5} : p ∈ E5 A B ↔ p.1.1.1.1.2 ∈ Icc A B ∧ p.1.1.1.2 ∈ Icc A B ∧
    p.1.1.2 ∈ Icc A B ∧ p.1.2 ∈ Icc A B ∧ p.2 ∈ Icc A B := by
  simp [E5, E4, E3, E2, E1, and_assoc]

end Ds3Am

end

end Goldbach
