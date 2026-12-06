import Goldbach.DoubleSieveDefs

/-! # Double sieve · A1: iterated interval integrals

Integrating out the last coordinate of a jointly measurable function that is bounded on a box
(`Good`), and the four-fold iterated integral `N4` over `[A, B]^4` of a curried function: it is
additive, subtractive and monotone on functions that are measurable and bounded on the box. -/

namespace Goldbach

open MeasureTheory Set

noncomputable section

namespace DsA1

section Level

variable {β : Type*} [MeasurableSpace β]

/-- Integrate out the last coordinate over `A..B`. -/
def iLast (A B : ℝ) (F : β × ℝ → ℝ) (b : β) : ℝ := ∫ t in A..B, F (b, t)

/-- Measurable, and bounded on `D × [A, B]`. -/
def Good (A B : ℝ) (D : Set β) (F : β × ℝ → ℝ) : Prop :=
  Measurable F ∧ ∃ M : ℝ, ∀ b ∈ D, ∀ t ∈ Icc A B, |F (b, t)| ≤ M

variable {A B : ℝ} {D : Set β}

lemma Good.ii {F : β × ℝ → ℝ} (hF : Good A B D F) (hAB : A ≤ B) {b : β} (hb : b ∈ D) :
    IntervalIntegrable (fun t => F (b, t)) volume A B := by
  obtain ⟨hm, M, hM⟩ := hF
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hAB]
  refine Measure.integrableOn_of_bounded (M := M) (by simp) ?_ ?_
  · exact (hm.comp measurable_prodMk_left).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t ht => by
      rw [Real.norm_eq_abs]; exact hM b hb t (Ioc_subset_Icc_self ht)

lemma measurable_iLast {F : β × ℝ → ℝ} (hF : Measurable F) : Measurable (iLast A B F) := by
  have h1 := hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc A B))
  have h2 := hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc B A))
  have : iLast A B F = fun b => (∫ t, F (b, t) ∂(volume.restrict (Ioc A B))) -
      ∫ t, F (b, t) ∂(volume.restrict (Ioc B A)) := by
    funext b
    simp only [iLast, intervalIntegral]
  rw [this]
  exact h1.measurable.sub h2.measurable

omit [MeasurableSpace β] in
lemma iLast_bound {F : β × ℝ → ℝ} {M : ℝ} {b : β} (hAB : A ≤ B) (hM : ∀ t ∈ Icc A B, |F (b, t)| ≤ M) :
    |iLast A B F b| ≤ M * (B - A) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := A) (b := B)
    (f := fun t => F (b, t)) (C := M) (fun t ht => by
      rw [uIoc_of_le hAB] at ht
      rw [Real.norm_eq_abs]
      exact hM t (Ioc_subset_Icc_self ht))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hAB)] at h
  exact h

/-- The next level is good on the shrunken domain. -/
lemma Good.next {F : (β × ℝ) × ℝ → ℝ} (hF : Good A B (D ×ˢ Icc A B) F) (hAB : A ≤ B) :
    Good A B D (iLast A B F) := by
  obtain ⟨hm, M, hM⟩ := hF
  refine ⟨measurable_iLast hm, M * (B - A), fun b hb t ht => ?_⟩
  exact iLast_bound hAB fun s hs => hM (b, t) ⟨hb, ht⟩ s hs

omit [MeasurableSpace β] in
lemma iLast_congr {F G : β × ℝ → ℝ} (hAB : A ≤ B) {b : β}
    (h : ∀ t ∈ Icc A B, F (b, t) = G (b, t)) : iLast A B F b = iLast A B G b := by
  unfold iLast
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hAB] at ht
  exact h t ht

lemma iLast_add {F G : β × ℝ → ℝ} (hF : Good A B D F) (hG : Good A B D G) (hAB : A ≤ B)
    {b : β} (hb : b ∈ D) :
    iLast A B (fun p => F p + G p) b = iLast A B F b + iLast A B G b :=
  intervalIntegral.integral_add (hF.ii hAB hb) (hG.ii hAB hb)

lemma iLast_sub {F G : β × ℝ → ℝ} (hF : Good A B D F) (hG : Good A B D G) (hAB : A ≤ B)
    {b : β} (hb : b ∈ D) :
    iLast A B (fun p => F p - G p) b = iLast A B F b - iLast A B G b :=
  intervalIntegral.integral_sub (hF.ii hAB hb) (hG.ii hAB hb)

lemma iLast_mono {F G : β × ℝ → ℝ} (hF : Good A B D F) (hG : Good A B D G) (hAB : A ≤ B)
    {b : β} (hb : b ∈ D) (h : ∀ t ∈ Icc A B, F (b, t) ≤ G (b, t)) :
    iLast A B F b ≤ iLast A B G b :=
  intervalIntegral.integral_mono_on hAB (hF.ii hAB hb) (hG.ii hAB hb) h

lemma Good.add {F G : β × ℝ → ℝ} (hF : Good A B D F) (hG : Good A B D G) :
    Good A B D (fun p => F p + G p) := by
  obtain ⟨hm, M, hM⟩ := hF
  obtain ⟨hm', M', hM'⟩ := hG
  exact ⟨hm.add hm', M + M', fun b hb t ht =>
    (abs_add_le _ _).trans (add_le_add (hM b hb t ht) (hM' b hb t ht))⟩

lemma Good.sub {F G : β × ℝ → ℝ} (hF : Good A B D F) (hG : Good A B D G) :
    Good A B D (fun p => F p - G p) := by
  obtain ⟨hm, M, hM⟩ := hF
  obtain ⟨hm', M', hM'⟩ := hG
  exact ⟨hm.sub hm', M + M', fun b hb t ht =>
    (abs_sub _ _).trans (add_le_add (hM b hb t ht) (hM' b hb t ht))⟩

end Level

/-! ### Four-fold iterated integrals -/

/-- `∫∫∫∫_{[A,B]^4} f`. -/
def N4 (A B : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ t₁ in A..B, ∫ t₂ in A..B, ∫ t₃ in A..B, ∫ t₄ in A..B, f t₁ t₂ t₃ t₄

/-- Uncurried form. -/
def u4 (f : ℝ → ℝ → ℝ → ℝ → ℝ) : ((ℝ × ℝ) × ℝ) × ℝ → ℝ := fun p => f p.1.1.1 p.1.1.2 p.1.2 p.2

/-- Measurable and bounded on `[A, B]^4`. -/
def Good4 (A B : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  Measurable (u4 f) ∧ ∃ M : ℝ, ∀ t₁ ∈ Icc A B, ∀ t₂ ∈ Icc A B, ∀ t₃ ∈ Icc A B, ∀ t₄ ∈ Icc A B,
    |f t₁ t₂ t₃ t₄| ≤ M

def D3 (A B : ℝ) : Set ((ℝ × ℝ) × ℝ) := (Icc A B ×ˢ Icc A B) ×ˢ Icc A B
def D2 (A B : ℝ) : Set (ℝ × ℝ) := Icc A B ×ˢ Icc A B

/-- The three inner levels. -/
def l3 (A B : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) : (ℝ × ℝ) × ℝ → ℝ := iLast A B (u4 f)
def l2 (A B : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ × ℝ → ℝ := iLast A B (l3 A B f)
def l1 (A B : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ := fun t => iLast A B (l2 A B f) t

lemma N4_eq (A B : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) : N4 A B f = ∫ t in A..B, l1 A B f t := rfl

variable {A B : ℝ}

lemma Good4.g4 {f : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : Good4 A B f) : Good A B (D3 A B) (u4 f) := by
  obtain ⟨hm, M, hM⟩ := hf
  exact ⟨hm, M, fun b hb t ht => hM _ hb.1.1 _ hb.1.2 _ hb.2 _ ht⟩

lemma Good4.g3 {f : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : Good4 A B f) (hAB : A ≤ B) :
    Good A B (D2 A B) (l3 A B f) := hf.g4.next hAB

lemma Good4.g2 {f : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : Good4 A B f) (hAB : A ≤ B) :
    Good A B (Icc A B) (l2 A B f) := (hf.g3 hAB).next hAB

lemma ii_of_bdd {g : ℝ → ℝ} {M : ℝ} (hm : Measurable g) (hAB : A ≤ B)
    (hM : ∀ t ∈ Icc A B, |g t| ≤ M) : IntervalIntegrable g volume A B := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hAB]
  refine Measure.integrableOn_of_bounded (M := M) (by simp) hm.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Filter.Eventually.of_forall fun t ht => by
    rw [Real.norm_eq_abs]; exact hM t (Ioc_subset_Icc_self ht)

lemma Good4.g1 {f : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : Good4 A B f) (hAB : A ≤ B) :
    IntervalIntegrable (l1 A B f) volume A B := by
  obtain ⟨hm, M, hM⟩ := hf.g2 hAB
  exact ii_of_bdd (measurable_iLast hm) hAB fun t ht => iLast_bound hAB fun s hs => hM t ht s hs

lemma N4_add {f g : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : Good4 A B f) (hg : Good4 A B g) (hAB : A ≤ B) :
    N4 A B (fun a b c d => f a b c d + g a b c d) = N4 A B f + N4 A B g := by
  have e3 : ∀ q ∈ D3 A B, l3 A B (fun a b c d => f a b c d + g a b c d) q =
      l3 A B f q + l3 A B g q := fun q hq => iLast_add hf.g4 hg.g4 hAB hq
  have e2 : ∀ q ∈ D2 A B, l2 A B (fun a b c d => f a b c d + g a b c d) q =
      l2 A B f q + l2 A B g q := fun q hq => by
    rw [l2, iLast_congr (G := fun p => l3 A B f p + l3 A B g p) hAB (fun t ht => e3 (q, t) ⟨hq, ht⟩)]
    exact iLast_add (hf.g3 hAB) (hg.g3 hAB) hAB hq
  have e1 : ∀ t ∈ Icc A B, l1 A B (fun a b c d => f a b c d + g a b c d) t =
      l1 A B f t + l1 A B g t := fun t ht => by
    rw [l1, iLast_congr (G := fun p => l2 A B f p + l2 A B g p) hAB (fun s hs => e2 (t, s) ⟨ht, hs⟩)]
    exact iLast_add (hf.g2 hAB) (hg.g2 hAB) hAB ht
  rw [N4_eq, N4_eq, N4_eq, intervalIntegral.integral_congr (g := fun t => l1 A B f t + l1 A B g t)
    (fun t ht => e1 t (by rwa [uIcc_of_le hAB] at ht))]
  exact intervalIntegral.integral_add (hf.g1 hAB) (hg.g1 hAB)

lemma N4_sub {f g : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : Good4 A B f) (hg : Good4 A B g) (hAB : A ≤ B) :
    N4 A B (fun a b c d => f a b c d - g a b c d) = N4 A B f - N4 A B g := by
  have e3 : ∀ q ∈ D3 A B, l3 A B (fun a b c d => f a b c d - g a b c d) q =
      l3 A B f q - l3 A B g q := fun q hq => iLast_sub hf.g4 hg.g4 hAB hq
  have e2 : ∀ q ∈ D2 A B, l2 A B (fun a b c d => f a b c d - g a b c d) q =
      l2 A B f q - l2 A B g q := fun q hq => by
    rw [l2, iLast_congr (G := fun p => l3 A B f p - l3 A B g p) hAB (fun t ht => e3 (q, t) ⟨hq, ht⟩)]
    exact iLast_sub (hf.g3 hAB) (hg.g3 hAB) hAB hq
  have e1 : ∀ t ∈ Icc A B, l1 A B (fun a b c d => f a b c d - g a b c d) t =
      l1 A B f t - l1 A B g t := fun t ht => by
    rw [l1, iLast_congr (G := fun p => l2 A B f p - l2 A B g p) hAB (fun s hs => e2 (t, s) ⟨ht, hs⟩)]
    exact iLast_sub (hf.g2 hAB) (hg.g2 hAB) hAB ht
  rw [N4_eq, N4_eq, N4_eq, intervalIntegral.integral_congr (g := fun t => l1 A B f t - l1 A B g t)
    (fun t ht => e1 t (by rwa [uIcc_of_le hAB] at ht))]
  exact intervalIntegral.integral_sub (hf.g1 hAB) (hg.g1 hAB)

lemma N4_mono {f g : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : Good4 A B f) (hg : Good4 A B g) (hAB : A ≤ B)
    (h : ∀ t₁ ∈ Icc A B, ∀ t₂ ∈ Icc A B, ∀ t₃ ∈ Icc A B, ∀ t₄ ∈ Icc A B,
      f t₁ t₂ t₃ t₄ ≤ g t₁ t₂ t₃ t₄) : N4 A B f ≤ N4 A B g := by
  have e3 : ∀ q ∈ D3 A B, l3 A B f q ≤ l3 A B g q := fun q hq =>
    iLast_mono hf.g4 hg.g4 hAB hq fun t ht => h _ hq.1.1 _ hq.1.2 _ hq.2 _ ht
  have e2 : ∀ q ∈ D2 A B, l2 A B f q ≤ l2 A B g q := fun q hq =>
    iLast_mono (hf.g3 hAB) (hg.g3 hAB) hAB hq fun t ht => e3 (q, t) ⟨hq, ht⟩
  have e1 : ∀ t ∈ Icc A B, l1 A B f t ≤ l1 A B g t := fun t ht =>
    iLast_mono (hf.g2 hAB) (hg.g2 hAB) hAB ht fun s hs => e2 (t, s) ⟨ht, hs⟩
  exact intervalIntegral.integral_mono_on hAB (hf.g1 hAB) (hg.g1 hAB) e1

lemma N4_zero : N4 A B (fun _ _ _ _ => 0) = 0 := by simp [N4]

lemma Good4.add {f g : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : Good4 A B f) (hg : Good4 A B g) :
    Good4 A B (fun a b c d => f a b c d + g a b c d) := by
  obtain ⟨hm, M, hM⟩ := hf
  obtain ⟨hm', M', hM'⟩ := hg
  exact ⟨hm.add hm', M + M', fun a ha b hb c hc d hd =>
    (abs_add_le _ _).trans (add_le_add (hM a ha b hb c hc d hd) (hM' a ha b hb c hc d hd))⟩

lemma Good4.sub {f g : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : Good4 A B f) (hg : Good4 A B g) :
    Good4 A B (fun a b c d => f a b c d - g a b c d) := by
  obtain ⟨hm, M, hM⟩ := hf
  obtain ⟨hm', M', hM'⟩ := hg
  exact ⟨hm.sub hm', M + M', fun a ha b hb c hc d hd =>
    (abs_sub _ _).trans (add_le_add (hM a ha b hb c hc d hd) (hM' a ha b hb c hc d hd))⟩

lemma Good4.abs {f : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : Good4 A B f) :
    Good4 A B (fun a b c d => |f a b c d|) := by
  obtain ⟨hm, M, hM⟩ := hf
  exact ⟨hm.abs, M, fun a ha b hb c hc d hd => by rw [abs_abs]; exact hM a ha b hb c hc d hd⟩

lemma good4_zero : Good4 A B (fun _ _ _ _ => 0) :=
  ⟨measurable_const, 0, fun _ _ _ _ _ _ _ _ => by simp⟩

lemma Good4.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : ∀ i ∈ s, Good4 A B (f i)) : Good4 A B (fun a b c d => ∑ i ∈ s, f i a b c d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (good4_zero (A := A) (B := B))
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma N4_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : ∀ i ∈ s, Good4 A B (f i)) (hAB : A ≤ B) :
    N4 A B (fun a b c d => ∑ i ∈ s, f i a b c d) = ∑ i ∈ s, N4 A B (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (N4_zero (A := A) (B := B))
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [N4_add (hf j (Finset.mem_insert_self _ _))
      (Good4.sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)) hAB,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma N4_abs_le {f : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : Good4 A B f) (hAB : A ≤ B) :
    |N4 A B f| ≤ N4 A B (fun a b c d => |f a b c d|) := by
  rw [abs_le]
  constructor
  · have h := N4_mono (good4_zero.sub hf) hf.abs hAB
      (fun a _ b _ c _ d _ => by simp only [zero_sub]; exact neg_le_abs _)
    rw [N4_sub good4_zero hf hAB, N4_zero] at h
    linarith
  · exact N4_mono hf hf.abs hAB (fun a _ b _ c _ d _ => le_abs_self _)

end DsA1

end

end Goldbach
