import Mathlib
import Conjectures.Goldbach.CircleCoefficient

open MeasureTheory

namespace Conjectures.Goldbach.WeightArcSplit_aux

noncomputable def E (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

noncomputable def S (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  Finset.sum (Finset.range (n + 1)) (fun k => (u k : ℂ) * E ((k : ℝ) * t))

noncomputable def Q (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

noncomputable def arcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}

noncomputable def fU (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ := (S n u t) ^ 2 * E (-(n : ℝ) * t)

noncomputable def majorU (n : ℕ) (u : ℕ → ℝ) : ℂ :=
  intervalIntegral (fun t => (arcs n).indicator (fU n u) t) (0 : ℝ) 1 volume

noncomputable def minorU (n : ℕ) (u : ℕ → ℝ) : ℂ :=
  intervalIntegral (fun t => (arcs n)ᶜ.indicator (fU n u) t) (0 : ℝ) 1 volume

noncomputable def conv (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  Finset.sum (Finset.range (n + 1)) (fun k => u k * v (n - k))

lemma measurable_arcs (R n : ℕ) :
    MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ R ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (R : ℝ) / ((q : ℝ) * (n : ℝ))} := by
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro a
  by_cases h : 1 ≤ q ∧ q ≤ R ∧ a ≤ q ∧ Nat.Coprime a q
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    have hmeas : MeasurableSet {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (R : ℝ) / (q * n)} :=
      measurableSet_le
        (show Continuous (fun t : ℝ => |t - (a : ℝ) / (q : ℝ)|) by fun_prop).measurable
        measurable_const
    convert hmeas using 1
    ext t
    exact ⟨fun h => h.2.2.2.2, fun h => ⟨h₁, h₂, h₃, h₄, h⟩⟩
  · convert MeasurableSet.empty (α := ℝ) using 1
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h₁, h₂, h₃, h₄, _⟩
    exact h ⟨h₁, h₂, h₃, h₄⟩

lemma continuous_fU (n : ℕ) (u : ℕ → ℝ) : Continuous (fU n u) := by
  unfold fU S E
  fun_prop

lemma indicator_integral_split {g : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s) (hg : Continuous g) :
    intervalIntegral (s.indicator g) (0 : ℝ) 1 volume +
      intervalIntegral (sᶜ.indicator g) (0 : ℝ) 1 volume =
      intervalIntegral g (0 : ℝ) 1 volume := by
  have hint : IntegrableOn g (Set.Ioc (0 : ℝ) 1) volume :=
    (hg.intervalIntegrable (μ := volume) (0 : ℝ) 1).1
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [MeasureTheory.integral_indicator hs, MeasureTheory.integral_indicator hs.compl]
  exact MeasureTheory.integral_add_compl hs hint

set_option maxHeartbeats 800000 in
/-- The `n`-th coefficient of the squared exponential sum of an arbitrary weight. -/
lemma coefficient (n : ℕ) (u : ℕ → ℝ) :
    intervalIntegral (fU n u) (0 : ℝ) 1 volume = ((conv u u n : ℝ) : ℂ) := by
  have h := Conjectures.Goldbach.CircleCoefficient n u
  dsimp only at h
  unfold fU S E conv
  exact h

lemma major_add_minor (n : ℕ) (u : ℕ → ℝ) :
    majorU n u + minorU n u = ((conv u u n : ℝ) : ℂ) := by
  have hsplit := indicator_integral_split (s := arcs n) (g := fU n u)
    (measurable_arcs (Q n) n) (continuous_fU n u)
  exact hsplit.trans (coefficient n u)

lemma re_major_add_minor (n : ℕ) (u : ℕ → ℝ) :
    (majorU n u).re + (minorU n u).re = conv u u n := by
  have h := congrArg Complex.re (major_add_minor n u)
  rw [Complex.add_re, Complex.ofReal_re] at h
  exact h

/-- A signed lower bound for the minor arc of `u` is the same as an upper bound for its major arc. -/
lemma per_n (n : ℕ) (u : ℕ → ℝ) (e : ℝ) :
    -(e * (n : ℝ)) ≤ (minorU n u).re ↔ (majorU n u).re ≤ conv u u n + e * (n : ℝ) := by
  have h := re_major_add_minor n u
  constructor <;> intro hh <;> linarith

end Conjectures.Goldbach.WeightArcSplit_aux

theorem Conjectures.Goldbach.WeightArcSplit :
    ∀ (n : ℕ) (u : ℕ → ℝ) (e : ℝ),
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) =>
        Finset.sum (Finset.range (n + 1)) (fun k => (u k : ℂ) * E ((k : ℝ) * t))
      let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
      let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}
      let f := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => (S n u t) ^ 2 * E (-(n : ℝ) * t)
      let major := fun (n : ℕ) (u : ℕ → ℝ) =>
        intervalIntegral (fun t => (arcs n).indicator (f n u) t) (0 : ℝ) 1 MeasureTheory.volume
      let minor := fun (n : ℕ) (u : ℕ → ℝ) =>
        intervalIntegral (fun t => (arcs n)ᶜ.indicator (f n u) t) (0 : ℝ) 1 MeasureTheory.volume
      let conv := fun (u v : ℕ → ℝ) (n : ℕ) =>
        Finset.sum (Finset.range (n + 1)) (fun k => u k * v (n - k))
      major n u + minor n u = ((conv u u n : ℝ) : ℂ) ∧
      (major n u).re + (minor n u).re = conv u u n ∧
      (-(e * (n : ℝ)) ≤ (minor n u).re ↔ (major n u).re ≤ conv u u n + e * (n : ℝ)) := by
  intro n u e
  dsimp only
  change Conjectures.Goldbach.WeightArcSplit_aux.majorU n u +
      Conjectures.Goldbach.WeightArcSplit_aux.minorU n u =
      ((Conjectures.Goldbach.WeightArcSplit_aux.conv u u n : ℝ) : ℂ) ∧
    (Conjectures.Goldbach.WeightArcSplit_aux.majorU n u).re +
      (Conjectures.Goldbach.WeightArcSplit_aux.minorU n u).re =
      Conjectures.Goldbach.WeightArcSplit_aux.conv u u n ∧
    (-(e * (n : ℝ)) ≤ (Conjectures.Goldbach.WeightArcSplit_aux.minorU n u).re ↔
      (Conjectures.Goldbach.WeightArcSplit_aux.majorU n u).re ≤
        Conjectures.Goldbach.WeightArcSplit_aux.conv u u n + e * (n : ℝ))
  exact ⟨Conjectures.Goldbach.WeightArcSplit_aux.major_add_minor n u,
    Conjectures.Goldbach.WeightArcSplit_aux.re_major_add_minor n u,
    Conjectures.Goldbach.WeightArcSplit_aux.per_n n u e⟩
