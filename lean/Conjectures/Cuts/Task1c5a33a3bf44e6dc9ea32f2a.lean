import Mathlib.Analysis.Convex.Radon
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring.RingNF

namespace Conjectures.Cuts
noncomputable section

private abbrev AxisPlane := ℝ × ℝ

private def sDot (v p : AxisPlane) : ℝ := v.1 * p.1 + v.2 * p.2
private def turn (v : AxisPlane) : AxisPlane := (-v.2, v.1)
private def sWidth (u e : AxisPlane) : ℝ := |sDot u e| + |sDot (turn u) e|
private def slab (e c : AxisPlane) : Set AxisPlane := {p | |sDot e (p - c)| < 1 / 2}

private theorem dot_sub_right (e p q : AxisPlane) : sDot e (p - q) = sDot e p - sDot e q := by
  change e.1 * (p.1 - q.1) + e.2 * (p.2 - q.2) = _
  unfold sDot
  ring

private theorem dot_zero_right (e : AxisPlane) : sDot e 0 = 0 := by simp [sDot]

private theorem dot_neg_left (e x : AxisPlane) : sDot (-e) x = -sDot e x := by
  simp [sDot]; ring

private theorem width_on_neg (a e : AxisPlane) : sWidth a (-e) = sWidth a e := by
  have h (b : AxisPlane) : sDot b (-e) = -sDot b e := by simp [sDot]; ring
  simp only [sWidth, h, abs_neg]

private theorem own_widths (u : AxisPlane) (hu : sDot u u = 1) :
    sWidth u u = 1 ∧ sWidth u (turn u) = 1 := by
  have h₁ : sDot (turn u) u = 0 := by simp [sDot, turn]; ring
  have h₂ : sDot u (turn u) = 0 := by simp [sDot, turn]; ring
  have h₃ : sDot (turn u) (turn u) = sDot u u := by simp [sDot, turn]; ring
  simp [sWidth, h₁, h₂, h₃, hu]

private theorem slab_convex (e c : AxisPlane) : Convex ℝ (slab e c) := by
  let f : AxisPlane →ₗ[ℝ] ℝ := e.1 • LinearMap.fst ℝ ℝ ℝ + e.2 • LinearMap.snd ℝ ℝ ℝ
  have h : slab e c = f ⁻¹' Set.Ioo (sDot e c - 1 / 2) (sDot e c + 1 / 2) := by
    ext p
    change |sDot e (p - c)| < (1 / 2 : ℝ) ↔ sDot e c - 1 / 2 < sDot e p ∧ sDot e p < sDot e c + 1 / 2
    rw [dot_sub_right, abs_lt]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [h]
  exact (convex_Ioo _ _).linear_preimage f

private def edgeSign (x : ℝ) : ℝ := if x < 0 then -1 else 1

private theorem edgeSign_abs (x : ℝ) : |edgeSign x| = 1 := by
  by_cases h : x < 0 <;> simp [edgeSign, h]

private theorem edgeSign_mul (x : ℝ) : edgeSign x * x = |x| := by
  by_cases h : x < 0
  · simp [edgeSign, h, abs_of_neg h]
  · simp [edgeSign, h, abs_of_nonneg (le_of_not_gt h)]

/-- A strict projected overlap supplies a point of the square in the third open strip. -/
private theorem square_meets_slab (a c e d : AxisPlane) (ha : sDot a a = 1)
    (H : 2 * |sDot e d - sDot e c| < sWidth a e + 1) :
    ∃ p, p ∈ slab a c ∧ p ∈ slab (turn a) c ∧ p ∈ slab e d := by
  let k := sDot e d - sDot e c
  let w := sWidth a e
  let t := k / (w + 1)
  have hw : 0 < w + 1 := add_pos_of_nonneg_of_pos (add_nonneg (abs_nonneg _) (abs_nonneg _)) zero_lt_one
  have ht : |t| < 1 / 2 := by
    change |k / (w + 1)| < _
    rw [abs_div, abs_of_pos hw, div_lt_iff₀ hw]
    change 2 * |k| < w + 1 at H
    linarith only [H]
  let r := t * edgeSign (sDot a e)
  let s := t * edgeSign (sDot (turn a) e)
  let p : AxisPlane := (c.1 + r * a.1 - s * a.2, c.2 + r * a.2 + s * a.1)
  have h₁ : sDot a p - sDot a c = r := calc
    _ = r * sDot a a := by dsimp only [p, sDot]; ring
    _ = r := by rw [ha, mul_one]
  have h₂ : sDot (turn a) p - sDot (turn a) c = s := calc
    _ = s * sDot a a := by dsimp only [p, sDot, turn]; ring
    _ = s := by rw [ha, mul_one]
  have h₃ : sDot e p - sDot e c = t * w := calc
    _ = r * sDot a e + s * sDot (turn a) e := by dsimp only [p, sDot, turn]; ring
    _ = t * w := by simp only [r, s, mul_assoc, edgeSign_mul, w, sWidth, mul_add]
  have kt : t * (w + 1) = k := div_mul_cancel₀ k hw.ne'
  have h₄ : sDot e p - sDot e d = -t := by
    change t * (w + 1) = sDot e d - sDot e c at kt
    linarith only [kt, h₃]
  refine ⟨p, ?_, ?_, ?_⟩
  · change |sDot a (p - c)| < (1 / 2 : ℝ)
    rw [dot_sub_right, h₁, show |r| = |t| by simp [r, abs_mul, edgeSign_abs]]
    exact ht
  · change |sDot (turn a) (p - c)| < (1 / 2 : ℝ)
    rw [dot_sub_right, h₂, show |s| = |t| by simp [s, abs_mul, edgeSign_abs]]
    exact ht
  · change |sDot e (p - d)| < (1 / 2 : ℝ)
    rw [dot_sub_right, h₄, abs_neg]
    exact ht

/-- For four convex plane sets, a witness in each three suffices. -/
private theorem four_meet {A B C D : Set AxisPlane} (a : Convex ℝ A) (b : Convex ℝ B)
    (c : Convex ℝ C) (d : Convex ℝ D)
    (abc : ∃ p, p ∈ A ∧ p ∈ B ∧ p ∈ C) (abd : ∃ p, p ∈ A ∧ p ∈ B ∧ p ∈ D)
    (cda : ∃ p, p ∈ C ∧ p ∈ D ∧ p ∈ A) (cdb : ∃ p, p ∈ C ∧ p ∈ D ∧ p ∈ B) :
    ∃ p, p ∈ A ∧ p ∈ B ∧ p ∈ C ∧ p ∈ D := by
  classical
  let F : Fin 4 → Set AxisPlane := ![A, B, C, D]
  have conv (i : Fin 4) : Convex ℝ (F i) := by fin_cases i <;> first | exact a | exact b | exact c | exact d
  have missOne (m : Fin 4) : ∃ p, ∀ i : Fin 4, i ≠ m → p ∈ F i := by
    fin_cases m
    · obtain ⟨p,hc,hd,hb⟩ := cdb
      refine ⟨p, ?_⟩; intro i hi; fin_cases i <;> first | exact (hi rfl).elim | exact hb | exact hc | exact hd
    · obtain ⟨p,hc,hd,ha⟩ := cda
      refine ⟨p, ?_⟩; intro i hi; fin_cases i <;> first | exact (hi rfl).elim | exact ha | exact hc | exact hd
    · obtain ⟨p,ha,hb,hd⟩ := abd
      refine ⟨p, ?_⟩; intro i hi; fin_cases i <;> first | exact (hi rfl).elim | exact ha | exact hb | exact hd
    · obtain ⟨p,ha,hb,hc⟩ := abc
      refine ⟨p, ?_⟩; intro i hi; fin_cases i <;> first | exact (hi rfl).elim | exact ha | exact hb | exact hc
  have dim : Module.finrank ℝ AxisPlane = 2 := by simp [AxisPlane]
  have allFour : (⋂ i ∈ (Finset.univ : Finset (Fin 4)), F i).Nonempty := by
    apply Convex.helly_theorem' (𝕜 := ℝ) (fun i _ => conv i)
    intro I _ hI
    have hm : ∃ m, m ∉ I := by
      by_contra! hall
      have he := Finset.eq_univ_of_forall hall
      rw [he, dim] at hI
      norm_num at hI
    obtain ⟨m,hm⟩ := hm
    obtain ⟨p,hp⟩ := missOne m
    exact ⟨p, Set.mem_iInter₂.mpr (fun i hi => hp i (fun h => hm (h ▸ hi)))⟩
  obtain ⟨p,hp⟩ := allFour
  have h (i : Fin 4) : p ∈ F i := Set.mem_iInter₂.mp hp i (Finset.mem_univ _)
  exact ⟨p,h 0,h 1,h 2,h 3⟩

theorem Task1c5a33a3bf44e6dc9ea32f2a :
    have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => (x5, x6) = (x1, x2) ∨ (x5, x6) = (-x1, -x2) ∨ (x5, x6) = (-x2, x1) ∨ (x5, x6) = (x2, -x1) ∨ (x5, x6) = (x3, x4) ∨ (x5, x6) = (-x3, -x4) ∨ (x5, x6) = (-x4, x3) ∨ (x5, x6) = (x4, -x3); have x2 : ℝ → ℝ → ℝ → ℝ → ℝ := fun (x2 x3 x4 x5 : ℝ) => |x2 * x4 + x3 * x5| + |-x3 * x4 + x2 * x5|; ∀ (x3 x4 x5 x6 x7 x8 : ℝ), x3 ^ (2 : ℕ) + x4 ^ (2 : ℕ) = (1 : ℝ) → x5 ^ (2 : ℕ) + x6 ^ (2 : ℕ) = (1 : ℝ) → (∀ (x11 x12 : ℝ), |x3 * x11 + x4 * x12| < (1 / 2 : ℝ) ∧ |-x4 * x11 + x3 * x12| < (1 / 2 : ℝ) → ¬(|x5 * (x11 - x7) + x6 * (x12 - x8)| < (1 / 2 : ℝ) ∧ |-x6 * (x11 - x7) + x5 * (x12 - x8)| < (1 / 2 : ℝ))) → ∃ (x12 : ℝ) (x13 : ℝ), x1 x3 x4 x5 x6 x12 x13 ∧ x2 x3 x4 x12 x13 + x2 x5 x6 x12 x13 ≤ (2 : ℝ) * (x12 * x7 + x13 * x8) := by
  classical
  intro axes proj a b c d dx dy hu hw disjoint
  let u : AxisPlane := (a,b)
  let w : AxisPlane := (c,d)
  let delta : AxisPlane := (dx,dy)
  have un : sDot u u = 1 := by simpa [sDot,u,pow_two] using hu
  have wn : sDot w w = 1 := by simpa [sDot,w,pow_two] using hw
  obtain ⟨uu,ut⟩ := own_widths u un
  obtain ⟨ww,wt⟩ := own_widths w wn
  by_contra none
  have fail (e : AxisPlane) (he : axes a b c d e.1 e.2) :
      2 * sDot e delta < sWidth u e + sWidth w e := by
    apply lt_of_not_ge
    intro h
    exact none ⟨e.1,e.2,he,h⟩
  have both (e : AxisPlane) (hp : axes a b c d e.1 e.2) (hm : axes a b c d (-e).1 (-e).2) :
      2 * |sDot e delta| < sWidth u e + sWidth w e := by
    have pos := fail e hp
    have neg := fail (-e) hm
    rw [dot_neg_left, width_on_neg, width_on_neg] at neg
    rcases le_total 0 (sDot e delta) with h | h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h]
  have first (e : AxisPlane) (he : sWidth w e = 1)
      (h : 2 * |sDot e delta| < sWidth u e + sWidth w e) :
      ∃ p, p ∈ slab u 0 ∧ p ∈ slab (turn u) 0 ∧ p ∈ slab e delta := by
    apply square_meets_slab u 0 e delta un
    simpa only [dot_zero_right, sub_zero, he] using h
  have second (e : AxisPlane) (he : sWidth u e = 1)
      (h : 2 * |sDot e delta| < sWidth u e + sWidth w e) :
      ∃ p, p ∈ slab w delta ∧ p ∈ slab (turn w) delta ∧ p ∈ slab e 0 := by
    apply square_meets_slab w delta e 0 wn
    simpa only [dot_zero_right, zero_sub, abs_neg, he, add_comm (1 : ℝ) (sWidth w e)] using h
  obtain ⟨p,ha,hb,hc,hd⟩ := four_meet (slab_convex u 0) (slab_convex (turn u) 0)
    (slab_convex w delta) (slab_convex (turn w) delta)
    (first w ww (both w (by simp [axes,w]) (by simp [axes,w])))
    (first (turn w) wt (both (turn w) (by simp [axes,w,turn]) (by simp [axes,w,turn])))
    (second u uu (both u (by simp [axes,u]) (by simp [axes,u])))
    (second (turn u) ut (both (turn u) (by simp [axes,u,turn]) (by simp [axes,u,turn])))
  change |sDot u (p - 0)| < (1 / 2 : ℝ) at ha
  change |sDot (turn u) (p - 0)| < (1 / 2 : ℝ) at hb
  rw [sub_zero] at ha hb
  exact disjoint p.1 p.2 ⟨ha,hb⟩ ⟨hc,hd⟩

end
end Conjectures.Cuts
