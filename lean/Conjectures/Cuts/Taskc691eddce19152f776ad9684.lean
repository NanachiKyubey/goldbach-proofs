import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

/-!
Oriented separating side axis for two interior-disjoint unit squares.

The proof is adapted from the accepted module `Conjectures.Cuts.Task1c5a33a3bf44e6dc9ea32f2a`
(same separating-axis statement with the first square centred at the origin), whose geometric
core is reproduced here under our own auxiliary namespace:

* `square_meets_slab`: a unit square strictly overlaps a third open strip of half-width `1/2`
  as soon as the two projected intervals overlap strictly; the witness is the point of the
  square on the segment joining the two support points, i.e. the centre moved by
  `t * sign(a . e)` along `a` and `t * sign(a^perp . e)` along `a^perp` with
  `t = (e . d - e . c) / (width + 1)`.
* `four_meet`: Helly's theorem in the plane (dimension 2) for four convex sets: if every three
  of them meet, all four meet.

Contrapositive: if none of the eight side normals separates the two squares with the required
gap, then the four open strips `|u . p| < 1/2`, `|u^perp . p| < 1/2`,
`|w . (p - delta)| < 1/2`, `|w^perp . (p - delta)| < 1/2` satisfy the hypothesis of
`four_meet`, so some point lies in the interior of both squares, contradicting the hypothesis.
-/

namespace Conjectures.Cuts.Taskc691eddce19152f776ad9684_aux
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

/-- The eight admissible axes of the statement. -/
private def axes (a b c d e1 e2 : ℝ) : Prop :=
  (e1, e2) = (a, b) ∨ (e1, e2) = (-a, -b) ∨ (e1, e2) = (-b, a) ∨ (e1, e2) = (b, -a) ∨
    (e1, e2) = (c, d) ∨ (e1, e2) = (-c, -d) ∨ (e1, e2) = (-d, c) ∨ (e1, e2) = (d, -c)

/-- The separating-axis statement with the first square centred at the origin; adapted from
`Conjectures.Cuts.Task1c5a33a3bf44e6dc9ea32f2a`. -/
private theorem origin_version (a b c d dx dy : ℝ)
    (hu : a ^ (2 : ℕ) + b ^ (2 : ℕ) = (1 : ℝ)) (hw : c ^ (2 : ℕ) + d ^ (2 : ℕ) = (1 : ℝ))
    (disjoint : ∀ (x11 x12 : ℝ),
      |a * x11 + b * x12| < (1 / 2 : ℝ) ∧ |-b * x11 + a * x12| < (1 / 2 : ℝ) →
      ¬(|c * (x11 - dx) + d * (x12 - dy)| < (1 / 2 : ℝ) ∧
        |-d * (x11 - dx) + c * (x12 - dy)| < (1 / 2 : ℝ))) :
    ∃ e1 e2 : ℝ, axes a b c d e1 e2 ∧
      (|a * e1 + b * e2| + |-b * e1 + a * e2|) + (|c * e1 + d * e2| + |-d * e1 + c * e2|) ≤
        (2 : ℝ) * (e1 * dx + e2 * dy) := by
  let u : AxisPlane := (a,b)
  let w : AxisPlane := (c,d)
  let delta : AxisPlane := (dx,dy)
  have un : sDot u u = 1 := by simpa [sDot,u,pow_two] using hu
  have wn : sDot w w = 1 := by simpa [sDot,w,pow_two] using hw
  obtain ⟨uu,ut⟩ := own_widths u un
  obtain ⟨ww,wt⟩ := own_widths w wn
  by_contra none
  push Not at none
  have fail (e : AxisPlane) (he : axes a b c d e.1 e.2) :
      2 * sDot e delta < sWidth u e + sWidth w e := by
    exact none e.1 e.2 he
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

/-- A support width along a nonzero axis is positive. -/
private theorem width_pos (a b e1 e2 : ℝ) (ha : a ^ (2 : ℕ) + b ^ (2 : ℕ) = (1 : ℝ))
    (he : e1 ^ (2 : ℕ) + e2 ^ (2 : ℕ) = (1 : ℝ)) :
    (0 : ℝ) < |a * e1 + b * e2| + |-b * e1 + a * e2| := by
  have hid : (a * e1 + b * e2) ^ (2 : ℕ) + (-b * e1 + a * e2) ^ (2 : ℕ)
      = (a ^ (2 : ℕ) + b ^ (2 : ℕ)) * (e1 ^ (2 : ℕ) + e2 ^ (2 : ℕ)) := by ring
  have h1 : (a * e1 + b * e2) ^ (2 : ℕ) = |a * e1 + b * e2| ^ (2 : ℕ) := (sq_abs _).symm
  have h2 : (-b * e1 + a * e2) ^ (2 : ℕ) = |-b * e1 + a * e2| ^ (2 : ℕ) := (sq_abs _).symm
  have hn1 : (0 : ℝ) ≤ |a * e1 + b * e2| := abs_nonneg _
  have hn2 : (0 : ℝ) ≤ |-b * e1 + a * e2| := abs_nonneg _
  nlinarith

/-- An axis in the admissible list has unit length when both frames are unit. -/
private theorem axes_unit (a b c d e1 e2 : ℝ) (ha : a ^ (2 : ℕ) + b ^ (2 : ℕ) = (1 : ℝ))
    (hb : c ^ (2 : ℕ) + d ^ (2 : ℕ) = (1 : ℝ)) (hax : axes a b c d e1 e2) :
    e1 ^ (2 : ℕ) + e2 ^ (2 : ℕ) = (1 : ℝ) := by
  rcases hax with h | h | h | h | h | h | h | h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]; exact ha
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]; linear_combination ha
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]; linear_combination ha
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]; linear_combination ha
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]; exact hb
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]; linear_combination hb
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]; linear_combination hb
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]; linear_combination hb

end
end Conjectures.Cuts.Taskc691eddce19152f776ad9684_aux

theorem Conjectures.Cuts.Taskc691eddce19152f776ad9684 :
    have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => (x5, x6) = (x1, x2) ∨ (x5, x6) = (-x1, -x2) ∨ (x5, x6) = (-x2, x1) ∨ (x5, x6) = (x2, -x1) ∨ (x5, x6) = (x3, x4) ∨ (x5, x6) = (-x3, -x4) ∨ (x5, x6) = (-x4, x3) ∨ (x5, x6) = (x4, -x3); have x2 : ℝ → ℝ → ℝ → ℝ → ℝ := fun (x2 x3 x4 x5 : ℝ) => |x2 * x4 + x3 * x5| + |-x3 * x4 + x2 * x5|; ∀ (x3 x4 x5 x6 x7 x8 x9 x10 : ℝ), x5 ^ (2 : ℕ) + x6 ^ (2 : ℕ) = (1 : ℝ) → x9 ^ (2 : ℕ) + x10 ^ (2 : ℕ) = (1 : ℝ) → (∀ (x13 x14 : ℝ), |x5 * (x13 - x3) + x6 * (x14 - x4)| < (1 / 2 : ℝ) ∧ |-x6 * (x13 - x3) + x5 * (x14 - x4)| < (1 / 2 : ℝ) → ¬(|x9 * (x13 - x7) + x10 * (x14 - x8)| < (1 / 2 : ℝ) ∧ |-x10 * (x13 - x7) + x9 * (x14 - x8)| < (1 / 2 : ℝ))) → ∃ (x14 : ℝ) (x15 : ℝ), x1 x5 x6 x9 x10 x14 x15 ∧ (0 : ℝ) < x14 * (x7 - x3) + x15 * (x8 - x4) ∧ x2 x5 x6 x14 x15 + x2 x9 x10 x14 x15 ≤ (2 : ℝ) * (x14 * (x7 - x3) + x15 * (x8 - x4)) := by
  classical
  intro axesF widthF x3 x4 x5 x6 x7 x8 x9 x10 hA hB hdisj
  have hshift : ∀ (x11 x12 : ℝ),
      |x5 * x11 + x6 * x12| < (1 / 2 : ℝ) ∧ |-x6 * x11 + x5 * x12| < (1 / 2 : ℝ) →
      ¬(|x9 * (x11 - (x7 - x3)) + x10 * (x12 - (x8 - x4))| < (1 / 2 : ℝ) ∧
        |-x10 * (x11 - (x7 - x3)) + x9 * (x12 - (x8 - x4))| < (1 / 2 : ℝ)) := by
    intro x11 x12 h
    have e1 : x5 * ((x11 + x3) - x3) + x6 * ((x12 + x4) - x4) = x5 * x11 + x6 * x12 := by ring
    have e2 : -x6 * ((x11 + x3) - x3) + x5 * ((x12 + x4) - x4) = -x6 * x11 + x5 * x12 := by ring
    have e3 : x9 * (x11 - (x7 - x3)) + x10 * (x12 - (x8 - x4))
        = x9 * ((x11 + x3) - x7) + x10 * ((x12 + x4) - x8) := by ring
    have e4 : -x10 * (x11 - (x7 - x3)) + x9 * (x12 - (x8 - x4))
        = -x10 * ((x11 + x3) - x7) + x9 * ((x12 + x4) - x8) := by ring
    rw [e3, e4]
    exact hdisj (x11 + x3) (x12 + x4) ⟨by rw [e1]; exact h.1, by rw [e2]; exact h.2⟩
  obtain ⟨e1, e2, hax, hsep⟩ :=
    Conjectures.Cuts.Taskc691eddce19152f776ad9684_aux.origin_version x5 x6 x9 x10
      (x7 - x3) (x8 - x4) hA hB hshift
  have hpos : (0 : ℝ) < |x5 * e1 + x6 * e2| + |-x6 * e1 + x5 * e2| :=
    Conjectures.Cuts.Taskc691eddce19152f776ad9684_aux.width_pos x5 x6 e1 e2 hA
      (Conjectures.Cuts.Taskc691eddce19152f776ad9684_aux.axes_unit x5 x6 x9 x10 e1 e2 hA hB hax)
  have hposB : (0 : ℝ) ≤ |x9 * e1 + x10 * e2| + |-x10 * e1 + x9 * e2| := by positivity
  refine ⟨e1, e2, hax, ?_, ?_⟩
  · linarith
  · exact hsep
