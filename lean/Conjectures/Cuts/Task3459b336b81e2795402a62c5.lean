import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

namespace CertificateSearch

def localInside (a b X Y : ℝ) : Prop :=
  |a * X + b * Y| < 1 / 2 ∧ |(-b) * X + a * Y| < 1 / 2

private lemma neg_frame (a b X Y : ℝ) :
    localInside (-a) (-b) X Y ↔ localInside a b X Y := by
  unfold localInside
  have h1 : -a * X + -b * Y = -(a * X + b * Y) := by ring
  have h2 : -(-b) * X + -a * Y = -((-b) * X + a * Y) := by ring
  rw [h1, h2, abs_neg, abs_neg]

private lemma quarter_frame (a b X Y : ℝ) :
    localInside b (-a) X Y ↔ localInside a b X Y := by
  unfold localInside
  have h1 : b * X + -a * Y = -((-b) * X + a * Y) := by ring
  have h2 : -(-a) * X + b * Y = a * X + b * Y := by ring
  rw [h1, h2, abs_neg, and_comm]

theorem canonical_frame (a b : ℝ) (hunit : a ^ 2 + b ^ 2 = 1) :
    ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧ 0 ≤ u ∧ |v| ≤ u ∧
      |u| + |v| = |a| + |b| ∧
      ∀ X Y, localInside u v X Y ↔ localInside a b X Y := by
  by_cases hmajor : |b| ≤ |a|
  · by_cases ha : 0 ≤ a
    · refine ⟨a, b, hunit, ha, ?_, rfl, ?_⟩
      · simpa only [abs_of_nonneg ha] using hmajor
      · intro X Y; rfl
    · have ha' : a ≤ 0 := le_of_not_ge ha
      refine ⟨-a, -b, ?_, by linarith, ?_, ?_, ?_⟩
      · simpa only [neg_sq] using hunit
      · simpa only [abs_neg, abs_of_nonpos ha'] using hmajor
      · simp only [abs_neg]
      · exact neg_frame a b
  · have hmajor' : |a| ≤ |b| := le_of_not_ge hmajor
    by_cases hb : 0 ≤ b
    · refine ⟨b, -a, ?_, hb, ?_, ?_, ?_⟩
      · nlinarith
      · simpa only [abs_neg, abs_of_nonneg hb] using hmajor'
      · simp only [abs_neg, add_comm]
      · exact quarter_frame a b
    · have hb' : b ≤ 0 := le_of_not_ge hb
      refine ⟨-b, a, ?_, by linarith, ?_, ?_, ?_⟩
      · nlinarith
      · simpa only [abs_of_nonpos hb'] using hmajor'
      · simp only [abs_neg, add_comm]
      · intro X Y
        have hn := neg_frame b (-a) X Y
        simp only [neg_neg] at hn
        exact hn.trans (quarter_frame a b X Y)


end CertificateSearch

namespace Sq17

/-- The closed unit square with centre `(cx, cy)` whose sides are parallel to `(ux, uy)` and
`(-uy, ux)`: the points whose two coordinates in that frame are at most 1/2 in absolute value.
It is a genuine unit square exactly when `(ux, uy)` is a unit vector. -/
def sq (cx cy ux uy : ℝ) : Set (ℝ × ℝ) :=
  {p | |(p.1 - cx) * ux + (p.2 - cy) * uy| ≤ 1/2 ∧ |(p.2 - cy) * ux - (p.1 - cx) * uy| ≤ 1/2}

/-- A set is a unit square if it is `sq` of some centre and some unit direction. -/
def IsUnitSquare (S : Set (ℝ × ℝ)) : Prop :=
  ∃ cx cy ux uy : ℝ, ux ^ 2 + uy ^ 2 = 1 ∧ S = sq cx cy ux uy

end Sq17

/-!
Proof contracts for connected propagation certificates.
These are proved theorems about arbitrary pose domains, not a completed
formalization of the Python checker, trigonometric enclosures, or the n=17 result.
-/
namespace Sq17.Propagation

variable {Owner Pose : Type*}

/-- A hypothetical packing is represented by the current pose domains. -/
def Represents (D : Owner → Set Pose) (p : Owner → Pose) : Prop :=
  ∀ i, p i ∈ D i

/-- Replacing one domain preserves a packing if every removed pose conflicts
with every pose in another owner's current domain. -/
theorem pair_prune [DecidableEq Owner]
    (D : Owner → Set Pose) (p : Owner → Pose)
    (compatible : Pose → Pose → Prop) (i j : Owner) (after : Set Pose)
    (hrep : Represents D p) (hpair : compatible (p i) (p j))
    (hremove : ∀ x ∈ D i, x ∉ after → ∀ y ∈ D j, ¬ compatible x y) :
    Represents (Function.update D i after) p := by
  intro k
  by_cases hk : k = i
  · subst k
    simp only [Function.update_self]
    by_contra hx
    exact hremove (p i) (hrep i) hx (p j) (hrep j) hpair
  · simpa [Function.update_of_ne hk] using hrep k

/-- A point satisfying a necessary wall constraint survives a certified wall cut. -/
theorem wall_prune [DecidableEq Owner]
    (D : Owner → Set Pose) (p : Owner → Pose) (i : Owner)
    (after legal : Set Pose) (hrep : Represents D p) (hlegal : p i ∈ legal)
    (hremove : ∀ x ∈ D i, x ∉ after → x ∉ legal) :
    Represents (Function.update D i after) p := by
  intro k
  by_cases hk : k = i
  · subst k
    simp only [Function.update_self]
    by_contra hx
    exact hremove (p i) (hrep i) hx hlegal
  · simpa [Function.update_of_ne hk] using hrep k

/-- Every represented packing chooses a child of a covering branch. Closed
boundary poses may belong to both children; no strict split is assumed. -/
theorem branch_cover [DecidableEq Owner]
    (D : Owner → Set Pose) (p : Owner → Pose) (i : Owner)
    (left right : Set Pose) (hrep : Represents D p)
    (hcover : D i ⊆ left ∪ right) :
    Represents (Function.update D i left) p ∨
    Represents (Function.update D i right) p := by
  rcases hcover (hrep i) with hl | hr
  · left
    intro k
    by_cases hk : k = i
    · subst k; simpa using hl
    · simpa [Function.update_of_ne hk] using hrep k
  · right
    intro k
    by_cases hk : k = i
    · subst k; simpa using hr
    · simpa [Function.update_of_ne hk] using hrep k

/-- An empty owner is incompatible with representation of a complete packing. -/
theorem empty_owner (D : Owner → Set Pose) (p : Owner → Pose)
    (i : Owner) (hempty : D i = ∅) : ¬ Represents D p := by
  intro h
  have hi := h i
  rw [hempty] at hi
  exact hi

/-- The connected invariant is preserved across any finite sequence. -/
theorem chain_preserves (D : ℕ → Owner → Set Pose) (p : Owner → Pose)
    (hstart : Represents (D 0) p)
    (hstep : ∀ k, Represents (D k) p → Represents (D (k+1)) p) :
    ∀ k, Represents (D k) p := by
  intro k
  induction k with
  | zero => exact hstart
  | succ k ih => exact hstep k ih

/-- A certified incompatible subfamily excludes every larger family containing
it. This is the logical basis for reusing a small pattern across many orbits. -/
theorem subfamily_exclusion {Small Big : Type*}
    (D : Big → Set Pose) (embed : Small → Big) (hinj : Function.Injective embed)
    (compatible : Pose → Pose → Prop)
    (hsmall : ¬ ∃ p : Small → Pose,
      Represents (D ∘ embed) p ∧ ∀ i j, i ≠ j → compatible (p i) (p j)) :
    ¬ ∃ p : Big → Pose,
      Represents D p ∧ ∀ i j, i ≠ j → compatible (p i) (p j) := by
  rintro ⟨p, hrep, hpair⟩
  apply hsmall
  refine ⟨p ∘ embed, ?_, ?_⟩
  · intro i
    exact hrep (embed i)
  · intro i j hij
    exact hpair (embed i) (embed j) (fun h => hij (hinj h))

/-- Checking a strict affine inequality on vertices proves it throughout their
convex hull. This is the continuous step used by removed-piece certificates. -/
theorem strict_linear_on_hull
    (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (V : Set (ℝ × ℝ)) (b : ℝ)
    (hvertices : ∀ v ∈ V, b < f v) :
    ∀ x ∈ convexHull ℝ V, b < f x := by
  exact convexHull_min (t := {x | b < f x}) hvertices
    (convex_halfSpace_gt ⟨f.map_add, f.map_smul⟩ b)

/-- Convex removed pieces covered by a certified strict half-plane contain
no feasible centre on its opposite closed half-plane. -/
theorem removed_piece_disjoint
    (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (V : Set (ℝ × ℝ)) (b : ℝ)
    (hvertices : ∀ v ∈ V, b < f v) :
    Disjoint (convexHull ℝ V) {x | f x ≤ b} := by
  rw [Set.disjoint_left]
  intro x hx hlegal
  exact (not_lt_of_ge hlegal) (strict_linear_on_hull f V b hvertices x hx)

end Sq17.Propagation

/-!
Geometric core containment for the connected propagation checker, stated using
the project's actual `Sq17.sq` definition. The checker must still certify the
support bound throughout each angle interval. This module proves the geometric
implication of that bound.
-/
namespace Sq17.Propagation

noncomputable def corePoint (cx cy c s h a b : ℝ) : ℝ × ℝ :=
  (cx + h / 2 * (a * c - b * s), cy + h / 2 * (a * s + b * c))

def core (cx cy c s h : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ p = corePoint cx cy c s h a b}

theorem abs_linear_box (a b D X : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * D + b * X| ≤ |D| + |X| := by
  calc
    |a * D + b * X| ≤ |a * D| + |b * X| := abs_add_le _ _
    _ = |a| * |D| + |b| * |X| := by rw [abs_mul, abs_mul]
    _ ≤ |D| + |X| := by
      simpa only [one_mul] using add_le_add
        (mul_le_mul_of_nonneg_right ha (abs_nonneg D))
        (mul_le_mul_of_nonneg_right hb (abs_nonneg X))

/-- The support inequality checked for a row implies containment of every
point of its core in the corresponding real unit-square predicate. The core
direction need not be exactly normalized, matching the dyadic trace format. -/
theorem corePoint_mem_sq (cx cy c s h a b u v : ℝ)
    (hh : 0 ≤ h) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hsupport : h * (|c*u+s*v| + |c*v-s*u|) ≤ 1) :
    corePoint cx cy c s h a b ∈ Sq17.sq cx cy u v := by
  have hfirst := abs_linear_box a b (c*u+s*v) (c*v-s*u) ha hb
  have hsecond := abs_linear_box b (-a) (c*u+s*v) (c*v-s*u) hb (by simpa using ha)
  have hscale : 0 ≤ h/2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hfirst hscale
  have h2 := mul_le_mul_of_nonneg_left hsecond hscale
  change |((corePoint cx cy c s h a b).1-cx)*u +
      ((corePoint cx cy c s h a b).2-cy)*v| ≤ 1/2 ∧
    |((corePoint cx cy c s h a b).2-cy)*u -
      ((corePoint cx cy c s h a b).1-cx)*v| ≤ 1/2
  have hx : ((corePoint cx cy c s h a b).1-cx)*u +
      ((corePoint cx cy c s h a b).2-cy)*v =
      h/2*(a*(c*u+s*v)+b*(c*v-s*u)) := by dsimp [corePoint]; ring
  have hy : ((corePoint cx cy c s h a b).2-cy)*u -
      ((corePoint cx cy c s h a b).1-cx)*v =
      h/2*(b*(c*u+s*v)+(-a)*(c*v-s*u)) := by dsimp [corePoint]; ring
  rw [hx, hy, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h/2)]
  have hbudget : h/2*(|c*u+s*v| + |c*v-s*u|) ≤ 1/2 := by
    nlinarith only [hsupport]
  exact ⟨h1.trans hbudget, h2.trans hbudget⟩

theorem core_subset_sq (cx cy c s h u v : ℝ) (hh : 0 ≤ h)
    (hsupport : h * (|c*u+s*v| + |c*v-s*u|) ≤ 1) :
    core cx cy c s h ⊆ Sq17.sq cx cy u v := by
  rintro p ⟨a, b, ha, hb, rfl⟩
  exact corePoint_mem_sq cx cy c s h a b u v hh ha hb hsupport

/-- Closed core containment suffices for transferring a strict interior
collision. It does not incorrectly exclude legal boundary contact. -/
theorem core_interior_subset (cx cy c s h u v : ℝ) (hh : 0 ≤ h)
    (hsupport : h * (|c*u+s*v| + |c*v-s*u|) ≤ 1) :
    interior (core cx cy c s h) ⊆ interior (Sq17.sq cx cy u v) :=
  interior_mono (core_subset_sq cx cy c s h u v hh hsupport)

/-- One support certificate valid for every angle in a closed row contains
the same core throughout that row, including its endpoints. -/
theorem row_core_contained (cx cy c s h lo hi : ℝ) (hh : 0 ≤ h)
    (hrow : ∀ θ ∈ Set.Icc lo hi,
      h * (|c*Real.cos θ+s*Real.sin θ| + |c*Real.sin θ-s*Real.cos θ|) ≤ 1) :
    ∀ θ ∈ Set.Icc lo hi, core cx cy c s h ⊆
      Sq17.sq cx cy (Real.cos θ) (Real.sin θ) := by
  intro θ hθ
  exact core_subset_sq cx cy c s h (Real.cos θ) (Real.sin θ) hh (hrow θ hθ)

/-- Strict core inequalities, with no normalization assumption on `(c,s)`. -/
def coreOpen (cx cy c s h : ℝ) : Set (ℝ × ℝ) :=
  {p | |(p.1-cx)*c+(p.2-cy)*s| < h*(c^2+s^2)/2 ∧
       |(p.2-cy)*c-(p.1-cx)*s| < h*(c^2+s^2)/2}

theorem coreOpen_isOpen (cx cy c s h : ℝ) : IsOpen (coreOpen cx cy c s h) := by
  change IsOpen ({p : ℝ × ℝ | |(p.1-cx)*c+(p.2-cy)*s| < h*(c^2+s^2)/2} ∩
    {p : ℝ × ℝ | |(p.2-cy)*c-(p.1-cx)*s| < h*(c^2+s^2)/2})
  apply IsOpen.inter <;> exact isOpen_lt (by fun_prop) (by fun_prop)

theorem coreOpen_subset_core (cx cy c s h : ℝ) (hh : 0 < h)
    (hn : 0 < c^2+s^2) : coreOpen cx cy c s h ⊆ core cx cy c s h := by
  rintro ⟨x,y⟩ ⟨hp, hq⟩
  have hd : 0 < h*(c^2+s^2) := mul_pos hh hn
  refine ⟨2*((x-cx)*c+(y-cy)*s)/(h*(c^2+s^2)),
    2*((y-cy)*c-(x-cx)*s)/(h*(c^2+s^2)), ?_, ?_, ?_⟩
  · rw [abs_div, abs_mul, abs_of_pos hd]
    norm_num
    apply (div_le_iff₀ hd).mpr
    change |(x-cx)*c+(y-cy)*s| < h*(c^2+s^2)/2 at hp
    linarith
  · rw [abs_div, abs_mul, abs_of_pos hd]
    norm_num
    apply (div_le_iff₀ hd).mpr
    change |(y-cy)*c-(x-cx)*s| < h*(c^2+s^2)/2 at hq
    linarith
  · apply Prod.ext <;> dsimp [corePoint]
    all_goals field_simp [ne_of_gt hh, ne_of_gt hn]
    all_goals ring

theorem coreOpen_subset_interior (cx cy c s h : ℝ) (hh : 0 < h)
    (hn : 0 < c^2+s^2) : coreOpen cx cy c s h ⊆ interior (core cx cy c s h) :=
  (coreOpen_isOpen cx cy c s h).subset_interior_iff.mpr
    (coreOpen_subset_core cx cy c s h hh hn)

/-- A strict rationally checkable core witness lies inside the true square,
provided the row support bound holds for that square's direction. -/
theorem coreOpen_subset_square_interior (cx cy c s h u v : ℝ)
    (hh : 0 < h) (hn : 0 < c^2+s^2)
    (hsupport : h * (|c*u+s*v| + |c*v-s*u|) ≤ 1) :
    coreOpen cx cy c s h ⊆ interior (Sq17.sq cx cy u v) :=
  (coreOpen_subset_interior cx cy c s h hh hn).trans
    (core_interior_subset cx cy c s h u v hh.le hsupport)

end Sq17.Propagation

/-! Exact support and ordinary convex separation for the actual unit-square
sets. The separation conclusion permits legal boundary contact. -/
namespace Sq17.WallCapacity

noncomputable def squareSupport (ux uy a b : ℝ) : ℝ :=
  (|a*ux+b*uy|+|b*ux-a*uy|)/2

theorem square_convex (cx cy ux uy : ℝ) : Convex ℝ (Sq17.sq cx cy ux uy) := by
  intro x hx y hy a b ha hb hab
  have combine (X Y : ℝ) (hX : |X| ≤ 1/2) (hY : |Y| ≤ 1/2) :
      |a*X+b*Y| ≤ 1/2 := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hX ha)
      (mul_le_mul_of_nonneg_left hY hb)
    have ht := abs_add_le (a*X) (b*Y)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at ht
    nlinarith
  change |((a • x+b • y).1-cx)*ux+((a • x+b • y).2-cy)*uy| ≤ 1/2 ∧
    |((a • x+b • y).2-cy)*ux-((a • x+b • y).1-cx)*uy| ≤ 1/2
  have he₁ : ((a • x+b • y).1-cx)*ux+((a • x+b • y).2-cy)*uy =
      a*((x.1-cx)*ux+(x.2-cy)*uy)+b*((y.1-cx)*ux+(y.2-cy)*uy) := by
    have hc : b = 1-a := by linarith
    subst b; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring
  have he₂ : ((a • x+b • y).2-cy)*ux-((a • x+b • y).1-cx)*uy =
      a*((x.2-cy)*ux-(x.1-cx)*uy)+b*((y.2-cy)*ux-(y.1-cx)*uy) := by
    have hc : b = 1-a := by linarith
    subst b; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring
  rw [he₁, he₂]
  exact ⟨combine _ _ hx.1 hy.1, combine _ _ hx.2 hy.2⟩

theorem square_closed (cx cy ux uy : ℝ) : IsClosed (Sq17.sq cx cy ux uy) := by
  change IsClosed ({p : ℝ × ℝ | |(p.1-cx)*ux+(p.2-cy)*uy| ≤ 1/2} ∩
    {p : ℝ × ℝ | |(p.2-cy)*ux-(p.1-cx)*uy| ≤ 1/2})
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_le (by fun_prop) (by fun_prop))

theorem square_center_mem_interior (cx cy ux uy : ℝ) :
    (cx,cy) ∈ interior (Sq17.sq cx cy ux uy) := by
  let O : Set (ℝ × ℝ) := {p | |(p.1-cx)*ux+(p.2-cy)*uy| < 1/2 ∧
    |(p.2-cy)*ux-(p.1-cx)*uy| < 1/2}
  have ho : IsOpen O := by
    change IsOpen ({p : ℝ × ℝ | |(p.1-cx)*ux+(p.2-cy)*uy| < 1/2} ∩
      {p : ℝ × ℝ | |(p.2-cy)*ux-(p.1-cx)*uy| < 1/2})
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (by fun_prop) (by fun_prop))
  have hsub : O ⊆ Sq17.sq cx cy ux uy := fun _ h => ⟨h.1.le,h.2.le⟩
  apply ho.subset_interior_iff.mpr hsub
  norm_num [O]

theorem square_closure_interior (cx cy ux uy : ℝ) :
    closure (interior (Sq17.sq cx cy ux uy)) = Sq17.sq cx cy ux uy := by
  rw [(square_convex cx cy ux uy).closure_interior_eq_closure_of_nonempty_interior
    ⟨(cx,cy), square_center_mem_interior cx cy ux uy⟩,
    (square_closed cx cy ux uy).closure_eq]

private theorem sign_mul (x : ℝ) : (if 0 ≤ x then 1 else -1)*x = |x| := by
  split <;> rename_i h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]

theorem squareSupport_attained (cx cy ux uy a b : ℝ) (hu : ux^2+uy^2=1) :
    ∃ p ∈ Sq17.sq cx cy ux uy, a*p.1+b*p.2 = a*cx+b*cy+squareSupport ux uy a b := by
  let D := a*ux+b*uy
  let E := b*ux-a*uy
  let A : ℝ := if 0 ≤ D then 1 else -1
  let B : ℝ := if 0 ≤ E then 1 else -1
  have hA : |A| ≤ 1 := by dsimp [A]; split <;> norm_num
  have hB : |B| ≤ 1 := by dsimp [B]; split <;> norm_num
  have hsupport : 1*(|ux*ux+uy*uy|+|ux*uy-uy*ux|) ≤ 1 := by
    have he : ux*ux+uy*uy = 1 := by nlinarith [hu]
    rw [he, mul_comm uy ux, sub_self]; norm_num
  refine ⟨Sq17.Propagation.corePoint cx cy ux uy 1 A B,
    Sq17.Propagation.corePoint_mem_sq cx cy ux uy 1 A B ux uy
      (by norm_num) hA hB hsupport, ?_⟩
  have hAD : A*D = |D| := sign_mul D
  have hBE : B*E = |E| := sign_mul E
  change a*(cx+1/2*(A*ux-B*uy))+b*(cy+1/2*(A*uy+B*ux)) = _
  change A*(a*ux+b*uy) = |a*ux+b*uy| at hAD
  change B*(b*ux-a*uy) = |b*ux-a*uy| at hBE
  dsimp [squareSupport]
  nlinarith only [hAD,hBE]

theorem squareSupport_neg (ux uy a b : ℝ) :
    squareSupport ux uy (-a) (-b) = squareSupport ux uy a b := by
  unfold squareSupport
  have he₁ : (-a)*ux+(-b)*uy = -(a*ux+b*uy) := by ring
  have he₂ : (-b)*ux-(-a)*uy = -(b*ux-a*uy) := by ring
  rw [he₁, he₂, abs_neg, abs_neg]

theorem squareSupport_upper (cx cy ux uy a b : ℝ) (hu : ux^2+uy^2=1)
    (z : ℝ × ℝ) (hz : z ∈ Sq17.sq cx cy ux uy) :
    a*z.1+b*z.2 ≤ a*cx+b*cy+squareSupport ux uy a b := by
  have bound (d x : ℝ) (hx : |x| ≤ 1/2) : d*x ≤ |d|/2 := by
    have h := mul_le_mul_of_nonneg_left hx (abs_nonneg d)
    have hd := le_abs_self (d*x)
    rw [abs_mul] at hd
    linarith
  have h₁ := bound (a*ux+b*uy) ((z.1-cx)*ux+(z.2-cy)*uy) hz.1
  have h₂ := bound (b*ux-a*uy) ((z.2-cy)*ux-(z.1-cx)*uy) hz.2
  have he : a*(z.1-cx)+b*(z.2-cy) =
      (a*ux+b*uy)*((z.1-cx)*ux+(z.2-cy)*uy)+
      (b*ux-a*uy)*((z.2-cy)*ux-(z.1-cx)*uy) := by
    calc
      _ = (a*(z.1-cx)+b*(z.2-cy))*(ux^2+uy^2) := by rw [hu]; ring
      _ = _ := by ring
  dsimp [squareSupport]
  linarith only [h₁,h₂,he]

theorem squareSupport_ge_half (ux uy a b : ℝ)
    (hu : ux^2+uy^2=1) (hm : a^2+b^2=1) : 1/2 ≤ squareSupport ux uy a b := by
  have he : (a*ux+b*uy)^2+(b*ux-a*uy)^2 = 1 := by
    calc
      _ = (a^2+b^2)*(ux^2+uy^2) := by ring
      _ = 1 := by rw [hu,hm]; norm_num
  have ha := abs_nonneg (a*ux+b*uy)
  have hb := abs_nonneg (b*ux-a*uy)
  have hp := mul_nonneg ha hb
  have ha2 := sq_abs (a*ux+b*uy)
  have hb2 := sq_abs (b*ux-a*uy)
  dsimp [squareSupport]
  nlinarith

theorem squareSupport_wall_bound (cx cy ux uy : ℝ) (hu : ux^2+uy^2=1)
    (hfit : Sq17.sq cx cy ux uy ⊆ {p | 0 ≤ p.2}) :
    squareSupport ux uy 0 1 ≤ cy := by
  obtain ⟨z,hz,he⟩ := squareSupport_attained cx cy ux uy 0 (-1) hu
  have hs : squareSupport ux uy 0 (-1) = squareSupport ux uy 0 1 := by
    simpa using squareSupport_neg ux uy 0 1
  rw [hs] at he
  have hz0 := hfit hz
  change 0 ≤ z.2 at hz0
  norm_num at he
  linarith

theorem squareSupport_div (ux uy a b r : ℝ) (hr : 0 < r) :
    squareSupport ux uy (a/r) (b/r) = squareSupport ux uy a b / r := by
  unfold squareSupport
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ←add_div,
    div_mul_eq_mul_div, div_mul_eq_mul_div, ←sub_div,
    abs_div, abs_div, abs_of_pos hr]
  ring

private theorem functional_coords (f : (ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ) :
    f p = p.1*f (1,0)+p.2*f (0,1) := by
  have he : p = p.1 • (1,0)+p.2 • (0,1) := by ext <;> simp
  conv_lhs => rw [he, map_add, map_smul, map_smul]
  rfl

/-- Weak separation of closed unit squares follows from disjoint interiors,
so touching configurations remain covered. The normal has Euclidean length one. -/
theorem square_disjoint_unit_separator (p q : ℝ × ℝ) (ux uy vx vy : ℝ)
    (hu : ux^2+uy^2=1) (hv : vx^2+vy^2=1)
    (hdis : Disjoint (interior (Sq17.sq p.1 p.2 ux uy))
      (interior (Sq17.sq q.1 q.2 vx vy))) :
    ∃ a b : ℝ, a^2+b^2=1 ∧
      squareSupport ux uy a b+squareSupport vx vy a b ≤ a*(q.1-p.1)+b*(q.2-p.2) := by
  have hd : Disjoint (interior (Sq17.sq p.1 p.2 ux uy)) (Sq17.sq q.1 q.2 vx vy) := by
    simpa only [square_closure_interior] using hdis.closure_right isOpen_interior
  obtain ⟨f, t, hf, hleft, hright⟩ := geometric_hahn_banach_of_nonempty_interior
    (square_convex p.1 p.2 ux uy) (square_convex q.1 q.2 vx vy) hd
    ⟨p, square_center_mem_interior p.1 p.2 ux uy⟩
    ⟨q, interior_subset (square_center_mem_interior q.1 q.2 vx vy)⟩
  let a := f (1,0)
  let b := f (0,1)
  have hn : 0 < a^2+b^2 := by
    by_contra h
    have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    apply hf
    apply ContinuousLinearMap.ext
    intro z
    rw [functional_coords]
    change z.1*a+z.2*b = 0
    rw [ha,hb]; ring
  obtain ⟨x,hx,heqx⟩ := squareSupport_attained p.1 p.2 ux uy a b hu
  obtain ⟨y,hy,heqy⟩ := squareSupport_attained q.1 q.2 vx vy (-a) (-b) hv
  rw [squareSupport_neg] at heqy
  have hx' := hleft x hx
  have hy' := hright y hy
  rw [functional_coords] at hx' hy'
  change x.1*a+x.2*b ≤ t at hx'
  change t ≤ y.1*a+y.2*b at hy'
  have hsep : squareSupport ux uy a b+squareSupport vx vy a b ≤
      a*(q.1-p.1)+b*(q.2-p.2) := by nlinarith only [heqx,heqy,hx',hy']
  let r := Real.sqrt (a^2+b^2)
  have hr : 0 < r := Real.sqrt_pos.2 hn
  have hr2 : r^2 = a^2+b^2 := Real.sq_sqrt hn.le
  refine ⟨a/r,b/r,?_,?_⟩
  · field_simp [ne_of_gt hr]
    nlinarith only [hr2]
  · rw [squareSupport_div _ _ _ _ _ hr, squareSupport_div _ _ _ _ _ hr]
    have h := div_le_div_of_nonneg_right hsep hr.le
    convert h using 1 <;> ring

end Sq17.WallCapacity

/-! Necessity of the finite separating-axis test for actual unit squares.
The support function is linear between successive edge-normal directions. -/
namespace Sq17.WallCapacity

private theorem weighted_negative (l m X Y : ℝ)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hlm : 0 < l+m)
    (hX : X < 0) (hY : Y < 0) : l*X+m*Y < 0 := by
  have hx := mul_nonpos_of_nonneg_of_nonpos hl hX.le
  have hy := mul_nonpos_of_nonneg_of_nonpos hm hY.le
  by_cases hp : 0 < l
  · have h := mul_neg_of_pos_of_neg hp hX
    linarith
  · have hp' : 0 < m := by linarith
    have h := mul_neg_of_pos_of_neg hp' hY
    linarith

/-- In one quadrant only the two coordinate axes and the other square's
edge normal can maximize the sign of the separation gap. -/
theorem separation_first_quadrant (c s x y dx dy : ℝ)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hu : c^2+s^2=1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x+y)
    (hgap : (x+y+((c*x+s*y)+|c*y-s*x|))/2 ≤ x*dx+y*dy) :
    (1+c+s)/2 ≤ dx ∨ (1+c+s)/2 ≤ dy ∨
      (1+c+s)/2 ≤ c*dx+s*dy := by
  by_contra hn
  push Not at hn
  obtain ⟨hdx,hdy,hcs⟩ := hn
  by_cases hsector : c*y ≤ s*x
  · rw [abs_of_nonpos (sub_nonpos.mpr hsector)] at hgap
    by_cases hs0 : s=0
    · subst s
      have hc1 : c=1 := by nlinarith
      have hy0 : y=0 := by nlinarith
      subst c; subst y
      norm_num at hgap hdx hxy
      nlinarith
    · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      let l := (s*x-c*y)/s
      let m := y/s
      have hl : 0 ≤ l := div_nonneg (sub_nonneg.mpr hsector) hs
      have hm : 0 ≤ m := div_nonneg hy hs
      have hex : l+m*c=x := by dsimp [l,m]; field_simp; ring
      have hey : m*s=y := by dsimp [m]; field_simp
      have hlm : 0 < l+m := by
        by_contra hh
        have hl0 : l=0 := by linarith
        have hm0 : m=0 := by linarith
        simp [hl0,hm0] at hex hey
        linarith
      have hn := weighted_negative l m (dx-(1+c+s)/2)
        (c*dx+s*dy-(1+c+s)/2) hl hm hlm (by linarith) (by linarith)
      have he : x*dx+y*dy-(x+y+((c*x+s*y)+ -(c*y-s*x)))/2 =
          l*(dx-(1+c+s)/2)+m*(c*dx+s*dy-(1+c+s)/2) := by
        calc
          _ = l*(dx-(1+c+s)/2)+m*(c*dx+s*dy-(1+c+s)/2)
              +m*(1-(c^2+s^2))/2 := by rw [←hex,←hey]; ring
          _ = _ := by rw [hu]; ring
      linarith
  · have hsector' : s*x ≤ c*y := le_of_not_ge hsector
    rw [abs_of_nonneg (sub_nonneg.mpr hsector')] at hgap
    have hc0 : c ≠ 0 := by intro he; subst c; nlinarith
    let l := (c*y-s*x)/c
    let m := x/c
    have hl : 0 ≤ l := div_nonneg (sub_nonneg.mpr hsector') hc
    have hm : 0 ≤ m := div_nonneg hx hc
    have hey : l+m*s=y := by dsimp [l,m]; field_simp; ring
    have hex : m*c=x := by dsimp [m]; field_simp
    have hlm : 0 < l+m := by
      by_contra hh
      have hl0 : l=0 := by linarith
      have hm0 : m=0 := by linarith
      simp [hl0,hm0] at hex hey
      linarith
    have hn := weighted_negative l m (dy-(1+c+s)/2)
      (c*dx+s*dy-(1+c+s)/2) hl hm hlm (by linarith) (by linarith)
    have he : x*dx+y*dy-(x+y+((c*x+s*y)+(c*y-s*x)))/2 =
        l*(dy-(1+c+s)/2)+m*(c*dx+s*dy-(1+c+s)/2) := by
      calc
        _ = l*(dy-(1+c+s)/2)+m*(c*dx+s*dy-(1+c+s)/2)
            +m*(1-(c^2+s^2))/2 := by rw [←hex,←hey]; ring
        _ = _ := by rw [hu]; ring
    linarith

/-- Four unoriented candidate axes, expressed in the first square's frame. -/
def AxisSeparated (c s dx dy : ℝ) : Prop :=
  (1+|c|+|s|)/2 ≤ |dx| ∨ (1+|c|+|s|)/2 ≤ |dy| ∨
  (1+|c|+|s|)/2 ≤ |c*dx+s*dy| ∨ (1+|c|+|s|)/2 ≤ |c*dy-s*dx|

private theorem axes_right_half (c s x y dx dy : ℝ)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hu : c^2+s^2=1)
    (hx : 0 ≤ x) (hxy : 0 < |x|+|y|)
    (hgap : (|x|+|y|)/2+squareSupport c s x y ≤ x*dx+y*dy) :
    AxisSeparated c s dx dy := by
  by_cases hy : 0 ≤ y
  · have hsum : 0 < x+y := by simpa [abs_of_nonneg hx,abs_of_nonneg hy] using hxy
    have hpos : 0 ≤ c*x+s*y := by positivity
    have hg : (x+y+((c*x+s*y)+|c*y-s*x|))/2 ≤ x*dx+y*dy := by
      simpa only [squareSupport, mul_comm x c, mul_comm y s, mul_comm y c,
        mul_comm x s, abs_of_nonneg hx, abs_of_nonneg hy,
        abs_of_nonneg hpos, add_div] using hgap
    rcases separation_first_quadrant c s x y dx dy hc hs hu hx hy hsum hg with h|h|h
    · exact Or.inl (by simpa [abs_of_nonneg hc,abs_of_nonneg hs] using h.trans (le_abs_self dx))
    · exact Or.inr (Or.inl (by simpa [abs_of_nonneg hc,abs_of_nonneg hs] using h.trans (le_abs_self dy)))
    · exact Or.inr (Or.inr (Or.inl (by simpa [abs_of_nonneg hc,abs_of_nonneg hs] using h.trans (le_abs_self (c*dx+s*dy)))))
  · have hy' : y ≤ 0 := le_of_not_ge hy
    have hny : 0 ≤ -y := neg_nonneg.mpr hy'
    have hsum : 0 < x+(-y) := by simpa [abs_of_nonneg hx,abs_of_nonpos hy',sub_eq_add_neg] using hxy
    have hpos : 0 ≤ s*x+c*(-y) := by positivity
    have he1 : x*c+y*s = -(s*(-y)-c*x) := by ring
    have he2 : y*c-x*s = -(s*x+c*(-y)) := by ring
    have hg : (x+(-y)+((s*x+c*(-y))+|s*(-y)-c*x|))/2 ≤ x*dx+(-y)*(-dy) := by
      dsimp [squareSupport] at hgap
      rw [he1,he2,abs_neg,abs_neg,abs_of_nonneg hpos,
        abs_of_nonneg hx,abs_of_nonpos hy'] at hgap
      nlinarith
    rcases separation_first_quadrant s c x (-y) dx (-dy) hs hc (by linarith)
      hx hny hsum hg with h|h|h
    · exact Or.inl (by rw [abs_of_nonneg hc,abs_of_nonneg hs]; linarith [le_abs_self dx])
    · exact Or.inr (Or.inl (by rw [abs_of_nonneg hc,abs_of_nonneg hs]; linarith [neg_le_abs dy]))
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      rw [abs_of_nonneg hc,abs_of_nonneg hs]
      have he : s*dx+c*(-dy) = -(c*dy-s*dx) := by ring
      rw [he] at h
      linarith [neg_le_abs (c*dy-s*dx)]

private theorem abs_neg_sum (a b : ℝ) : |-a + -b| = |a+b| := by
  rw [show -a + -b = -(a+b) by ring,abs_neg]

private theorem abs_neg_difference (a b : ℝ) : |-a - -b| = |a-b| := by
  rw [show -a - -b = -(a-b) by ring,abs_neg]

private theorem axes_nonnegative_orientation (c s x y dx dy : ℝ)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hu : c^2+s^2=1)
    (hxy : 0 < |x|+|y|)
    (hgap : (|x|+|y|)/2+squareSupport c s x y ≤ x*dx+y*dy) :
    AxisSeparated c s dx dy := by
  by_cases hx : 0 ≤ x
  · exact axes_right_half c s x y dx dy hc hs hu hx hxy hgap
  · have h := axes_right_half c s (-x) (-y) (-dx) (-dy) hc hs hu
      (by linarith) (by simpa using hxy) (by simpa only [squareSupport,neg_mul,mul_neg,neg_neg,abs_neg,abs_neg_sum,abs_neg_difference] using hgap)
    simpa only [AxisSeparated,neg_mul,mul_neg,neg_neg,abs_neg,abs_neg_sum,abs_neg_difference] using h

private theorem axes_nonnegative_c (c s x y dx dy : ℝ)
    (hc : 0 ≤ c) (hu : c^2+s^2=1) (hxy : 0 < |x|+|y|)
    (hgap : (|x|+|y|)/2+squareSupport c s x y ≤ x*dx+y*dy) :
    AxisSeparated c s dx dy := by
  by_cases hs : 0 ≤ s
  · exact axes_nonnegative_orientation c s x y dx dy hc hs hu hxy hgap
  · have h := axes_nonnegative_orientation c (-s) x (-y) dx (-dy) hc
      (by linarith) (by nlinarith) (by simpa using hxy)
      (by simpa only [squareSupport,neg_mul,mul_neg,neg_neg,abs_neg,abs_neg_sum,abs_neg_difference] using hgap)
    simpa only [AxisSeparated,neg_mul,mul_neg,neg_neg,abs_neg,abs_neg_sum,abs_neg_difference] using h

/-- An arbitrary separating support normal implies one of four edge axes
separates. This is the algebraic finite-axis necessity theorem. -/
theorem support_implies_axis (c s x y dx dy : ℝ)
    (hu : c^2+s^2=1) (hxy : 0 < |x|+|y|)
    (hgap : (|x|+|y|)/2+squareSupport c s x y ≤ x*dx+y*dy) :
    AxisSeparated c s dx dy := by
  by_cases hc : 0 ≤ c
  · exact axes_nonnegative_c c s x y dx dy hc hu hxy hgap
  · have h := axes_nonnegative_c (-c) (-s) x y dx dy (by linarith)
      (by nlinarith) hxy
      (by simpa only [squareSupport,neg_mul,mul_neg,neg_neg,abs_neg,abs_neg_sum,abs_neg_difference] using hgap)
    simpa only [AxisSeparated,neg_mul,mul_neg,neg_neg,abs_neg,abs_neg_sum,abs_neg_difference] using h

end Sq17.WallCapacity

/-! Actual disjoint unit squares satisfy one of the four unoriented
edge-normal separation inequalities. Boundary contact is permitted. -/
namespace Sq17.WallCapacity

private theorem frame_dot (ux uy a b vx vy : ℝ) :
    (ux*vx+uy*vy)*(a*ux+b*uy)+(ux*vy-uy*vx)*(b*ux-a*uy) =
      (ux^2+uy^2)*(a*vx+b*vy) := by ring

private theorem frame_cross (ux uy a b vx vy : ℝ) :
    (ux*vx+uy*vy)*(b*ux-a*uy)-(ux*vy-uy*vx)*(a*ux+b*uy) =
      (ux^2+uy^2)*(b*vx-a*vy) := by ring

/-- The complete finite-axis necessity theorem, for the same real square
sets as the packing problem. No axis-selection premise is assumed. -/
theorem square_disjoint_axis (p q : ℝ × ℝ) (ux uy vx vy : ℝ)
    (hu : ux^2+uy^2=1) (hv : vx^2+vy^2=1)
    (hdis : Disjoint (interior (Sq17.sq p.1 p.2 ux uy))
      (interior (Sq17.sq q.1 q.2 vx vy))) :
    let H := (1+|ux*vx+uy*vy|+|ux*vy-uy*vx|)/2
    H ≤ |ux*(q.1-p.1)+uy*(q.2-p.2)| ∨
    H ≤ |ux*(q.2-p.2)-uy*(q.1-p.1)| ∨
    H ≤ |vx*(q.1-p.1)+vy*(q.2-p.2)| ∨
    H ≤ |vx*(q.2-p.2)-vy*(q.1-p.1)| := by
  obtain ⟨a,b,hab,hgap⟩ := square_disjoint_unit_separator p q ux uy vx vy hu hv hdis
  let c := ux*vx+uy*vy
  let s := ux*vy-uy*vx
  let x := a*ux+b*uy
  let y := b*ux-a*uy
  let dx := ux*(q.1-p.1)+uy*(q.2-p.2)
  let dy := ux*(q.2-p.2)-uy*(q.1-p.1)
  have hcs : c^2+s^2=1 := by
    calc
      _ = (ux^2+uy^2)*(vx^2+vy^2) := by dsimp [c,s]; ring
      _ = 1 := by rw [hu,hv]; norm_num
  have hxy : x^2+y^2=1 := by
    calc
      _ = (ux^2+uy^2)*(a^2+b^2) := by dsimp [x,y]; ring
      _ = 1 := by rw [hu,hab]; norm_num
  have hxypos : 0 < |x|+|y| := by
    by_contra hn
    have hx0 : x=0 := abs_eq_zero.mp (by linarith [abs_nonneg x,abs_nonneg y])
    have hy0 : y=0 := abs_eq_zero.mp (by linarith [abs_nonneg x,abs_nonneg y])
    simp [hx0,hy0] at hxy
  have hp1 : c*x+s*y = a*vx+b*vy := by
    dsimp [c,s,x,y]
    rw [frame_dot,hu,one_mul]
  have hp2 : c*y-s*x = b*vx-a*vy := by
    dsimp [c,s,x,y]
    rw [frame_cross,hu,one_mul]
  have hd : x*dx+y*dy = a*(q.1-p.1)+b*(q.2-p.2) := by
    calc
      _ = (ux^2+uy^2)*(a*(q.1-p.1)+b*(q.2-p.2)) := by dsimp [x,y,dx,dy]; ring
      _ = _ := by rw [hu,one_mul]
  have hgap' : (|x|+|y|)/2+squareSupport c s x y ≤ x*dx+y*dy := by
    rw [hd]
    have he : squareSupport c s x y = squareSupport vx vy a b := by
      dsimp [squareSupport]
      rw [mul_comm x c,mul_comm y s,mul_comm y c,mul_comm x s,hp1,hp2]
    rw [he]
    exact hgap
  have ha := support_implies_axis c s x y dx dy hcs hxypos hgap'
  have hd1 : c*dx+s*dy = vx*(q.1-p.1)+vy*(q.2-p.2) := by
    calc
      _ = (ux^2+uy^2)*(vx*(q.1-p.1)+vy*(q.2-p.2)) := by dsimp [c,s,dx,dy]; ring
      _ = _ := by rw [hu,one_mul]
  have hd2 : c*dy-s*dx = vx*(q.2-p.2)-vy*(q.1-p.1) := by
    calc
      _ = (ux^2+uy^2)*(vx*(q.2-p.2)-vy*(q.1-p.1)) := by dsimp [c,s,dx,dy]; ring
      _ = _ := by rw [hu,one_mul]
  dsimp [AxisSeparated] at ha
  rw [hd1,hd2] at ha
  exact ha

end Sq17.WallCapacity

/-! Explicit finite axis witnesses for use by checked local feature tables. -/
namespace Sq17.WallCapacity

noncomputable def edgeNormal (ux uy vx vy : ℝ) : Fin 4 → ℝ × ℝ :=
  ![(ux,uy),(-uy,ux),(vx,vy),(-vy,vx)]

theorem support_self (ux uy : ℝ) (hu : ux^2+uy^2=1) :
    squareSupport ux uy ux uy = 1/2 := by
  have h1 : ux*ux+uy*uy=1 := by nlinarith
  have h2 : uy*ux-ux*uy=0 := by ring
  simp [squareSupport,h1,h2]

theorem support_swap (ux uy vx vy : ℝ) :
    squareSupport ux uy vx vy = squareSupport vx vy ux uy := by
  have h1 : vx*ux+vy*uy=ux*vx+uy*vy := by ring
  have h2 : vy*ux-vx*uy= -(uy*vx-ux*vy) := by ring
  simp only [squareSupport,h1,h2,abs_neg]

theorem support_perp (ux uy a b : ℝ) :
    squareSupport ux uy (-b) a = squareSupport ux uy a b := by
  have h1 : (-b)*ux+a*uy= -(b*ux-a*uy) := by ring
  have h2 : a*ux-(-b)*uy=a*ux+b*uy := by ring
  simp only [squareSupport,h1,h2,abs_neg,add_comm]

theorem edgeNormal_unit (ux uy vx vy : ℝ)
    (hu : ux^2+uy^2=1) (hv : vx^2+vy^2=1) (i : Fin 4) :
    (edgeNormal ux uy vx vy i).1^2+(edgeNormal ux uy vx vy i).2^2=1 := by
  fin_cases i <;> simp [edgeNormal] <;> nlinarith

theorem edgeNormal_support (ux uy vx vy : ℝ)
    (hu : ux^2+uy^2=1) (hv : vx^2+vy^2=1) (i : Fin 4) :
    squareSupport ux uy (edgeNormal ux uy vx vy i).1 (edgeNormal ux uy vx vy i).2+
    squareSupport vx vy (edgeNormal ux uy vx vy i).1 (edgeNormal ux uy vx vy i).2 =
      (1+|ux*vx+uy*vy|+|ux*vy-uy*vx|)/2 := by
  have hbase : squareSupport vx vy ux uy = (|ux*vx+uy*vy|+|ux*vy-uy*vx|)/2 := by
    dsimp [squareSupport]
    rw [show uy*vx-ux*vy= -(ux*vy-uy*vx) by ring,abs_neg]
  have hfirst : squareSupport ux uy ux uy+squareSupport vx vy ux uy =
      (1+|ux*vx+uy*vy|+|ux*vy-uy*vx|)/2 := by rw [support_self ux uy hu,hbase];ring
  have hsecond : squareSupport ux uy vx vy+squareSupport vx vy vx vy =
      (1+|ux*vx+uy*vy|+|ux*vy-uy*vx|)/2 := by
    rw [support_swap ux uy vx vy,support_self vx vy hv,hbase];ring
  fin_cases i
  · exact hfirst
  · simpa [edgeNormal,support_perp] using hfirst
  · exact hsecond
  · simpa [edgeNormal,support_perp] using hsecond

/-- A disjoint pair has one of eight directed edge-normal witnesses. -/
theorem square_disjoint_finite_axis (p q : ℝ × ℝ) (ux uy vx vy : ℝ)
    (hu : ux^2+uy^2=1) (hv : vx^2+vy^2=1)
    (hdis : Disjoint (interior (Sq17.sq p.1 p.2 ux uy))
      (interior (Sq17.sq q.1 q.2 vx vy))) :
    ∃ i : Fin 4, ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧
      squareSupport ux uy (σ*(edgeNormal ux uy vx vy i).1) (σ*(edgeNormal ux uy vx vy i).2)+
      squareSupport vx vy (σ*(edgeNormal ux uy vx vy i).1) (σ*(edgeNormal ux uy vx vy i).2) ≤
      (σ*(edgeNormal ux uy vx vy i).1)*(q.1-p.1)+
      (σ*(edgeNormal ux uy vx vy i).2)*(q.2-p.2) := by
  let H := (1+|ux*vx+uy*vy|+|ux*vy-uy*vx|)/2
  have he : ∃ i : Fin 4, H ≤ |(edgeNormal ux uy vx vy i).1*(q.1-p.1)+
      (edgeNormal ux uy vx vy i).2*(q.2-p.2)| := by
    rcases square_disjoint_axis p q ux uy vx vy hu hv hdis with h|h|h|h
    · exact ⟨0,h⟩
    · refine ⟨1,?_⟩
      convert h using 1 <;> simp only [edgeNormal,Matrix.cons_val_one,Matrix.cons_val_zero,Prod.fst,Prod.snd] <;> congr 1 <;> ring
    · exact ⟨2,h⟩
    · refine ⟨3,?_⟩
      convert h using 1 <;> simp [edgeNormal] <;> congr 1 <;> ring
  obtain ⟨i,hi⟩ := he
  let a := (edgeNormal ux uy vx vy i).1
  let b := (edgeNormal ux uy vx vy i).2
  have hs : squareSupport ux uy a b+squareSupport vx vy a b=H :=
    edgeNormal_support ux uy vx vy hu hv i
  by_cases hp : 0 ≤ a*(q.1-p.1)+b*(q.2-p.2)
  · refine ⟨i,1,Or.inl rfl,?_⟩
    simp only [one_mul]
    rw [hs]
    exact (abs_of_nonneg hp) ▸ hi
  · refine ⟨i,-1,Or.inr rfl,?_⟩
    simp only [neg_one_mul,squareSupport_neg]
    change squareSupport ux uy a b+squareSupport vx vy a b ≤ -a*(q.1-p.1)+ -b*(q.2-p.2)
    rw [hs]
    have hn : a*(q.1-p.1)+b*(q.2-p.2) ≤ 0 := le_of_not_ge hp
    rw [abs_of_nonpos hn] at hi
    linarith

end Sq17.WallCapacity


namespace GoldbachSATStudy
open Sq17.WallCapacity

def inside (x y a b : ℝ) : Set (ℝ × ℝ) :=
  {z | |a * (z.1 - x) + b * (z.2 - y)| < 1 / 2 ∧
    |(-b) * (z.1 - x) + a * (z.2 - y)| < 1 / 2}

private noncomputable def localFrame (x y a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := ((z.1-x)*a+(z.2-y)*b, (z.2-y)*a-(z.1-x)*b)
  invFun z := (x+z.1*a-z.2*b, y+z.1*b+z.2*a)
  left_inv := by
    intro z
    apply Prod.ext
    · dsimp
      linear_combination (z.1-x) * h
    · dsimp
      linear_combination (z.2-y) * h
  right_inv := by
    intro z
    apply Prod.ext
    · dsimp
      linear_combination z.1 * h
    · dsimp
      linear_combination z.2 * h
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem interior_eq_inside (x y a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    interior (Sq17.sq x y a b) = inside x y a b := by
  let F := localFrame x y a b h
  let I := Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
  have hclosed : Sq17.sq x y a b = F ⁻¹' (I ×ˢ I) := by
    ext z
    change (|(z.1-x)*a+(z.2-y)*b| ≤ 1/2 ∧ |(z.2-y)*a-(z.1-x)*b| ≤ 1/2) ↔
      ((z.1-x)*a+(z.2-y)*b ∈ I ∧ (z.2-y)*a-(z.1-x)*b ∈ I)
    simp only [I, Set.mem_Icc, abs_le]
  rw [hclosed, ← F.preimage_interior]
  simp only [I, interior_prod_eq, interior_Icc]
  ext z
  have h₁ : (z.1-x)*a+(z.2-y)*b = a*(z.1-x)+b*(z.2-y) := by ring
  have h₂ : (z.2-y)*a-(z.1-x)*b = (-b)*(z.1-x)+a*(z.2-y) := by ring
  change ((z.1-x)*a+(z.2-y)*b ∈ Set.Ioo (-(1/2 : ℝ)) (1/2) ∧
      (z.2-y)*a-(z.1-x)*b ∈ Set.Ioo (-(1/2 : ℝ)) (1/2)) ↔
    (|a*(z.1-x)+b*(z.2-y)| < 1/2 ∧ |(-b)*(z.1-x)+a*(z.2-y)| < 1/2)
  simp only [h₁, h₂, Set.mem_Ioo, abs_lt]

theorem inside_disjoint_axis (p q : ℝ × ℝ) (ux uy vx vy : ℝ)
    (hu : ux ^ 2 + uy ^ 2 = 1) (hv : vx ^ 2 + vy ^ 2 = 1)
    (hdis : Disjoint (inside p.1 p.2 ux uy) (inside q.1 q.2 vx vy)) :
    let H := (1 + |ux * vx + uy * vy| + |ux * vy - uy * vx|) / 2
    H ≤ |ux * (q.1 - p.1) + uy * (q.2 - p.2)| ∨
    H ≤ |ux * (q.2 - p.2) - uy * (q.1 - p.1)| ∨
    H ≤ |vx * (q.1 - p.1) + vy * (q.2 - p.2)| ∨
    H ≤ |vx * (q.2 - p.2) - vy * (q.1 - p.1)| := by
  apply Sq17.WallCapacity.square_disjoint_axis p q ux uy vx vy hu hv
  simpa only [interior_eq_inside p.1 p.2 ux uy hu, interior_eq_inside q.1 q.2 vx vy hv]
    using hdis

private theorem strict_projection (p z : ℝ × ℝ) (u v a b : ℝ)
    (hu : u ^ 2 + v ^ 2 = 1) (hn : a ^ 2 + b ^ 2 = 1)
    (hz : z ∈ inside p.1 p.2 u v) :
    a * (z.1 - p.1) + b * (z.2 - p.2) < squareSupport u v a b := by
  let X := u * (z.1 - p.1) + v * (z.2 - p.2)
  let Y := (-v) * (z.1 - p.1) + u * (z.2 - p.2)
  let A := a * u + b * v
  let B := b * u - a * v
  let M := max |X| |Y|
  change |X| < 1 / 2 ∧ |Y| < 1 / 2 at hz
  have hM : M < 1 / 2 := max_lt hz.1 hz.2
  have hsum : A ^ 2 + B ^ 2 = 1 := by
    calc
      _ = (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) := by dsimp [A, B]; ring
      _ = _ := by rw [hu, hn, one_mul]
  have hpos : 0 < |A| + |B| := by
    by_contra h
    have hnonpos := le_of_not_gt h
    have hA : A = 0 := abs_eq_zero.mp (by linarith [abs_nonneg A, abs_nonneg B])
    have hB : B = 0 := abs_eq_zero.mp (by linarith [abs_nonneg A, abs_nonneg B])
    norm_num [hA, hB] at hsum
  have bound (C T : ℝ) (hT : |T| ≤ M) : C * T ≤ |C| * M := by
    calc
      C * T ≤ |C * T| := le_abs_self _
      _ = |C| * |T| := abs_mul _ _
      _ ≤ |C| * M := mul_le_mul_of_nonneg_left hT (abs_nonneg C)
  change _ < (|A| + |B|) / 2
  calc
    a * (z.1 - p.1) + b * (z.2 - p.2) = A * X + B * Y := by
      dsimp [A, B, X, Y]
      linear_combination -(a * (z.1 - p.1) + b * (z.2 - p.2)) * hu
    _ ≤ |A| * M + |B| * M := add_le_add (bound A X (le_max_left _ _)) (bound B Y (le_max_right _ _))
    _ = (|A| + |B|) * M := by ring
    _ < (|A| + |B|) * (1 / 2) := mul_lt_mul_of_pos_left hM hpos
    _ = _ := by ring

theorem inside_disjoint_of_directed_axis (p q : ℝ × ℝ) (ux uy vx vy a b : ℝ)
    (hu : ux ^ 2 + uy ^ 2 = 1) (hv : vx ^ 2 + vy ^ 2 = 1)
    (hn : a ^ 2 + b ^ 2 = 1)
    (hsep : squareSupport ux uy a b + squareSupport vx vy a b ≤
      a * (q.1 - p.1) + b * (q.2 - p.2)) :
    Disjoint (inside p.1 p.2 ux uy) (inside q.1 q.2 vx vy) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have hn' : (-a) ^ 2 + (-b) ^ 2 = 1 := by simpa only [neg_sq] using hn
  have h₁ := strict_projection p z ux uy a b hu hn hz₁
  have h₂ := strict_projection q z vx vy (-a) (-b) hv hn' hz₂
  rw [squareSupport_neg] at h₂
  linarith only [hsep, h₁, h₂]

theorem inside_disjoint_iff_finite_axis (p q : ℝ × ℝ) (ux uy vx vy : ℝ)
    (hu : ux ^ 2 + uy ^ 2 = 1) (hv : vx ^ 2 + vy ^ 2 = 1) :
    Disjoint (inside p.1 p.2 ux uy) (inside q.1 q.2 vx vy) ↔
    ∃ i : Fin 4,
      (1 + |ux * vx + uy * vy| + |ux * vy - uy * vx|) / 2 ≤
        |(edgeNormal ux uy vx vy i).1 * (q.1 - p.1) +
          (edgeNormal ux uy vx vy i).2 * (q.2 - p.2)| := by
  constructor
  · intro hinside
    have hdis : Disjoint (interior (Sq17.sq p.1 p.2 ux uy)) (interior (Sq17.sq q.1 q.2 vx vy)) := by
      simpa only [interior_eq_inside p.1 p.2 ux uy hu, interior_eq_inside q.1 q.2 vx vy hv] using hinside
    obtain ⟨i, σ, hsign, hsep⟩ := square_disjoint_finite_axis p q ux uy vx vy hu hv hdis
    refine ⟨i, ?_⟩
    rw [← edgeNormal_support ux uy vx vy hu hv i]
    rcases hsign with rfl | rfl
    · simp only [one_mul] at hsep
      exact hsep.trans (le_abs_self _)
    · simp only [squareSupport_neg, neg_mul, one_mul, ← neg_add] at hsep
      exact hsep.trans (by simpa only [abs_neg] using le_abs_self (-((edgeNormal ux uy vx vy i).1 *
        (q.1 - p.1) + (edgeNormal ux uy vx vy i).2 * (q.2 - p.2))))
  · rintro ⟨i, hsep⟩
    rw [← edgeNormal_support ux uy vx vy hu hv i] at hsep
    let a := (edgeNormal ux uy vx vy i).1
    let b := (edgeNormal ux uy vx vy i).2
    have hn : a ^ 2 + b ^ 2 = 1 := edgeNormal_unit ux uy vx vy hu hv i
    change squareSupport ux uy a b + squareSupport vx vy a b ≤ |a * (q.1 - p.1) + b * (q.2 - p.2)| at hsep
    by_cases hsign : 0 ≤ a * (q.1 - p.1) + b * (q.2 - p.2)
    · rw [abs_of_nonneg hsign] at hsep
      exact inside_disjoint_of_directed_axis p q ux uy vx vy a b hu hv hn hsep
    · rw [abs_of_nonpos (le_of_not_ge hsign)] at hsep
      have hn' : (-a) ^ 2 + (-b) ^ 2 = 1 := by simpa only [neg_sq] using hn
      apply inside_disjoint_of_directed_axis p q ux uy vx vy (-a) (-b) hu hv hn'
      simpa only [squareSupport_neg, neg_mul, ← neg_add] using hsep

end GoldbachSATStudy

theorem Conjectures.Cuts.Task3459b336b81e2795402a62c5 : (have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧ |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ); have x2 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x2 x3 x4 x5 x6 x7 : ℝ) =>   have x8 : ℝ := ((1 : ℝ) + |x4 * x6 + x5 * x7| + |x4 * x7 - x5 * x6|) / (2 : ℝ);   x8 ≤ |x4 * x2 + x5 * x3| ∨ x8 ≤ |-x5 * x2 + x4 * x3| ∨ x8 ≤ |x6 * x2 + x7 * x3| ∨ x8 ≤ |-x7 * x2 + x6 * x3|; ∀ (x3 x4 x5 x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ)) → (∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), x1 (x3 x8) (x4 x8) (x5 x8) (x6 x8) x11 x12 → ¬x1 (x3 x9) (x4 x9) (x5 x9) (x6 x9) x11 x12) → ∃ (x9 : Fin (17 : ℕ) → ℝ) (x10 : Fin (17 : ℕ) → ℝ), (∀ (x11 : Fin (17 : ℕ)), x9 x11 ^ (2 : ℕ) + x10 x11 ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ x9 x11 ∧ |x10 x11| ≤ x9 x11 ∧ x9 x11 + |x10 x11| = |x5 x11| + |x6 x11|) ∧ ∀ (x11 x12 : Fin (17 : ℕ)), x11 ≠ x12 → x2 (x3 x12 - x3 x11) (x4 x12 - x4 x11) (x9 x11) (x10 x11) (x9 x12) (x10 x12)) := by
  classical
  dsimp only
  intro x y a b hunit hdis
  have hcanon (i : Fin 17) := CertificateSearch.canonical_frame (a i) (b i) (hunit i)
  choose u v hu_unit hu_nonneg hv_le hw hinside using hcanon
  refine ⟨u, v, fun i => ⟨hu_unit i, hu_nonneg i, hv_le i, ?_⟩, ?_⟩
  · rw [← hw i, abs_of_nonneg (hu_nonneg i)]
  · intro i j hij
    have hpair : Disjoint
        (GoldbachSATStudy.inside (x i) (y i) (u i) (v i))
        (GoldbachSATStudy.inside (x j) (y j) (u j) (v j)) := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have hi : CertificateSearch.localInside (a i) (b i) (z.1 - x i) (z.2 - y i) :=
        (hinside i (z.1 - x i) (z.2 - y i)).mp hz1
      have hj : CertificateSearch.localInside (a j) (b j) (z.1 - x j) (z.2 - y j) :=
        (hinside j (z.1 - x j) (z.2 - y j)).mp hz2
      exact hdis i j hij z.1 z.2 hi hj
    have hax := GoldbachSATStudy.inside_disjoint_axis
      (x i, y i) (x j, y j) (u i) (v i) (u j) (v j) (hu_unit i) (hu_unit j) hpair
    dsimp only at hax ⊢
    rcases hax with h0 | h1 | h2 | h3
    · exact Or.inl h0
    · refine Or.inr (Or.inl ?_)
      have heq : u i * (y j - y i) - v i * (x j - x i) = -v i * (x j - x i) + u i * (y j - y i) := by ring
      rw [← heq]
      exact h1
    · exact Or.inr (Or.inr (Or.inl h2))
    · refine Or.inr (Or.inr (Or.inr ?_))
      have heq : u j * (y j - y i) - v j * (x j - x i) = -v j * (x j - x i) + u j * (y j - y i) := by ring
      rw [← heq]
      exact h3
