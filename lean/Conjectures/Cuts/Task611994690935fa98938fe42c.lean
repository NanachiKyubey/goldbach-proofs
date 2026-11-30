import Mathlib

/-!
Premise 1/2 of a cut of `L-square-packing-cut-75b67ad78fa64e001b109b95`.

Method.  The last hypothesis pins every frame to the x-axis: `(x9 i).1 ^ 2 + (x9 i).2 ^ 2 = 1`
with `(x9 i).2 = 0` gives `|(x9 i).1| = 1`, so `x9 i = (±1, 0)`.  Hence the rotation clause
`x5` forces every pair vector `x10 e` to be one of `(±1, 0), (0, ±1)`, and the functional
`x6 (x9 i) w = |w.1| + |w.2|` for every vertex `i`.

Colour each pair by the axis it uses: an `x`-arc `u → w` means `x10 {u,w} = (1,0)` oriented from
`u` to `w` (or `(-1,0)` oriented from `w` to `u`), and a `y`-arc is the same with `(0,1)`.  Every
pair is exactly one of `x u w`, `x w u`, `y u w`, `y w u`; the hypothesis `x8 x10` (the existence
of a strictly positive potential) is not needed for this.

Pigeonhole (`exists_chain`).  If neither colour had a path of four arcs, peel the digraph of each
colour into layers `peel 1 ⊇ peel 2 ⊇ peel 3 ⊇ peel 4 = ∅` (a vertex stays while it has an
in-arc from a vertex that stays).  Two vertices in the same layer of one colour are joined by an
arc of the other colour, so the map `v ↦ (x-level, y-level)` into `Fin 4 × Fin 4` is injective,
which contradicts `17 > 16`.  So one colour has a path `a → b → c → d → e`.

Witness.  Put weight `1` on the four pairs of that path and `0` elsewhere (`X17`, counting
multiplicities), and let `X15`, `X16` be the positive and negative part of the divergence.  The
divergence telescopes to `q * ([a = t] - [e = t])`, so `∑ (X16 t).1 + (X16 t).2 = q.1 + q.2 = 1`,
the vertex term of the objective is `2` and the pair term is `2 * 4 = 8`; `2 * 4.67553 ≤ 10`.

Adapted from the peeling/pigeonhole scheme of the sibling cut
`L-square-packing-cut-31a9fa3adc97fb78230396b7`.
-/


namespace Conjectures.Cuts.Task611994690935fa98938fe42c_aux

abbrev V := Fin 17
abbrev PP := {e : V × V // e.1 < e.2}

def dot (a b : ℝ × ℝ) : ℝ := a.1 * b.1 + a.2 * b.2

def six (a b : ℝ × ℝ) : ℝ := |dot a b| + |dot (-a.2, a.1) b|

def seven (w : PP → ℝ) (f : PP → ℝ) (i : V) : ℝ :=
  (∑ e : PP, if e.1.1 = i then w e * f e else 0) - ∑ e : PP, if e.1.2 = i then w e * f e else 0

def pairOf (u w : V) (h : u ≠ w) : PP :=
  if h' : u < w then ⟨(u, w), h'⟩ else ⟨(w, u), lt_of_le_of_ne (le_of_not_gt h') (Ne.symm h)⟩

lemma pairOf_fst {u w : V} (h : u ≠ w) (hlt : u < w) : (pairOf u w h).1 = (u, w) := by
  unfold pairOf; rw [dite_eq_left hlt]

lemma pairOf_fst' {u w : V} (h : u ≠ w) (hlt : ¬ u < w) : (pairOf u w h).1 = (w, u) := by
  unfold pairOf; rw [dite_eq_right hlt]

lemma pairOf_symm {u w : V} (h : u ≠ w) : pairOf w u (Ne.symm h) = pairOf u w h := by
  apply Subtype.ext
  by_cases hlt : u < w
  · rw [pairOf_fst h hlt, pairOf_fst' (Ne.symm h) (not_lt_of_ge (le_of_lt hlt))]
  · rw [pairOf_fst' h hlt, pairOf_fst (Ne.symm h) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h))]

/-- `u → w` is an arc of colour `q`: the pair `{u,w}` carries the vector `q` or `-q`, oriented so
that the arc goes from `u` to `w`. -/
def Arc (p : PP → ℝ × ℝ) (q : ℝ × ℝ) (u w : V) : Prop :=
  ∃ h : u ≠ w, ((pairOf u w h).1 = (u, w) ∧ p (pairOf u w h) = q) ∨
              ((pairOf u w h).1 = (w, u) ∧ p (pairOf u w h) = -q)

lemma neg_fst' (p : ℝ × ℝ) : (-p).1 = -p.1 := rfl
lemma fst_mk' (a b : ℝ) : ((a, b) : ℝ × ℝ).1 = a := rfl
lemma snd_mk' (a b : ℝ) : ((a, b) : ℝ × ℝ).2 = b := rfl
lemma fst_sub' (x y : ℝ × ℝ) : (x - y).1 = x.1 - y.1 := rfl
lemma snd_sub' (x y : ℝ × ℝ) : (x - y).2 = x.2 - y.2 := rfl
lemma neg_snd' (p : ℝ × ℝ) : (-p).2 = -p.2 := rfl

lemma axis_of_rot (v w : ℝ × ℝ) (hv2 : v.2 = 0) (hv1 : |v.1| = 1)
    (h : w = v ∨ w = -v ∨ w = (-v.2, v.1) ∨ w = (v.2, -v.1)) :
    w = (1, 0) ∨ w = (-1, 0) ∨ w = (0, 1) ∨ w = (0, -1) := by
  have hvw : (w.2 = 0 ∧ |w.1| = 1) ∨ (w.1 = 0 ∧ |w.2| = 1) := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hv1 with h1 | h1 <;>
      rcases h with rfl | rfl | rfl | rfl <;>
      simp [h1, hv2, neg_fst', neg_snd']
  rcases hvw with ⟨hw2, hw1⟩ | ⟨hw1, hw2⟩
  · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hw1 with h1 | h1
    · exact Or.inl (Prod.ext (by change w.1 = 1; exact h1) (by change w.2 = 0; exact hw2))
    · exact Or.inr (Or.inl (Prod.ext (by change w.1 = -1; exact h1) (by change w.2 = 0; exact hw2)))
  · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hw2 with h2 | h2
    · exact Or.inr (Or.inr (Or.inl
        (Prod.ext (by change w.1 = 0; exact hw1) (by change w.2 = 1; exact h2))))
    · exact Or.inr (Or.inr (Or.inr
        (Prod.ext (by change w.1 = 0; exact hw1) (by change w.2 = -1; exact h2))))

lemma arc_of_axis (p : PP → ℝ × ℝ)
    (hax : ∀ s : PP, p s = (1, 0) ∨ p s = (-1, 0) ∨ p s = (0, 1) ∨ p s = (0, -1))
    (u w : V) (hne : u ≠ w) :
    Arc p (1, 0) u w ∨ Arc p (1, 0) w u ∨ Arc p (0, 1) u w ∨ Arc p (0, 1) w u := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hp : (pairOf u w hne).1 = (u, w) := pairOf_fst hne hlt
    have hp' : (pairOf w u (Ne.symm hne)).1 = (u, w) := pairOf_fst' (Ne.symm hne) (not_lt_of_ge (le_of_lt hlt))
    have hsym : pairOf w u (Ne.symm hne) = pairOf u w hne := pairOf_symm hne
    rcases hax (pairOf u w hne) with h | h | h | h
    · exact Or.inl ⟨hne, Or.inl ⟨hp, h⟩⟩
    · exact Or.inr (Or.inl ⟨Ne.symm hne, Or.inr ⟨hp', by rw [hsym, h]; norm_num⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hne, Or.inl ⟨hp, h⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Ne.symm hne, Or.inr ⟨hp', by rw [hsym, h]; norm_num⟩⟩))
  · have hp : (pairOf u w hne).1 = (w, u) := pairOf_fst' hne (not_lt_of_gt hlt)
    have hp' : (pairOf w u (Ne.symm hne)).1 = (w, u) := pairOf_fst (Ne.symm hne) hlt
    have hsym : pairOf w u (Ne.symm hne) = pairOf u w hne := pairOf_symm hne
    rcases hax (pairOf u w hne) with h | h | h | h
    · exact Or.inr (Or.inl ⟨Ne.symm hne, Or.inl ⟨hp', by rw [hsym, h]⟩⟩)
    · exact Or.inl ⟨hne, Or.inr ⟨hp, by rw [h]; norm_num⟩⟩
    · exact Or.inr (Or.inr (Or.inr ⟨Ne.symm hne, Or.inl ⟨hp', by rw [hsym, h]⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hne, Or.inr ⟨hp, by rw [h]; norm_num⟩⟩))

lemma six_of (x9 : V → ℝ × ℝ) (hxs : ∀ i, (x9 i).2 = 0) (hxs1 : ∀ i, |(x9 i).1| = 1)
    (i : V) (w : ℝ × ℝ) : six (x9 i) w = |w.1| + |w.2| := by
  unfold six dot
  rw [hxs i]
  simp only [mul_zero, zero_mul, add_zero, neg_zero, zero_add]
  rw [abs_mul, abs_mul, hxs1 i]
  ring

lemma arc_term1 (p : PP → ℝ × ℝ) (q : ℝ × ℝ) (u w t : V) (h : u ≠ w)
    (harc : ((pairOf u w h).1 = (u, w) ∧ p (pairOf u w h) = q) ∨
            ((pairOf u w h).1 = (w, u) ∧ p (pairOf u w h) = -q)) :
    (p (pairOf u w h)).1 * ((if (pairOf u w h).1.1 = t then (1 : ℝ) else 0) -
        (if (pairOf u w h).1.2 = t then (1 : ℝ) else 0)) =
      q.1 * ((if u = t then (1 : ℝ) else 0) - (if w = t then (1 : ℝ) else 0)) := by
  rcases harc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    simp only [neg_fst']
    ring

lemma arc_term2 (p : PP → ℝ × ℝ) (q : ℝ × ℝ) (u w t : V) (h : u ≠ w)
    (harc : ((pairOf u w h).1 = (u, w) ∧ p (pairOf u w h) = q) ∨
            ((pairOf u w h).1 = (w, u) ∧ p (pairOf u w h) = -q)) :
    (p (pairOf u w h)).2 * ((if (pairOf u w h).1.1 = t then (1 : ℝ) else 0) -
        (if (pairOf u w h).1.2 = t then (1 : ℝ) else 0)) =
      q.2 * ((if u = t then (1 : ℝ) else 0) - (if w = t then (1 : ℝ) else 0)) := by
  rcases harc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    simp only [neg_snd']
    ring

def peel {α : Type*} (X : α → α → Prop) : ℕ → Set α
  | 0 => Set.univ
  | k + 1 => {x ∈ peel X k | ∃ y ∈ peel X k, X y x}

lemma mem_peel {α : Type*} (X : α → α → Prop) (k : ℕ) {x y : α}
    (hx : x ∈ peel X k) (hy : y ∈ peel X k) (h : X y x) : x ∈ peel X (k + 1) :=
  ⟨hx, y, hy, h⟩

/-- Pigeonhole on a 4 × 4 grid of levels: with more than 16 vertices, one of the two arc
relations contains a path of four arcs. -/
lemma exists_chain {α : Type*} [Fintype α] (X Y : α → α → Prop)
    (htot : ∀ u w, u ≠ w → X u w ∨ X w u ∨ Y u w ∨ Y w u)
    (hcard : 16 < Fintype.card α) :
    (∃ a b c d e : α, X a b ∧ X b c ∧ X c d ∧ X d e) ∨
    (∃ a b c d e : α, Y a b ∧ Y b c ∧ Y c d ∧ Y d e) := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨hx, hy⟩ := h
  have chainX : ∀ v ∈ peel X 4, ∃ a b c d e, X a b ∧ X b c ∧ X c d ∧ X d e := by
    intro v hv
    obtain ⟨_, c, hc, hXc⟩ := hv
    obtain ⟨_, b, hb, hXb⟩ := hc
    obtain ⟨_, a, ha, hXa⟩ := hb
    obtain ⟨_, a0, _, hXa0⟩ := ha
    exact ⟨a0, a, b, c, v, hXa0, hXa, hXb, hXc⟩
  have chainY : ∀ v ∈ peel Y 4, ∃ a b c d e, Y a b ∧ Y b c ∧ Y c d ∧ Y d e := by
    intro v hv
    obtain ⟨_, c, hc, hYc⟩ := hv
    obtain ⟨_, b, hb, hYb⟩ := hc
    obtain ⟨_, a, ha, hYa⟩ := hb
    obtain ⟨_, a0, _, hYa0⟩ := ha
    exact ⟨a0, a, b, c, v, hYa0, hYa, hYb, hYc⟩
  have eX : peel X 4 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨a, b, c, d, e, h1, h2, h3, h4⟩ := chainX v hv
    exact hx a b c d e h1 h2 h3 h4
  have eY : peel Y 4 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨a, b, c, d, e, h1, h2, h3, h4⟩ := chainY v hv
    exact hy a b c d e h1 h2 h3 h4
  let K : α → ℕ := fun v =>
    if v ∈ peel X 1 then (if v ∈ peel X 2 then (if v ∈ peel X 3 then 3 else 2) else 1) else 0
  let L : α → ℕ := fun v =>
    if v ∈ peel Y 1 then (if v ∈ peel Y 2 then (if v ∈ peel Y 3 then 3 else 2) else 1) else 0
  have hK : ∀ v : α, (K v = 0 ∧ v ∉ peel X 1) ∨ (K v = 1 ∧ v ∈ peel X 1 ∧ v ∉ peel X 2) ∨
      (K v = 2 ∧ v ∈ peel X 2 ∧ v ∉ peel X 3) ∨ (K v = 3 ∧ v ∈ peel X 3) := by
    intro v
    by_cases h1 : v ∈ peel X 1
    · by_cases h2 : v ∈ peel X 2
      · by_cases h3 : v ∈ peel X 3
        · exact Or.inr (Or.inr (Or.inr ⟨by simp [K, h1, h2, h3], h3⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨by simp [K, h1, h2, h3], h2, h3⟩))
      · exact Or.inr (Or.inl ⟨by simp [K, h1, h2], h1, h2⟩)
    · exact Or.inl ⟨by simp [K, h1], h1⟩
  have hL : ∀ v : α, (L v = 0 ∧ v ∉ peel Y 1) ∨ (L v = 1 ∧ v ∈ peel Y 1 ∧ v ∉ peel Y 2) ∨
      (L v = 2 ∧ v ∈ peel Y 2 ∧ v ∉ peel Y 3) ∨ (L v = 3 ∧ v ∈ peel Y 3) := by
    intro v
    by_cases h1 : v ∈ peel Y 1
    · by_cases h2 : v ∈ peel Y 2
      · by_cases h3 : v ∈ peel Y 3
        · exact Or.inr (Or.inr (Or.inr ⟨by simp [L, h1, h2, h3], h3⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨by simp [L, h1, h2, h3], h2, h3⟩))
      · exact Or.inr (Or.inl ⟨by simp [L, h1, h2], h1, h2⟩)
    · exact Or.inl ⟨by simp [L, h1], h1⟩
  have keyX : ∀ u v : α, K u = K v → ¬ (X u v ∨ X v u) := by
    intro u v hKuv
    rcases hK u with ⟨hu0, hu1⟩ | ⟨hu1, hu1m, hu2⟩ | ⟨hu2, hu2m, hu3⟩ | ⟨hu3, hu3m⟩
    · have hv1 : v ∉ peel X 1 := by
        rcases hK v with ⟨_, hv1⟩ | ⟨hv0, _, _⟩ | ⟨hv0, _, _⟩ | ⟨hv0, _⟩ <;> omega
      rintro (h | h)
      · exact hv1 (mem_peel X 0 (Set.mem_univ v) (Set.mem_univ u) h)
      · exact hu1 (mem_peel X 0 (Set.mem_univ u) (Set.mem_univ v) h)
    · have hv2 : v ∉ peel X 2 := by
        rcases hK v with ⟨_, _⟩ | ⟨hv0, _, hv2⟩ | ⟨hv0, _, _⟩ | ⟨hv0, _⟩ <;> omega
      have hv1m : v ∈ peel X 1 := by
        rcases hK v with ⟨_, _⟩ | ⟨_, hv1m, _⟩ | ⟨hv0, _, _⟩ | ⟨hv0, _⟩ <;> omega
      rintro (h | h)
      · exact hv2 (mem_peel X 1 hv1m hu1m h)
      · exact hu2 (mem_peel X 1 hu1m hv1m h)
    · have hv3 : v ∉ peel X 3 := by
        rcases hK v with ⟨_, _⟩ | ⟨hv0, _, _⟩ | ⟨hv0, _, hv3⟩ | ⟨hv0, _⟩ <;> omega
      have hv2m : v ∈ peel X 2 := by
        rcases hK v with ⟨_, _⟩ | ⟨hv0, _, _⟩ | ⟨_, hv2m, _⟩ | ⟨hv0, _⟩ <;> omega
      rintro (h | h)
      · exact hv3 (mem_peel X 2 hv2m hu2m h)
      · exact hu3 (mem_peel X 2 hu2m hv2m h)
    · have hu4 : u ∉ peel X 4 := by simp [eX]
      have hv4 : v ∉ peel X 4 := by simp [eX]
      have hv3m : v ∈ peel X 3 := by
        rcases hK v with ⟨_, _⟩ | ⟨hv0, _, _⟩ | ⟨hv0, _, _⟩ | ⟨_, hv3m⟩ <;> omega
      rintro (h | h)
      · exact hv4 (mem_peel X 3 hv3m hu3m h)
      · exact hu4 (mem_peel X 3 hu3m hv3m h)
  have keyY : ∀ u v : α, L u = L v → ¬ (Y u v ∨ Y v u) := by
    intro u v hLuv
    rcases hL u with ⟨hu0, hu1⟩ | ⟨hu1, hu1m, hu2⟩ | ⟨hu2, hu2m, hu3⟩ | ⟨hu3, hu3m⟩
    · have hv1 : v ∉ peel Y 1 := by
        rcases hL v with ⟨_, hv1⟩ | ⟨hv0, _, _⟩ | ⟨hv0, _, _⟩ | ⟨hv0, _⟩ <;> omega
      rintro (h | h)
      · exact hv1 (mem_peel Y 0 (Set.mem_univ v) (Set.mem_univ u) h)
      · exact hu1 (mem_peel Y 0 (Set.mem_univ u) (Set.mem_univ v) h)
    · have hv2 : v ∉ peel Y 2 := by
        rcases hL v with ⟨_, _⟩ | ⟨hv0, _, hv2⟩ | ⟨hv0, _, _⟩ | ⟨hv0, _⟩ <;> omega
      have hv1m : v ∈ peel Y 1 := by
        rcases hL v with ⟨_, _⟩ | ⟨_, hv1m, _⟩ | ⟨hv0, _, _⟩ | ⟨hv0, _⟩ <;> omega
      rintro (h | h)
      · exact hv2 (mem_peel Y 1 hv1m hu1m h)
      · exact hu2 (mem_peel Y 1 hu1m hv1m h)
    · have hv3 : v ∉ peel Y 3 := by
        rcases hL v with ⟨_, _⟩ | ⟨hv0, _, _⟩ | ⟨hv0, _, hv3⟩ | ⟨hv0, _⟩ <;> omega
      have hv2m : v ∈ peel Y 2 := by
        rcases hL v with ⟨_, _⟩ | ⟨hv0, _, _⟩ | ⟨_, hv2m, _⟩ | ⟨hv0, _⟩ <;> omega
      rintro (h | h)
      · exact hv3 (mem_peel Y 2 hv2m hu2m h)
      · exact hu3 (mem_peel Y 2 hu2m hv2m h)
    · have hu4 : u ∉ peel Y 4 := by simp [eY]
      have hv4 : v ∉ peel Y 4 := by simp [eY]
      have hv3m : v ∈ peel Y 3 := by
        rcases hL v with ⟨_, _⟩ | ⟨hv0, _, _⟩ | ⟨hv0, _, _⟩ | ⟨_, hv3m⟩ <;> omega
      rintro (h | h)
      · exact hv4 (mem_peel Y 3 hv3m hu3m h)
      · exact hu4 (mem_peel Y 3 hu3m hv3m h)
  have hK4 : ∀ v : α, K v < 4 := by intro v; dsimp only [K]; split_ifs <;> omega
  have hL4 : ∀ v : α, L v < 4 := by intro v; dsimp only [L]; split_ifs <;> omega
  let Φ : α → Fin 4 × Fin 4 := fun v => (⟨K v, hK4 v⟩, ⟨L v, hL4 v⟩)
  have hinj : Function.Injective Φ := by
    intro u v huv
    by_contra hne
    have hKu : K u = K v := by
      have h := congrArg (fun p : Fin 4 × Fin 4 => (p.1 : ℕ)) huv
      simpa [Φ] using h
    have hLv : L u = L v := by
      have h := congrArg (fun p : Fin 4 × Fin 4 => (p.2 : ℕ)) huv
      simpa [Φ] using h
    rcases htot u v hne with h | h | h | h
    · exact keyX u v hKu (Or.inl h)
    · exact keyX u v hKu (Or.inr h)
    · exact keyY u v hLv (Or.inl h)
    · exact keyY u v hLv (Or.inr h)
  have hle : Fintype.card α ≤ Fintype.card (Fin 4 × Fin 4) := Fintype.card_le_of_injective Φ hinj
  have h16 : Fintype.card (Fin 4 × Fin 4) = 16 := by simp
  omega

lemma chain_witness (x9 : V → ℝ × ℝ) (p : PP → ℝ × ℝ)
    (hxs : ∀ i, (x9 i).2 = 0) (hxs1 : ∀ i, |(x9 i).1| = 1)
    (q : ℝ × ℝ) (hq0 : 0 ≤ q.1) (hq1 : 0 ≤ q.2) (hq2 : q.1 + q.2 = 1)
    (a b c d e : V)
    (h1 : Arc p q a b) (h2 : Arc p q b c) (h3 : Arc p q c d) (h4 : Arc p q d e) :
    ∃ (X15 : V → ℝ × ℝ) (X16 : V → ℝ × ℝ) (X17 : PP → ℝ),
      (0 : V → ℝ × ℝ) ≤ X15 ∧ (0 : V → ℝ × ℝ) ≤ X16 ∧ (0 : PP → ℝ) ≤ X17 ∧
      (∀ t : V, X15 t - X16 t =
        (seven X17 (fun s => (p s).1) t, seven X17 (fun s => (p s).2) t)) ∧
      (∑ t : V, ((X16 t).1 + (X16 t).2) = 1) ∧
      ((2 : ℝ) * (467553 / 100000 : ℝ) ≤
        (∑ t : V, ((X15 t).1 + (X16 t).1 + (X15 t).2 + (X16 t).2) *
          (|(x9 t).1| + |(x9 t).2|)) +
        (∑ s : PP, X17 s * (six (x9 s.1.1) (p s) + six (x9 s.1.2) (p s)))) := by
  obtain ⟨hab, h1'⟩ := h1
  obtain ⟨hbc, h2'⟩ := h2
  obtain ⟨hcd, h3'⟩ := h3
  obtain ⟨hde, h4'⟩ := h4
  let X15 : V → ℝ × ℝ := fun t => (if a = t then q.1 else 0, if a = t then q.2 else 0)
  let X16 : V → ℝ × ℝ := fun t => (if e = t then q.1 else 0, if e = t then q.2 else 0)
  let X17 : PP → ℝ := fun s =>
    (if pairOf a b hab = s then (1 : ℝ) else 0) + (if pairOf b c hbc = s then 1 else 0) +
    (if pairOf c d hcd = s then 1 else 0) + (if pairOf d e hde = s then 1 else 0)
  have hsum : ∀ F : PP → ℝ, (∑ s : PP, X17 s * F s) =
      F (pairOf a b hab) + F (pairOf b c hbc) + F (pairOf c d hcd) + F (pairOf d e hde) := by
    intro F
    have hh : ∀ s : PP, X17 s * F s =
        (if pairOf a b hab = s then F s else 0) + (if pairOf b c hbc = s then F s else 0) +
        (if pairOf c d hcd = s then F s else 0) + (if pairOf d e hde = s then F s else 0) := by
      intro s
      dsimp only [X17]
      simp only [add_mul, ite_mul, one_mul, zero_mul]
    simp_rw [hh, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hd1 : ∀ t : V, seven X17 (fun s => (p s).1) t =
      q.1 * ((if a = t then (1 : ℝ) else 0) - (if e = t then 1 else 0)) := by
    intro t
    unfold seven
    have e1 : ∀ s : PP, (if s.1.1 = t then X17 s * (p s).1 else 0) =
        X17 s * ((p s).1 * (if s.1.1 = t then (1 : ℝ) else 0)) := by
      intro s; split_ifs <;> ring
    have e2 : ∀ s : PP, (if s.1.2 = t then X17 s * (p s).1 else 0) =
        X17 s * ((p s).1 * (if s.1.2 = t then (1 : ℝ) else 0)) := by
      intro s; split_ifs <;> ring
    have e3 : ∀ s : PP, X17 s * ((p s).1 * (if s.1.1 = t then (1 : ℝ) else 0)) -
        X17 s * ((p s).1 * (if s.1.2 = t then (1 : ℝ) else 0)) =
        X17 s * ((p s).1 * ((if s.1.1 = t then (1 : ℝ) else 0) -
          (if s.1.2 = t then (1 : ℝ) else 0))) := by
      intro s; ring
    simp_rw [e1, e2, ← Finset.sum_sub_distrib, e3]
    rw [hsum (fun s => (p s).1 * ((if s.1.1 = t then (1 : ℝ) else 0) -
      (if s.1.2 = t then (1 : ℝ) else 0)))]
    rw [arc_term1 p q a b t hab h1', arc_term1 p q b c t hbc h2', arc_term1 p q c d t hcd h3',
      arc_term1 p q d e t hde h4']
    ring
  have hd2 : ∀ t : V, seven X17 (fun s => (p s).2) t =
      q.2 * ((if a = t then (1 : ℝ) else 0) - (if e = t then 1 else 0)) := by
    intro t
    unfold seven
    have e1 : ∀ s : PP, (if s.1.1 = t then X17 s * (p s).2 else 0) =
        X17 s * ((p s).2 * (if s.1.1 = t then (1 : ℝ) else 0)) := by
      intro s; split_ifs <;> ring
    have e2 : ∀ s : PP, (if s.1.2 = t then X17 s * (p s).2 else 0) =
        X17 s * ((p s).2 * (if s.1.2 = t then (1 : ℝ) else 0)) := by
      intro s; split_ifs <;> ring
    have e3 : ∀ s : PP, X17 s * ((p s).2 * (if s.1.1 = t then (1 : ℝ) else 0)) -
        X17 s * ((p s).2 * (if s.1.2 = t then (1 : ℝ) else 0)) =
        X17 s * ((p s).2 * ((if s.1.1 = t then (1 : ℝ) else 0) -
          (if s.1.2 = t then (1 : ℝ) else 0))) := by
      intro s; ring
    simp_rw [e1, e2, ← Finset.sum_sub_distrib, e3]
    rw [hsum (fun s => (p s).2 * ((if s.1.1 = t then (1 : ℝ) else 0) -
      (if s.1.2 = t then (1 : ℝ) else 0)))]
    rw [arc_term2 p q a b t hab h1', arc_term2 p q b c t hbc h2', arc_term2 p q c d t hcd h3',
      arc_term2 p q d e t hde h4']
    ring
  refine ⟨X15, X16, X17, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [Pi.zero_apply]
    have hz : (0 : ℝ × ℝ) = (0, 0) := rfl
    rw [hz, Prod.le_def]
    dsimp only [X15]
    constructor <;> split_ifs <;> simp [hq0, hq1]
  · intro t
    rw [Pi.zero_apply]
    have hz : (0 : ℝ × ℝ) = (0, 0) := rfl
    rw [hz, Prod.le_def]
    dsimp only [X16]
    constructor <;> split_ifs <;> simp [hq0, hq1]
  · intro s
    rw [Pi.zero_apply]
    dsimp only [X17]
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;> split_ifs <;> norm_num
  · intro t
    rw [hd1 t, hd2 t]
    dsimp only [X15, X16]
    apply Prod.ext
    · simp only [fst_sub', fst_mk']; split_ifs <;> ring
    · simp only [snd_sub', snd_mk']; split_ifs <;> ring
  · dsimp only [X16]
    simp only [fst_mk', snd_mk', Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    exact hq2
  · have hf : ∀ t : V, |(x9 t).1| + |(x9 t).2| = 1 := by
      intro t; rw [hxs t, abs_zero]; simpa using hxs1 t
    simp_rw [hf, mul_one]
    dsimp only [X15, X16]
    simp only [fst_mk', snd_mk', Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have hs : ∀ s : PP, six (x9 s.1.1) (p s) + six (x9 s.1.2) (p s) =
        2 * (|(p s).1| + |(p s).2|) := by
      intro s; rw [six_of x9 hxs hxs1, six_of x9 hxs hxs1]; ring
    have qa : |(p (pairOf a b hab)).1| + |(p (pairOf a b hab)).2| = 1 := by
      rcases h1' with ⟨_, hp⟩ | ⟨_, hp⟩ <;> rw [hp] <;>
        simp [abs_of_nonneg hq0, abs_of_nonneg hq1, neg_fst', neg_snd', hq2]
    have qb : |(p (pairOf b c hbc)).1| + |(p (pairOf b c hbc)).2| = 1 := by
      rcases h2' with ⟨_, hp⟩ | ⟨_, hp⟩ <;> rw [hp] <;>
        simp [abs_of_nonneg hq0, abs_of_nonneg hq1, neg_fst', neg_snd', hq2]
    have qc : |(p (pairOf c d hcd)).1| + |(p (pairOf c d hcd)).2| = 1 := by
      rcases h3' with ⟨_, hp⟩ | ⟨_, hp⟩ <;> rw [hp] <;>
        simp [abs_of_nonneg hq0, abs_of_nonneg hq1, neg_fst', neg_snd', hq2]
    have qd : |(p (pairOf d e hde)).1| + |(p (pairOf d e hde)).2| = 1 := by
      rcases h4' with ⟨_, hp⟩ | ⟨_, hp⟩ <;> rw [hp] <;>
        simp [abs_of_nonneg hq0, abs_of_nonneg hq1, neg_fst', neg_snd', hq2]
    have h2 : (∑ s : PP, X17 s * (six (x9 s.1.1) (p s) + six (x9 s.1.2) (p s))) = 8 := by
      rw [hsum (fun s => six (x9 s.1.1) (p s) + six (x9 s.1.2) (p s))]
      rw [hs (pairOf a b hab), hs (pairOf b c hbc), hs (pairOf c d hcd), hs (pairOf d e hde)]
      rw [qa, qb, qc, qd]
      ring
    have hq : q.1 + q.1 + q.2 + q.2 = 2 := by linarith
    rw [hq, h2]
    norm_num

end Conjectures.Cuts.Task611994690935fa98938fe42c_aux

open Conjectures.Cuts.Task611994690935fa98938fe42c_aux

theorem Conjectures.Cuts.Task611994690935fa98938fe42c : let x1 : Type := Fin (17 : ℕ); let x2 : Type := ℝ × ℝ; let x3 : Type := { x3 : x1 × x1 // x3.1 < x3.2 }; have x4 : x2 → x2 → ℝ := fun (x4 x5 : x2) => x4.1 * x5.1 + x4.2 * x5.2; have x5 : x2 → x2 → Prop := fun (x5 x6 : x2) => x6 = x5 ∨ x6 = -x5 ∨ x6 = (-x5.2, x5.1) ∨ x6 = (x5.2, -x5.1); have x6 : x2 → x2 → ℝ := fun (x6 x7 : x2) => |x4 x6 x7| + |x4 (-x6.2, x6.1) x7|; have x7 : (x3 → ℝ) → (x3 → ℝ) → x1 → ℝ := fun (x7 x8 : x3 → ℝ) (x9 : x1) => (∑ x10 : x3, if (↑x10 : x1 × x1).1 = x9 then x7 x10 * x8 x10 else (0 : ℝ)) - ∑ x10 : x3, if (↑x10 : x1 × x1).2 = x9 then x7 x10 * x8 x10 else (0 : ℝ); have x8 : (x3 → x2) → Prop := fun (x8 : x3 → x2) => ∃ (x9 : x1 → x2), ∀ (x10 : x3), (0 : ℝ) < x4 (x8 x10) (x9 (↑x10 : x1 × x1).2 - x9 (↑x10 : x1 × x1).1); ∀ (x9 : x1 → x2) (x10 : x3 → x2), (∀ (x11 : x1), (x9 x11).1 ^ (2 : ℕ) + (x9 x11).2 ^ (2 : ℕ) = (1 : ℝ)) → (∀ (x12 : x3), x5 (x9 (↑x12 : x1 × x1).1) (x10 x12) ∨ x5 (x9 (↑x12 : x1 × x1).2) (x10 x12)) → x8 x10 → (∀ (x14 : x1), (x9 x14).2 = (0 : ℝ)) → ∃ (x15 : x1 → x2) (x16 : x1 → x2) (x17 : x3 → ℝ), (0 : x1 → x2) ≤ x15 ∧ (0 : x1 → x2) ≤ x16 ∧ (0 : x3 → ℝ) ≤ x17 ∧ (∀ (x18 : x1), x15 x18 - x16 x18 = (x7 x17 (fun (x19 : x3) => (x10 x19).1) x18, x7 x17 (fun (x19 : x3) => (x10 x19).2) x18)) ∧ ∑ x18 : x1, ((x16 x18).1 + (x16 x18).2) = (1 : ℝ) ∧ (2 : ℝ) * (467553 / 100000 : ℝ) ≤ ∑ x18 : x1, ((x15 x18).1 + (x16 x18).1 + (x15 x18).2 + (x16 x18).2) * (|(x9 x18).1| + |(x9 x18).2|) + ∑ x18 : x3, x17 x18 * (x6 (x9 (↑x18 : x1 × x1).1) (x10 x18) + x6 (x9 (↑x18 : x1 × x1).2) (x10 x18)) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 hnorm hrot hpos hzero
  have hx9b : ∀ i : V, (x9 i).2 = 0 := hzero
  have hx9a : ∀ i : V, |(x9 i).1| = 1 := by
    intro i
    have h := hnorm i
    rw [hx9b i] at h
    have h1 : (x9 i).1 ^ 2 = 1 := by linarith [h]
    nlinarith [abs_nonneg (x9 i).1, sq_abs (x9 i).1]
  have haxis : ∀ s : PP, x10 s = (1, 0) ∨ x10 s = (-1, 0) ∨ x10 s = (0, 1) ∨ x10 s = (0, -1) := by
    intro s
    rcases hrot s with h | h
    · exact axis_of_rot _ _ (hx9b _) (hx9a _) h
    · exact axis_of_rot _ _ (hx9b _) (hx9a _) h
  obtain ⟨a, b, c, d, e, h1, h2, h3, h4⟩ | ⟨a, b, c, d, e, h1, h2, h3, h4⟩ :=
    exists_chain (Arc x10 (1, 0)) (Arc x10 (0, 1))
      (fun u w hne => arc_of_axis x10 haxis u w hne) (by simp)
  · exact chain_witness x9 x10 hx9b hx9a (1, 0) (by norm_num) (by norm_num) (by norm_num)
      a b c d e h1 h2 h3 h4
  · exact chain_witness x9 x10 hx9b hx9a (0, 1) (by norm_num) (by norm_num) (by norm_num)
      a b c d e h1 h2 h3 h4
