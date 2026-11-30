import GBLinnikPolygon

namespace GBLinnikPolygon.Enclosure

@[ext]
structure Pt where
  x : ℝ
  y : ℝ

def mix (a b : Pt) (t : ℝ) : Pt :=
  ⟨(1-t)*a.x+t*b.x,(1-t)*a.y+t*b.y⟩

def r (c : ℝ) (a : Pt) : ℝ := (a.x-c)^2+a.y^2
def R (a : Pt) : ℝ := min 1 (r 0 a)

noncomputable def A (c s : ℝ) (a b : Pt) : ℝ := min 1 (max (r c a) (r c b) / s)
noncomputable def charge (p q : ℕ) (a b : Pt) : ℝ := (A 0 1 a b)^p * (A (1/5) (16/25) a b)^q

theorem on_segment (p q : ℕ) (a b : Pt) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    clip p q (mix a b t).x (mix a b t).y ≤ charge p q a b ∧
    R (mix a b t) ≤ A 0 1 a b := by
  have hh (c s : ℝ) (hs : 0 ≤ s) : min 1 (r c (mix a b t) / s) ≤ A c s a b :=
    min_le_min_left 1 (div_le_div_of_nonneg_right
      (segment_square t a.x a.y b.x b.y c ht.1 ht.2) hs)
  have hn : 0 ≤ min 1 (r 0 (mix a b t) / 1) := le_min (by norm_num) (by unfold r; positivity)
  have hm : 0 ≤ min 1 (r (1/5) (mix a b t) / (16/25)) :=
    le_min (by norm_num) (by unfold r; positivity)
  have hc : 0 ≤ A 0 1 a b := hn.trans (hh 0 1 (by norm_num))
  constructor
  · have h := mul_le_mul (pow_le_pow_left₀ hn (hh 0 1 (by norm_num)) p)
      (pow_le_pow_left₀ hm (hh (1/5) (16/25) (by norm_num)) q)
      (pow_nonneg hm _) (pow_nonneg hc _)
    norm_num [clip, r, charge] at h ⊢
    exact h
  · simpa [R] using hh 0 1 (by norm_num)

theorem vertical_R (x y l u : ℝ) (hl : l ≤ y) (hu : y ≤ u) :
    R ⟨x,y⟩ ≤ max (R ⟨x,l⟩) (R ⟨x,u⟩) := by
  by_cases hy : 0 ≤ y
  · apply le_trans ?_ (le_max_right _ _)
    exact min_le_min_left _ (add_le_add_right (pow_le_pow_left₀ hy hu 2) _)
  · apply le_trans ?_ (le_max_left _ _)
    have h := pow_le_pow_left₀ (show 0 ≤ -y by linarith) (show -y ≤ -l by linarith) 2
    exact min_le_min_left _ (add_le_add_right (by simpa only [neg_sq] using h) _)

/-- Finite edge certificates suffice once vertical sections have covered boundary endpoints. -/
theorem from_vertical_cover (p q : ℕ) (edges : List (Pt × Pt)) (x y H B : ℝ)
    (hcross : ∃ l u : ℝ, l ≤ y ∧ y ≤ u ∧
      (∃ e ∈ edges, ∃ t ∈ Set.Icc (0:ℝ) 1, mix e.1 e.2 t = ⟨x,l⟩) ∧
      (∃ e ∈ edges, ∃ t ∈ Set.Icc (0:ℝ) 1, mix e.1 e.2 t = ⟨x,u⟩))
    (hrows : ∀ e ∈ edges, charge p q e.1 e.2 ≤ H ∧ A 0 1 e.1 e.2 ≤ B) :
    clip p q x y ≤ H ∧ R ⟨x,y⟩ ≤ B := by
  obtain ⟨l,u,hl,hu,hl',hu'⟩ := hcross
  have h (v : ℝ) (hv : ∃ e ∈ edges, ∃ t ∈ Set.Icc (0:ℝ) 1, mix e.1 e.2 t = ⟨x,v⟩) :
      clip p q x v ≤ H ∧ R ⟨x,v⟩ ≤ B := by
    obtain ⟨e,he,t,ht,hs⟩ := hv
    have hseg := on_segment p q e.1 e.2 t ht
    rw [hs] at hseg
    exact ⟨hseg.1.trans (hrows e he).1, hseg.2.trans (hrows e he).2⟩
  exact ⟨(clip_vertical p q x y l u hl hu).trans (max_le (h l hl').1 (h u hu').1),
    (vertical_R x y l u hl hu).trans (max_le (h l hl').2 (h u hu').2)⟩

structure Halfplane where
  a : ℝ
  b : ℝ
  c : ℝ

def eval (h : Halfplane) (v : Pt) : ℝ := h.a*v.x+h.b*v.y

def inside {ι : Type*} (hs : ι → Halfplane) (v : Pt) : Prop :=
  ∀ i, eval (hs i) v ≤ (hs i).c

theorem nesting {ι : Type*} (hs gs : ι → Halfplane)
    (ha : ∀ i, (hs i).a = (gs i).a) (hb : ∀ i, (hs i).b = (gs i).b)
    (hc : ∀ i, (hs i).c ≤ (gs i).c) {v : Pt} (hv : inside hs v) :
    inside gs v := by
  intro i
  simpa [eval, ha i, hb i] using (hv i).trans (hc i)

noncomputable def height (h : Halfplane) (x : ℝ) : ℝ := (h.c-h.a*x)/h.b

/-- The vertical section of a finite half-plane intersection has endpoints on
    two active nonvertical normals. Include the initial square constraints
    among the normals, so both height-bound sets are nonempty. -/
theorem active_endpoints {ι : Type*} [Fintype ι] (hs : ι → Halfplane) (x y : ℝ)
    (hlo : ∃ i, (hs i).b < 0) (hhi : ∃ i, 0 < (hs i).b)
    (hv : inside hs ⟨x,y⟩) :
    ∃ i j l u, l ≤ y ∧ y ≤ u ∧
      (hs i).b < 0 ∧ 0 < (hs j).b ∧
      inside hs ⟨x,l⟩ ∧ inside hs ⟨x,u⟩ ∧
      eval (hs i) ⟨x,l⟩ = (hs i).c ∧ eval (hs j) ⟨x,u⟩ = (hs j).c := by
  classical
  let lo := Finset.univ.filter fun i => (hs i).b < 0
  let hi := Finset.univ.filter fun i => 0 < (hs i).b
  have ml (i : ι) : i ∈ lo ↔ (hs i).b < 0 := by simp [lo]
  have mu (i : ι) : i ∈ hi ↔ 0 < (hs i).b := by simp [hi]
  obtain ⟨i,hi',hil⟩ := Finset.exists_max_image lo (fun j => height (hs j) x)
    (hlo.imp fun j hj => (ml j).mpr hj)
  obtain ⟨j,hj',hju⟩ := Finset.exists_min_image hi (fun i => height (hs i) x)
    (hhi.imp fun i hi => (mu i).mpr hi)
  have hval (k : ι) (hk : (hs k).b ≠ 0) :
      eval (hs k) ⟨x,height (hs k) x⟩ = (hs k).c := by
    simp only [eval,height]
    field_simp
    ring
  have hdiff (k : ι) (v w : ℝ) :
      eval (hs k) ⟨x,v⟩ - eval (hs k) ⟨x,w⟩ = (hs k).b * (v-w) := by
    unfold eval
    ring
  have hn (k : ι) (hk : (hs k).b < 0) : height (hs k) x ≤ y := by
    have h := hv k
    have h' := hdiff k y (height (hs k) x)
    rw [hval k hk.ne] at h'
    by_contra! hc
    have hp := mul_pos_of_neg_of_neg hk (sub_neg.mpr hc)
    linarith
  have hp (k : ι) (hk : 0 < (hs k).b) : y ≤ height (hs k) x := by
    have h := hv k
    have h' := hdiff k y (height (hs k) x)
    rw [hval k hk.ne'] at h'
    by_contra! hc
    have hp := mul_pos hk (sub_pos.mpr hc)
    linarith
  have hli := (ml i).mp hi'
  have huj := (mu j).mp hj'
  refine ⟨i,j,height (hs i) x,height (hs j) x,hn i hli,hp j huj,hli,huj,?_,?_,
    hval i hli.ne,hval j huj.ne'⟩
  · intro k
    by_cases hk : (hs k).b < 0
    · have h' := hdiff k (height (hs i) x) (height (hs k) x)
      rw [hval k hk.ne] at h'
      have h'' := mul_nonpos_of_nonpos_of_nonneg hk.le
        (sub_nonneg.mpr (hil k ((ml k).mpr hk)))
      linarith
    · have h' := hdiff k (height (hs i) x) y
      have h'' := mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hk)
        (sub_nonpos.mpr (hn i hli))
      linarith [hv k]
  · intro k
    by_cases hk : 0 < (hs k).b
    · have h' := hdiff k (height (hs j) x) (height (hs k) x)
      rw [hval k hk.ne'] at h'
      have h'' := mul_nonpos_of_nonneg_of_nonpos hk.le
        (sub_nonpos.mpr (hju k ((mu k).mpr hk)))
      linarith
    · have h' := hdiff k (height (hs j) x) y
      have h'' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hk)
        (sub_nonneg.mpr (hp j huj))
      linarith [hv k]

theorem from_support_cover {ι : Type*} [Fintype ι] (hs : ι → Halfplane)
    (hlo : ∃ i, (hs i).b < 0) (hhi : ∃ i, 0 < (hs i).b)
    (p q : ℕ) (edges : List (Pt × Pt)) (x y H B : ℝ)
    (hv : inside hs ⟨x,y⟩)
    (hcover : ∀ v, inside hs v → ∀ i, (hs i).b ≠ 0 → eval (hs i) v = (hs i).c →
      ∃ e ∈ edges, ∃ t ∈ Set.Icc (0:ℝ) 1, mix e.1 e.2 t = v)
    (hrows : ∀ e ∈ edges, charge p q e.1 e.2 ≤ H ∧ A 0 1 e.1 e.2 ≤ B) :
    clip p q x y ≤ H ∧ R ⟨x,y⟩ ≤ B := by
  obtain ⟨i,j,l,u,hl,hu,hi,hj,hil,hju,he,he'⟩ := active_endpoints hs x y hlo hhi hv
  exact from_vertical_cover p q edges x y H B
    ⟨l,u,hl,hu,hcover _ hil i hi.ne he,hcover _ hju j hj.ne' he'⟩ hrows

end GBLinnikPolygon.Enclosure

namespace GBLinnikPolygon.Enclosure

/-- Value of a witness normal on a supporting line, as a function of x. -/
def crossSlope (h w : Halfplane) : ℝ := w.a*h.b - w.b*h.a

theorem xdiff_times_b (h w : Halfplane) (a v : Pt)
    (ha : eval h a = h.c) (hv : eval h v = h.c) :
    h.b * (eval w v - eval w a) = crossSlope h w * (v.x-a.x) := by
  have he : h.b*(v.y-a.y) = -h.a*(v.x-a.x) := by
    simp only [eval] at ha hv
    linear_combination hv - ha
  unfold eval crossSlope
  linear_combination w.b * he

theorem xdiff (h w : Halfplane) (a v : Pt) (hn : h.b ≠ 0)
    (ha : eval h a = h.c) (hv : eval h v = h.c) :
    eval w v - eval w a = (crossSlope h w / h.b) * (v.x-a.x) := by
  have he := xdiff_times_b h w a v ha hv
  apply mul_left_cancel₀ hn
  rw [he]
  field_simp

end GBLinnikPolygon.Enclosure

namespace GBLinnikPolygon.Enclosure

theorem witness_left (h w : Halfplane) (a v : Pt) (hn : h.b ≠ 0)
    (ha : eval h a = h.c) (hv : eval h v = h.c)
    (hw : w.c ≤ eval w a) (hw' : eval w v ≤ w.c)
    (hs : crossSlope h w / h.b < 0) : a.x ≤ v.x := by
  have he := xdiff h w a v hn ha hv
  by_contra! hc
  have hf := mul_pos_of_neg_of_neg hs (sub_neg.mpr hc)
  linarith

theorem witness_right (h w : Halfplane) (a v : Pt) (hn : h.b ≠ 0)
    (ha : eval h a = h.c) (hv : eval h v = h.c)
    (hw : w.c ≤ eval w a) (hw' : eval w v ≤ w.c)
    (hs : 0 < crossSlope h w / h.b) : v.x ≤ a.x := by
  have he := xdiff h w a v hn ha hv
  by_contra! hc
  have hf := mul_pos hs (sub_pos.mpr hc)
  linarith

theorem on_support_segment (h : Halfplane) (a b v : Pt)
    (hn : h.b ≠ 0) (ha : eval h a = h.c) (hb : eval h b = h.c)
    (hv : eval h v = h.c) (hl : a.x ≤ v.x) (hu : v.x ≤ b.x) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, mix a b t = v := by
  have ht (t : ℝ) (hx : (mix a b t).x = v.x) : mix a b t = v := by
    have hLine : eval h (mix a b t) = h.c := by
      calc
        _ = (1-t)*eval h a + t*eval h b := by simp only [eval,mix]; ring
        _ = _ := by rw [ha,hb]; ring
    unfold eval at hLine hv
    rw [hx] at hLine
    have hy : h.b*((mix a b t).y-v.y)=0 := by linear_combination hLine - hv
    apply Pt.ext
    · exact hx
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hn)
  by_cases he : a.x = b.x
  · exact ⟨0, by norm_num, ht 0 (by simp [mix]; linarith)⟩
  have hpos : 0 < b.x-a.x := sub_pos.mpr (lt_of_le_of_ne (hl.trans hu) he)
  let t := (v.x-a.x)/(b.x-a.x)
  have hfrac : t*(b.x-a.x) = v.x-a.x := div_mul_cancel₀ _ hpos.ne'
  have hx' : (mix a b t).x = v.x := by simp only [mix]; linear_combination hfrac
  exact ⟨t,⟨div_nonneg (sub_nonneg.mpr hl) hpos.le,
    (div_le_one hpos).mpr (sub_le_sub_right hu _)⟩,ht t hx'⟩

/-- A finite certificate for the part of a support line lying in a polygon:
 two rational witness half-planes enforce that no feasible point lies beyond
 the proposed endpoints. Endpoints need not themselves be feasible. -/
theorem support_segment_from_witnesses {ι : Type*} (hs : ι → Halfplane)
    (i j k : ι) (a b v : Pt) (hn : (hs i).b ≠ 0)
    (ha : eval (hs i) a = (hs i).c) (hb : eval (hs i) b = (hs i).c)
    (hl : (hs j).c ≤ eval (hs j) a) (hu : (hs k).c ≤ eval (hs k) b)
    (hl' : crossSlope (hs i) (hs j) / (hs i).b < 0)
    (hu' : 0 < crossSlope (hs i) (hs k) / (hs i).b)
    (hv : inside hs v) (hvi : eval (hs i) v = (hs i).c) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, mix a b t = v :=
  on_support_segment _ a b v hn ha hb hvi
    (witness_left _ _ a v hn ha hvi hl (hv j) hl')
    (witness_right _ _ b v hn hb hvi hu (hv k) hu')

/-- If a support is redundant (not met), contradictory endpoint witnesses
 discharge it before any polynomial evaluations. -/
theorem support_empty_from_witnesses {ι : Type*} (hs : ι → Halfplane)
    (i j k : ι) (a b v : Pt) (hn : (hs i).b ≠ 0)
    (ha : eval (hs i) a = (hs i).c) (hb : eval (hs i) b = (hs i).c)
    (hl : (hs j).c ≤ eval (hs j) a) (hu : (hs k).c ≤ eval (hs k) b)
    (hl' : crossSlope (hs i) (hs j) / (hs i).b < 0)
    (hu' : 0 < crossSlope (hs i) (hs k) / (hs i).b)
    (hempty : b.x < a.x)
    (hv : inside hs v) (hvi : eval (hs i) v = (hs i).c) : False :=
  (not_le_of_gt hempty) ((witness_left _ _ a v hn ha hvi hl (hv j) hl').trans
    (witness_right _ _ b v hn hb hvi hu (hv k) hu'))

end GBLinnikPolygon.Enclosure

namespace GBLinnikPolygon.Enclosure

theorem mix_mix (a b : Pt) (s t v : ℝ) :
    mix (mix a b s) (mix a b t) v = mix a b ((1-v)*s+v*t) := by
  apply Pt.ext <;> simp only [mix] <;> ring

theorem fraction_subdivision (a b : Pt) (n : ℕ) (hn : 0 < n) (t : ℝ)
    (ht : t ∈ Set.Icc 0 1) :
    ∃ j < n, ∃ v ∈ Set.Icc (0:ℝ) 1,
      mix (mix a b ((j:ℝ)/n)) (mix a b (((j:ℝ)+1)/n)) v = mix a b t := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnt : 0 ≤ (n:ℝ)*t := mul_nonneg hn'.le ht.1
  suffices hj : ∃ j < n, (j:ℝ) ≤ (n:ℝ)*t ∧ (n:ℝ)*t ≤ (j:ℝ)+1 by
    obtain ⟨j,hj,hl,hu⟩ := hj
    refine ⟨j,hj,(n:ℝ)*t-j,⟨sub_nonneg.mpr hl, by linarith⟩,?_⟩
    rw [mix_mix]
    congr 1
    field_simp
    ring
  by_cases he : t = 1
  · refine ⟨n-1, by omega, ?_, ?_⟩ <;> rw [Nat.cast_pred hn, he] <;> linarith
  · let j := ⌊(n:ℝ)*t⌋₊
    have hlt : t < 1 := lt_of_le_of_ne ht.2 he
    exact ⟨j, (Nat.floor_lt hnt).mpr (by nlinarith [mul_pos hn' (sub_pos.mpr hlt)]),
      Nat.floor_le hnt, (Nat.lt_floor_add_one _).le⟩

theorem complex_sq_eq_clip (p q : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (hz' : ‖z - (1/5:ℂ)‖ ≤ (4/5:ℝ)) :
    ‖z^p * ((z-(1/5:ℂ))/(4/5:ℂ))^q‖ ^ 2 = clip p q z.re z.im := by
  have hr : z.re^2+z.im^2 = ‖z‖^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, pow_two]
  have hr' : (z.re-1/5)^2+z.im^2 = ‖z-(1/5:ℂ)‖^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, pow_two]
  have h4 : ‖(4/5:ℂ)‖ = (4/5:ℝ) := by norm_num [norm_div]
  rw [clip, hr, hr', min_eq_right (by nlinarith [norm_nonneg z]), min_eq_right]
  · simp only [norm_mul, norm_pow, norm_div]
    have h₄₅ : ‖(4:ℂ)‖ / ‖(5:ℂ)‖ = (4/5:ℝ) := by simpa only [norm_div] using h4
    rw [h₄₅]
    simp only [mul_pow, div_pow]
    rw [pow_right_comm ‖z‖ p 2, pow_right_comm ‖z - (1/5:ℂ)‖ q 2]
    rw [pow_right_comm (4:ℝ) q 2, pow_right_comm (5:ℝ) q 2]
  · apply (div_le_one (by norm_num)).mpr
    exact pow_le_pow_left₀ (norm_nonneg _) hz' _

theorem complex_of_clipped (p q : ℕ) (z : ℂ) (H B : ℝ)
    (hH : 0 ≤ H) (hz : ‖z‖ ≤ 1) (hz' : ‖z-(1/5:ℂ)‖ ≤ (4/5:ℝ))
    (h : clip p q z.re z.im ≤ H^2 ∧ R ⟨z.re,z.im⟩ ≤ B) :
    ‖z^p * ((z-(1/5:ℂ))/(4/5:ℂ))^q‖ ≤ H ∧ ‖z‖^2 ≤ B := by
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) hH).mp
    rw [complex_sq_eq_clip p q z hz hz']
    exact h.1
  · have hr : r 0 ⟨z.re,z.im⟩ = ‖z‖^2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [r, Complex.normSq_apply, pow_two]
    simpa [R, hr, min_eq_right (show ‖z‖^2 ≤ 1 by nlinarith [norm_nonneg z])] using h.2

end GBLinnikPolygon.Enclosure
