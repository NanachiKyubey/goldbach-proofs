import GBLinnikMajorAnalyticCompactRowScale

open Set MeasureTheory Finset
namespace GBLinnikMajorAnalyticCompactGeometry

lemma rational_gap {a b c d : ℤ} (hb : 0<b) (hd : 0<d) (hne : a*d≠c*b) :
    1/((b:ℝ)*(d:ℝ)) ≤ |(a:ℝ)/b-(c:ℝ)/d| := by
  have hb0 : 0<(b:ℝ) := by exact_mod_cast hb
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have he : (a:ℝ)/b-(c:ℝ)/d = (((a*d-c*b:ℤ):ℝ))/((b:ℝ)*(d:ℝ)) := by
    push_cast
    field_simp [hb0.ne',hd0.ne']
  have hi : 1≤|(a*d-c*b:ℤ)| := by have h := abs_pos.mpr (sub_ne_zero.mpr hne); omega
  have hi' : (1:ℝ)≤|((a*d-c*b:ℤ):ℝ)| := by exact_mod_cast hi
  rw [he,abs_div,abs_of_nonneg (mul_nonneg hb0.le hd0.le)]
  exact div_le_div_of_nonneg_right hi' (by positivity)

lemma disjoint_closed_of_gap {c d L : ℝ} (hgap : 2*L < |c-d|) :
    Disjoint (Icc (c-L) (c+L)) (Icc (d-L) (d+L)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hs : |c-d|≤2*L := by
    apply abs_le.mpr
    exact ⟨by linarith [hx.1,hx.2,hy.1,hy.2],by linarith [hx.1,hx.2,hy.1,hy.2]⟩
  exact (not_lt_of_ge hs) hgap

/-- Rational major arcs, including the half-shifts with denominators <=2Q,
are disjoint under the manuscript's elementary spacing test. -/
theorem disjoint_arcs {a b c d : ℤ} {Q L : ℝ}
    (hb : 0<b) (hd : 0<d) (hbQ : (b:ℝ)≤2*Q) (hdQ : (d:ℝ)≤2*Q)
    (hne : a*d≠c*b) (hL : 0≤L) (hS : 8*L*Q^2<1) :
    Disjoint (Icc ((a:ℝ)/b-L) ((a:ℝ)/b+L)) (Icc ((c:ℝ)/d-L) ((c:ℝ)/d+L)) := by
  have hb0 : 0<(b:ℝ) := by exact_mod_cast hb
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hQ : 0<Q := by linarith
  apply disjoint_closed_of_gap
  apply (show 2*L<1/((b:ℝ)*(d:ℝ)) from ?_).trans_le (rational_gap hb hd hne)
  apply (lt_div_iff₀ (show 0<(b:ℝ)*(d:ℝ) by positivity)).2
  have t := mul_le_mul_of_nonneg_left (mul_le_mul hbQ hdQ hd0.le (show 0≤2*Q by positivity))
    (show 0≤2*L by positivity)
  nlinarith only [t,hS]

/-- The same gap holds after arbitrary integral translates, yielding disjoint
wrapped arcs as soon as rational centers are distinct modulo one. -/
theorem disjoint_translates {a b c d z : ℤ} {Q L : ℝ}
    (hb : 0<b) (hd : 0<d) (hbQ : (b:ℝ)≤2*Q) (hdQ : (d:ℝ)≤2*Q)
    (hne : a*d ≠ (c+z*d)*b) (hL : 0≤L) (hS : 8*L*Q^2<1) :
    Disjoint (Icc ((a:ℝ)/b-L) ((a:ℝ)/b+L))
      (Icc ((c:ℝ)/d+z-L) ((c:ℝ)/d+z+L)) := by
  have he : ((c+z*d:ℤ):ℝ)/d=(c:ℝ)/d+z := by
    have hd0 : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
    push_cast
    field_simp
  simpa only [he] using disjoint_arcs hb hd hbQ hdQ hne hL hS


/-- Exact interface from translated disjoint real major arcs to the β integrals
used by the finite numerator sums. Centers may first be lifted into a common period. -/
theorem major_arc_union_integral {ι : Type*} (s : Finset ι) (c : ι→ℝ)
    {L : ℝ} (hL : 0≤L)
    (hDis : (↑s : Set ι).Pairwise (fun i j =>
      Disjoint (Ioc (c i-L) (c i+L)) (Ioc (c j-L) (c j+L))))
    (F : ℝ→ℝ) (G : ι→ℝ→ℝ)
    (hI : ∀ i∈s, IntegrableOn F (Ioc (c i-L) (c i+L)))
    (hG : ∀ i∈s, ∀ β ∈ Ioc (-L) L, F (c i+β)=G i β) :
    (∫ α in ⋃ i∈s, Ioc (c i-L) (c i+L), F α) =
      ∑ i ∈ s, ∫ β in -L..L, G i β := by
  rw [integral_biUnion_finset s (fun _ _ => measurableSet_Ioc) hDis hI]
  apply sum_congr rfl
  intro i hi
  have h0 : -L≤L := by linarith
  have h1 : c i-L≤c i+L := by linarith
  rw [← intervalIntegral.integral_of_le h1]
  have ht := intervalIntegral.integral_comp_add_left F (a:=-L) (b:=L) (c i)
  rw [show c i + -L=c i - L by ring] at ht
  rw [← ht,intervalIntegral.integral_of_le h0,intervalIntegral.integral_of_le h0]
  apply setIntegral_congr_fun measurableSet_Ioc
  exact hG i hi


end GBLinnikMajorAnalyticCompactGeometry
#print axioms GBLinnikMajorAnalyticCompactGeometry.disjoint_arcs

#print axioms GBLinnikMajorAnalyticCompactGeometry.major_arc_union_integral
