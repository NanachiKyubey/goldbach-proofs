import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
open Set MeasureTheory intervalIntegral BigOperators
namespace GBLinnikWeilGrid

/-- Geometry of the positive translation bin. No rounded difference is negated. -/
theorem abs_sub_le_cell {t s a b c d : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc c d) :
    |t-s| ≤ max (d-a) (b-c) := by
  apply abs_le.mpr
  constructor
  · have h := le_max_left (d-a) (b-c)
    linarith only [ht.1,hs.2,h]
  · have h := le_max_right (d-a) (b-c)
    linarith only [ht.2,hs.1,h]

theorem pointwise_lower_bin {g w : ℝ → ℝ} (hg : AntitoneOn g (Ici 0))
    {t s a b c d l p n : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc c d)
    (hl : 0 ≤ l) (hp : 0 ≤ p) (hn : 0 ≤ n)
    (hw : l ≤ w s) (hP : p ≤ g (max (d-a) (b-c))) (hN : n ≤ g (b+d)) :
    l*(p+n) ≤ w s * (g |t-s| + g (t+s)) := by
  have ha' := ha.trans ht.1
  have hc' := hc.trans hs.1
  have hd' := abs_sub_le_cell ht hs
  have hq' := add_le_add ht.2 hs.2
  have hp' := hP.trans (hg (mem_Ici.mpr (abs_nonneg (t-s))) (mem_Ici.mpr ((abs_nonneg (t-s)).trans hd')) hd')
  have hn' := hN.trans (hg (mem_Ici.mpr (add_nonneg ha' hc')) (mem_Ici.mpr ((add_nonneg ha' hc').trans hq')) hq')
  exact mul_le_mul hw (add_le_add hp' hn') (add_nonneg hp hn) (hl.trans hw)

theorem lower_grid {f : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ} {l : ℕ → ℝ}
    (hx : Monotone x)
    (hf : ∀ i < n, IntervalIntegrable f volume (x i) (x (i+1)))
    (hl : ∀ i < n, ∀ s ∈ Icc (x i) (x (i+1)), l i ≤ f s) :
    (∑ i ∈ Finset.range n, (x (i+1) - x i)*l i) ≤ ∫ s in (x 0)..(x n), f s := by
  rw [← sum_integral_adjacent_intervals hf]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h := integral_mono_on (hx (Nat.le_succ i)) intervalIntegrable_const (hf i hi') (hl i hi')
  simpa [intervalIntegral.integral_const, smul_eq_mul] using h

theorem upper_grid {f : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ} {u : ℕ → ℝ}
    (hx : Monotone x)
    (hf : ∀ i < n, IntervalIntegrable f volume (x i) (x (i+1)))
    (hu : ∀ i < n, ∀ s ∈ Icc (x i) (x (i+1)), f s ≤ u i) :
    (∫ s in (x 0)..(x n), f s) ≤ ∑ i ∈ Finset.range n, (x (i+1) - x i)*u i := by
  rw [← sum_integral_adjacent_intervals hf]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h := integral_mono_on (hx (Nat.le_succ i)) (hf i hi') intervalIntegrable_const (hu i hi')
  simpa [intervalIntegral.integral_const, smul_eq_mul] using h

/-- Upper integral samples use opposite endpoints for the two monotone factors. -/
theorem upper_antimono_mono_product_grid {g r : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ}
    (hx : Monotone x) (hx0 : 0 ≤ x 0)
    (hg : AntitoneOn g (Ici 0)) (hR : MonotoneOn r (Ici 0))
    (hg0 : ∀ s ≥ 0, 0 ≤ g s) (hr0 : ∀ s ≥ 0, 0 ≤ r s)
    (hf : ∀ i < n, IntervalIntegrable (fun s => g s * r s) volume (x i) (x (i+1))) :
    (∫ s in (x 0)..(x n), g s*r s) ≤
      ∑ i ∈ Finset.range n, (x (i+1) - x i)*(g (x i)*r (x (i+1))) := by
  apply upper_grid hx hf
  intro i _ s hs
  have hA := hx0.trans (hx (Nat.zero_le i))
  have hB := hA.trans hs.1
  have hC := hB.trans hs.2
  exact mul_le_mul (hg hA hB hs.1) (hR hB hC hs.2) (hr0 s hB) (hg0 (x i) hA)

/-- A certified lower width may be strictly smaller than the *actual* width.
Each bin joins the next at its actual shared endpoint. -/
theorem lower_convolution_grid {g w : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ}
    {a b t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc a b) (hx : Monotone x)
    (hx₀ : 0 ≤ x 0) (hg : AntitoneOn g (Ici 0))
    (L P N D : ℕ → ℝ)
    (hl : ∀ i < n, 0 ≤ L i) (hp : ∀ i < n, 0 ≤ P i) (hn : ∀ i < n, 0 ≤ N i)
    (hW : ∀ i < n, ∀ s ∈ Icc (x i) (x (i+1)), L i ≤ w s)
    (hP : ∀ i < n, P i ≤ g (max (x (i+1)-a) (b-x i)))
    (hN : ∀ i < n, N i ≤ g (b+x (i+1)))
    (hD : ∀ i < n, D i ≤ x (i+1) - x i)
    (hf : ∀ i < n, IntervalIntegrable
      (fun s => w s*(g |t - s|+g (t+s))) volume (x i) (x (i+1))) :
    (∑ i ∈ Finset.range n, D i*(L i*(P i+N i))) ≤
      ∫ s in (x 0)..(x n), w s*(g |t - s|+g (t+s)) := by
  refine le_trans ?_ (lower_grid (l := fun i => L i*(P i+N i)) hx hf ?_)
  · apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact mul_le_mul_of_nonneg_right (hD i hi')
      (mul_nonneg (hl i hi') (add_nonneg (hp i hi') (hn i hi')))
  · intro i hi s hs
    exact pointwise_lower_bin hg ha (hx₀.trans (hx (Nat.zero_le i))) ht hs
      (hl i hi) (hp i hi) (hn i hi) (hW i hi s hs) (hP i hi) (hN i hi)

/-- An omitted final sliver in a *lower* quadrature is harmless when the
integrand is nonnegative on it. -/
theorem lower_prefix {f : ℝ → ℝ} {a b c : ℝ} (hbc : b ≤ c)
    (habI : IntervalIntegrable f volume a b) (hbcI : IntervalIntegrable f volume b c)
    (hf : ∀ x ∈ Icc b c, 0 ≤ f x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..c, f x := by
  have h := integral_nonneg hbc hf (μ := volume)
  rw [← integral_add_adjacent_intervals habI hbcI]
  linarith

theorem lower_antimono_mono_product_grid {w c : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ}
    {L C D : ℕ → ℝ} (hx : Monotone x) (hx₀ : 0 ≤ x 0)
    (hw : AntitoneOn w (Ici 0)) (hc : MonotoneOn c (Ici 0))
    (hL₀ : ∀ i < n, 0 ≤ L i) (hC₀ : ∀ i < n, 0 ≤ C i)
    (hL : ∀ i < n, L i ≤ w (x (i+1))) (hC : ∀ i < n, C i ≤ c (x i))
    (hD : ∀ i < n, D i ≤ x (i+1) - x i)
    (hf : ∀ i < n, IntervalIntegrable (fun s => w s*c s) volume (x i) (x (i+1))) :
    (∑ i ∈ Finset.range n, D i*(L i*C i)) ≤ ∫ s in (x 0)..(x n), w s*c s := by
  refine le_trans ?_ (lower_grid (l := fun i => L i*C i) hx hf ?_)
  · apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact mul_le_mul_of_nonneg_right (hD i hi') (mul_nonneg (hL₀ i hi') (hC₀ i hi'))
  · intro i hi s hs
    have ha := hx₀.trans (hx (Nat.zero_le i))
    have hb := ha.trans hs.1
    have hd := hb.trans hs.2
    have hls := (hL i hi).trans (hw hb hd hs.2)
    exact mul_le_mul hls ((hC i hi).trans (hc ha hb hs.1)) (hC₀ i hi) ((hL₀ i hi).trans hls)

theorem majorant_from_cell_data {g w conv : ℝ → ℝ} {t hi wlo clo c₀ α : ℝ}
    (hc₀ : 0 ≤ c₀) (hα : 0 ≤ α) (hg : g t ≤ hi)
    (hw : wlo ≤ w t) (hc : clo ≤ conv t) (hcheck : hi - c₀*wlo ≤ α*clo) :
    g t ≤ c₀*w t + α*conv t := by
  have h1 := mul_le_mul_of_nonneg_left hw hc₀
  have h2 := mul_le_mul_of_nonneg_left hc hα
  linarith only [h1,h2,hg,hcheck]

noncomputable def logWeight (base sigma logY t : ℝ) : ℝ :=
  1/2 + max 0 (base + Real.log (t^2+sigma) / 2) / logY

theorem logWeight_mono {base sigma logY : ℝ} (hσ : 0 < sigma) (hY : 0 ≤ logY) :
    MonotoneOn (logWeight base sigma logY) (Ici 0) := by
  intro s hs t ht hst
  change 0 ≤ s at hs
  change 0 ≤ t at ht
  have hsq := (sq_le_sq₀ hs ht).2 hst
  have ha : 0 < s^2+sigma := by linarith only [sq_nonneg s,hσ]
  have hl := Real.log_le_log ha (add_le_add_left hsq sigma)
  unfold logWeight
  exact add_le_add_right (div_le_div_of_nonneg_right
    (max_le_max le_rfl (add_le_add_right (div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 2)) base))
    hY) _

#print axioms logWeight_mono
#print axioms lower_antimono_mono_product_grid
#print axioms majorant_from_cell_data
#print axioms lower_convolution_grid
#print axioms lower_prefix
#print axioms abs_sub_le_cell
#print axioms pointwise_lower_bin
#print axioms lower_grid
#print axioms upper_grid
#print axioms upper_antimono_mono_product_grid
end GBLinnikWeilGrid
