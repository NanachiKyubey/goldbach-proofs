import Goldbach.Linnik4FacetData
import Goldbach.Linnik4MajorantCheck01
import Goldbach.Linnik4MajorantCheck02
import Goldbach.Linnik4MajorantCheck03
import Goldbach.Linnik4MajorantCheck04
import Goldbach.Linnik4MajorantCheck05
import Goldbach.Linnik4MajorantCheck06
import Goldbach.Linnik4MajorantCheck07
import Goldbach.Linnik4MajorantCheck08
import Goldbach.Linnik4MajorantCheck09
import Goldbach.Linnik4MajorantCheck10
import Goldbach.Linnik4MajorantCheck11
import Goldbach.Linnik4MajorantCheck12
import Goldbach.Linnik4MajorantCheck13
import Goldbach.Linnik4MajorantCheck14
import Goldbach.Linnik4MajorantCheck15
import Goldbach.Linnik4MajorantCheck16
import Goldbach.Linnik4MajorantCheck17
import Goldbach.Linnik4MajorantCheck18

/-!
# 4M · the majorant certificate: `lk4_majorant facets`

`|symbol designK4 p| ≤ (1 - 10⁻⁵) · majorant p` on `region2 facets (1 + dil)` (plan §3.1).

* The chart: `w = u + v`, `d = u - v`, `x' = (Re w, Im w, Re d, Im d) = s · y` with `s = |x'|_∞`; by conjugation
  (`facets_conj`, `symbol_conj`, `majorant_conj`) we may assume `Im w ≥ 0`.  The point `y` lies on one of the
  seven cube faces `y₀ = ±1, y₁ = 1, y₂ = ±1, y₃ = ±1`, whose root boxes the checker covers
  (`Linnik4MajorantCore.check_sound`): `FacesGood`.
* `s < 1` comes from the certificate itself: every accepted leaf has `s_hi < 1`, and if `s ≥ 1` the point
  `(y, 1)` would satisfy the facets (the region contains `0` and the offsets are positive).
* `qval_id`, `pval_id`: the checker's integer polynomials are `SC · U⁶ · s⁻² ·` the symbol and the scaled
  majorant (`SC = 1.6 · 10¹²`, `U = 2²⁵`).
* The generated part (below the marker) assembles the 351 chunk facts of the shards (each with `fac ⊆ chkLit`), the seven skeleton
  trees and `faces_good : FacesGood`; the chunk checks are in `Linnik4MajorantCheck01…18`.
-/

set_option Elab.async false
set_option maxRecDepth 100000

namespace Goldbach.Linnik4

open MCore Complex
open scoped ComplexConjugate

/-- Root boxes of the faces `y_k = ±1` (offset coordinates; `y₁ ∈ [0, 1]`, `s ∈ [0, 1]`). -/
def rootBox : Nat → MCore.Box
  | 0 => ⟨16777216, 33554432, 0, 33554432, 0, 33554432, 0, 16777216⟩
  | 1 => ⟨0, 33554432, 0, 33554432, 0, 33554432, 0, 16777216⟩
  | _ => ⟨0, 33554432, 16777216, 33554432, 0, 33554432, 0, 16777216⟩

def FacesGood : Prop :=
  Good desK4 chkLit 0 true (rootBox 0) ∧ Good desK4 chkLit 0 false (rootBox 0) ∧
  Good desK4 chkLit 1 true (rootBox 1) ∧ Good desK4 chkLit 2 true (rootBox 2) ∧
  Good desK4 chkLit 2 false (rootBox 2) ∧ Good desK4 chkLit 3 true (rootBox 3) ∧
  Good desK4 chkLit 3 false (rootBox 3)

def refsOf (L : List (List (MCore.Tree × MCore.Box))) : List MCore.Box := L.flatMap (fun l => l.map Prod.snd)

lemma refs_good {P : MCore.Box → Prop} {L : List (List (MCore.Tree × MCore.Box))} (h : ∀ l ∈ L, ∀ it ∈ l, P it.2) :
    ∀ b ∈ refsOf L, P b := by
  intro b hb
  simp only [refsOf, List.mem_flatMap, List.mem_map] at hb
  obtain ⟨l, hl, it, hit, rfl⟩ := hb
  exact h l hl it hit

lemma fm_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (h1 : P a) (h2 : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := List.forall_mem_cons.2 ⟨h1, h2⟩

lemma fm_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by simp

noncomputable section

/-! ### Conjugation -/

lemma Mono.eval_conj (m : Mono) (p : ℂ × ℂ) : m.eval (conj p.1, conj p.2) = conj (m.eval p) := by
  simp [Mono.eval, map_mul, map_pow]

lemma symbol_conj (D : Design) (p : ℂ × ℂ) : symbol D (conj p.1, conj p.2) = conj (symbol D p) := by
  induction D with
  | nil => simp [symbol]
  | cons mc D ih =>
    simp only [symbol, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Mono.eval_conj, map_add, map_mul, Complex.conj_ofReal]

lemma majorant_conj (p : ℂ × ℂ) : majorant (conj p.1, conj p.2) = majorant p := by
  unfold majorant
  have : (conj p.1 * conj (conj p.2)).re = (p.1 * conj p.2).re := by
    simp only [Complex.conj_conj, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  simp only [Complex.norm_conj] at *
  rw [this]

lemma region_conj {p : ℂ × ℂ} {c : ℝ} (hp : p ∈ region2 facets c) : (conj p.1, conj p.2) ∈ region2 facets c := by
  intro h hh
  have := hp (hconj h) (facets_conj h hh)
  have e : h.eval (conj p.1, conj p.2) = (hconj h).eval p := by
    simp [HalfSpace.eval, hconj]
  rw [e]; simpa [hconj] using this

/-! ### The chart identities -/

lemma symbol_zero : symbol designK4 (0, 0) = 0 := by
  simp [symbol, designK4, Mono.eval]

lemma qval_id (W D : ℂ) (s : ℝ) :
    ((s ^ 2 : ℝ) : ℂ) * qval desK4 ((Uc : ℂ) * W) ((Uc : ℂ) * D) (Uc * s) =
      ((1600000000000 * Uc ^ 6 : ℝ) : ℂ) * symbol designK4 (((s : ℂ) * W + s * D) / 2, ((s : ℂ) * W - s * D) / 2) := by
  simp only [qval, symbol, designK4, Mono.eval, desK4, Z2.val, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, map_mul, map_div₀, map_add, map_sub, Complex.conj_ofReal, map_ofNat, U4, U2, Uc]
  push_cast
  ring

lemma norm_sq_mul_ofReal (a : ℝ) (W : ℂ) : ‖(a : ℂ) * W‖ ^ 2 = a ^ 2 * (W.re ^ 2 + W.im ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

lemma pval_id (W D : ℂ) (s : ℝ) :
    s ^ 2 * pval desK4 ((Uc : ℂ) * W) ((Uc : ℂ) * D) =
      1600000000000 * Uc ^ 6 * ((1 - slack4) * majorant (((s : ℂ) * W + s * D) / 2, ((s : ℂ) * W - s * D) / 2)) := by
  simp only [pval, majorant, norm_sq_mul_ofReal]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, desK4, majA, majB, slack4, U4, Uc]
  push_cast
  ring

/-! ### From the faces to the region -/

lemma inI_of_abs {y : ℝ} (h : |y| ≤ 1) : inI 0 33554432 y := by
  rw [abs_le] at h
  constructor <;> push_cast <;> linarith [h.1, h.2]

lemma cube_good (hF : FacesGood) (z : Pt) (h0 : |z.y0| ≤ 1) (h1 : 0 ≤ z.y1) (h1' : z.y1 ≤ 1) (h2 : |z.y2| ≤ 1)
    (h3 : |z.y3| ≤ 1) (hface : |z.y0| = 1 ∨ z.y1 = 1 ∨ |z.y2| = 1 ∨ |z.y3| = 1) (hs0 : 0 ≤ z.s) (hs1 : z.s ≤ 1)
    (hsat : ∀ f ∈ chkLit, sat f z) :
    z.s < 1 ∧ ‖qval desK4 (vW z) (vD z) (vS z)‖ ≤ pval desK4 (vW z) (vD z) := by
  obtain ⟨g00, g01, g1, g20, g21, g30, g31⟩ := hF
  have i0 := inI_of_abs h0
  have i1 : inI 16777216 33554432 z.y1 := by constructor <;> push_cast <;> linarith
  have i2 := inI_of_abs h2
  have i3 := inI_of_abs h3
  have is : inS 0 16777216 z.s := by constructor <;> push_cast <;> linarith
  rcases hface with h | h | h | h
  · rcases (abs_eq (zero_le_one)).1 h with h | h
    · exact g00 z ⟨i1, i2, i3, by simp [fixc, sgv, h], is⟩ hsat
    · exact g01 z ⟨i1, i2, i3, by simp [fixc, sgv, h], is⟩ hsat
  · exact g1 z ⟨i0, i2, i3, by simp [fixc, sgv, h], is⟩ hsat
  · rcases (abs_eq (zero_le_one)).1 h with h | h
    · exact g20 z ⟨i0, i1, i3, by simp [fixc, sgv, h], is⟩ hsat
    · exact g21 z ⟨i0, i1, i3, by simp [fixc, sgv, h], is⟩ hsat
  · rcases (abs_eq (zero_le_one)).1 h with h | h
    · exact g30 z ⟨i0, i1, i2, by simp [fixc, sgv, h], is⟩ hsat
    · exact g31 z ⟨i0, i1, i2, by simp [fixc, sgv, h], is⟩ hsat

/-- The facets in chart coordinates. -/
lemma chart_facets {p : ℂ × ℂ} (hp : p ∈ region2 facets (1 + dil)) :
    ∀ f ∈ chkLit, f.t0.val * (p.1 + p.2).re + f.t1.val * (p.1 + p.2).im + f.t2.val * (p.1 - p.2).re +
      f.t3.val * (p.1 - p.2).im ≤ (f.b : ℝ) / 536870912 := by
  intro f hf
  rw [← chkFacets_eq] at hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  rw [chk_eval]
  have := hp g.toHS (List.mem_map.2 ⟨g, hg, rfl⟩)
  linarith [chk_b g]

lemma chart_bound (hF : FacesGood) (p : ℂ × ℂ) (hp : p ∈ region2 facets (1 + dil))
    (him : 0 ≤ (p.1 + p.2).im) : ‖symbol designK4 p‖ ≤ (1 - slack4) * majorant p := by
  have hT := chart_facets hp
  generalize hX0 : (p.1 + p.2).re = X0 at hT
  generalize hX1 : (p.1 + p.2).im = X1 at hT him
  generalize hX2 : (p.1 - p.2).re = X2 at hT
  generalize hX3 : (p.1 - p.2).im = X3 at hT
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = max (max |X0| |X1|) (max |X2| |X3|) := ⟨_, rfl⟩
  have a0 : |X0| ≤ s := by rw [hs]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have a1 : |X1| ≤ s := by rw [hs]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have a2 : |X2| ≤ s := by rw [hs]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have a3 : |X3| ≤ s := by rw [hs]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hs0 : 0 ≤ s := (abs_nonneg _).trans a0
  by_cases hz : s = 0
  · -- the origin
    rw [hz] at a0 a1 a2 a3
    have z0 : X0 = 0 := abs_eq_zero.1 (le_antisymm a0 (abs_nonneg _))
    have z1 : X1 = 0 := abs_eq_zero.1 (le_antisymm a1 (abs_nonneg _))
    have z2 : X2 = 0 := abs_eq_zero.1 (le_antisymm a2 (abs_nonneg _))
    have z3 : X3 = 0 := abs_eq_zero.1 (le_antisymm a3 (abs_nonneg _))
    have w0 : p.1 + p.2 = 0 := Complex.ext (by rw [hX0, z0]; simp) (by rw [hX1, z1]; simp)
    have d0 : p.1 - p.2 = 0 := Complex.ext (by rw [hX2, z2]; simp) (by rw [hX3, z3]; simp)
    have hp0 : p = (0, 0) := by
      have e1 : p.1 = 0 := by linear_combination (w0 + d0) / 2
      have e2 : p.2 = 0 := by linear_combination (w0 - d0) / 2
      exact Prod.ext e1 e2
    rw [hp0, symbol_zero]
    simp [majorant]
  have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hz)
  have e1 : (s : ℂ) * ⟨X0 / s, X1 / s⟩ = p.1 + p.2 := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [mul_div_cancel₀ _ hz, ← hX0]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [mul_div_cancel₀ _ hz, ← hX1]
  have e2 : (s : ℂ) * ⟨X2 / s, X3 / s⟩ = p.1 - p.2 := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [mul_div_cancel₀ _ hz, ← hX2]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [mul_div_cancel₀ _ hz, ← hX3]
  have hpq : p = (((s : ℂ) * ⟨X0 / s, X1 / s⟩ + (s : ℂ) * ⟨X2 / s, X3 / s⟩) / 2,
      ((s : ℂ) * ⟨X0 / s, X1 / s⟩ - (s : ℂ) * ⟨X2 / s, X3 / s⟩) / 2) := by
    rw [e1, e2]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  have bnd : ∀ X : ℝ, |X| ≤ s → |X / s| ≤ 1 := fun X hX => by
    rw [abs_div, abs_of_pos hspos, div_le_one hspos]; exact hX
  have b1 : 0 ≤ X1 / s := div_nonneg him hspos.le
  have b1' : X1 / s ≤ 1 := (le_abs_self _).trans (bnd X1 a1)
  have hface : |X0 / s| = 1 ∨ X1 / s = 1 ∨ |X2 / s| = 1 ∨ |X3 / s| = 1 := by
    have one : ∀ X : ℝ, |X| = s → |X / s| = 1 := fun X hX => by
      rw [abs_div, abs_of_pos hspos, hX, div_self hz]
    rcases max_choice (max |X0| |X1|) (max |X2| |X3|) with h | h <;> rw [← hs] at h
    · rcases max_choice |X0| |X1| with h' | h' <;> rw [h'] at h
      · exact Or.inl (one X0 h.symm)
      · right; left
        rw [abs_of_nonneg him] at h
        rw [← h, div_self hz]
    · rcases max_choice |X2| |X3| with h' | h' <;> rw [h'] at h
      · exact Or.inr (Or.inr (Or.inl (one X2 h.symm)))
      · exact Or.inr (Or.inr (Or.inr (one X3 h.symm)))
  -- the facets hold at the heights `σ ≤ s`
  have hsat : ∀ σ : ℝ, 0 ≤ σ → σ ≤ s → ∀ f ∈ chkLit, sat f ⟨X0 / s, X1 / s, X2 / s, X3 / s, σ⟩ := by
    intro σ hσ0 hσs f hf
    have h := hT f hf
    unfold sat vS
    dsimp only
    have e : Uc * σ * (f.t0.val * (Uc * (X0 / s)) + f.t1.val * (Uc * (X1 / s)) + f.t2.val * (Uc * (X2 / s)) +
        f.t3.val * (Uc * (X3 / s))) =
        Uc ^ 2 * (σ / s * (f.t0.val * X0 + f.t1.val * X1 + f.t2.val * X2 + f.t3.val * X3)) := by
      field_simp
    rw [e]
    have hr0 : 0 ≤ σ / s := div_nonneg hσ0 hspos.le
    have hr1 : σ / s ≤ 1 := (div_le_one hspos).2 hσs
    have hB : (0 : ℝ) ≤ f.b := Nat.cast_nonneg _
    have hm : σ / s * (f.t0.val * X0 + f.t1.val * X1 + f.t2.val * X2 + f.t3.val * X3) ≤
        (f.b : ℝ) / 536870912 := by
      rcases le_total 0 (f.t0.val * X0 + f.t1.val * X1 + f.t2.val * X2 + f.t3.val * X3) with hT0 | hT0
      · nlinarith [mul_le_mul_of_nonneg_right hr1 hT0]
      · nlinarith [mul_nonneg hr0 (neg_nonneg.2 hT0)]
    simp only [Uc]
    nlinarith
  have hs1 : s < 1 := by
    by_contra hge
    have hge := not_lt.1 hge
    have := cube_good hF ⟨X0 / s, X1 / s, X2 / s, X3 / s, 1⟩ (bnd X0 a0) b1 b1' (bnd X2 a2) (bnd X3 a3) hface
      zero_le_one le_rfl (hsat 1 zero_le_one hge)
    exact absurd this.1 (lt_irrefl _)
  have hmain := (cube_good hF ⟨X0 / s, X1 / s, X2 / s, X3 / s, s⟩ (bnd X0 a0) b1 b1' (bnd X2 a2) (bnd X3 a3) hface
      hs0 hs1.le (hsat s hs0 le_rfl)).2
  have eW : vW ⟨X0 / s, X1 / s, X2 / s, X3 / s, s⟩ = (Uc : ℂ) * ⟨X0 / s, X1 / s⟩ := by
    apply Complex.ext <;> simp [vW]
  have eD : vD ⟨X0 / s, X1 / s, X2 / s, X3 / s, s⟩ = (Uc : ℂ) * ⟨X2 / s, X3 / s⟩ := by
    apply Complex.ext <;> simp [vD]
  have eS : vS ⟨X0 / s, X1 / s, X2 / s, X3 / s, s⟩ = Uc * s := rfl
  rw [eW, eD, eS] at hmain
  have hq := qval_id ⟨X0 / s, X1 / s⟩ ⟨X2 / s, X3 / s⟩ s
  have hpv := pval_id ⟨X0 / s, X1 / s⟩ ⟨X2 / s, X3 / s⟩ s
  rw [← hpq] at hq hpv
  have hc : (0 : ℝ) < 1600000000000 * Uc ^ 6 := by norm_num [Uc]
  have hn : (1600000000000 * Uc ^ 6) * ‖symbol designK4 p‖ =
      s ^ 2 * ‖qval desK4 ((Uc : ℂ) * ⟨X0 / s, X1 / s⟩) ((Uc : ℂ) * ⟨X2 / s, X3 / s⟩) (Uc * s)‖ := by
    have := congrArg (‖·‖) hq
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg s), abs_of_nonneg hc.le] at this
    linarith
  have : (1600000000000 * Uc ^ 6) * ‖symbol designK4 p‖ ≤
      (1600000000000 * Uc ^ 6) * ((1 - slack4) * majorant p) := by
    rw [hn, ← hpv]
    exact mul_le_mul_of_nonneg_left hmain (sq_nonneg s)
  exact le_of_mul_le_mul_left this hc

/-- `lk4_majorant facets`, given the seven checked faces. -/
theorem lk4_majorant_of_faces (hF : FacesGood) : lk4_majorant facets := by
  intro p hp
  by_cases him : 0 ≤ (p.1 + p.2).im
  · exact chart_bound hF p hp him
  · have hc := region_conj hp
    have him' : 0 ≤ (conj p.1 + conj p.2).im := by
      simp only [Complex.add_im, Complex.conj_im]; simp only [Complex.add_im] at him; linarith
    have := chart_bound hF _ hc him'
    rwa [symbol_conj, Complex.norm_conj, majorant_conj] at this

end

end Goldbach.Linnik4

/-! ## Generated certificate join -/

namespace Goldbach.Linnik4

open MCore

set_option maxHeartbeats 0

def itemsF0 : List (List (MCore.Tree × MCore.Box)) :=
  [items_c000, items_c001, items_c002, items_c003, items_c004, items_c005, items_c006, items_c007, items_c008, items_c009, items_c010, items_c011, items_c012, items_c013]

theorem itemsF0_good : ∀ l ∈ itemsF0, ∀ it ∈ l, Good desK4 chkLit 0 true it.2 := by
  unfold itemsF0
  exact fm_cons good_c000 (fm_cons good_c001 (fm_cons good_c002 (fm_cons good_c003 (fm_cons good_c004 (fm_cons good_c005 (fm_cons good_c006 (fm_cons good_c007 (fm_cons good_c008 (fm_cons good_c009 (fm_cons good_c010 (fm_cons good_c011 (fm_cons good_c012 (fm_cons good_c013 fm_nil)))))))))))))

def facSk0 : List Facet :=
  [⟨⟨1495, 0⟩, ⟨7, 0⟩, ⟨51, 0⟩, ⟨111, 0⟩, 461993836173⟩,
   ⟨⟨1486, 0⟩, ⟨657, 0⟩, ⟨60, 0⟩, ⟨67, 0⟩, 484763318692⟩,
   ⟨⟨1449, 0⟩, ⟨1404, 0⟩, ⟨31, 0⟩, ⟨74, 0⟩, 555101769808⟩,
   ⟨⟨1497, 0⟩, ⟨6, 0⟩, ⟨207, 0⟩, ⟨0, 40⟩, 463590313966⟩,
   ⟨⟨1371, 0⟩, ⟨1991, 0⟩, ⟨167, 0⟩, ⟨63, 0⟩, 627378713084⟩]

def skel0 : Tree :=
  (.split 0 (.split 1 (.split 1 (.split 2 (.split 2 (.ref 3) (.ref 5)) (.split 2 (.ref 2) (.ref 0))) (.split 2 (.split 2 (.ref 1) (.ref 17)) (.split 2 (.ref 20) (.ref 4)))) (.split 1 (.split 2 (.split 2 (.ref 6) (.clip 3 (.split 3 (.ref 29) (.split 0 (.ref 30) (.ref 31))))) (.split 2 (.clip 0 (.split 3 (.ref 32) (.split 0 (.ref 33) (.clip 1 (.split 3 (.ref 34) (.ref 35)))))) (.ref 8))) (.split 2 (.split 2 (.ref 7) (.ref 11)) (.split 2 (.ref 10) (.ref 9))))) (.split 1 (.split 1 (.split 2 (.split 2 (.ref 12) (.ref 15)) (.split 2 (.ref 14) (.ref 13))) (.split 2 (.split 2 (.ref 16) (.ref 26)) (.split 2 (.ref 28) (.ref 19)))) (.split 1 (.split 2 (.split 2 (.ref 18) (.ref 27)) (.split 2 (.clip 2 (.split 3 (.ref 36) (.split 0 (.split 3 (.ref 37) (.split 0 (.ref 38) (.ref 39))) (.clip 4 (.split 3 (.ref 40) (.split 0 (.ref 41) (.ref 42))))))) (.ref 21))) (.split 2 (.split 2 (.ref 22) (.ref 24)) (.split 2 (.ref 23) (.ref 25))))))

theorem skel0_ok : check desK4 facSk0 0 true (refsOf itemsF0) skel0 (rootBox 0) = true := by
  decide +kernel

theorem subSk0 : ∀ f ∈ facSk0, f ∈ chkLit := by
  have h : facSk0 = pickL chkLit 0 [1844, 5180, 5232, 5517, 5740] := by decide +kernel
  rw [h]; exact pickL_sub _ _ _

theorem good_root0 : Good desK4 chkLit 0 true (rootBox 0) :=
  check_sound desK4 facSk0 chkLit 0 true (refsOf itemsF0) subSk0 (refs_good itemsF0_good)
    skel0 (rootBox 0) skel0_ok

def itemsF1 : List (List (MCore.Tree × MCore.Box)) :=
  [items_c014, items_c015, items_c016, items_c017, items_c018, items_c019, items_c020, items_c021]

theorem itemsF1_good : ∀ l ∈ itemsF1, ∀ it ∈ l, Good desK4 chkLit 0 false it.2 := by
  unfold itemsF1
  exact fm_cons good_c014 (fm_cons good_c015 (fm_cons good_c016 (fm_cons good_c017 (fm_cons good_c018 (fm_cons good_c019 (fm_cons good_c020 (fm_cons good_c021 fm_nil)))))))

def facSk1 : List Facet :=
  []

def skel1 : Tree :=
  (.split 0 (.split 1 (.split 1 (.split 2 (.split 2 (.ref 6) (.ref 0)) (.split 2 (.ref 1) (.ref 4))) (.split 2 (.split 2 (.ref 2) (.ref 5)) (.split 2 (.ref 3) (.ref 10)))) (.split 1 (.split 2 (.split 2 (.ref 8) (.ref 7)) (.split 2 (.ref 9) (.ref 11))) (.split 2 (.split 2 (.ref 13) (.ref 14)) (.split 2 (.ref 15) (.ref 12))))) (.split 1 (.split 1 (.split 2 (.split 2 (.ref 18) (.ref 19)) (.split 2 (.ref 17) (.ref 16))) (.split 2 (.split 2 (.ref 21) (.ref 29)) (.split 2 (.ref 23) (.ref 26)))) (.split 1 (.split 2 (.split 2 (.ref 22) (.ref 20)) (.split 2 (.ref 24) (.ref 28))) (.split 2 (.split 2 (.ref 30) (.ref 27)) (.split 2 (.ref 25) (.ref 31))))))

theorem skel1_ok : check desK4 facSk1 0 false (refsOf itemsF1) skel1 (rootBox 0) = true := by
  decide +kernel

theorem subSk1 : ∀ f ∈ facSk1, f ∈ chkLit := by
  have h : facSk1 = pickL chkLit 0 [] := by decide +kernel
  rw [h]; exact pickL_sub _ _ _

theorem good_root1 : Good desK4 chkLit 0 false (rootBox 0) :=
  check_sound desK4 facSk1 chkLit 0 false (refsOf itemsF1) subSk1 (refs_good itemsF1_good)
    skel1 (rootBox 0) skel1_ok

def itemsF2 : List (List (MCore.Tree × MCore.Box)) :=
  [items_c022, items_c023, items_c024, items_c025, items_c026, items_c027, items_c028, items_c029, items_c030, items_c031, items_c032, items_c033, items_c034, items_c035, items_c036, items_c037, items_c038, items_c039, items_c040, items_c041, items_c042, items_c043, items_c044, items_c045, items_c046, items_c047, items_c048, items_c049, items_c050, items_c051, items_c052, items_c053, items_c054, items_c055, items_c056, items_c057, items_c058]

theorem itemsF2_good : ∀ l ∈ itemsF2, ∀ it ∈ l, Good desK4 chkLit 1 true it.2 := by
  unfold itemsF2
  exact fm_cons good_c022 (fm_cons good_c023 (fm_cons good_c024 (fm_cons good_c025 (fm_cons good_c026 (fm_cons good_c027 (fm_cons good_c028 (fm_cons good_c029 (fm_cons good_c030 (fm_cons good_c031 (fm_cons good_c032 (fm_cons good_c033 (fm_cons good_c034 (fm_cons good_c035 (fm_cons good_c036 (fm_cons good_c037 (fm_cons good_c038 (fm_cons good_c039 (fm_cons good_c040 (fm_cons good_c041 (fm_cons good_c042 (fm_cons good_c043 (fm_cons good_c044 (fm_cons good_c045 (fm_cons good_c046 (fm_cons good_c047 (fm_cons good_c048 (fm_cons good_c049 (fm_cons good_c050 (fm_cons good_c051 (fm_cons good_c052 (fm_cons good_c053 (fm_cons good_c054 (fm_cons good_c055 (fm_cons good_c056 (fm_cons good_c057 (fm_cons good_c058 fm_nil))))))))))))))))))))))))))))))))))))

def facSk2 : List Facet :=
  [⟨⟨0, 380⟩, ⟨3269, 0⟩, ⟨204, 0⟩, ⟨829, 0⟩, 751369943887⟩,
   ⟨⟨697, 0⟩, ⟨3272, 0⟩, ⟨219, 0⟩, ⟨120, 0⟩, 773270868066⟩,
   ⟨⟨0, 1548⟩, ⟨3741, 0⟩, ⟨16, 0⟩, ⟨13, 0⟩, 830266800149⟩,
   ⟨⟨1082, 0⟩, ⟨2818, 0⟩, ⟨148, 0⟩, ⟨114, 0⟩, 727778753046⟩,
   ⟨⟨312, 0⟩, ⟨3608, 0⟩, ⟨28, 0⟩, ⟨0, 24⟩, 808238492389⟩,
   ⟨⟨0, 166⟩, ⟨3678, 0⟩, ⟨172, 0⟩, ⟨280, 0⟩, 805866566952⟩,
   ⟨⟨152, 0⟩, ⟨3618, 0⟩, ⟨0, 20⟩, ⟨436, 0⟩, 806915582463⟩,
   ⟨⟨0, 523⟩, ⟨3850, 0⟩, ⟨45, 0⟩, ⟨0, 24⟩, 828688825075⟩,
   ⟨⟨0, 542⟩, ⟨3853, 0⟩, ⟨0, 104⟩, ⟨59, 0⟩, 829329355398⟩,
   ⟨⟨0, 1119⟩, ⟨3834, 0⟩, ⟨99, 0⟩, ⟨0, 24⟩, 831538163477⟩]

def skel2 : Tree :=
  (.split 0 (.split 0 (.split 1 (.split 1 (.split 2 (.split 2 (.ref 1) (.ref 5)) (.split 2 (.ref 2) (.ref 0))) (.split 2 (.split 2 (.ref 4) (.ref 10)) (.split 2 (.ref 14) (.ref 6)))) (.split 1 (.split 2 (.split 2 (.ref 3) (.ref 8)) (.split 2 (.ref 16) (.ref 25))) (.split 2 (.split 2 (.ref 7) (.ref 9)) (.split 2 (.ref 11) (.ref 12))))) (.split 1 (.split 1 (.split 2 (.split 2 (.ref 13) (.ref 20)) (.split 2 (.ref 18) (.ref 15))) (.split 2 (.split 2 (.ref 17) (.ref 23)) (.split 2 (.clip 8 (.split 3 (.ref 36) (.split 0 (.ref 37) (.ref 38)))) (.ref 21)))) (.split 1 (.split 2 (.split 2 (.ref 19) (.ref 27)) (.split 2 (.clip 7 (.split 3 (.ref 65) (.split 0 (.clip 2 (.split 0 (.ref 66) (.ref 67))) (.split 3 (.ref 68) (.split 0 (.clip 9 (.split 3 (.ref 69) (.split 0 (.ref 70) (.ref 71)))) (.split 3 (.ref 72) (.split 0 (.ref 73) (.ref 74)))))))) (.clip 0 (.split 3 (.ref 50) (.split 0 (.ref 51) (.ref 52)))))) (.split 2 (.split 2 (.ref 22) (.ref 24)) (.split 2 (.ref 26) (.ref 33)))))) (.split 0 (.split 1 (.split 1 (.split 2 (.split 2 (.ref 28) (.ref 29)) (.split 2 (.ref 31) (.ref 30))) (.split 2 (.split 2 (.ref 32) (.ref 39)) (.split 2 (.ref 54) (.ref 34)))) (.split 1 (.split 2 (.split 2 (.ref 35) (.ref 41)) (.split 2 (.clip 6 (.split 3 (.ref 75) (.split 0 (.clip 5 (.split 3 (.ref 76) (.split 0 (.ref 77) (.split 3 (.ref 78) (.split 0 (.ref 79) (.ref 80)))))) (.clip 4 (.split 3 (.ref 81) (.split 0 (.split 3 (.ref 82) (.split 0 (.ref 83) (.ref 84))) (.ref 85))))))) (.ref 44))) (.split 2 (.split 2 (.ref 40) (.ref 42)) (.split 2 (.ref 43) (.ref 47))))) (.split 1 (.split 1 (.split 2 (.split 2 (.ref 46) (.ref 45)) (.split 2 (.ref 48) (.ref 49))) (.split 2 (.split 2 (.ref 53) (.ref 59)) (.split 2 (.ref 64) (.ref 55)))) (.split 1 (.split 2 (.split 2 (.ref 56) (.ref 63)) (.split 2 (.clip 1 (.split 3 (.ref 86) (.split 0 (.split 3 (.ref 87) (.split 0 (.ref 88) (.ref 89))) (.clip 3 (.split 3 (.ref 90) (.split 0 (.split 3 (.ref 91) (.split 0 (.ref 92) (.ref 93))) (.ref 94))))))) (.ref 58))) (.split 2 (.split 2 (.ref 57) (.ref 60)) (.split 2 (.ref 61) (.ref 62)))))))

theorem skel2_ok : check desK4 facSk2 1 true (refsOf itemsF2) skel2 (rootBox 1) = true := by
  decide +kernel

theorem subSk2 : ∀ f ∈ facSk2, f ∈ chkLit := by
  have h : facSk2 = pickL chkLit 0 [510, 587, 1320, 1539, 1956, 4480, 4896, 5522, 5588, 5710] := by decide +kernel
  rw [h]; exact pickL_sub _ _ _

theorem good_root2 : Good desK4 chkLit 1 true (rootBox 1) :=
  check_sound desK4 facSk2 chkLit 1 true (refsOf itemsF2) subSk2 (refs_good itemsF2_good)
    skel2 (rootBox 1) skel2_ok

def itemsF3 : List (List (MCore.Tree × MCore.Box)) :=
  [items_c059, items_c060, items_c061, items_c062, items_c063, items_c064, items_c065, items_c066, items_c067, items_c068, items_c069, items_c070, items_c071, items_c072, items_c073, items_c074, items_c075, items_c076, items_c077, items_c078, items_c079, items_c080, items_c081, items_c082, items_c083, items_c084, items_c085, items_c086, items_c087, items_c088, items_c089, items_c090, items_c091, items_c092, items_c093, items_c094, items_c095, items_c096, items_c097, items_c098, items_c099, items_c100, items_c101, items_c102, items_c103, items_c104, items_c105, items_c106, items_c107, items_c108, items_c109, items_c110, items_c111, items_c112, items_c113, items_c114, items_c115, items_c116, items_c117, items_c118, items_c119, items_c120, items_c121, items_c122, items_c123, items_c124]

theorem itemsF3_good : ∀ l ∈ itemsF3, ∀ it ∈ l, Good desK4 chkLit 2 true it.2 := by
  unfold itemsF3
  exact fm_cons good_c059 (fm_cons good_c060 (fm_cons good_c061 (fm_cons good_c062 (fm_cons good_c063 (fm_cons good_c064 (fm_cons good_c065 (fm_cons good_c066 (fm_cons good_c067 (fm_cons good_c068 (fm_cons good_c069 (fm_cons good_c070 (fm_cons good_c071 (fm_cons good_c072 (fm_cons good_c073 (fm_cons good_c074 (fm_cons good_c075 (fm_cons good_c076 (fm_cons good_c077 (fm_cons good_c078 (fm_cons good_c079 (fm_cons good_c080 (fm_cons good_c081 (fm_cons good_c082 (fm_cons good_c083 (fm_cons good_c084 (fm_cons good_c085 (fm_cons good_c086 (fm_cons good_c087 (fm_cons good_c088 (fm_cons good_c089 (fm_cons good_c090 (fm_cons good_c091 (fm_cons good_c092 (fm_cons good_c093 (fm_cons good_c094 (fm_cons good_c095 (fm_cons good_c096 (fm_cons good_c097 (fm_cons good_c098 (fm_cons good_c099 (fm_cons good_c100 (fm_cons good_c101 (fm_cons good_c102 (fm_cons good_c103 (fm_cons good_c104 (fm_cons good_c105 (fm_cons good_c106 (fm_cons good_c107 (fm_cons good_c108 (fm_cons good_c109 (fm_cons good_c110 (fm_cons good_c111 (fm_cons good_c112 (fm_cons good_c113 (fm_cons good_c114 (fm_cons good_c115 (fm_cons good_c116 (fm_cons good_c117 (fm_cons good_c118 (fm_cons good_c119 (fm_cons good_c120 (fm_cons good_c121 (fm_cons good_c122 (fm_cons good_c123 (fm_cons good_c124 fm_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def facSk3 : List Facet :=
  [⟨⟨0, 51⟩, ⟨164, 0⟩, ⟨2817, 0⟩, ⟨0, 1322⟩, 711699120147⟩,
   ⟨⟨0, 51⟩, ⟨0, 164⟩, ⟨2817, 0⟩, ⟨1322, 0⟩, 711699120147⟩,
   ⟨⟨206, 0⟩, ⟨75, 0⟩, ⟨3532, 0⟩, ⟨51, 0⟩, 767941772962⟩,
   ⟨⟨657, 0⟩, ⟨522, 0⟩, ⟨3605, 0⟩, ⟨0, 1456⟩, 832479587272⟩,
   ⟨⟨46, 0⟩, ⟨726, 0⟩, ⟨2818, 0⟩, ⟨0, 1456⟩, 720082688600⟩,
   ⟨⟨0, 162⟩, ⟨259, 0⟩, ⟨3014, 0⟩, ⟨891, 0⟩, 724042193268⟩,
   ⟨⟨129, 0⟩, ⟨1254, 0⟩, ⟨3363, 0⟩, ⟨644, 0⟩, 813876595625⟩,
   ⟨⟨0, 7⟩, ⟨0, 59⟩, ⟨2629, 0⟩, ⟨1515, 0⟩, 701672154547⟩,
   ⟨⟨0, 320⟩, ⟨343, 0⟩, ⟨2804, 0⟩, ⟨0, 935⟩, 690058323813⟩,
   ⟨⟨681, 0⟩, ⟨0, 106⟩, ⟨3539, 0⟩, ⟨1746, 0⟩, 850402883034⟩,
   ⟨⟨0, 1099⟩, ⟨238, 0⟩, ⟨2435, 0⟩, ⟨0, 40⟩, 648047605423⟩,
   ⟨⟨1099, 0⟩, ⟨165, 0⟩, ⟨4121, 0⟩, ⟨1917, 0⟩, 971129692121⟩,
   ⟨⟨1571, 0⟩, ⟨98, 0⟩, ⟨4587, 0⟩, ⟨2286, 0⟩, 1087985519902⟩,
   ⟨⟨1762, 0⟩, ⟨57, 0⟩, ⟨5244, 0⟩, ⟨77, 0⟩, 1102600722139⟩,
   ⟨⟨1818, 0⟩, ⟨22, 0⟩, ⟨5310, 0⟩, ⟨0, 4⟩, 1117267959260⟩,
   ⟨⟨1755, 0⟩, ⟨111, 0⟩, ⟨5231, 0⟩, ⟨0, 23⟩, 1099998233066⟩,
   ⟨⟨1790, 0⟩, ⟨0, 2⟩, ⟨5198, 0⟩, ⟨1052, 0⟩, 1116264256161⟩,
   ⟨⟨0, 35⟩, ⟨11, 0⟩, ⟨3303, 0⟩, ⟨0, 3⟩, 733475812806⟩,
   ⟨⟨8, 0⟩, ⟨132, 0⟩, ⟨3338, 0⟩, ⟨0, 160⟩, 739280675889⟩,
   ⟨⟨0, 35⟩, ⟨38, 0⟩, ⟨3303, 0⟩, ⟨12, 0⟩, 733526870188⟩,
   ⟨⟨203, 0⟩, ⟨297, 0⟩, ⟨3451, 0⟩, ⟨0, 655⟩, 766347334786⟩,
   ⟨⟨360, 0⟩, ⟨175, 0⟩, ⟨3670, 0⟩, ⟨0, 273⟩, 791930559640⟩,
   ⟨⟨401, 0⟩, ⟨213, 0⟩, ⟨3661, 0⟩, ⟨0, 627⟩, 798406006181⟩,
   ⟨⟨1299, 0⟩, ⟨318, 0⟩, ⟨4505, 0⟩, ⟨0, 1162⟩, 976914911769⟩,
   ⟨⟨1340, 0⟩, ⟨375, 0⟩, ⟨4220, 0⟩, ⟨0, 1919⟩, 977180167651⟩]

def skel3 : Tree :=
  (.split 0 (.split 0 (.split 1 (.split 2 (.split 2 (.clip 8 (.split 3 (.ref 13) (.split 0 (.ref 14) (.ref 15)))) (.clip 10 (.split 3 (.ref 6) (.split 0 (.ref 7) (.split 1 (.ref 8) (.ref 9)))))) (.split 2 (.ref 5) (.ref 3))) (.split 2 (.split 2 (.ref 2) (.ref 0)) (.split 2 (.ref 1) (.ref 4)))) (.split 1 (.split 2 (.split 2 (.clip 4 (.split 3 (.ref 55) (.split 0 (.clip 0 (.split 1 (.split 3 (.ref 56) (.split 2 (.ref 57) (.split 0 (.ref 58) (.ref 59)))) (.ref 60))) (.clip 3 (.split 1 (.split 2 (.ref 61) (.split 0 (.ref 62) (.ref 63))) (.ref 64)))))) (.clip 18 (.split 3 (.ref 85) (.split 0 (.clip 17 (.split 1 (.split 0 (.clip 17 (.split 3 (.ref 86) (.split 2 (.ref 87) (.ref 88)))) (.split 2 (.clip 20 (.split 1 (.ref 89) (.ref 90))) (.split 1 (.ref 91) (.ref 92)))) (.ref 93))) (.clip 21 (.split 1 (.split 2 (.clip 22 (.split 0 (.ref 94) (.ref 95))) (.split 0 (.ref 96) (.ref 97))) (.ref 98))))))) (.split 2 (.clip 19 (.split 3 (.ref 24) (.split 0 (.clip 19 (.split 1 (.split 3 (.ref 25) (.split 0 (.ref 26) (.split 2 (.ref 27) (.ref 28)))) (.ref 29))) (.clip 2 (.split 1 (.split 2 (.split 0 (.ref 30) (.ref 31)) (.ref 32)) (.ref 33)))))) (.clip 7 (.split 3 (.ref 37) (.split 0 (.clip 5 (.split 1 (.clip 1 (.split 3 (.ref 38) (.ref 39))) (.ref 40))) (.clip 11 (.split 1 (.clip 9 (.split 2 (.ref 41) (.ref 42))) (.ref 43)))))))) (.split 2 (.split 2 (.ref 10) (.ref 11)) (.split 2 (.ref 12) (.clip 6 (.split 3 (.ref 16) (.split 1 (.ref 17) (.ref 18)))))))) (.split 0 (.split 1 (.split 2 (.split 2 (.clip 24 (.split 3 (.ref 19) (.split 0 (.split 1 (.split 2 (.ref 20) (.ref 21)) (.ref 22)) (.ref 23)))) (.clip 15 (.split 3 (.ref 46) (.split 0 (.split 1 (.split 2 (.clip 23 (.split 0 (.ref 47) (.ref 48))) (.split 0 (.ref 49) (.clip 14 (.split 1 (.ref 50) (.ref 51))))) (.ref 52)) (.ref 53))))) (.split 2 (.clip 13 (.split 3 (.ref 76) (.split 0 (.split 1 (.split 2 (.split 0 (.ref 77) (.clip 13 (.split 1 (.ref 78) (.ref 79)))) (.clip 16 (.split 0 (.ref 80) (.ref 81)))) (.ref 82)) (.clip 14 (.split 1 (.ref 83) (.ref 84)))))) (.clip 12 (.split 3 (.ref 68) (.split 0 (.split 1 (.split 2 (.ref 69) (.ref 70)) (.ref 71)) (.ref 72)))))) (.split 2 (.split 2 (.ref 34) (.ref 35)) (.split 2 (.ref 36) (.ref 66)))) (.split 1 (.split 2 (.split 2 (.ref 44) (.ref 54)) (.split 2 (.ref 45) (.ref 65))) (.split 2 (.split 2 (.ref 67) (.ref 73)) (.split 2 (.ref 75) (.ref 74))))))

theorem skel3_ok : check desK4 facSk3 2 true (refsOf itemsF3) skel3 (rootBox 2) = true := by
  decide +kernel

theorem subSk3 : ∀ f ∈ facSk3, f ∈ chkLit := by
  have h : facSk3 = pickL chkLit 0 [34, 35, 188, 283, 366, 1455, 1651, 2159, 2771, 3378, 3523, 4107, 4283, 4302, 4422, 4446, 4451, 5008, 5089, 5220, 5301, 5801, 6025, 6369, 6378] := by decide +kernel
  rw [h]; exact pickL_sub _ _ _

theorem good_root3 : Good desK4 chkLit 2 true (rootBox 2) :=
  check_sound desK4 facSk3 chkLit 2 true (refsOf itemsF3) subSk3 (refs_good itemsF3_good)
    skel3 (rootBox 2) skel3_ok

def itemsF4 : List (List (MCore.Tree × MCore.Box)) :=
  [items_c125, items_c126, items_c127, items_c128, items_c129, items_c130, items_c131, items_c132, items_c133, items_c134, items_c135, items_c136, items_c137, items_c138, items_c139, items_c140, items_c141, items_c142, items_c143, items_c144, items_c145, items_c146, items_c147, items_c148, items_c149, items_c150, items_c151, items_c152, items_c153, items_c154, items_c155, items_c156, items_c157, items_c158, items_c159, items_c160, items_c161, items_c162, items_c163, items_c164, items_c165, items_c166, items_c167, items_c168, items_c169, items_c170, items_c171, items_c172, items_c173, items_c174, items_c175, items_c176, items_c177, items_c178, items_c179, items_c180, items_c181, items_c182, items_c183]

theorem itemsF4_good : ∀ l ∈ itemsF4, ∀ it ∈ l, Good desK4 chkLit 2 false it.2 := by
  unfold itemsF4
  exact fm_cons good_c125 (fm_cons good_c126 (fm_cons good_c127 (fm_cons good_c128 (fm_cons good_c129 (fm_cons good_c130 (fm_cons good_c131 (fm_cons good_c132 (fm_cons good_c133 (fm_cons good_c134 (fm_cons good_c135 (fm_cons good_c136 (fm_cons good_c137 (fm_cons good_c138 (fm_cons good_c139 (fm_cons good_c140 (fm_cons good_c141 (fm_cons good_c142 (fm_cons good_c143 (fm_cons good_c144 (fm_cons good_c145 (fm_cons good_c146 (fm_cons good_c147 (fm_cons good_c148 (fm_cons good_c149 (fm_cons good_c150 (fm_cons good_c151 (fm_cons good_c152 (fm_cons good_c153 (fm_cons good_c154 (fm_cons good_c155 (fm_cons good_c156 (fm_cons good_c157 (fm_cons good_c158 (fm_cons good_c159 (fm_cons good_c160 (fm_cons good_c161 (fm_cons good_c162 (fm_cons good_c163 (fm_cons good_c164 (fm_cons good_c165 (fm_cons good_c166 (fm_cons good_c167 (fm_cons good_c168 (fm_cons good_c169 (fm_cons good_c170 (fm_cons good_c171 (fm_cons good_c172 (fm_cons good_c173 (fm_cons good_c174 (fm_cons good_c175 (fm_cons good_c176 (fm_cons good_c177 (fm_cons good_c178 (fm_cons good_c179 (fm_cons good_c180 (fm_cons good_c181 (fm_cons good_c182 (fm_cons good_c183 fm_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def facSk4 : List Facet :=
  [⟨⟨0, 51⟩, ⟨0, 164⟩, ⟨0, 2817⟩, ⟨0, 1322⟩, 711699120147⟩,
   ⟨⟨206, 0⟩, ⟨75, 0⟩, ⟨0, 3532⟩, ⟨0, 51⟩, 767941772962⟩,
   ⟨⟨0, 84⟩, ⟨657, 0⟩, ⟨0, 3154⟩, ⟨0, 823⟩, 757039318018⟩,
   ⟨⟨46, 0⟩, ⟨726, 0⟩, ⟨0, 2818⟩, ⟨1456, 0⟩, 720082688600⟩,
   ⟨⟨0, 162⟩, ⟨259, 0⟩, ⟨0, 3014⟩, ⟨0, 891⟩, 724042193268⟩,
   ⟨⟨19, 0⟩, ⟨2114, 0⟩, ⟨0, 3029⟩, ⟨0, 4⟩, 809503111712⟩,
   ⟨⟨0, 573⟩, ⟨377, 0⟩, ⟨0, 2561⟩, ⟨0, 891⟩, 675926770204⟩,
   ⟨⟨0, 7⟩, ⟨0, 59⟩, ⟨0, 2629⟩, ⟨0, 1515⟩, 701672154547⟩,
   ⟨⟨611, 0⟩, ⟨958, 0⟩, ⟨0, 3877⟩, ⟨60, 0⟩, 852007226342⟩,
   ⟨⟨681, 0⟩, ⟨0, 106⟩, ⟨0, 3539⟩, ⟨0, 1746⟩, 850402883034⟩,
   ⟨⟨0, 1064⟩, ⟨1935, 0⟩, ⟨0, 2788⟩, ⟨0, 177⟩, 804869145491⟩,
   ⟨⟨0, 80⟩, ⟨497, 0⟩, ⟨0, 3278⟩, ⟨0, 25⟩, 738307002881⟩,
   ⟨⟨1099, 0⟩, ⟨165, 0⟩, ⟨0, 4121⟩, ⟨0, 1917⟩, 971129692121⟩,
   ⟨⟨782, 0⟩, ⟨429, 0⟩, ⟨0, 3960⟩, ⟨0, 1361⟩, 906515085314⟩,
   ⟨⟨1668, 0⟩, ⟨49, 0⟩, ⟨0, 4420⟩, ⟨0, 2653⟩, 1098553495879⟩,
   ⟨⟨1571, 0⟩, ⟨98, 0⟩, ⟨0, 4587⟩, ⟨0, 2286⟩, 1087985519902⟩,
   ⟨⟨1762, 0⟩, ⟨57, 0⟩, ⟨0, 5244⟩, ⟨0, 77⟩, 1102600722139⟩,
   ⟨⟨1755, 0⟩, ⟨111, 0⟩, ⟨0, 5231⟩, ⟨23, 0⟩, 1099998233066⟩,
   ⟨⟨1790, 0⟩, ⟨0, 2⟩, ⟨0, 5198⟩, ⟨0, 1052⟩, 1116264256161⟩,
   ⟨⟨8, 0⟩, ⟨132, 0⟩, ⟨0, 3338⟩, ⟨160, 0⟩, 739280675889⟩,
   ⟨⟨0, 35⟩, ⟨38, 0⟩, ⟨0, 3303⟩, ⟨0, 12⟩, 733526870188⟩,
   ⟨⟨360, 0⟩, ⟨175, 0⟩, ⟨0, 3670⟩, ⟨273, 0⟩, 791930559640⟩,
   ⟨⟨376, 0⟩, ⟨0, 63⟩, ⟨0, 3672⟩, ⟨0, 455⟩, 795783407749⟩,
   ⟨⟨1299, 0⟩, ⟨318, 0⟩, ⟨0, 4505⟩, ⟨1162, 0⟩, 976914911769⟩,
   ⟨⟨1340, 0⟩, ⟨375, 0⟩, ⟨0, 4220⟩, ⟨1919, 0⟩, 977180167651⟩]

def skel4 : Tree :=
  (.split 0 (.split 0 (.split 1 (.split 2 (.split 2 (.clip 4 (.split 3 (.ref 17) (.split 0 (.ref 18) (.split 1 (.ref 19) (.clip 6 (.split 3 (.ref 20) (.ref 21))))))) (.ref 4)) (.split 2 (.ref 1) (.ref 0))) (.split 2 (.split 2 (.clip 10 (.split 3 (.ref 6) (.split 3 (.ref 7) (.ref 8)))) (.ref 5)) (.split 2 (.ref 3) (.ref 2)))) (.split 1 (.split 2 (.split 2 (.clip 7 (.split 3 (.ref 76) (.split 0 (.clip 4 (.split 1 (.clip 0 (.split 3 (.ref 77) (.ref 78))) (.clip 2 (.split 3 (.ref 79) (.split 2 (.ref 80) (.ref 81)))))) (.clip 12 (.split 1 (.clip 9 (.split 2 (.ref 82) (.ref 83))) (.clip 13 (.split 3 (.ref 84) (.ref 85)))))))) (.clip 20 (.split 3 (.ref 46) (.split 0 (.clip 20 (.split 1 (.ref 47) (.clip 11 (.split 3 (.ref 48) (.ref 49))))) (.clip 1 (.split 1 (.split 2 (.clip 22 (.split 0 (.ref 50) (.ref 51))) (.ref 52)) (.clip 8 (.split 1 (.split 2 (.ref 53) (.ref 54)) (.ref 55))))))))) (.split 2 (.clip 19 (.split 3 (.ref 24) (.split 0 (.ref 25) (.clip 21 (.split 1 (.split 2 (.ref 26) (.ref 27)) (.ref 28)))))) (.clip 3 (.split 3 (.ref 10) (.ref 11))))) (.split 2 (.split 2 (.ref 9) (.clip 5 (.split 3 (.ref 13) (.split 1 (.ref 14) (.ref 15))))) (.split 2 (.ref 16) (.ref 12))))) (.split 0 (.split 1 (.split 2 (.split 2 (.clip 15 (.split 3 (.ref 38) (.split 1 (.split 0 (.split 2 (.clip 14 (.split 0 (.ref 39) (.ref 40))) (.split 3 (.ref 41) (.split 0 (.ref 42) (.ref 43)))) (.ref 44)) (.ref 45)))) (.clip 16 (.split 3 (.ref 62) (.split 0 (.split 1 (.split 2 (.clip 18 (.split 0 (.ref 63) (.ref 64))) (.split 0 (.ref 65) (.ref 66))) (.ref 67)) (.ref 68))))) (.split 2 (.clip 17 (.split 3 (.ref 69) (.split 0 (.split 1 (.split 2 (.split 0 (.ref 70) (.ref 71)) (.clip 23 (.split 0 (.ref 72) (.ref 73)))) (.ref 74)) (.ref 75)))) (.clip 24 (.split 3 (.ref 57) (.split 0 (.split 1 (.split 2 (.ref 58) (.ref 59)) (.ref 60)) (.ref 61)))))) (.split 2 (.split 2 (.ref 22) (.ref 23)) (.split 2 (.ref 29) (.ref 32)))) (.split 1 (.split 2 (.split 2 (.ref 30) (.ref 31)) (.split 2 (.ref 33) (.ref 36))) (.split 2 (.split 2 (.ref 34) (.ref 35)) (.split 2 (.ref 37) (.ref 56))))))

theorem skel4_ok : check desK4 facSk4 2 false (refsOf itemsF4) skel4 (rootBox 2) = true := by
  decide +kernel

theorem subSk4 : ∀ f ∈ facSk4, f ∈ chkLit := by
  have h : facSk4 = pickL chkLit 0 [33, 190, 322, 364, 1453, 1510, 1546, 2157, 2511, 3376, 3616, 3696, 4105, 4245, 4257, 4281, 4300, 4444, 4449, 5091, 5222, 5803, 6010, 6371, 6376] := by decide +kernel
  rw [h]; exact pickL_sub _ _ _

theorem good_root4 : Good desK4 chkLit 2 false (rootBox 2) :=
  check_sound desK4 facSk4 chkLit 2 false (refsOf itemsF4) subSk4 (refs_good itemsF4_good)
    skel4 (rootBox 2) skel4_ok

def itemsF5 : List (List (MCore.Tree × MCore.Box)) :=
  [items_c184, items_c185, items_c186, items_c187, items_c188, items_c189, items_c190, items_c191, items_c192, items_c193, items_c194, items_c195, items_c196, items_c197, items_c198, items_c199, items_c200, items_c201, items_c202, items_c203, items_c204, items_c205, items_c206, items_c207, items_c208, items_c209, items_c210, items_c211, items_c212, items_c213, items_c214, items_c215, items_c216, items_c217, items_c218, items_c219, items_c220, items_c221, items_c222, items_c223, items_c224, items_c225, items_c226, items_c227, items_c228, items_c229, items_c230, items_c231, items_c232, items_c233, items_c234, items_c235, items_c236, items_c237, items_c238, items_c239, items_c240, items_c241, items_c242, items_c243, items_c244, items_c245, items_c246, items_c247, items_c248, items_c249, items_c250, items_c251, items_c252, items_c253, items_c254, items_c255, items_c256, items_c257, items_c258, items_c259, items_c260, items_c261, items_c262, items_c263, items_c264, items_c265, items_c266, items_c267, items_c268, items_c269, items_c270, items_c271]

theorem itemsF5_good : ∀ l ∈ itemsF5, ∀ it ∈ l, Good desK4 chkLit 3 true it.2 := by
  unfold itemsF5
  exact fm_cons good_c184 (fm_cons good_c185 (fm_cons good_c186 (fm_cons good_c187 (fm_cons good_c188 (fm_cons good_c189 (fm_cons good_c190 (fm_cons good_c191 (fm_cons good_c192 (fm_cons good_c193 (fm_cons good_c194 (fm_cons good_c195 (fm_cons good_c196 (fm_cons good_c197 (fm_cons good_c198 (fm_cons good_c199 (fm_cons good_c200 (fm_cons good_c201 (fm_cons good_c202 (fm_cons good_c203 (fm_cons good_c204 (fm_cons good_c205 (fm_cons good_c206 (fm_cons good_c207 (fm_cons good_c208 (fm_cons good_c209 (fm_cons good_c210 (fm_cons good_c211 (fm_cons good_c212 (fm_cons good_c213 (fm_cons good_c214 (fm_cons good_c215 (fm_cons good_c216 (fm_cons good_c217 (fm_cons good_c218 (fm_cons good_c219 (fm_cons good_c220 (fm_cons good_c221 (fm_cons good_c222 (fm_cons good_c223 (fm_cons good_c224 (fm_cons good_c225 (fm_cons good_c226 (fm_cons good_c227 (fm_cons good_c228 (fm_cons good_c229 (fm_cons good_c230 (fm_cons good_c231 (fm_cons good_c232 (fm_cons good_c233 (fm_cons good_c234 (fm_cons good_c235 (fm_cons good_c236 (fm_cons good_c237 (fm_cons good_c238 (fm_cons good_c239 (fm_cons good_c240 (fm_cons good_c241 (fm_cons good_c242 (fm_cons good_c243 (fm_cons good_c244 (fm_cons good_c245 (fm_cons good_c246 (fm_cons good_c247 (fm_cons good_c248 (fm_cons good_c249 (fm_cons good_c250 (fm_cons good_c251 (fm_cons good_c252 (fm_cons good_c253 (fm_cons good_c254 (fm_cons good_c255 (fm_cons good_c256 (fm_cons good_c257 (fm_cons good_c258 (fm_cons good_c259 (fm_cons good_c260 (fm_cons good_c261 (fm_cons good_c262 (fm_cons good_c263 (fm_cons good_c264 (fm_cons good_c265 (fm_cons good_c266 (fm_cons good_c267 (fm_cons good_c268 (fm_cons good_c269 (fm_cons good_c270 (fm_cons good_c271 fm_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def facSk5 : List Facet :=
  [⟨⟨0, 424⟩, ⟨47, 0⟩, ⟨158, 0⟩, ⟨1489, 0⟩, 467015555548⟩,
   ⟨⟨0, 161⟩, ⟨456, 0⟩, ⟨0, 133⟩, ⟨1670, 0⟩, 484396309726⟩,
   ⟨⟨221, 0⟩, ⟨997, 0⟩, ⟨99, 0⟩, ⟨1919, 0⟩, 542055810714⟩,
   ⟨⟨0, 26⟩, ⟨636, 0⟩, ⟨628, 0⟩, ⟨1722, 0⟩, 520822883512⟩,
   ⟨⟨109, 0⟩, ⟨120, 0⟩, ⟨0, 337⟩, ⟨1852, 0⟩, 495119752325⟩,
   ⟨⟨272, 0⟩, ⟨206, 0⟩, ⟨1630, 0⟩, ⟨1950, 0⟩, 615377000198⟩,
   ⟨⟨1085, 0⟩, ⟨363, 0⟩, ⟨1927, 0⟩, ⟨2581, 0⟩, 738324806062⟩,
   ⟨⟨0, 1387⟩, ⟨1016, 0⟩, ⟨17, 0⟩, ⟨990, 0⟩, 517352566658⟩,
   ⟨⟨0, 609⟩, ⟨1062, 0⟩, ⟨0, 351⟩, ⟨1436, 0⟩, 513649655653⟩,
   ⟨⟨0, 244⟩, ⟨721, 0⟩, ⟨0, 1488⟩, ⟨1657, 0⟩, 575286835075⟩,
   ⟨⟨84, 0⟩, ⟨312, 0⟩, ⟨1140, 0⟩, ⟨1808, 0⟩, 553376291860⟩,
   ⟨⟨0, 489⟩, ⟨2198, 0⟩, ⟨0, 659⟩, ⟨1654, 0⟩, 655977927250⟩,
   ⟨⟨671, 0⟩, ⟨39, 0⟩, ⟨1043, 0⟩, ⟨2281, 0⟩, 587450189454⟩,
   ⟨⟨16, 0⟩, ⟨438, 0⟩, ⟨0, 962⟩, ⟨1818, 0⟩, 529837898830⟩,
   ⟨⟨0, 1240⟩, ⟨634, 0⟩, ⟨0, 132⟩, ⟨1048, 0⟩, 487178152744⟩,
   ⟨⟨0, 168⟩, ⟨897, 0⟩, ⟨0, 34⟩, ⟨1671, 0⟩, 509615274153⟩,
   ⟨⟨0, 365⟩, ⟨102, 0⟩, ⟨0, 89⟩, ⟨1528, 0⟩, 467941946704⟩,
   ⟨⟨1724, 0⟩, ⟨0, 32⟩, ⟨2064, 0⟩, ⟨3136, 0⟩, 830495732379⟩,
   ⟨⟨0, 768⟩, ⟨1377, 0⟩, ⟨1010, 0⟩, ⟨1195, 0⟩, 583793940747⟩,
   ⟨⟨0, 1080⟩, ⟨1815, 0⟩, ⟨104, 0⟩, ⟨1149, 0⟩, 587655158189⟩,
   ⟨⟨155, 0⟩, ⟨1110, 0⟩, ⟨1237, 0⟩, ⟨1704, 0⟩, 603391087430⟩,
   ⟨⟨71, 0⟩, ⟨180, 0⟩, ⟨287, 0⟩, ⟨1818, 0⟩, 493383801046⟩,
   ⟨⟨0, 866⟩, ⟨226, 0⟩, ⟨0, 78⟩, ⟨1230, 0⟩, 464596774336⟩,
   ⟨⟨0, 0⟩, ⟨1745, 0⟩, ⟨0, 0⟩, ⟨1745, 0⟩, 598545281032⟩,
   ⟨⟨0, 1135⟩, ⟨385, 0⟩, ⟨0, 651⟩, ⟨1095, 0⟩, 492147780562⟩,
   ⟨⟨0, 520⟩, ⟨1161, 0⟩, ⟨8, 0⟩, ⟨1457, 0⟩, 520723305580⟩,
   ⟨⟨0, 932⟩, ⟨1343, 0⟩, ⟨16, 0⟩, ⟨1233, 0⟩, 535388287733⟩,
   ⟨⟨1571, 0⟩, ⟨136, 0⟩, ⟨0, 165⟩, ⟨3078, 0⟩, 685052559481⟩,
   ⟨⟨1508, 0⟩, ⟨587, 0⟩, ⟨0, 1748⟩, ⟨2979, 0⟩, 756992069471⟩,
   ⟨⟨0, 1983⟩, ⟨49, 0⟩, ⟨0, 3⟩, ⟨689, 0⟩, 512564588430⟩]

def skel5 : Tree :=
  (.split 0 (.split 0 (.split 1 (.split 2 (.split 2 (.clip 9 (.split 3 (.ref 2) (.split 0 (.ref 3) (.ref 4)))) (.clip 16 (.split 3 (.ref 104) (.split 3 (.split 0 (.split 1 (.split 0 (.ref 105) (.ref 106)) (.ref 107)) (.ref 108)) (.split 1 (.split 0 (.clip 29 (.split 1 (.ref 109) (.ref 110))) (.split 2 (.clip 13 (.split 1 (.split 0 (.clip 24 (.split 3 (.ref 111) (.ref 112))) (.ref 113)) (.ref 114))) (.split 0 (.clip 22 (.split 1 (.split 3 (.ref 115) (.ref 116)) (.clip 14 (.split 3 (.ref 117) (.ref 118))))) (.split 1 (.split 3 (.ref 119) (.split 2 (.ref 120) (.ref 121))) (.clip 1 (.split 3 (.ref 122) (.split 2 (.ref 123) (.ref 124)))))))) (.clip 8 (.split 0 (.ref 125) (.split 0 (.ref 126) (.ref 127))))))))) (.split 2 (.clip 0 (.split 3 (.ref 88) (.split 0 (.ref 89) (.split 1 (.split 3 (.ref 90) (.split 0 (.ref 91) (.split 2 (.split 1 (.ref 92) (.ref 93)) (.ref 94)))) (.clip 25 (.split 3 (.ref 95) (.split 0 (.clip 7 (.split 1 (.ref 96) (.ref 97))) (.split 2 (.clip 15 (.split 1 (.split 3 (.ref 98) (.split 0 (.ref 99) (.ref 100))) (.clip 25 (.split 3 (.ref 101) (.ref 102))))) (.ref 103))))))))) (.ref 1))) (.split 2 (.split 2 (.ref 0) (.clip 11 (.split 3 (.ref 10) (.split 3 (.ref 11) (.ref 12))))) (.split 2 (.clip 26 (.split 3 (.ref 39) (.split 3 (.split 1 (.ref 40) (.split 0 (.ref 41) (.ref 42))) (.split 1 (.split 0 (.ref 43) (.split 1 (.split 0 (.ref 44) (.ref 45)) (.clip 19 (.split 0 (.ref 46) (.ref 47))))) (.ref 48))))) (.clip 18 (.split 3 (.ref 6) (.split 3 (.ref 7) (.ref 8))))))) (.split 1 (.split 2 (.split 2 (.ref 5) (.clip 4 (.split 3 (.ref 14) (.split 1 (.split 0 (.split 3 (.ref 15) (.split 2 (.ref 16) (.ref 17))) (.ref 18)) (.ref 19))))) (.split 2 (.clip 21 (.split 3 (.ref 74) (.split 1 (.split 0 (.split 3 (.ref 75) (.split 2 (.split 0 (.ref 76) (.ref 77)) (.ref 78))) (.ref 79)) (.clip 2 (.split 0 (.split 3 (.ref 80) (.split 2 (.split 1 (.split 0 (.ref 81) (.ref 82)) (.ref 83)) (.clip 3 (.split 0 (.clip 3 (.split 1 (.ref 84) (.ref 85))) (.ref 86))))) (.ref 87)))))) (.clip 5 (.split 3 (.ref 31) (.split 0 (.split 1 (.ref 32) (.clip 10 (.split 3 (.ref 33) (.ref 34)))) (.clip 12 (.split 1 (.ref 35) (.clip 6 (.split 3 (.ref 36) (.ref 37)))))))))) (.split 2 (.split 2 (.ref 9) (.ref 13)) (.split 2 (.clip 23 (.split 3 (.ref 49) (.split 1 (.split 0 (.split 3 (.ref 50) (.split 1 (.split 0 (.split 2 (.ref 51) (.ref 52)) (.ref 53)) (.ref 54))) (.ref 55)) (.clip 23 (.split 0 (.ref 56) (.ref 57)))))) (.clip 20 (.split 3 (.ref 24) (.split 3 (.ref 25) (.split 0 (.split 1 (.ref 26) (.ref 27)) (.ref 28))))))))) (.split 0 (.split 1 (.split 2 (.split 2 (.clip 28 (.split 3 (.ref 20) (.split 0 (.split 1 (.ref 21) (.ref 22)) (.ref 23)))) (.clip 27 (.split 3 (.ref 29) (.ref 30)))) (.split 2 (.ref 38) (.clip 17 (.split 3 (.ref 67) (.split 0 (.split 1 (.ref 68) (.ref 69)) (.ref 70)))))) (.split 2 (.split 2 (.ref 58) (.ref 59)) (.split 2 (.ref 61) (.ref 73)))) (.split 1 (.split 2 (.split 2 (.ref 63) (.ref 60)) (.split 2 (.ref 62) (.ref 64))) (.split 2 (.split 2 (.ref 66) (.ref 65)) (.split 2 (.ref 71) (.ref 72))))))

theorem skel5_ok : check desK4 facSk5 3 true (refsOf itemsF5) skel5 (rootBox 3) = true := by
  decide +kernel

theorem subSk5 : ∀ f ∈ facSk5, f ∈ chkLit := by
  have h : facSk5 = pickL chkLit 0 [101, 231, 298, 548, 568, 902, 1000, 1349, 1711, 1962, 2099, 2288, 2327, 2430, 2539, 2618, 2719, 2807, 2900, 3135, 3437, 3487, 3799, 3880, 4544, 5072, 5988, 6116, 6179, 6284] := by decide +kernel
  rw [h]; exact pickL_sub _ _ _

theorem good_root5 : Good desK4 chkLit 3 true (rootBox 3) :=
  check_sound desK4 facSk5 chkLit 3 true (refsOf itemsF5) subSk5 (refs_good itemsF5_good)
    skel5 (rootBox 3) skel5_ok

def itemsF6 : List (List (MCore.Tree × MCore.Box)) :=
  [items_c272, items_c273, items_c274, items_c275, items_c276, items_c277, items_c278, items_c279, items_c280, items_c281, items_c282, items_c283, items_c284, items_c285, items_c286, items_c287, items_c288, items_c289, items_c290, items_c291, items_c292, items_c293, items_c294, items_c295, items_c296, items_c297, items_c298, items_c299, items_c300, items_c301, items_c302, items_c303, items_c304, items_c305, items_c306, items_c307, items_c308, items_c309, items_c310, items_c311, items_c312, items_c313, items_c314, items_c315, items_c316, items_c317, items_c318, items_c319, items_c320, items_c321, items_c322, items_c323, items_c324, items_c325, items_c326, items_c327, items_c328, items_c329, items_c330, items_c331, items_c332, items_c333, items_c334, items_c335, items_c336, items_c337, items_c338, items_c339, items_c340, items_c341, items_c342, items_c343, items_c344, items_c345, items_c346, items_c347, items_c348, items_c349, items_c350]

theorem itemsF6_good : ∀ l ∈ itemsF6, ∀ it ∈ l, Good desK4 chkLit 3 false it.2 := by
  unfold itemsF6
  exact fm_cons good_c272 (fm_cons good_c273 (fm_cons good_c274 (fm_cons good_c275 (fm_cons good_c276 (fm_cons good_c277 (fm_cons good_c278 (fm_cons good_c279 (fm_cons good_c280 (fm_cons good_c281 (fm_cons good_c282 (fm_cons good_c283 (fm_cons good_c284 (fm_cons good_c285 (fm_cons good_c286 (fm_cons good_c287 (fm_cons good_c288 (fm_cons good_c289 (fm_cons good_c290 (fm_cons good_c291 (fm_cons good_c292 (fm_cons good_c293 (fm_cons good_c294 (fm_cons good_c295 (fm_cons good_c296 (fm_cons good_c297 (fm_cons good_c298 (fm_cons good_c299 (fm_cons good_c300 (fm_cons good_c301 (fm_cons good_c302 (fm_cons good_c303 (fm_cons good_c304 (fm_cons good_c305 (fm_cons good_c306 (fm_cons good_c307 (fm_cons good_c308 (fm_cons good_c309 (fm_cons good_c310 (fm_cons good_c311 (fm_cons good_c312 (fm_cons good_c313 (fm_cons good_c314 (fm_cons good_c315 (fm_cons good_c316 (fm_cons good_c317 (fm_cons good_c318 (fm_cons good_c319 (fm_cons good_c320 (fm_cons good_c321 (fm_cons good_c322 (fm_cons good_c323 (fm_cons good_c324 (fm_cons good_c325 (fm_cons good_c326 (fm_cons good_c327 (fm_cons good_c328 (fm_cons good_c329 (fm_cons good_c330 (fm_cons good_c331 (fm_cons good_c332 (fm_cons good_c333 (fm_cons good_c334 (fm_cons good_c335 (fm_cons good_c336 (fm_cons good_c337 (fm_cons good_c338 (fm_cons good_c339 (fm_cons good_c340 (fm_cons good_c341 (fm_cons good_c342 (fm_cons good_c343 (fm_cons good_c344 (fm_cons good_c345 (fm_cons good_c346 (fm_cons good_c347 (fm_cons good_c348 (fm_cons good_c349 (fm_cons good_c350 fm_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def facSk6 : List Facet :=
  [⟨⟨0, 424⟩, ⟨47, 0⟩, ⟨0, 158⟩, ⟨0, 1489⟩, 467015555548⟩,
   ⟨⟨0, 390⟩, ⟨407, 0⟩, ⟨0, 1320⟩, ⟨0, 1471⟩, 555286780384⟩,
   ⟨⟨221, 0⟩, ⟨997, 0⟩, ⟨0, 99⟩, ⟨0, 1919⟩, 542055810714⟩,
   ⟨⟨109, 0⟩, ⟨120, 0⟩, ⟨337, 0⟩, ⟨0, 1852⟩, 495119752325⟩,
   ⟨⟨0, 396⟩, ⟨160, 0⟩, ⟨0, 1438⟩, ⟨0, 1474⟩, 559311231317⟩,
   ⟨⟨0, 1297⟩, ⟨0, 101⟩, ⟨0, 755⟩, ⟨0, 991⟩, 500522845154⟩,
   ⟨⟨272, 0⟩, ⟨206, 0⟩, ⟨0, 1630⟩, ⟨0, 1950⟩, 615377000198⟩,
   ⟨⟨669, 0⟩, ⟨512, 0⟩, ⟨479, 0⟩, ⟨0, 2304⟩, 560415817478⟩,
   ⟨⟨84, 0⟩, ⟨312, 0⟩, ⟨0, 1140⟩, ⟨0, 1808⟩, 553376291860⟩,
   ⟨⟨1115, 0⟩, ⟨0, 18⟩, ⟨0, 799⟩, ⟨0, 2660⟩, 626948338904⟩,
   ⟨⟨1115, 0⟩, ⟨18, 0⟩, ⟨799, 0⟩, ⟨0, 2660⟩, 626948338904⟩,
   ⟨⟨1724, 0⟩, ⟨0, 32⟩, ⟨0, 2064⟩, ⟨0, 3136⟩, 830495732379⟩,
   ⟨⟨1149, 0⟩, ⟨0, 210⟩, ⟨0, 1525⟩, ⟨0, 2706⟩, 689152686793⟩,
   ⟨⟨0, 1460⟩, ⟨281, 0⟩, ⟨0, 954⟩, ⟨0, 885⟩, 528966802178⟩,
   ⟨⟨0, 1833⟩, ⟨7, 0⟩, ⟨0, 1085⟩, ⟨0, 691⟩, 557633270441⟩,
   ⟨⟨14, 0⟩, ⟨0, 36⟩, ⟨0, 606⟩, ⟨0, 1784⟩, 500941350579⟩,
   ⟨⟨71, 0⟩, ⟨180, 0⟩, ⟨0, 287⟩, ⟨0, 1818⟩, 493383801046⟩,
   ⟨⟨0, 10⟩, ⟨0, 169⟩, ⟨0, 1426⟩, ⟨0, 1773⟩, 568125987935⟩,
   ⟨⟨0, 10⟩, ⟨169, 0⟩, ⟨1426, 0⟩, ⟨0, 1773⟩, 568125987935⟩,
   ⟨⟨800, 0⟩, ⟨1348, 0⟩, ⟨2050, 0⟩, ⟨0, 2446⟩, 730342701264⟩,
   ⟨⟨1583, 0⟩, ⟨0, 115⟩, ⟨0, 2397⟩, ⟨0, 3053⟩, 848966334013⟩,
   ⟨⟨0, 1168⟩, ⟨0, 23⟩, ⟨0, 1024⟩, ⟨0, 1039⟩, 517531097088⟩,
   ⟨⟨1587, 0⟩, ⟨0, 140⟩, ⟨0, 1673⟩, ⟨0, 3054⟩, 768168938718⟩,
   ⟨⟨1571, 0⟩, ⟨136, 0⟩, ⟨165, 0⟩, ⟨0, 3078⟩, 685052559481⟩,
   ⟨⟨1566, 0⟩, ⟨130, 0⟩, ⟨170, 0⟩, ⟨0, 3074⟩, 684183024201⟩,
   ⟨⟨1588, 0⟩, ⟨0, 12⟩, ⟨0, 408⟩, ⟨0, 3086⟩, 691907102564⟩,
   ⟨⟨1402, 0⟩, ⟨565, 0⟩, ⟨1848, 0⟩, ⟨0, 2901⟩, 752249233395⟩,
   ⟨⟨1508, 0⟩, ⟨587, 0⟩, ⟨1748, 0⟩, ⟨0, 2979⟩, 756992069471⟩,
   ⟨⟨1568, 0⟩, ⟨47, 0⟩, ⟨0, 58⟩, ⟨0, 3075⟩, 683569243262⟩,
   ⟨⟨0, 2024⟩, ⟨24, 0⟩, ⟨0, 26⟩, ⟨0, 672⟩, 515792051883⟩]

def skel6 : Tree :=
  (.split 0 (.split 0 (.split 1 (.split 2 (.split 2 (.clip 4 (.split 3 (.ref 99) (.split 3 (.split 0 (.split 1 (.ref 100) (.split 3 (.ref 101) (.ref 102))) (.ref 103)) (.split 0 (.clip 14 (.split 1 (.clip 21 (.split 1 (.ref 104) (.clip 13 (.split 0 (.ref 105) (.ref 106))))) (.ref 107))) (.split 1 (.clip 17 (.split 2 (.ref 108) (.split 1 (.ref 109) (.clip 4 (.split 0 (.ref 110) (.ref 111)))))) (.clip 1 (.split 2 (.ref 112) (.ref 113)))))))) (.clip 0 (.split 3 (.ref 85) (.split 0 (.clip 29 (.split 1 (.split 3 (.ref 86) (.split 1 (.split 0 (.ref 87) (.split 2 (.ref 88) (.ref 89))) (.ref 90))) (.ref 91))) (.split 1 (.split 3 (.ref 92) (.split 2 (.clip 15 (.split 1 (.clip 15 (.split 0 (.clip 5 (.split 3 (.ref 93) (.ref 94))) (.ref 95))) (.ref 96))) (.ref 97))) (.ref 98)))))) (.split 2 (.ref 0) (.ref 1))) (.split 2 (.split 2 (.ref 2) (.ref 3)) (.split 2 (.ref 4) (.ref 5)))) (.split 1 (.split 2 (.split 2 (.clip 6 (.split 3 (.ref 17) (.split 1 (.clip 17 (.split 0 (.clip 17 (.split 3 (.ref 18) (.split 2 (.ref 19) (.ref 20)))) (.clip 12 (.split 2 (.ref 21) (.split 1 (.ref 22) (.ref 23)))))) (.clip 8 (.split 0 (.split 3 (.ref 24) (.ref 25)) (.ref 26)))))) (.clip 16 (.split 3 (.ref 28) (.split 1 (.split 0 (.split 3 (.ref 29) (.split 2 (.ref 30) (.ref 31))) (.clip 28 (.split 2 (.clip 9 (.split 1 (.ref 32) (.ref 33))) (.split 1 (.ref 34) (.ref 35))))) (.clip 2 (.split 0 (.ref 36) (.ref 37))))))) (.split 2 (.clip 3 (.split 3 (.ref 6) (.split 0 (.split 1 (.ref 7) (.ref 8)) (.clip 24 (.split 1 (.split 2 (.split 1 (.ref 9) (.ref 10)) (.clip 10 (.split 1 (.ref 11) (.ref 12)))) (.clip 7 (.split 2 (.ref 13) (.ref 14)))))))) (.clip 18 (.split 3 (.ref 39) (.split 0 (.clip 18 (.split 1 (.split 3 (.ref 40) (.ref 41)) (.ref 42))) (.clip 26 (.split 1 (.split 2 (.split 1 (.ref 43) (.ref 44)) (.ref 45)) (.clip 19 (.split 3 (.ref 46) (.ref 47)))))))))) (.split 2 (.split 2 (.ref 15) (.ref 16)) (.split 2 (.ref 27) (.ref 38))))) (.split 0 (.split 1 (.split 2 (.split 2 (.clip 11 (.split 3 (.ref 70) (.split 1 (.clip 22 (.split 0 (.split 2 (.clip 20 (.split 3 (.ref 71) (.ref 72))) (.split 3 (.ref 73) (.split 0 (.ref 74) (.ref 75)))) (.ref 76))) (.ref 77)))) (.clip 28 (.split 3 (.ref 78) (.split 1 (.split 0 (.split 2 (.clip 25 (.split 1 (.ref 79) (.ref 80))) (.split 1 (.ref 81) (.ref 82))) (.ref 83)) (.ref 84))))) (.split 2 (.clip 23 (.split 3 (.ref 56) (.split 1 (.split 0 (.split 2 (.ref 57) (.ref 58)) (.ref 59)) (.ref 60)))) (.clip 27 (.split 3 (.ref 50) (.split 1 (.split 0 (.split 2 (.ref 51) (.ref 52)) (.ref 53)) (.ref 54)))))) (.split 2 (.split 2 (.ref 48) (.ref 49)) (.split 2 (.ref 55) (.ref 61)))) (.split 1 (.split 2 (.split 2 (.ref 63) (.ref 64)) (.split 2 (.ref 62) (.ref 65))) (.split 2 (.split 2 (.ref 67) (.ref 66)) (.split 2 (.ref 68) (.ref 69))))))

theorem skel6_ok : check desK4 facSk6 3 false (refsOf itemsF6) skel6 (rootBox 3) = true := by
  decide +kernel

theorem subSk6 : ∀ f ∈ facSk6, f ∈ chkLit := by
  have h : facSk6 = pickL chkLit 0 [103, 224, 296, 570, 615, 800, 900, 2049, 2097, 2796, 2799, 2805, 2917, 3117, 3145, 3215, 3485, 3513, 3514, 3832, 4357, 4917, 5897, 6118, 6137, 6146, 6150, 6177, 6181, 6394] := by decide +kernel
  rw [h]; exact pickL_sub _ _ _

theorem good_root6 : Good desK4 chkLit 3 false (rootBox 3) :=
  check_sound desK4 facSk6 chkLit 3 false (refsOf itemsF6) subSk6 (refs_good itemsF6_good)
    skel6 (rootBox 3) skel6_ok

theorem faces_good : FacesGood :=
  ⟨good_root0, good_root1, good_root2, good_root3, good_root4, good_root5, good_root6⟩

/-- **4M.** The majorant inequality on the pricing region of the concrete facet list. -/
theorem lk4_majorant_of : lk4_majorant facets := lk4_majorant_of_faces faces_good

end Goldbach.Linnik4
