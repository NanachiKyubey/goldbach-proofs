import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Conjectures.Cuts.FractionalCover

private noncomputable def load {n k : ℕ} (I : Fin k → Finset (Fin n)) (w : Fin k → ℝ)
    (i : Fin n) := ∑ h, if i ∈ I h then w h else 0

-- Assign each rectangle to a short side. The mean load on either side
-- is at most one quarter, so at least half its vertices have load below one half.
private lemma light_vertices {n k : ℕ} (I : Fin k → Finset (Fin n)) (w : Fin k → ℝ)
    {T : ℝ} (hT : 1 ≤ T) (hw : ∀ h, 0 ≤ w h) (hW : ∑ h, w h ≤ T)
    (hshort : ∀ h, 4*T*((I h).card:ℝ) ≤ (n:ℝ)) :
    ∃ G : Finset (Fin n), (n:ℝ) ≤ 2*(G.card:ℝ) ∧ ∀ i ∈ G, load I w i < 1/2 := by
  classical
  let G := Finset.univ.filter (fun i => load I w i < 1/2)
  have hpos (i : Fin n) : 0 ≤ load I w i :=
    Finset.sum_nonneg fun h _ => by split <;> simp [hw]
  have hall : (∑ i, load I w i) = ∑ h, ((I h).card:ℝ)*w h := by
    unfold load
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    rw [← Finset.sum_filter]
    simp
  have hbudget : 4 * ∑ i, load I w i ≤ (n:ℝ) := by
    have hscaled : T * (4 * ∑ i, load I w i) ≤ T * n := by
      calc
        _ = ∑ h, (4*T*((I h).card:ℝ))*w h := by
          rw [hall, ← mul_assoc, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro h _; ring
        _ ≤ ∑ h : Fin k, (n:ℝ)*w h := Finset.sum_le_sum fun h _ =>
          mul_le_mul_of_nonneg_right (hshort h) (hw h)
        _ = (n:ℝ)*∑ h, w h := (Finset.mul_sum ..).symm
        _ ≤ T*n := by rw [mul_comm T]; exact mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)
    exact (mul_le_mul_iff_right₀ (by linarith : 0 < T)).mp hscaled
  have hbad : (Gᶜ.card:ℝ)*(1/2) ≤ ∑ i, load I w i := by
    calc
      _ = ∑ _i ∈ Gᶜ, (1/2:ℝ) := by simp
      _ ≤ ∑ i ∈ Gᶜ, load I w i := by
        apply Finset.sum_le_sum
        intro i hi
        have hnot := Finset.mem_compl.mp hi
        simpa [G] using hnot
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hpos i)
  have hsize : (G.card:ℝ)+(Gᶜ.card:ℝ) = n := by
    exact_mod_cast (show G.card+Gᶜ.card=n by simpa using Finset.card_add_card_compl G)
  exact ⟨G,by linarith,fun _ hi => (Finset.mem_filter.mp hi).2⟩

end Conjectures.Cuts.FractionalCover
open Conjectures.Cuts.FractionalCover

theorem Conjectures.Cuts.Task7193b78990c2a32aa44beb57 : (∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ), (∀ (x4 : Fin x1) (x5 : Fin x2), x3 x4 x5 = (0 : ℝ) ∨ x3 x4 x5 = (1 : ℝ)) → ∀ (x5 : ℝ), (1 : ℝ) ≤ x5 → ∀ (x7 : ℕ) (x8 : Fin x7 → Finset (Fin x1)) (x9 : Fin x7 → Finset (Fin x2)) (x10 : Fin x7 → ℝ), (∀ (x11 : Fin x7), (0 : ℝ) ≤ x10 x11) → ∑ x12 : Fin x7, x10 x12 ≤ x5 → (∀ (x13 : Fin x7), ∀ x14 ∈ x8 x13, ∀ x16 ∈ x9 x13, x3 x14 x16 = (1 : ℝ)) → (∀ (x14 : Fin x1) (x15 : Fin x2), x3 x14 x15 = (1 : ℝ) → (1 : ℝ) ≤ ∑ x17 : Fin x7, if x14 ∈ x8 x17 ∧ x15 ∈ x9 x17 then x10 x17 else (0 : ℝ)) → ∃ (x15 : Finset (Fin x1)) (x16 : Finset (Fin x2)) (x17 : ℝ), (∀ x18 ∈ x15, ∀ x20 ∈ x16, x3 x18 x20 = x17) ∧ ↑x1 * ↑x2 ≤ ↑x15.card * ↑x16.card * ((16 : ℝ) * x5 ^ (2 : ℕ))) := by
  classical
  intro m n M hbool T hT k I J w hw hW hmono hcover
  by_cases big : ∃ h, (m:ℝ)*n ≤ ((I h).card:ℝ)*(J h).card*(16*T^2)
  · obtain ⟨h,ha⟩ := big
    exact ⟨I h,J h,1,hmono h,ha⟩
  let short := fun h : Fin k => 4*T*((I h).card:ℝ) ≤ (m:ℝ)
  have hother (h : Fin k) (hh : ¬short h) : 4*T*((J h).card:ℝ) ≤ (n:ℝ) := by
    by_contra! hc
    have hr : (m:ℝ) < 4*T*((I h).card:ℝ) := lt_of_not_ge hh
    have hp := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hr.le hc (Nat.cast_nonneg n)
      (lt_of_le_of_lt (Nat.cast_nonneg m) hr)
    apply big
    exact ⟨h,by nlinarith only [hp]⟩
  let L := fun h => if short h then I h else ∅
  let R := fun h => if short h then ∅ else J h
  have hL (h : Fin k) : 4*T*((L h).card:ℝ) ≤ m := by
    by_cases hs : short h
    · simpa [L,hs] using (show 4*T*((I h).card:ℝ) ≤ m from hs)
    · simp [L,hs]
  have hR (h : Fin k) : 4*T*((R h).card:ℝ) ≤ n := by
    by_cases hs : short h
    · simp [R,hs]
    · simpa [R,hs] using hother h hs
  obtain ⟨A,ha,hA⟩ := light_vertices L w hT hw hW hL
  obtain ⟨B,hb,hB⟩ := light_vertices R w hT hw hW hR
  refine ⟨A,B,0,?_,?_⟩
  · intro i hi j hj
    rcases hbool i j with hz | ho
    · exact hz
    have hbound : (∑ h, if i ∈ I h ∧ j ∈ J h then w h else 0) ≤
        load L w i + load R w j := by
      unfold load
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro h _
      by_cases hs : short h <;> by_cases h1 : i ∈ I h <;> by_cases h2 : j ∈ J h <;>
        simp [L,R,hs,h1,h2,hw h]
    have := hcover i j ho
    linarith only [this,hbound,hA i hi,hB j hj]
  · have hp := mul_le_mul ha hb (Nat.cast_nonneg n)
      (show 0 ≤ 2*(A.card:ℝ) by positivity)
    have hscale : (4:ℝ) ≤ 16*T^2 := by nlinarith [sq_nonneg (T-1)]
    calc
      (m:ℝ)*n ≤ (2*(A.card:ℝ))*(2*(B.card:ℝ)) := hp
      _ = (A.card:ℝ)*(B.card:ℝ)*4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
