import GBLinnikMajorAnalyticCompactMersenneEuler

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactPhi
open GBLinnikMajorAnalyticCompactSquaredEuler
open GBLinnikMajorAnalyticCompactPhiCumulative

noncomputable section

def oddD (h Q : ℕ) : Finset ℕ :=
  h.divisors.filter (fun d => d≤Q ∧ Odd d ∧ Squarefree d)

def oddTotTail (B Q : ℕ) : ℝ :=
  ∑ e ∈ (sqOdds Q).filter (fun e => B<e),sqInvPhi e

theorem ram_tail_convolution (B Q h : ℕ) (hh : 0<h) :
    (∑ q ∈ (sqOdds Q).filter (fun q => B<q),|ramScore q h|) ≤
      ∑ d ∈ oddD h Q, invPhi d*oddTotTail (B/d) (Q/d) := by
  let A := (sqOdds Q).filter (fun q => B<q)
  let V : Finset (Σ _ : ℕ, ℕ) := A.sigma (fun q => q.divisors.filter (fun d => d∣h))
  let U : Finset (Σ _ : ℕ, ℕ) := (oddD h Q).sigma
    (fun d => (sqOdds (Q/d)).filter (fun e => B/d<e))
  let tr : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun g => ⟨g.2,g.1/g.2⟩
  let f : (Σ _ : ℕ, ℕ) → ℝ := fun g => invPhi g.1 * sqInvPhi g.2
  have hV (g : Σ _ : ℕ, ℕ) (hg : g∈V) :
      0<g.1 ∧ g.1≤Q ∧ Odd g.1 ∧ Squarefree g.1 ∧ B<g.1 ∧ g.2∣g.1 ∧ g.2∣h := by
    obtain ⟨hq,hd⟩ := mem_sigma.mp hg
    obtain ⟨hq',hB⟩ := mem_filter.mp hq
    obtain ⟨h0,h1,h2,h3⟩ := sqOdds_mem.mp hq'
    obtain ⟨hd0,hd1⟩ := mem_filter.mp hd
    exact ⟨h0,h1,h2,h3,hB,Nat.dvd_of_mem_divisors hd0,hd1⟩
  have hTr : V.image tr⊆U := by
    intro g hg
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
    obtain ⟨h0,h1,h2,h3,hB,hd,hh1⟩ := hV j hj
    have hd0 : 0<j.2 := Nat.pos_of_dvd_of_pos hd h0
    have hDe : j.1/j.2∣j.1 := Nat.div_dvd_of_dvd hd
    have hO {e : ℕ} (he : e∣j.1) : Odd e := by
      apply Nat.not_even_iff_odd.mp
      intro h
      apply Nat.not_even_iff_odd.mpr h2
      exact even_iff_two_dvd.mpr ((even_iff_two_dvd.mp h).trans he)
    refine mem_sigma.mpr ⟨?_,?_⟩
    · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hh1,hh.ne'⟩,(Nat.le_of_dvd h0 hd).trans h1,hO hd,
         h3.squarefree_of_dvd hd⟩
    · have hE : (j.1/j.2)*j.2=j.1 := Nat.div_mul_cancel hd
      have hL : B/j.2<j.1/j.2 := (Nat.div_lt_iff_lt_mul hd0).mpr (by rwa [hE])
      have hU : j.1/j.2≤Q/j.2 := Nat.div_le_div_right h1
      exact mem_filter.mpr ⟨sqOdds_mem.mpr ⟨Nat.pos_of_dvd_of_pos hDe h0,hU,hO hDe,
        h3.squarefree_of_dvd hDe⟩,hL⟩
  have hInj : Set.InjOn tr V := by
    intro a ha b hb he
    have hD₁ := (hV a ha).2.2.2.2.2.1
    have hD₂ := (hV b hb).2.2.2.2.2.1
    have hF : a.2=b.2 := congrArg Sigma.fst he
    have hS : a.1/a.2=b.1/b.2 := congrArg (fun g : Σ _ : ℕ, ℕ => g.2) he
    have hEq : a.1=b.1 := by
      have hA := Nat.div_mul_cancel hD₁
      have hB := Nat.div_mul_cancel hD₂
      rw [hS,hF,hB] at hA
      exact hA.symm
    rcases a with ⟨a,d⟩
    rcases b with ⟨b,e⟩
    cases hEq; cases hF; rfl
  have hL : (∑ q ∈ A,|ramScore q h|) ≤ ∑ g ∈ V,f (tr g) := by
    unfold V
    rw [Finset.sum_sigma]
    apply Finset.sum_le_sum
    intro q hq
    have hs := (sqOdds_mem.mp (mem_filter.mp hq).1).2.2.2
    have h := ramScore_abs_divisors hs h
    unfold f tr
    rw [Finset.sum_filter]
    exact h
  have hR : (∑ g ∈ U,f g)=∑ d ∈ oddD h Q,invPhi d*oddTotTail (B/d) (Q/d) := by
    unfold U oddTotTail
    rw [Finset.sum_sigma]
    simp only [f,Finset.mul_sum]
  rw [←hR]
  apply hL.trans
  rw [←Finset.sum_image hInj]
  apply Finset.sum_le_sum_of_subset_of_nonneg hTr
  intro a _ _
  unfold f
  change 0 ≤ invPhi a.1*(invPhi a.2)^2
  rw [invPhi_apply]
  positivity

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.ram_tail_convolution
