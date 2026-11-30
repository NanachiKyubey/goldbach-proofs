import GBLinnikMajorAnalyticCompactGeometryPull

open MeasureTheory Set Finset
namespace GBLinnikMajorAnalyticCompactGeometryPull
open LinnikMajorIndex
open GBLinnikMajorAnalyticCompactTwins
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)
open GBLinnikMajorAnalyticCompactFullQ (arcNorm)

def reduced (q : ℕ) : Finset (ZMod q) :=
  if h : q=0 then ∅ else by
    letI : NeZero q := ⟨h⟩
    exact Finset.univ.filter (fun a => a.val.Coprime q)

lemma mem_reduced {q : ℕ} [NeZero q] {a : ZMod q} :
    a∈reduced q ↔ a.val.Coprime q := by
  unfold reduced
  rw [dif_neg (NeZero.ne _)]
  simp

lemma sum_zmod_reduced {q : ℕ} [NeZero q] (f : ℕ→ℝ) :
    (∑ a ∈ reduced q, f a.val) = ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), f a := by
  classical
  apply Finset.sum_bij (fun a _ => a.val)
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.val_lt,mem_reduced.mp ha⟩
  · intro a _ b _ hab
    exact ZMod.val_injective q hab
  · intro b hb
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hb
    have he : (b:ZMod q).val=b := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp h1)]
    exact ⟨(b:ZMod q),mem_reduced.mpr (he.symm ▸ h2),he⟩
  · intro a _
    rfl

lemma sum_odd_range {Q : ℕ} (f : ℕ→ℝ) :
    (∑ j : Fin ((Q+1)/2), f (2*j.val+1)) =
    ∑ q ∈ (Finset.range (Q+1)).filter Odd, f q := by
  apply Finset.sum_bij (fun j _ => 2*j.val+1)
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := j.isLt; omega),⟨j.val,by omega⟩⟩
  · intro a _ b _ h
    apply Fin.ext
    omega
  · intro b hb
    obtain ⟨h1, k, hk⟩ := Finset.mem_filter.mp hb
    have h1' := Finset.mem_range.mp h1
    exact ⟨⟨k,by omega⟩, Finset.mem_univ _,by simpa using hk.symm⟩
  · intro a _
    rfl

theorem regroup (Q : ℕ) (f : ℕ→ℕ→ℝ) :
    (∑ i ∈ indices Q, f i.1.1 i.1.2) =
     2*(∑ j : Fin ((Q+1)/2), ∑ a ∈ reduced (2*j.val+1), f (2*j.val+1) a.val) := by
  unfold indices
  rw [Finset.sum_product]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  congr 1
  rw [sum_odd_range (f:=fun q => ∑ a ∈ reduced q, f q a.val)]
  unfold pairs
  rw [Finset.sum_filter,Finset.sum_product,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases ho : Odd q
  · have hp : 0<q := ho.pos
    letI : NeZero q := ⟨hp.ne'⟩
    rw [if_pos ho,sum_zmod_reduced]
    simp only [ho,true_and, Finset.sum_filter]
    symm
    calc
      _ = ∑ a ∈ Finset.range q, if a < q ∧ a.Coprime q then f q a else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        simp [Finset.mem_range.mp ha]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (by simpa using Finset.mem_range.mp hq))
        intro a ha hnot
        have hh : ¬a<q := fun h => hnot (Finset.mem_range.mpr h)
        simp [hh]
  · simp [ho]

lemma base_cast (q a : ℕ) : (base (q,a):ℝ)=(a:ℝ)/q := by
  unfold base
  push_cast
  rfl

lemma integral_centered (N q : ℕ) (L : ℝ) (s : Finset (ZMod q)) :
    (∑ a ∈ s, ∫ β in -L..L, ‖oddLambdaCentered N a β‖^2) =
    ∫ β in -L..L, ∑ a ∈ s, ‖oddLambdaCentered N a β‖^2 := by
  symm
  apply intervalIntegral.integral_finsetSum
  intro a _
  have ht : Continuous (fun β => ‖oddLambdaCentered N a β‖^2) := by
    unfold oddLambdaCentered
    apply Continuous.pow
    apply Continuous.norm
    apply ((oddLambda_continuous N).comp (continuous_const.add continuous_id)).sub
    have hc : Continuous (fun x => atom N ((q,0),false) x) := atom_continuous N ((q,0),false)
    simpa [atom,phase] using hc
  exact ht.intervalIntegrable _ _

end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.regroup
