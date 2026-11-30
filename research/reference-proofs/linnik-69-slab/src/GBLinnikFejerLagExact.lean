import GBLinnikFejerLag

open Finset
noncomputable section
namespace GBLinnikFejerLagExact
open GBLinnikFejerLag GBLinnikWeights

def natWeight (K i : ℕ) : ℝ := wf K (i+1)/((K-2:ℕ):ℝ)

theorem cw_positive_eq {K s : ℕ} (hs : 0<s) :
    cw K s = 2*∑ i ∈ range (K-s), natWeight K i*natWeight K (i+s) := by
  classical
  let T := range (K-s) ×ˢ (univ : Finset Bool)
  let φ := fun p : Fin K × Fin K => (min p.1.val p.2.val, decide (p.1.val≤p.2.val))
  have ht : (∑ p ∈ T, natWeight K p.1*natWeight K (p.1+s)) =
      2*∑ i ∈ range (K-s), natWeight K i*natWeight K (i+s) := by
    unfold T
    rw [sum_product,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    simp [mul_assoc]
  rw [←ht]
  unfold cw
  apply Finset.sum_nbij φ
  · intro p hp
    have hh := (mem_filter.mp hp).2
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    rw [mem_product,mem_range]
    change min p.1.val p.2.val < K-s ∧ decide (p.1.val≤p.2.val) ∈ (univ:Finset Bool)
    unfold lag at hh
    exact ⟨by omega,mem_univ _⟩
  · intro a ha b hb he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have hm : min a.1.val a.2.val = min b.1.val b.2.val := congrArg Prod.fst he
    have hd : decide (a.1.val≤a.2.val) = decide (b.1.val≤b.2.val) := congrArg Prod.snd he
    have hd' : a.1.val≤a.2.val ↔ b.1.val≤b.2.val := by simpa using hd
    unfold lag at ha' hb'
    apply Prod.ext <;> apply Fin.ext <;> omega
  · rintro ⟨i,b⟩ hi
    have hii := mem_range.mp (mem_product.mp hi).1
    have hiK : i<K := by omega
    have his : i+s<K := by omega
    let u : Fin K := ⟨i,hiK⟩
    let v : Fin K := ⟨i+s,his⟩
    have hLE : i ≤ i+s := by omega
    have hLT : ¬ (i+s ≤ i) := by omega
    cases b
    · refine ⟨(v,u),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · change max (i+s) i-min (i+s) i=s
        omega
      · change (min (i+s) i, decide (i+s ≤ i))=(i,false)
        simp [min_eq_right hLE,hLT]
    · refine ⟨(u,v),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · change max i (i+s)-min i (i+s)=s
        omega
      · change (min i (i+s), decide (i ≤ i+s))=(i,true)
        simp [min_eq_left hLE,hLE]
  · intro a ha
    have h := (mem_filter.mp ha).2
    unfold φ lag at *
    change natWeight K a.1.val*natWeight K a.2.val =
      natWeight K (min a.1.val a.2.val)*natWeight K (min a.1.val a.2.val+s)
    by_cases hab : a.1.val≤a.2.val
    · rw [max_eq_right hab,min_eq_left hab] at h
      rw [min_eq_left hab,show a.1.val+s=a.2.val by omega]
    · have hba : a.2.val≤a.1.val := by omega
      rw [max_eq_left hba,min_eq_right hba] at h
      rw [min_eq_right hba,show a.2.val+s=a.1.val by omega,mul_comm]

#print axioms cw_positive_eq
end GBLinnikFejerLagExact
