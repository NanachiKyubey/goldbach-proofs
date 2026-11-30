import GBLinnikGatedForwardRun

namespace GBLinnikGatedForward
open GBLinnikTransfer

/-- Exactly the two same-bit predecessors of a dyadic window. -/
theorem next_preimages {B p j : ℕ} {b : Bool}
    (hp : p<2^(B+1)) (hj : j<2^(B+1)) :
    next (B+1) p b=j ↔ (p=j/2 ∨ p=j/2+2^B) ∧ j%2=(if b then 1 else 0) := by
  let H := (2:ℕ)^B
  have hn : (2:ℕ)^(B+1)=2*H := by unfold H; rw [pow_succ,mul_comm]
  have hH : 0<H := by unfold H; positivity
  let e : ℕ := if b then 1 else 0
  have he : e≤1 := by unfold e; split <;> decide
  change (2*p+e)%2^(B+1)=j ↔ (p=j/2 ∨ p=j/2+H) ∧ j%2=e
  rw [hn] at hp hj ⊢
  by_cases h : p<H
  · rw [Nat.mod_eq_of_lt (by omega : 2*p+e<2*H)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 2*H≤2*p+e),
      Nat.mod_eq_of_lt (by omega : 2*p+e-2*H<2*H)]
    omega

/-- Predecessors of a nonextreme destination in the actual guard automaton
have exactly the indicated branch and predecessor window; no run gate can
delete such a transition. -/
theorem runStep_nonext_preimages {B M K s j : ℕ} {v : RunState} {b : Bool}
    (hv : v.1<2^(B+1)) (hj : j<2^(B+1)) (h : ¬isExtreme (B+1) j) :
    runStep (B+1) M K s v b=some (j,0) ↔
      (v.1=j/2 ∨ v.1=j/2+2^B) ∧ j%2=(if b then 1 else 0) := by
  rw [←next_preimages hv hj]
  constructor
  · intro hm
    unfold runStep at hm
    dsimp only at hm
    split at hm
    · split at hm
      · split at hm
        · cases hm
        · exact congrArg Prod.fst (Option.some.inj hm)
      · exact congrArg Prod.fst (Option.some.inj hm)
    · exact congrArg Prod.fst (Option.some.inj hm)
  · intro hn
    simp [runStep,hn,h]

#print axioms runStep_nonext_preimages

theorem runStep_window {B M K s : ℕ} {v w : RunState} {b : Bool}
    (h : runStep B M K s v b = some w) :
    w.1 = next B v.1 b := by
  unfold runStep at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · cases h
      · exact (congrArg Prod.fst (Option.some.inj h)).symm
    · exact (congrArg Prod.fst (Option.some.inj h)).symm
  · exact (congrArg Prod.fst (Option.some.inj h)).symm

theorem runStep_zero_preimages {B M K s p r k : ℕ} {b : Bool}
    (hp : p<2^(B+1)) :
    runStep (B+1) M K s (p,r) b=some (0,k) ↔
      b=false ∧ ((p=0 ∧ ¬(r+1=M-(B+1)+1 ∧ s+2-(M-(B+1)+1)≤K) ∧
          k=min (M-(B+1)+1) (r+1)) ∨ (p=2^B ∧ k=1)) := by
  let R := M-(B+1)+1
  have hwin : next (B+1) p b=0 ↔ (p=0 ∨ p=2^B) ∧ b=false := by
    rw [next_preimages hp (by positivity : 0<2^(B+1))]
    cases b <;> simp
  constructor
  · intro h
    obtain ⟨hp',rfl⟩ := hwin.mp (runStep_window h).symm
    refine ⟨rfl,?_⟩
    rcases hp' with rfl|rfl
    · left
      have h0 : next (B+1) 0 false=0 := by simp [next]
      rw [runStep,h0] at h
      dsimp only at h
      simp only [isExtreme,true_or,ite_true] at h
      change (if r+1=R ∧ s+2-R≤K then none else some (0,min R (r+1))) = some (0,k) at h
      by_cases hg : r+1=R ∧ s+2-R≤K
      · rw [ite_eq_left hg] at h
        cases h
      · rw [ite_eq_right hg,Option.some.injEq] at h
        exact ⟨rfl,hg,(congrArg Prod.snd h).symm⟩
    · right
      have he0 : next (B+1) (2^B) false=0 := by
        simp [next,pow_succ,mul_comm (2:ℕ)]
      have hpow : (0:ℕ)≠2^B := by positivity
      rw [runStep,he0] at h
      simp only [isExtreme,true_or,ite_true,ite_eq_right hpow,Option.some.injEq] at h
      exact ⟨rfl,(congrArg Prod.snd h).symm⟩
  · rintro ⟨rfl,⟨rfl,hg,rfl⟩ | ⟨rfl,rfl⟩⟩
    · have h0 : next (B+1) 0 false=0 := by simp [next]
      rw [runStep,h0]
      change (if r+1=R ∧ s+2-R≤K then none else some (0,min R (r+1))) = _
      rw [ite_eq_right hg]
    · have he0 : next (B+1) (2^B) false=0 := by
        simp [next,pow_succ,mul_comm (2:ℕ)]
      have hpow : (0:ℕ)≠2^B := by positivity
      simp [runStep,he0,isExtreme,hpow]

#print axioms runStep_zero_preimages

theorem runStep_last_preimages {B M K s p r k : ℕ} {b : Bool}
    (hp : p<2^(B+1)) :
    let N := (2:ℕ)^(B+1)
    let H := (2:ℕ)^B
    let R := M-(B+1)+1
    runStep (B+1) M K s (p,r) b=some (N-1,k) ↔
      b=true ∧ ((p=N-1 ∧ ¬(r+1=R ∧ s+2-R≤K) ∧ k=min R (r+1)) ∨ (p=H-1 ∧ k=1)) := by
  intro N H R
  have hNH : N=2*H := by unfold N H; rw [pow_succ,mul_comm]
  have hHp : 0<H := by unfold H; positivity
  have hNp : 0<N := by omega
  have hN : N-1<2^(B+1) := by change N-1<N; omega
  have hh₀ : (N-1)/2=H-1 := by omega
  have hh₁ : (N-1)%2=1 := by omega
  have hwin : next (B+1) p b=N-1 ↔ (p=N-1 ∨ p=H-1) ∧ b=true := by
    rw [next_preimages hp hN,hh₀,hh₁,show (H-1)+2^B=N-1 by change (H-1)+H=N-1; omega]
    cases b <;> simp [or_comm]
  have hs₀ : isExtreme (B+1) (N-1) := Or.inr rfl
  constructor
  · intro h
    obtain ⟨hp',rfl⟩ := hwin.mp (runStep_window h).symm
    refine ⟨rfl,?_⟩
    rcases hp' with rfl|rfl
    · left
      have hw : next (B+1) (N-1) true=N-1 := by
        rw [next_preimages hN hN,hh₀,hh₁]
        exact ⟨Or.inr (by change N-1=H-1+H; omega),rfl⟩
      rw [runStep,hw] at h
      simp only [hs₀,ite_true] at h
      change (if r+1=R ∧ s+2-R≤K then none else some (N-1,min R (r+1))) = some (N-1,k) at h
      by_cases hg : r+1=R ∧ s+2-R≤K
      · rw [ite_eq_left hg] at h; cases h
      · rw [ite_eq_right hg,Option.some.injEq] at h
        exact ⟨rfl,hg,(congrArg Prod.snd h).symm⟩
    · right
      have hm : H-1<2^(B+1) := by change H-1<N; omega
      have hw : next (B+1) (H-1) true=N-1 := by
        rw [next_preimages hm hN,hh₀,hh₁]
        exact ⟨Or.inl rfl,rfl⟩
      rw [runStep,hw] at h
      simp only [hs₀,ite_true,ite_eq_right (by omega : N-1≠H-1),Option.some.injEq] at h
      exact ⟨rfl,(congrArg Prod.snd h).symm⟩
  · rintro ⟨rfl,⟨rfl,hg,rfl⟩ | ⟨rfl,rfl⟩⟩
    · rw [runStep,hwin.mpr ⟨Or.inl rfl,rfl⟩]
      simp only [hs₀,ite_true]
      change (if r+1=R ∧ s+2-R≤K then none else some (N-1,min R (r+1))) = _
      rw [ite_eq_right hg]
    · rw [runStep,hwin.mpr ⟨Or.inr rfl,rfl⟩]
      simp only [hs₀,ite_true,ite_eq_right (by omega : N-1≠H-1)]

#print axioms runStep_last_preimages
end GBLinnikGatedForward
