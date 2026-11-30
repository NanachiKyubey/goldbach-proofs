import GBLinnikGatedForwardNat
import GBLinnikGatedForwardAdjacent

namespace GBLinnikGatedForward
open Finset GBLinnikTransfer
noncomputable section

def parentMass (B R d : ℕ) (w P : RunState→ℕ) (p : ℕ) : ℕ :=
  ∑ a ∈ runSet B R, if a.1=p then ceilDiv (w a*P a) d else 0

def stepGuard (B M K s : ℕ) : Guards RunState :=
  ⟨fun v => runStep B M K s v false,fun v => runStep B M K s v true⟩

theorem push_regular {B M K s j : ℕ} (hj : j<2^(B+1)) (hn : ¬isExtreme (B+1) j)
    (d : ℕ) (w P : RunState→ℕ) :
    pushNat d (runSet (B+1) (M-(B+1)+1)) (stepGuard (B+1) M K s) w P (j,0) =
      parentMass (B+1) (M-(B+1)+1) d w P (j/2)+
      parentMass (B+1) (M-(B+1)+1) d w P (j/2+2^B) := by
  unfold pushNat parentMass
  rw [←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have hv := (mem_runSet.mp ha).1
  change (if runStep (B+1) M K s a false=some (j,0) then _ else 0)
    +(if runStep (B+1) M K s a true=some (j,0) then _ else 0) = _
  simp only [runStep_nonext_preimages hv hj hn]
  have hbits : j%2=0 ∨ j%2=1 := by omega
  have hneq : j/2≠j/2+2^B := by
    have hh : 0<(2:ℕ)^B := by positivity
    omega
  by_cases hp₀ : a.1=j/2
  · have hp₁ : a.1≠j/2+2^B := hp₀ ▸ hneq
    rcases hbits with h|h <;> simp [hp₀,hp₁,h]
  · by_cases hp₁ : a.1=j/2+2^B
    · rcases hbits with h|h <;> simp [hp₀,hp₁,h]
    · simp [hp₀,hp₁]

theorem parentMass_regular {B R d p : ℕ} (hp : p<2^B) (hn : ¬isExtreme B p)
    (w P : RunState→ℕ) :
    parentMass B R d w P p = ceilDiv (w (p,0)*P (p,0)) d := by
  unfold parentMass
  have hmem : (p,0)∈runSet B R :=
    mem_runSet.mpr ⟨hp,Nat.zero_le _,fun _ => rfl⟩
  calc
    _ = ∑ a ∈ runSet B R, if a=(p,0) then ceilDiv (w a*P a) d else 0 := by
      apply sum_congr rfl
      intro v hv
      have ht : v.1=p ↔ v=(p,0) := by
        constructor
        · intro he
          have hr := (mem_runSet.mp hv).2.2 (by rwa [he])
          exact Prod.ext he hr
        · intro he; exact congrArg Prod.fst he
      simp only [ht]
    _ = _ := by simp [hmem]

theorem parentMass_extreme {B R d p : ℕ} (hp : p<2^B) (hn : isExtreme B p)
    (w P : RunState→ℕ) :
    parentMass B R d w P p = ∑ r∈range (R+1), ceilDiv (w (p,r)*P (p,r)) d := by
  let I := (range (R+1)).image (fun r => (p,r))
  have hsub : I⊆runSet B R := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact mem_runSet.mpr ⟨hp,(Nat.lt_succ_iff.mp (mem_range.mp hr)),fun h => (h hn).elim⟩
  unfold parentMass
  rw [←sum_subset hsub]
  · unfold I
    rw [sum_image]
    · simp
    · intro x hx y hy he
      exact congrArg Prod.snd he
  · intro a ha hna
    have hpa : a.1≠p := by
      intro he
      apply hna
      refine mem_image.mpr ⟨a.2,mem_range.mpr (Nat.lt_succ_iff.mpr (mem_runSet.mp ha).2.1),?_⟩
      exact Prod.ext he.symm rfl
    simp [hpa]

#print axioms push_regular
#print axioms parentMass_extreme

def edgeMass (R d K s : ℕ) (w P : RunState→ℕ) (p k : ℕ) : ℕ :=
  ∑ r∈range (R+1), if ¬(r+1=R ∧ s+2-R≤K) ∧ k=min R (r+1)
    then ceilDiv (w (p,r)*P (p,r)) d else 0

private theorem edge_mass_fiber {B R d K s p k : ℕ}
    (hp : p<2^B) (he : isExtreme B p) (w P : RunState→ℕ) :
    (∑ a∈runSet B R, if a.1=p ∧ ¬(a.2+1=R ∧ s+2-R≤K) ∧ k=min R (a.2+1)
        then ceilDiv (w a*P a) d else 0) = edgeMass R d K s w P p k := by
  unfold edgeMass
  let I := (range (R+1)).image (fun r => (p,r))
  have hsub : I⊆runSet B R := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    exact mem_runSet.mpr ⟨hp,Nat.lt_succ_iff.mp (mem_range.mp hr),fun h => (h he).elim⟩
  rw [←sum_subset hsub]
  · unfold I
    rw [sum_image]
    · simp
    · intro r hr t ht hrt; exact congrArg Prod.snd hrt
  · intro a ha hn
    have h : a.1≠p := by
      intro he
      apply hn
      refine mem_image.mpr ⟨a.2,mem_range.mpr (Nat.lt_succ_iff.mpr (mem_runSet.mp ha).2.1),?_⟩
      exact Prod.ext he.symm rfl
    simp [h]

theorem push_left_edge {B M K s k : ℕ} (d : ℕ) (w P : RunState→ℕ) :
    let R := M-(B+1)+1
    pushNat d (runSet (B+1) R) (stepGuard (B+1) M K s) w P (0,k) =
      edgeMass R d K s w P 0 k + (if k=1 then parentMass (B+1) R d w P (2^B) else 0) := by
  intro R
  unfold pushNat
  rw [←edge_mass_fiber (B:=B+1) (by positivity : 0<2^(B+1)) (Or.inl rfl)]
  have hm : (if k=1 then parentMass (B+1) R d w P (2^B) else 0) =
      ∑ a∈runSet (B+1) R, if (a.1=2^B ∧ k=1) then ceilDiv (w a*P a) d else 0 := by
    by_cases h : k=1 <;> simp [h,parentMass]
  rw [hm,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have hp := (mem_runSet.mp ha).1
  rcases a with ⟨p,r⟩
  simp only [stepGuard,runStep_zero_preimages hp,Bool.false_eq_true,Bool.true_eq_false, false_and,ite_false,
    and_true,true_and,add_zero,Prod.fst,Prod.snd]
  by_cases h : p=0
  · subst p
    have h' : (0:ℕ)≠2^B := by positivity
    simp only [R,h',false_and,or_false,ite_false,add_zero,eq_self,true_and]
  · simp only [R,h,false_and,false_or,ite_false,zero_add]

theorem push_right_edge {B M K s k : ℕ} (d : ℕ) (w P : RunState→ℕ) :
    let N := (2:ℕ)^(B+1)
    let H := (2:ℕ)^B
    let R := M-(B+1)+1
    pushNat d (runSet (B+1) R) (stepGuard (B+1) M K s) w P (N-1,k) =
      edgeMass R d K s w P (N-1) k + (if k=1 then parentMass (B+1) R d w P (H-1) else 0) := by
  intro N H R
  have hNH : N=2*H := by unfold N H; rw [pow_succ,mul_comm]
  have hH : 0<H := by unfold H; positivity
  have hN : N-1<2^(B+1) := by change N-1<N; omega
  unfold pushNat
  rw [←edge_mass_fiber (B:=B+1) hN (Or.inr rfl)]
  have hm : (if k=1 then parentMass (B+1) R d w P (H-1) else 0) =
      ∑ a∈runSet (B+1) R, if (a.1=H-1 ∧ k=1) then ceilDiv (w a*P a) d else 0 := by
    by_cases h : k=1 <;> simp [h,parentMass]
  rw [hm,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have hp := (mem_runSet.mp ha).1
  rcases a with ⟨p,r⟩
  have no : ¬runStep (B+1) M K s (p,r) false=some (N-1,k) := by
    intro hn
    have hh := (runStep_last_preimages (M:=M) (K:=K) (s:=s) (r:=r) (k:=k) (b:=false) hp).mp hn
    cases hh.1
  have yes : runStep (B+1) M K s (p,r) true=some (N-1,k) ↔
      (p=N-1 ∧ ¬(r+1=R ∧ s+2-R≤K) ∧ k=min R (r+1)) ∨ p=H-1 ∧ k=1 := by
    have h := runStep_last_preimages (M:=M) (K:=K) (s:=s) (r:=r) (k:=k) (b:=true) hp
    exact ⟨fun x => (h.mp x).2,fun x => h.mpr ⟨rfl,x⟩⟩
  simp only [stepGuard,no,ite_false,zero_add,yes,Prod.fst,Prod.snd]
  by_cases h : p=N-1
  · have h' : N-1≠H-1 := by omega
    simp only [h,h',eq_self,true_and,false_and,or_false,ite_false,add_zero]
  · simp only [h,false_and,false_or,ite_false,zero_add]

#print axioms push_left_edge
#print axioms push_right_edge
end
end GBLinnikGatedForward
