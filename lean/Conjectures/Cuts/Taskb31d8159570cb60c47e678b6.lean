import Mathlib
import Conjectures.Cuts.Task6714f23562a7153bc9829e85

/-!
# Mixed triple sums in regular residue classes

Square-modulus Taylor congruences force first moments to agree inside one
regular class. This uses the project's equal-coordinate-sum bound by SaladDay,
contribution 5350. A finite Cauchy inequality and two symmetrizations control
the mixed sixth moment. Summing paired residues costs only the six permutations.

The cubic examples determine the modulus sharply. All primes at least 1024
have a regular class with the minimum nonzero gap at quadratic ambient scale.
A separate Pell family keeps the residue fixed at one.
-/

namespace Conjectures.Goldbach.CongruenceEnergy

open Finset Classical

abbrev Triple := ℕ × ℕ × ℕ

def box (A B C : Finset ℕ) : Finset Triple := A ×ˢ (B ×ˢ C)

def total (w : ℕ → ℤ) (x : Triple) := w x.1+w x.2.1+w x.2.2
def signedSum (w : ℕ → ℤ) (x : Triple) := w x.1-w x.2.1+w x.2.2

def cross {α β : Type*} (X : Finset α) (Y : Finset β) (f : α → ℤ) (g : β → ℤ) : ℕ :=
  ((X ×ˢ Y).filter (fun z => f z.1=g z.2)).card

def energy (w : ℕ → ℤ) (A B C : Finset ℕ) :=
  cross (box A B C) (box A B C) (total w) (total w)

private theorem fiber_sum {α β : Type*} (X : Finset α) (Y : Finset β) (f : α → ℤ) (g : β → ℤ)
    (S : Finset ℤ) (hf : ∀ a ∈ X,f a ∈ S) :
    cross X Y f g = ∑ k ∈ S,(X.filter (fun a => f a=k)).card*(Y.filter (fun b => g b=k)).card := by
  classical
  let E := (X ×ˢ Y).filter (fun z => f z.1=g z.2)
  let key := fun z : α × β => f z.1
  have he : E.filter (fun z => key z ∈ S)=E :=
    filter_true_of_mem (fun z hz => hf z.1 (mem_product.mp (mem_filter.mp hz).1).1)
  change E.card = _
  rw [←show (E.filter (fun z => key z ∈ S)).card=E.card from congrArg card he,
    ←sum_card_fiberwise_eq_card_filter]
  apply sum_congr rfl
  intro k _
  rw [←card_product]
  apply congrArg card
  ext z
  simp only [E,key,mem_filter,mem_product]
  exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.1.2,h.1.2.symm.trans h.2⟩,
    fun h => ⟨⟨⟨h.1.1,h.2.1⟩,h.1.2.trans h.2.2.symm⟩,h.1.2⟩⟩

theorem cross_sq {α β : Type*} (X : Finset α) (Y : Finset β) (f : α → ℤ) (g : β → ℤ) :
    cross X Y f g ^ 2 ≤ cross X X f f * cross Y Y g g := by
  classical
  let S := X.image f ∪ Y.image g
  have hf (a) (ha : a ∈ X) : f a ∈ S := mem_union_left _ (mem_image_of_mem _ ha)
  have hg (a) (ha : a ∈ Y) : g a ∈ S := mem_union_right _ (mem_image_of_mem _ ha)
  rw [fiber_sum X Y f g S hf,fiber_sum X X f f S hf,fiber_sum Y Y g g S hg]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq S
    (fun k => (X.filter (fun a => f a=k)).card) (fun k => (Y.filter (fun b => g b=k)).card)

private theorem mem_criteria (U V W X Y Z : Finset ℕ) (f g : Triple → ℤ) (k : Triple × Triple) :
    k ∈ ((box U V W ×ˢ box X Y Z).filter (fun z => f z.1=g z.2)) ↔
    ((k.1.1∈U ∧ k.1.2.1∈V ∧ k.1.2.2∈W) ∧ (k.2.1∈X ∧ k.2.2.1∈Y ∧ k.2.2.2∈Z)) ∧ f k.1=g k.2 := by
  simp only [mem_filter,box,mem_product]

/-- Exchange coordinates between the two sides of an additive equation. -/
private theorem mixed_signed (w : ℕ → ℤ) (A B C : Finset ℕ) :
    energy w A B C = cross (box A A C) (box B B C) (signedSum w) (signedSum w) := by
  classical
  unfold energy cross
  refine card_bij' (fun z _ => ((z.1.1,z.2.1,z.1.2.2),(z.2.2.1,z.1.2.1,z.2.2.2)))
    (fun z _ => ((z.1.1,z.2.2.1,z.1.2.2),(z.1.2.1,z.2.1,z.2.2.2))) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro z hz
    rw [mem_criteria] at hz ⊢
    dsimp only [total] at hz
    dsimp only [signedSum]
    exact ⟨⟨⟨hz.1.1.1,hz.1.2.1,hz.1.1.2.2⟩,hz.1.2.2.1,hz.1.1.2.1,hz.1.2.2.2⟩,by linarith only [hz.2]⟩
  · intro z hz
    rw [mem_criteria] at hz ⊢
    dsimp only [signedSum] at hz
    dsimp only [total]
    exact ⟨⟨⟨hz.1.1.1,hz.1.2.2.1,hz.1.1.2.2⟩,hz.1.1.2.1,hz.1.2.1,hz.1.2.2.2⟩,by linarith only [hz.2]⟩

private theorem swap_last (w : ℕ → ℤ) (A B C : Finset ℕ) : energy w A B C=energy w A C B := by
  classical
  let s := fun x : Triple => (x.1,x.2.2,x.2.1)
  unfold energy cross
  refine card_bij' (fun z _ => (s z.1,s z.2)) (fun z _ => (s z.1,s z.2)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  all_goals
    intro z hz
    rw [mem_criteria] at hz ⊢
    dsimp only [s,total] at *
    exact ⟨⟨⟨hz.1.1.1,hz.1.1.2.2,hz.1.1.2.1⟩,hz.1.2.1,hz.1.2.2.2,hz.1.2.2.1⟩,by linarith only [hz.2]⟩

private theorem mixed_sq (w : ℕ → ℤ) (A B C : Finset ℕ) :
    energy w A B C ^ 2 ≤ energy w A A C * energy w B B C := by
  simpa only [mixed_signed] using cross_sq (box A A C) (box B B C) (signedSum w) (signedSum w)

private theorem repeat_bound (w : ℕ → ℤ) (A C : Finset ℕ) :
    energy w A A C ^3 ≤ energy w A A A ^2 * energy w C C C := by
  let X := energy w A A C
  let Y := energy w C C A
  let a := energy w A A A
  let c := energy w C C C
  have hx : X^2 ≤ a*Y := by simpa only [←swap_last w A A C] using mixed_sq w A C A
  have hy : Y^2 ≤ c*X := by simpa only [←swap_last w C C A] using mixed_sq w C A C
  change X^3 ≤ a^2*c
  by_cases h : X=0
  · simp [h]
  · apply Nat.le_of_mul_le_mul_right (c:=X) _ (Nat.pos_of_ne_zero h)
    calc
      X^3*X = (X^2)^2 := by ring
      _ ≤ (a*Y)^2 := Nat.pow_le_pow_left hx 2
      _ ≤ a^2*(c*X) := by rw [mul_pow]; gcongr
      _ = _ := by ring

/-- Discrete Holder for the sixth moment, with no separation or periodicity hypothesis. -/
theorem mixed_cube (w : ℕ → ℤ) (A B C : Finset ℕ) :
    energy w A B C ^3 ≤ energy w A A A * energy w B B B * energy w C C C := by
  have h := mixed_sq w A B C
  have hA := repeat_bound w A C
  have hB := repeat_bound w B C
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  calc
    (energy w A B C ^3)^2 = (energy w A B C ^2)^3 := by ring
    _ ≤ (energy w A A C * energy w B B C)^3 := Nat.pow_le_pow_left h 3
    _ ≤ (energy w A A A ^2 * energy w C C C) * (energy w B B B ^2 * energy w C C C) := by
      rw [mul_pow]; gcongr
    _ = _ := by ring

end Conjectures.Goldbach.CongruenceEnergy

namespace Conjectures.Goldbach.ModularTriples

open Polynomial Finset Classical

private theorem taylor_remainder (P : Polynomial ℤ) (r q x : ℤ) (h : q ∣ x-r) :
    q^2 ∣ P.eval x-P.derivative.eval r*(x-r)-P.eval r := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨a,ha⟩ := P.exists_mul_sq_add_linear_part_eq_eval_add r (x-r)
  rw [show r+(x-r)=x by ring] at ha
  refine ⟨a*k^2,?_⟩
  calc
    _ = a*(x-r)^2 := by linarith only [ha]
    _ = _ := by rw [hk]; ring

/-- A single collision in one residue class lifts the first-moment constraint to the square modulus. -/
theorem weighted_gap {ι : Type*} [Fintype ι] (P : Polynomial ℤ) (r q : ℤ) (u v : ι → ℤ)
    (hu : ∀ i,q ∣ u i-r) (hv : ∀ i,q ∣ v i-r)
    (eqn : (∑ i,P.eval (u i))=(∑ i,P.eval (v i))) :
    q^2 ∣ P.derivative.eval r*((∑ i,u i)-(∑ i,v i)) := by
  let rem := fun x => P.eval x-P.derivative.eval r*(x-r)-P.eval r
  have h : q^2 ∣ (∑ i,rem (u i))-(∑ i,rem (v i)) :=
    dvd_sub (Finset.dvd_sum (fun i _ => taylor_remainder P r q _ (hu i)))
      (Finset.dvd_sum (fun i _ => taylor_remainder P r q _ (hv i)))
  have e : (∑ i,rem (u i))-(∑ i,rem (v i)) =
      -(P.derivative.eval r*((∑ i,u i)-(∑ i,v i))) := by
    simp only [rem,Finset.sum_sub_distrib,←Finset.mul_sum,eqn]
    ring
  rw [e,dvd_neg] at h
  exact h

theorem square_gap {ι : Type*} [Fintype ι] (P : Polynomial ℤ) (r q : ℤ) (u v : ι → ℤ)
    (hr : IsCoprime q (P.derivative.eval r))
    (hu : ∀ i,q ∣ u i-r) (hv : ∀ i,q ∣ v i-r)
    (eqn : (∑ i,P.eval (u i))=(∑ i,P.eval (v i))) : q^2 ∣ (∑ i,u i)-(∑ i,v i) :=
  hr.pow_left.dvd_of_dvd_mul_left (weighted_gap P r q u v hu hv eqn)

private theorem small_multiple {q z : ℤ} (hd : q ∣ z) (hm : |z|<q) : z=0 := by
  by_contra hn
  have ab : q ∣ |z| := by
    rcases abs_choice z with h|h <;> rw [h]
    · exact hd
    · exact dvd_neg.mpr hd
  exact (Int.le_of_dvd (abs_pos.mpr hn) ab).not_gt hm

/-- On a nonsingular progression with square modulus beyond three times the width,
a polynomial collision has the same ordinary coordinate sum. -/
theorem first_moment (P : Polynomial ℤ) (r q H W : ℤ) (u v : Fin 3 → ℤ)
    (hr : IsCoprime q (P.derivative.eval r))
    (hu : ∀ i,q ∣ u i-r) (hv : ∀ i,q ∣ v i-r)
    (bu : ∀ i,H≤u i ∧ u i≤H+W) (bv : ∀ i,H≤v i ∧ v i≤H+W) (hq : 3*W < q^2)
    (eqn : (∑ i,P.eval (u i))=(∑ i,P.eval (v i))) : (∑ i,u i)=(∑ i,v i) := by
  apply sub_eq_zero.mp
  apply small_multiple (square_gap P r q u v hr hu hv eqn)
  rw [abs_lt]
  simp only [Fin.sum_univ_three]
  constructor <;> linarith only [hq,(bu 0).1,(bu 1).1,(bu 2).1,(bu 0).2,(bu 1).2,(bu 2).2,
    (bv 0).1,(bv 1).1,(bv 2).1,(bv 0).2,(bv 1).2,(bv 2).2]

end Conjectures.Goldbach.ModularTriples

namespace Conjectures.Goldbach.ResidueCount
open Finset Classical CongruenceEnergy
open Conjectures.Cuts.Task6714f23562a7153bc9829e85_aux

private theorem equal_sum_energy(P : Polynomial ℤ) (hd : 2 ≤ P.natDegree) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ((univ.filter (fun z : (Fin 3 → ↥A) × (Fin 3 → ↥A) => Good P A z)).card:ℝ) ≤
        C*(M:ℝ)^ε*(A.card:ℝ)^3 := by
  classical
  obtain ⟨D,hD,hτ⟩ := tau_bound P hd ε hε
  refine ⟨2*(P.natDegree:ℝ)*D+((P.natDegree:ℝ)+1)^2,by positivity,?_⟩
  intro M hM A hA
  have sum_bound : (∑ k : ↥A × ↥A × ↥A, ((kN P A k).natAbs.divisors.card:ℝ)) ≤
      (A.card:ℝ)^3*(D*(M:ℝ)^ε) := by
    calc
      _ ≤ ∑ _k : ↥A × ↥A × ↥A,D*(M:ℝ)^ε := sum_le_sum fun k _ => hτ M hM A hA k
      _ = _ := by
        simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_coe,nsmul_eq_mul]
        push_cast; ring
  have hG := Nat.cast_le (α:=ℝ) |>.mpr (card_good P A hd)
  push_cast at hG
  have hMε : 1 ≤ (M:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) hε.le
  have main := mul_le_mul_of_nonneg_left sum_bound (show 0 ≤ 2*(P.natDegree:ℝ) by positivity)
  have extra := mul_le_mul_of_nonneg_left hMε (show 0 ≤ ((P.natDegree:ℝ)+1)^2*(A.card:ℝ)^3 by positivity)
  linarith only [hG,main,extra]

def row (t : Triple) : Fin 3 → ℕ := ![t.1,t.2.1,t.2.2]
def triple (f : Fin 3 → ℕ) : Triple := (f 0,f 1,f 2)

private theorem row_mem (A : Finset ℕ) (t : Triple) (ht : t∈box A A A) (i : Fin 3) : row t i∈A := by
  have h := mem_product.mp ht
  have h' := mem_product.mp h.2
  fin_cases i
  · exact h.1
  · exact h'.1
  · exact h'.2

private theorem homogeneous_le_good (P : Polynomial ℤ) (M q r : ℕ) (V : Finset ℕ)
    (hV : V ⊆ Icc 1 M) (hr : IsCoprime (q:ℤ) (P.derivative.eval (r:ℤ)))
    (hc : ∀ x∈V,x % q = r % q) (hq : 3*M < q^2) :
    energy (fun x : ℕ => P.eval (x:ℤ)) V V V ≤
    (univ.filter (fun z : (Fin 3 → ↥V) × (Fin 3 → ↥V) => Good P V z)).card := by
  classical
  let w := fun x : ℕ => P.eval (x:ℤ)
  let E := (box V V V ×ˢ box V V V).filter (fun z => total w z.1=total w z.2)
  let G := univ.filter (fun z : (Fin 3 → ↥V) × (Fin 3 → ↥V) => Good P V z)
  let mk (t : Triple) (ht : t ∈ box V V V) (i : Fin 3) : ↥V := ⟨row t i,row_mem V t ht i⟩
  let left (z : ↥E) := mk z.val.1 (mem_product.mp (mem_filter.mp z.property).1).1
  let right (z : ↥E) := mk z.val.2 (mem_product.mp (mem_filter.mp z.property).1).2
  have agree (x : ↥V) : (q:ℤ) ∣ ((x:ℕ):ℤ)-(r:ℤ) := Nat.modEq_iff_dvd.mp
    (show r ≡ (x:ℕ) [MOD q] from (hc x x.property).symm)
  have bounds (x : ↥V) : 0≤((x:ℕ):ℤ) ∧ ((x:ℕ):ℤ)≤0+(M:ℤ) := by
    obtain ⟨_,hi⟩ := mem_Icc.mp (hV x.property)
    exact ⟨by positivity,by exact_mod_cast (show (x:ℕ)≤0+M by omega)⟩
  have member (z : ↥E) : (left z,right z)∈G := by
    have he := (mem_filter.mp z.property).2
    have eqn : psum P V (left z)=psum P V (right z) := by
      simp only [psum,Fin.sum_univ_three]
      exact he
    have lin := ModularTriples.first_moment P r q 0 M (fun i => ((left z i:ℕ):ℤ))
      (fun i => ((right z i:ℕ):ℤ)) hr (fun i => agree _) (fun i => agree _)
      (fun i => bounds _) (fun i => bounds _) (by exact_mod_cast hq) eqn
    apply mem_filter.mpr
    refine ⟨mem_univ _,eqn,?_⟩
    exact_mod_cast lin
  let f (z : ↥E) : ↥G := ⟨(left z,right z),member z⟩
  have hj : Function.Injective f := by
    intro z y he
    have h := congrArg (fun k : ↥G =>
      (triple (fun i => (k.val.1 i:ℕ)),triple (fun i => (k.val.2 i:ℕ)))) he
    exact Subtype.ext (show z.val=y.val from h)
  change E.card≤G.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hj

private theorem box_mass (I : Finset ℕ) (b : ℕ → ℝ) :
    (∑ x ∈ CongruenceEnergy.box I I I,b x.1*b x.2.1*b x.2.2)=(∑ i∈I,b i)^3 := by
  change (∑ x ∈ I ×ˢ (I ×ˢ I),b x.1*b x.2.1*b x.2.2)=(∑ i∈I,b i)^3
  simp only [Finset.sum_product,←Finset.mul_sum,←Finset.sum_mul]
  ring

end Conjectures.Goldbach.ResidueCount

namespace Conjectures.Goldbach.ResidueCount
open Finset Classical CongruenceEnergy
open Conjectures.Cuts.Task6714f23562a7153bc9829e85_aux

private theorem triple_injective : Function.Injective triple := by
  intro a b e
  funext i
  fin_cases i
  · exact congrArg Prod.fst e
  · exact congrArg (fun t : Triple => t.2.1) e
  · exact congrArg (fun t : Triple => t.2.2) e

def cell (A : Finset ℕ) (q r : ℕ) := A.filter (fun x => x % q=r)

private theorem fixed_block (P : Polynomial ℤ) (M q : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 M)
    (hq : 3*M<q^2) (K : ℝ) (hk : 0 ≤ K)
    (zeroBound : ∀ V ⊆ Icc 1 M, ((univ.filter (fun z : (Fin 3 → ↥V) × (Fin 3 → ↥V) =>
      Good P V z)).card:ℝ) ≤ K*(V.card:ℝ)^3)
    (t : Triple) (σ : Equiv.Perm (Fin 3)) (U : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)))
    (hU : ∀ z∈U, psum P A z.1=psum P A z.2 ∧
      (∀ i, IsCoprime (q:ℤ) (P.derivative.eval ((z.1 i:ℕ):ℤ))) ∧
      (∀ i,(z.1 i:ℕ) % q=row t i) ∧ (∀ i,(z.2 (σ i):ℕ) % q=row t i)) :
    (U.card:ℝ) ≤ K*((cell A q t.1).card:ℝ)*(cell A q t.2.1).card*(cell A q t.2.2).card := by
  classical
  let w := fun x : ℕ => P.eval (x:ℤ)
  let V := fun i => cell A q (row t i)
  by_cases non : U.Nonempty
  · obtain ⟨u,hu⟩ := non
    have mono (i : Fin 3) : (energy w (V i) (V i) (V i):ℝ) ≤ K*((V i).card:ℝ)^3 := by
      have sub : V i⊆Icc 1 M := (filter_subset _ _).trans hA
      have reg := (hU u hu).2.1 i
      have hc (x) (h : x∈V i) : x % q=(u.1 i:ℕ) % q := (mem_filter.mp h).2.trans ((hU u hu).2.2.1 i).symm
      have raw := homogeneous_le_good P M q (u.1 i:ℕ) (V i) sub reg hc hq
      exact (Nat.cast_le (α:=ℝ) |>.mpr raw).trans (zeroBound (V i) sub)
    let B := box (V 0) (V 1) (V 2)
    let E := (B ×ˢ B).filter (fun z => total w z.1=total w z.2)
    let f := fun z : (Fin 3 → ↥A) × (Fin 3 → ↥A) =>
      (triple (fun i => (z.1 i:ℕ)),triple (fun i => (z.2 (σ i):ℕ)))
    have maps (z) (hz : z∈U) : f z∈E := by
      obtain ⟨he,_,hleft,hright⟩ := hU z hz
      have h1 (i : Fin 3) : (z.1 i:ℕ)∈V i := mem_filter.mpr ⟨(z.1 i).property,hleft i⟩
      have h2 (i : Fin 3) : (z.2 (σ i):ℕ)∈V i := mem_filter.mpr ⟨(z.2 (σ i)).property,hright i⟩
      have hsum := he.trans (Equiv.sum_comp σ (fun i => w (z.2 i:ℕ))).symm
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨h1 0,mem_product.mpr ⟨h1 1,h1 2⟩⟩,
        mem_product.mpr ⟨h2 0,mem_product.mpr ⟨h2 1,h2 2⟩⟩⟩,?_⟩
      simpa only [f,triple,total,psum,Fin.sum_univ_three,w] using hsum
    have inj : Function.Injective f := by
      intro z y e
      have a : (fun i => (z.1 i:ℕ))=(fun i => (y.1 i:ℕ)) := triple_injective (congrArg Prod.fst e)
      have b : (fun i => (z.2 (σ i):ℕ))=(fun i => (y.2 (σ i):ℕ)) := triple_injective (congrArg Prod.snd e)
      apply Prod.ext
      · funext i; exact Subtype.ext (congrFun a i)
      · funext i; obtain ⟨j,rfl⟩ := σ.surjective i; exact Subtype.ext (congrFun b j)
    have count : U.card ≤ E.card := card_le_card_of_injOn f maps inj.injOn
    have mix := Nat.cast_le (α:=ℝ) |>.mpr (mixed_cube w (V 0) (V 1) (V 2))
    push_cast at mix
    have mixed : (energy w (V 0) (V 1) (V 2):ℝ) ≤ K*((V 0).card:ℝ)*(V 1).card*(V 2).card := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
      calc
        _ ≤ _ := mix
        _ ≤ (K*((V 0).card:ℝ)^3)*(K*((V 1).card:ℝ)^3)*(K*((V 2).card:ℝ)^3) :=
          mul_le_mul (mul_le_mul (mono 0) (mono 1) (by positivity) (by positivity)) (mono 2) (by positivity) (by positivity)
        _ = _ := by ring
    exact (Nat.cast_le (α:=ℝ) |>.mpr count).trans mixed
  · rw [Finset.not_nonempty_iff_eq_empty.mp non]
    simp only [card_empty,Nat.cast_zero]
    positivity

end Conjectures.Goldbach.ResidueCount

namespace Conjectures.Goldbach.ResidueCount
open Finset Classical CongruenceEnergy
open Conjectures.Cuts.Task6714f23562a7153bc9829e85_aux

theorem regular_matched (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, 2≤M → ∀ A ⊆ Icc 1 M, ∀ q : ℕ, 3*M<q^2 →
    ∀ U : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)), (∀ z∈U,
      psum P A z.1=psum P A z.2 ∧ (∀ i,IsCoprime (q:ℤ) (P.derivative.eval ((z.1 i:ℕ):ℤ))) ∧
      ∃ σ : Equiv.Perm (Fin 3),∀ i,(z.1 i:ℕ) % q=(z.2 (σ i):ℕ) % q) →
    (U.card:ℝ) ≤ C*(M:ℝ)^ε*(A.card:ℝ)^3 := by
  classical
  obtain ⟨D,hD,zeroBound⟩ := equal_sum_energy P hd ε hε
  refine ⟨6*D,by positivity,?_⟩
  intro M hM A hA q hq U hU
  have qpos : 0<q := by
    by_contra! hn
    have eq : q=0 := by omega
    rw [eq] at hq
    omega
  let K := D*(M:ℝ)^ε
  have hK : 0≤K := by dsimp [K]; positivity
  let I := range q
  let perm (z : (Fin 3 → ↥A) × (Fin 3 → ↥A)) : Equiv.Perm (Fin 3) :=
    if h : z∈U then ((hU z h).2.2).choose else 1
  have ps (z) (hz : z∈U) (i) : (z.1 i:ℕ) % q=(z.2 (perm z i):ℕ) % q := by
    dsimp only [perm]
    rw [dite_eq_left hz]
    exact ((hU z hz).2.2).choose_spec i
  let tag (z : (Fin 3 → ↥A) × (Fin 3 → ↥A)) :=
    (perm z,triple (fun i => (z.1 i:ℕ) % q))
  let T := (univ : Finset (Equiv.Perm (Fin 3))) ×ˢ box I I I
  let b (r : ℕ) : ℝ := (cell A q r).card
  have inside (z) (_hz : z∈U) : tag z∈T := by
    have h (i : Fin 3) : (z.1 i:ℕ) % q∈I := mem_range.mpr (Nat.mod_lt _ qpos)
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨h 0,mem_product.mpr ⟨h 1,h 2⟩⟩⟩
  have localBound (k : Equiv.Perm (Fin 3) × Triple) :
      ((U.filter (fun z => tag z=k)).card:ℝ) ≤ K*b k.2.1*b k.2.2.1*b k.2.2.2 := by
    apply fixed_block P M q A hA hq K hK (zeroBound M hM) k.2 k.1
    intro z hz
    obtain ⟨hz,e⟩ := mem_filter.mp hz
    have ep : perm z=k.1 := congrArg Prod.fst e
    have er : triple (fun i => (z.1 i:ℕ) % q)=k.2 := congrArg Prod.snd e
    have h1 (i : Fin 3) : (z.1 i:ℕ) % q=row k.2 i := by rw [←er]; fin_cases i <;> rfl
    refine ⟨(hU z hz).1,(hU z hz).2.1,h1,?_⟩
    intro i
    rw [←ep,←ps z hz i,h1]
  have full : U.filter (fun z => tag z ∈ T)=U := filter_true_of_mem inside
  have part : ∑ k ∈ T,(U.filter (fun z => tag z=k)).card=U.card := by
    rw [sum_card_fiberwise_eq_card_filter,full]
  have allR : A.filter (fun x => x % q∈I)=A := filter_true_of_mem fun x _ => mem_range.mpr (Nat.mod_lt _ qpos)
  have partR : ∑ r∈I,(cell A q r).card=A.card := by
    unfold cell
    rw [sum_card_fiberwise_eq_card_filter,allR]
  have mass : ∑ r∈I,b r=(A.card:ℝ) := by dsimp only [b]; exact_mod_cast partR
  have cube : (∑ t∈box I I I,K*b t.1*b t.2.1*b t.2.2)=K*(A.card:ℝ)^3 := by
    simp_rw [mul_assoc]
    rw [←Finset.mul_sum]
    simpa only [mul_assoc,mass] using congrArg (fun x => K*x) (box_mass I b)
  calc
    (U.card:ℝ) = ∑ k∈T,((U.filter (fun z => tag z=k)).card:ℝ) := by exact_mod_cast part.symm
    _ ≤ ∑ k∈T,K*b k.2.1*b k.2.2.1*b k.2.2.2 := sum_le_sum (fun k _ => localBound k)
    _ = _ := by
      dsimp only [T]
      rw [sum_product]
      simp only [cube,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      norm_num [K,Nat.factorial]
      ring

end Conjectures.Goldbach.ResidueCount


namespace Conjectures.Goldbach.ModularTriples
open Finset Polynomial

theorem least_cubic_modulus (q r : ℤ) (u v : Fin 3 → ℤ)
    (h6 : IsCoprime (6:ℤ) q) (hr : IsCoprime q (3*r^2))
    (hu : ∀ i,q ∣ u i-r) (hv : ∀ i,q ∣ v i-r)
    (eqn : (∑ i,(u i)^3)=(∑ i,(v i)^3)) : 6*q^2 ∣ (∑ i,u i)-(∑ i,v i) := by
  apply h6.pow_right.mul_dvd
  · have small : ∀ a : ZMod 6,a^3=a := by decide
    have cong (z : Fin 3 → ℤ) : ((∑ i,(z i)^3:ℤ):ZMod 6)=((∑ i,z i:ℤ):ZMod 6) := by
      simp only [Int.cast_sum,Int.cast_pow,small]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp
    rw [Int.cast_sub,←cong u,←cong v,eqn,sub_self]
  · apply square_gap ((X:Polynomial ℤ)^3) r q u v _ hu hv
    · simpa only [eval_pow,eval_X] using eqn
    · simpa [derivative_X_pow] using hr

/-- The same rigidity fails in the singular zero class for every sufficiently large modulus. -/
theorem singular_zero_class (q : ℤ) (hq : 87<q) :
    3*(29*q)<q^2 ∧
    (9*q)^3+(29*q)^3+(20*q)^3=(15*q)^3+(23*q)^3+(26*q)^3 ∧
    (15*q+23*q+26*q)-(9*q+29*q+20*q)=6*q ∧ 0<6*q ∧ ¬q^2 ∣ 6*q := by
  have h : 87*q<q^2 := by nlinarith only [mul_pos (show 0<q by omega) (show 0<q-87 by omega)]
  refine ⟨by linarith,by ring,by ring,by omega,?_⟩
  intro d
  have := Int.le_of_dvd (show 0<6*q by omega) d
  omega

end Conjectures.Goldbach.ModularTriples


namespace Conjectures.Goldbach.CubicResidueExamples

/-- One step acts by a unit of norm one on the underlying Pell conic. -/
def step (v : ℤ × ℤ) : ℤ × ℤ :=
  (45601*v.1+6040*v.2+9600,344280*v.1+45601*v.2+72480)

private theorem preserve (q x : ℤ) (hp : x^2=57*q^2+24*q+19) :
    (step (q,x)).2^2=57*(step (q,x)).1^2+24*(step (q,x)).1+19 := by
  dsimp [step]
  linear_combination hp

private theorem grow (q x : ℤ) (hq : 1≤q) (hx : 1≤x) :
    q < (step (q,x)).1 ∧ 1≤(step (q,x)).2 := by
  dsimp [step]; omega

theorem large_parameters (N : ℕ) : ∃ q x : ℤ,
    N<q ∧ 1≤x ∧ q % 6=1 ∧ x^2=57*q^2+24*q+19 := by
  induction N with
  | zero => exact ⟨1,10,by decide,by decide,by decide,by decide⟩
  | succ N ih =>
    obtain ⟨q,x,hq,hx,hm,hp⟩ := ih
    let a := step (q,x)
    let b := step a
    let c := step b
    have ga : q<a.1 ∧ 1≤a.2 := grow q x (by omega) hx
    have gb : a.1<b.1 ∧ 1≤b.2 := grow a.1 a.2 (by omega) ga.2
    have gc : b.1<c.1 ∧ 1≤c.2 := grow b.1 b.2 (by omega) gb.2
    have ha := preserve q x hp
    have hb := preserve a.1 a.2 ha
    have hc := preserve b.1 b.2 hb
    refine ⟨c.1,c.2,?_,gc.2,?_,hc⟩
    · have h1 : q<a.1 := ga.1
      have h2 : a.1<b.1 := gb.1
      omega
    · dsimp [c,b,a,step]
      omega

/-- Six positive distinct integers in one regular class, at ambient scale quadratic in q.
Their first-coordinate sums differ by exactly six times q squared. -/
theorem sharp_cubic_examples (N : ℕ) : ∃ q a b c d e f : ℤ,
    (N:ℤ)<q ∧ q % 6=1 ∧ 0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ f≤29*q^2 ∧
    (∀ t ∈ [a,b,c,d,e,f], q ∣ t-1) ∧
    a^3+f^3+c^3=b^3+d^3+e^3 ∧ (b+d+e)-(a+f+c)=6*q^2 := by
  obtain ⟨q,x,hq,hx,hm,hp⟩ := large_parameters N
  have q1 : 1≤q := by omega
  have q0 : 0<q := by omega
  have q2 : q≤q^2 := by nlinarith only [mul_nonneg (show 0≤q by omega) (show 0≤q-1 by omega)]
  have xmax : x≤10*q := by
    by_contra! h
    have cross := mul_lt_mul_of_pos_right h (show 0<x+10*q by omega)
    nlinarith only [hp,cross,q2,q1]
  have xmin : 6*q+1 < x := by
    by_contra! h
    have cross := mul_le_mul_of_nonneg_right h (show 0≤x+(6*q+1) by omega)
    nlinarith only [hp,cross,q2,q1]
  let H := 12*q^2+6*q+1
  refine ⟨q,H-q*x,H-4*q,H+q,H+4*q,H+q+6*q^2,H+q*x,hq,hm,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [H]; nlinarith only [mul_le_mul_of_nonneg_left xmax q0.le,q2,q1]
  · nlinarith only [mul_lt_mul_of_pos_left xmin q0,q2,q1]
  · omega
  · omega
  · nlinarith only [q2,q1]
  · nlinarith only [mul_lt_mul_of_pos_left xmin q0]
  · dsimp [H]; nlinarith only [mul_le_mul_of_nonneg_left xmax q0.le,q2,q1]
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals dsimp [H]
    · exact ⟨12*q+6-x,by ring⟩
    · exact ⟨12*q+2,by ring⟩
    · exact ⟨12*q+7,by ring⟩
    · exact ⟨12*q+10,by ring⟩
    · exact ⟨18*q+7,by ring⟩
    · exact ⟨12*q+6+x,by ring⟩
  · dsimp [H]
    linear_combination 6*q^2*(12*q^2+6*q+1)*hp
  · ring

end Conjectures.Goldbach.CubicResidueExamples


namespace Conjectures.Goldbach.PrimeResidueExamples

private theorem scale (p : ℕ) (hp : 1024≤p) : ∃ a L : ℤ,
    Even a ∧ L=a^2+3 ∧ 0<L ∧ L<(p:ℤ) ∧ 3*(p:ℤ)≤4*L := by
  let n : ℤ := p.sqrt
  let a := 2*(n/2)-2
  have s0 : 32≤n := by dsimp [n]; exact_mod_cast (Nat.le_sqrt.mpr (show 32*32≤p by omega))
  have lower : n^2≤(p:ℤ) := by dsimp [n]; exact_mod_cast Nat.sqrt_le' p
  have upper : (p:ℤ)<(n+1)^2 := by
    have h : p<(p.sqrt+1)^2 := by simpa only [sq] using Nat.lt_succ_sqrt p
    dsimp [n]; exact_mod_cast h
  have a0 : 29≤a := by dsimp [a]; omega
  have a1 : a+2≤n := by dsimp [a]; omega
  have a2 : n+1≤a+4 := by dsimp [a]; omega
  refine ⟨a,a^2+3,⟨n/2-1,by dsimp [a]; ring⟩,rfl,by positivity,?_,?_⟩
  · nlinarith only [pow_le_pow_left₀ (by omega : 0≤a+2) a1 2,lower,a0]
  · nlinarith only [upper,pow_le_pow_left₀ (by omega : 0≤n+1) a2 2,sq_nonneg (a-25),a0]

/-- Choose an even representative of the split norm congruence away from zero modulo p. -/
private theorem representative (p L a : ℤ) (hp : Prime p) (large : 3<p)
    (hL : 0<L) (hlt : L<p) (evenA : Even a) : ∃ z : ℤ,
    Even z ∧ 16*L≤z ∧ z≤20*L ∧ ¬p ∣ z ∧ L ∣ z+4*p-a*p := by
  obtain ⟨m,hm⟩ := evenA
  let t := (m-2)*p
  let b := t % L
  let z := 2*b+16*L
  have b0 : 0≤b := Int.emod_nonneg _ hL.ne'
  have bL : b<L := Int.emod_lt_of_pos _ hL
  have diff : L ∣ t-b := Int.modEq_iff_dvd.mp (show b ≡ t [ZMOD L] by simp only [b,Int.ModEq,Int.emod_emod])
  obtain ⟨e,he⟩ := diff
  have hz : L ∣ z+4*p-a*p := by
    refine ⟨16-2*e,?_⟩
    dsimp only [z]
    rw [hm]
    dsimp only [t] at he
    linear_combination -2*he
  have no : ¬p ∣ 2*L := by
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · have := Int.le_of_dvd (by decide : 0<(2:ℤ)) h; omega
    · exact hlt.not_ge (Int.le_of_dvd hL h)
  by_cases d : p ∣ z
  · refine ⟨z+2*L,⟨b+9*L,by dsimp [z];ring⟩,by dsimp [z];omega,by dsimp [z];omega,?_,?_⟩
    · intro h; exact no (by simpa only [add_sub_cancel_left] using dvd_sub h d)
    · convert dvd_add hz (show L ∣ 2*L from ⟨2,by ring⟩) using 1; ring
  · exact ⟨z,⟨b+8*L,by dsimp [z];ring⟩,by dsimp [z];omega,by dsimp [z];omega,d,hz⟩

private theorem factors (p a L z : ℤ) (oa : Even a) (op : Odd p) (ez : Even z)
    (eqL : L=a^2+3) (div : L ∣ z+4*p-a*p) :
    ∃ k x y : ℤ, k*L=(z+4*p)^2+3*p^2 ∧ 2*x=k+3*L ∧ 2*y=k-3*L := by
  obtain ⟨v,hv⟩ := div
  have h : z+4*p=a*p+L*v := by linarith
  let k := p^2+2*a*p*v+L*v^2
  have ek : k*L=(z+4*p)^2+3*p^2 := by dsimp only [k]; rw [h,eqL]; ring
  obtain ⟨m,hm⟩ := oa
  have oL : Odd L := ⟨2*m^2+1,by rw [eqL,hm];ring⟩
  obtain ⟨u,hu⟩ := ez
  obtain ⟨v',hv'⟩ := op
  have oN : Odd ((z+4*p)^2+3*p^2) :=
    ⟨2*(u+2*p)^2+6*v'^2+6*v'+1,by rw [hu,hv'];ring⟩
  have ok : k % 2=1 := by
    have t := congrArg (fun x : ℤ => x % 2) ek
    change (k*L) % 2=((z+4*p)^2+3*p^2) % 2 at t
    rw [Int.mul_emod,Int.odd_iff.mp oL,Int.odd_iff.mp oN] at t
    omega
  have l := Int.odd_iff.mp oL
  exact ⟨k,(k+3*L)/2,(k-3*L)/2,ek,by omega,by omega⟩

end Conjectures.Goldbach.PrimeResidueExamples

namespace Conjectures.Goldbach.PrimeResidueExamples

private theorem geometry (q L z k x y : ℤ) (q0 : 0<q) (hL : 0<L) (lq : L<q) (ql : 3*q≤4*L)
    (z1 : 16*L≤z) (z2 : z≤20*L)
    (ek : k*L=(z+4*q)^2+3*q^2) (ex : 2*x=k+3*L) (ey : 2*y=k-3*L) :
    let H := z^2+6*q*z+12*q^2
    0<H-q*x ∧ z+6*q<y ∧ y<x ∧ H+q*x≤1064*q^2 := by
  intro H
  have z0 : 0≤z := by omega
  have zlo : 12*q≤z := by omega
  have zhi : z≤20*q := by omega
  have k0 : 0<k := by
    have e : 0<k*L := by rw [ek]; positivity
    exact pos_of_mul_pos_left e hL.le
  have comp : (2*z+12*q+3*L)*L < k*L := by
    rw [ek]
    calc
      _ ≤ (2*z+15*q)*q := mul_le_mul (by linarith) lq.le hL.le (by positivity)
      _ < _ := by nlinarith only [sq_nonneg z,mul_nonneg z0 q0.le,sq_pos_of_pos q0]
  have ly := (mul_lt_mul_iff_left₀ hL).mp comp
  have qk := mul_le_mul_of_nonneg_right ql k0.le
  have ll := mul_le_mul_of_nonneg_left lq.le q0.le
  have qq := mul_le_mul_of_nonneg_left zlo q0.le
  have pos : q*x<H := by
    dsimp only [H]
    have xx : 6*q*x=3*q*k+9*q*L := by linear_combination 3*q*ex
    nlinarith only [xx,qk,ek,ll,qq,sq_nonneg z,sq_pos_of_pos q0]
  have cap : H≤532*q^2 := by
    dsimp only [H]
    nlinarith only [pow_le_pow_left₀ z0 zhi 2,mul_le_mul_of_nonneg_left zhi q0.le]
  exact ⟨by omega,by omega,by omega,by omega⟩

/-- Every sufficiently large prime has a regular class with the least possible
nonzero cubic first-moment gap attained by distinct positive indices of quadratic size. -/
theorem every_large_prime (p : ℕ) (hp : p.Prime) (large : 1024≤p) :
    ∃ r a b c d e f : ℤ, IsCoprime (p:ℤ) (3*r^2) ∧
    0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ f≤1064*(p:ℤ)^2 ∧
    (∀ t ∈ [a,b,c,d,e,f], (p:ℤ) ∣ t-r) ∧
    a^3+f^3+c^3=b^3+e^3+d^3 ∧ (b+e+d)-(a+f+c)=6*(p:ℤ)^2 := by
  let q : ℤ := p
  have qp : Prime q := Nat.prime_iff_prime_int.mp hp
  have q3 : 3<q := by dsimp [q];exact_mod_cast (show 3<p by omega)
  have q0 : 0<q := by omega
  obtain ⟨a,L,ae,el,hL,lq,ql⟩ := scale p large
  obtain ⟨z,ez,z1,z2,pz,div⟩ := representative q L a qp q3 hL lq ae
  have po : Odd q := by
    obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨(j:ℤ),by dsimp [q];exact_mod_cast hj⟩
  obtain ⟨k,x,y,ek,ex,ey⟩ := factors q a L z ae po ez el div
  let H := z^2+6*q*z+12*q^2
  obtain ⟨pos,ly,xy,cap⟩ := geometry q L z k x y q0 hL lq ql z1 z2 ek ex ey
  have z0 : 0≤z := by omega
  have diff : x^2-y^2=3*(z+4*q)^2+9*q^2 := by
    have d : x-y=3*L := by omega
    have s : x+y=k := by omega
    calc
      _ = (x+y)*(x-y) := by ring
      _ = 3*(k*L) := by rw [s,d];ring
      _ = _ := by rw [ek];ring
  have cop3 : IsCoprime q 3 := qp.coprime_iff_not_dvd.mpr
    (fun h => q3.not_ge (Int.le_of_dvd (by decide : 0<(3:ℤ)) h))
  have rz : IsCoprime q z := qp.coprime_iff_not_dvd.mpr pz
  refine ⟨z^2,H-q*x,H-q*y,H+q*z,H+q*z+6*q^2,H+q*y,H+q*x,
    cop3.mul_right (rz.pow_right.pow_right),pos,?_,?_,?_,?_,?_,cap,?_,?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_left xy q0]
  · have y0 : 0<y := by omega
    nlinarith only [mul_pos q0 y0,mul_nonneg q0.le z0]
  · nlinarith only [sq_pos_of_pos q0]
  · nlinarith only [mul_lt_mul_of_pos_left ly q0]
  · linarith only [mul_lt_mul_of_pos_left xy q0]
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals dsimp only [H]
    · exact ⟨6*z+12*q-x,by ring⟩
    · exact ⟨6*z+12*q-y,by ring⟩
    · exact ⟨7*z+12*q,by ring⟩
    · exact ⟨7*z+18*q,by ring⟩
    · exact ⟨6*z+12*q+y,by ring⟩
    · exact ⟨6*z+12*q+x,by ring⟩
  · dsimp only [H]
    linear_combination 6*q^2*(z^2+6*q*z+12*q^2)*diff
  · ring

end Conjectures.Goldbach.PrimeResidueExamples

theorem Conjectures.Cuts.Taskb31d8159570cb60c47e678b6 :
∀ (x1 : Polynomial ℤ),   (2 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   ∀ (x10 : ℕ),                     (3 : ℕ) * x6 < x10 ^ (2 : ℕ) →                       have x12 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x12 : Fin (3 : ℕ) → ↥x8) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(↑(x12 x13) : ℕ) : ℤ) x1;                       have x13 : (Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8) → Prop := fun (x13 : (Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) => (∀ (x14 : Fin (3 : ℕ)), IsCoprime (↑x10 : ℤ) (Polynomial.eval (↑(↑(x13.1 x14) : ℕ) : ℤ) ((Polynomial.derivative : Polynomial ℤ → Polynomial ℤ) x1))) ∧ ∃ (x14 : Equiv.Perm (Fin (3 : ℕ))), ∀ (x15 : Fin (3 : ℕ)), (↑(x13.1 x15) : ℕ).mod x10 = (↑(x13.2 ((x14 : Fin (3 : ℕ) → Fin (3 : ℕ)) x15)) : ℕ).mod x10;                       ∀ (x14 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8))), (∀ x15 ∈ x14, x12 x15.1 = x12 x15.2 ∧ x13 x15) → (↑x14.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (3 : ℕ) := by
  exact Conjectures.Goldbach.ResidueCount.regular_matched
