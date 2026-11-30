import Mathlib

open scoped BigOperators
open Finset

noncomputable section
namespace TriplePolynomialCollision

def tuples (k : ℕ) (A : Finset ℕ) := Fintype.piFinset (fun _ : Fin k => A)
def value (P : Polynomial ℤ) (k : ℕ) (v : Fin k → ℕ) := ∑ i, P.eval (v i : ℤ)
def collisions (P : Polynomial ℤ) (A : Finset ℕ) :=
  ((tuples 3 A).product (tuples 3 A)).filter (fun z => value P 3 z.1 = value P 3 z.2)
def projection (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : (Fin 2 → ℕ) × (Fin 3 → ℕ) :=
  (fun i => z.1 i.succ, z.2)

theorem value_fiber (P : Polynomial ℤ) (hP : 0 < P.natDegree) (A : Finset ℕ) (v : ℤ) :
    (A.filter (fun x : ℕ => P.eval (x : ℤ) = v)).card ≤ P.natDegree := by
  classical
  let Q := P - Polynomial.C v
  have hdeg : Q.natDegree = P.natDegree := Polynomial.natDegree_sub_C
  have hQ : Q ≠ 0 := by intro h; simp [h] at hdeg; omega
  have hm : Set.MapsTo (fun x : ℕ => (x : ℤ))
      (A.filter (fun x : ℕ => P.eval (x : ℤ) = v)) Q.roots.toFinset := by
    intro x hx
    have he := (mem_filter.mp hx).2
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hQ).mpr
    change (P - Polynomial.C v).eval (x : ℤ) = 0
    simp [he]
  have hi : Set.InjOn (fun x : ℕ => (x : ℤ)) (A.filter (fun x : ℕ => P.eval (x : ℤ) = v)) := by
    intro x _hx y _hy he
    change (x : ℤ) = (y : ℤ) at he
    exact_mod_cast he
  calc
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card_of_injOn _ hm hi
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ = P.natDegree := hdeg

theorem projection_fiber (P : Polynomial ℤ) (hP : 0 < P.natDegree) (A : Finset ℕ)
    (t : (Fin 2 → ℕ) × (Fin 3 → ℕ)) :
    ((collisions P A).filter (fun z => projection z = t)).card ≤ P.natDegree := by
  classical
  let F := (collisions P A).filter (fun z => projection z = t)
  let B := A.filter (fun x : ℕ => P.eval (x : ℤ) = value P 3 t.2 - value P 2 t.1)
  have hm : Set.MapsTo (fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) => z.1 0) F B := by
    intro z hz
    obtain ⟨hz, hzt⟩ := mem_filter.mp hz
    obtain ⟨hzA, hsum⟩ := mem_filter.mp hz
    have hL := congrArg Prod.fst hzt
    have hR := congrArg Prod.snd hzt
    change (fun i : Fin 2 => z.1 i.succ) = t.1 at hL
    change z.2 = t.2 at hR
    have hsplit : value P 3 z.1 = P.eval (z.1 0 : ℤ) + value P 2 t.1 := by
      unfold value
      rw [Fin.sum_univ_succ]
      congr 1
      exact congrArg (fun v : Fin 2 → ℕ => ∑ i, P.eval (v i : ℤ)) hL
    rw [hsplit, hR] at hsum
    apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mp (mem_product.mp hzA).1 0, ?_⟩
    dsimp only
    linarith
  have hi : Set.InjOn (fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) => z.1 0) F := by
    intro z hz w hw hzero
    have hzT := (mem_filter.mp hz).2
    have hwT := (mem_filter.mp hw).2
    have hproj := hzT.trans hwT.symm
    apply Prod.ext
    · funext i
      refine Fin.cases hzero (fun j => ?_) i
      exact congrFun (congrArg Prod.fst hproj) j
    · have hh := congrArg Prod.snd hproj
      exact hh
  exact (Finset.card_le_card_of_injOn _ hm hi).trans (value_fiber P hP A _)

theorem count_bound (P : Polynomial ℤ) (hP : 0 < P.natDegree) (A : Finset ℕ) :
    (collisions P A).card ≤ P.natDegree * A.card^5 := by
  classical
  let T := (tuples 2 A).product (tuples 3 A)
  have hm : ∀ z ∈ collisions P A, projection z ∈ T := by
    intro z hz
    obtain ⟨hl, hr⟩ := mem_product.mp (mem_filter.mp hz).1
    apply mem_product.mpr
    refine ⟨?_, hr⟩
    exact Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp hl i.succ)
  have h := Finset.card_le_mul_card_image_of_maps_to hm P.natDegree
    (fun t _ht => projection_fiber P hP A t)
  have hcard : T.card = A.card^5 := by
    simp [T, tuples, Finset.card_product, ← pow_add]
  simpa only [hcard] using h

end TriplePolynomialCollision


theorem Conjectures.Cuts.Task558779147ccd2ff3a406154b : (∀ (x1 : Polynomial ℤ),   (0 : ℕ) < x1.natDegree →     ∀ (x3 : Finset ℕ),       have x4 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x4 : Fin (3 : ℕ)) => x3;       have x5 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x5 : Fin (3 : ℕ) → ℕ) => ∑ x6 : Fin (3 : ℕ), Polynomial.eval (↑(x5 x6)) x1;       {x6 ∈ x4.product x4 | x5 x6.1 = x5 x6.2}.card ≤ x1.natDegree * x3.card ^ (5 : ℕ)) := by
  intro P hP A
  exact TriplePolynomialCollision.count_bound P hP A
