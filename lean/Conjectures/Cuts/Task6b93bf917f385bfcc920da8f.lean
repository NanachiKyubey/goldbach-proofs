import Mathlib

/-!
Cut lemma for the no-three-in-line problem (route: prove-a-uniform-net-gain).

Statement: for every finite set `S` of lattice points and every three-colouring `col`,
there is a colour `c` such that three times the number of oblique triples that survive
erasing colour `c`, plus the number of rainbow triples, is at most the number of
oblique triples plus the number of monochromatic triples.

Method (pure finite double counting, no estimate).  A triple `t = (P, Q, R)` of `S` with
`P.1 < Q.1 < R.1`, `P.2 ≠ Q.2` and collinear survives the colour-`c` erasure exactly
when none of `P, Q, R` has colour `c`, so for each triple the number of colours `c`
keeping it is `2` for a monochromatic triple, `1` for a two-coloured triple and `0` for
a rainbow triple (`fin_key`, a `decide` check over the 27 colour patterns).  Summing
over the triples and swapping the two sums (`sum_key`) gives: the sum over the three
colours of the surviving triple counts equals the monochromatic count plus the total
count minus the rainbow count.  Some colour `c` has three times its surviving count at
most this sum (pigeonhole over the three colours), which is the claim.

Adapted in style from the accepted sibling cut proofs of the same route
(Conjectures.Cuts.Taskb05fe4f00fb2fddc73c9c373 and
Conjectures.Cuts.Task9871c3c162dd39abfba15c47).
-/

namespace Conjectures.Cuts.Task6b93bf917f385bfcc920da8f_aux

/-- The oblique triples of a set of lattice points: `(P, Q, R)` with `P, Q, R` in the
set, `P.1 < Q.1 < R.1`, `P.2 ≠ Q.2` and `P, Q, R` collinear. -/
def tri (S : Finset (ℕ × ℕ)) : Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) :=
  {x2 ∈ (S ×ˢ S) ×ˢ S | x2.1.1.1 < x2.1.2.1 ∧ x2.1.2.1 < x2.2.1 ∧ x2.1.1.2 ≠ x2.1.2.2 ∧ ((↑x2.1.2.1 : ℤ) - (↑x2.1.1.1 : ℤ)) * ((↑x2.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) = ((↑x2.1.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) * ((↑x2.2.1 : ℤ) - (↑x2.1.1.1 : ℤ))}

/-- Erasing one colour keeps exactly the triples whose three points avoid that colour. -/
lemma tri_filter (S : Finset (ℕ × ℕ)) (col : ℕ × ℕ → Fin 3) (c : Fin 3) :
    tri (S.filter (fun p => col p ≠ c)) =
      (tri S).filter (fun t => col t.1.1 ≠ c ∧ col t.1.2 ≠ c ∧ col t.2 ≠ c) := by
  ext t
  simp only [tri, Finset.mem_filter, Finset.mem_product]
  tauto

/-- A triple is kept by two colours when monochromatic, by one when two-coloured and
by none when rainbow. -/
lemma fin_key : ∀ a b c : Fin 3,
    (∑ k : Fin 3, if a ≠ k ∧ b ≠ k ∧ c ≠ k then (1 : ℕ) else 0) =
      (if a = b ∧ b = c then 1 else 0) + (if ¬(a ≠ b ∧ a ≠ c ∧ b ≠ c) then 1 else 0) := by
  decide

/-- Double counting over the three colours. -/
lemma sum_key (S : Finset (ℕ × ℕ)) (col : ℕ × ℕ → Fin 3) :
    (∑ c : Fin 3, ((tri S).filter (fun t => col t.1.1 ≠ c ∧ col t.1.2 ≠ c ∧ col t.2 ≠ c)).card) =
      ((tri S).filter (fun t => col t.1.1 = col t.1.2 ∧ col t.1.2 = col t.2)).card +
        ((tri S).card -
          ((tri S).filter (fun t => col t.1.1 ≠ col t.1.2 ∧ col t.1.1 ≠ col t.2 ∧
            col t.1.2 ≠ col t.2)).card) := by
  have h1 : ∀ c : Fin 3,
      ((tri S).filter (fun t => col t.1.1 ≠ c ∧ col t.1.2 ≠ c ∧ col t.2 ≠ c)).card =
        ∑ t ∈ tri S, (if col t.1.1 ≠ c ∧ col t.1.2 ≠ c ∧ col t.2 ≠ c then (1 : ℕ) else 0) :=
    fun c => Finset.card_filter _ _
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ t ∈ tri S,
      (∑ c : Fin 3, (if col t.1.1 ≠ c ∧ col t.1.2 ≠ c ∧ col t.2 ≠ c then (1 : ℕ) else 0)) =
        (if col t.1.1 = col t.1.2 ∧ col t.1.2 = col t.2 then (1 : ℕ) else 0) +
          (if ¬(col t.1.1 ≠ col t.1.2 ∧ col t.1.1 ≠ col t.2 ∧ col t.1.2 ≠ col t.2) then
            (1 : ℕ) else 0) :=
    fun t _ => fin_key (col t.1.1) (col t.1.2) (col t.2)
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib]
  have hmono : (∑ t ∈ tri S,
      (if col t.1.1 = col t.1.2 ∧ col t.1.2 = col t.2 then (1 : ℕ) else 0)) =
      ((tri S).filter (fun t => col t.1.1 = col t.1.2 ∧ col t.1.2 = col t.2)).card :=
    (Finset.card_filter _ _).symm
  have hnon : (∑ t ∈ tri S,
      (if ¬(col t.1.1 ≠ col t.1.2 ∧ col t.1.1 ≠ col t.2 ∧ col t.1.2 ≠ col t.2) then
        (1 : ℕ) else 0)) =
      ((tri S).filter (fun t => ¬(col t.1.1 ≠ col t.1.2 ∧ col t.1.1 ≠ col t.2 ∧
        col t.1.2 ≠ col t.2))).card :=
    (Finset.card_filter _ _).symm
  rw [hmono, hnon]
  have hsplit := Finset.card_filter_add_card_filter_not (s := tri S)
      (fun t => col t.1.1 ≠ col t.1.2 ∧ col t.1.1 ≠ col t.2 ∧ col t.1.2 ≠ col t.2)
  omega

/-- The uniform net gain, in the form used by the statement. -/
theorem main (S : Finset (ℕ × ℕ)) (col : ℕ × ℕ → Fin 3) :
    ∃ c : Fin 3,
      3 * (tri (S.filter (fun p => col p ≠ c))).card
        + ((tri S).filter (fun t => col t.1.1 ≠ col t.1.2 ∧ col t.1.1 ≠ col t.2 ∧
            col t.1.2 ≠ col t.2)).card
      ≤ (tri S).card +
          ((tri S).filter (fun t => col t.1.1 = col t.1.2 ∧ col t.1.2 = col t.2)).card := by
  have key := sum_key S col
  have hex : ∃ c : Fin 3,
      3 * ((tri S).filter (fun t => col t.1.1 ≠ c ∧ col t.1.2 ≠ c ∧ col t.2 ≠ c)).card ≤
        ∑ c : Fin 3,
          ((tri S).filter (fun t => col t.1.1 ≠ c ∧ col t.1.2 ≠ c ∧ col t.2 ≠ c)).card := by
    by_contra h
    push_neg at h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [Fin.sum_univ_three] at h0 h1 h2
    omega
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, ?_⟩
  rw [tri_filter S col c]
  have hR : ((tri S).filter (fun t => col t.1.1 ≠ col t.1.2 ∧ col t.1.1 ≠ col t.2 ∧
      col t.1.2 ≠ col t.2)).card ≤ (tri S).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  omega

end Conjectures.Cuts.Task6b93bf917f385bfcc920da8f_aux

theorem Conjectures.Cuts.Task6b93bf917f385bfcc920da8f :
  have x1 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x1 : Finset (ℕ × ℕ)) => {x2 ∈ (x1 ×ˢ x1) ×ˢ x1 | x2.1.1.1 < x2.1.2.1 ∧ x2.1.2.1 < x2.2.1 ∧ x2.1.1.2 ≠ x2.1.2.2 ∧ ((↑x2.1.2.1 : ℤ) - (↑x2.1.1.1 : ℤ)) * ((↑x2.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) = ((↑x2.1.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) * ((↑x2.2.1 : ℤ) - (↑x2.1.1.1 : ℤ))}; ∀ (x2 : Finset (ℕ × ℕ)) (x3 : ℕ × ℕ → Fin (3 : ℕ)),   have x4 : Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := x1 x2;   have x5 : Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := {x5 ∈ x4 | x3 x5.1.1 = x3 x5.1.2 ∧ x3 x5.1.2 = x3 x5.2};   have x6 : Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := {x6 ∈ x4 | x3 x6.1.1 ≠ x3 x6.1.2 ∧ x3 x6.1.1 ≠ x3 x6.2 ∧ x3 x6.1.2 ≠ x3 x6.2};   ∃ (x7 : Fin (3 : ℕ)), (3 : ℕ) * (x1 ({x8 ∈ x2 | x3 x8 ≠ x7})).card + x6.card ≤ x4.card + x5.card :=
  Conjectures.Cuts.Task6b93bf917f385bfcc920da8f_aux.main
