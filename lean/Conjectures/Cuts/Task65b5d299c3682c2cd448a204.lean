import Mathlib

/-!
# Cut `L-goldbach-cut-65b5d299c3682c2cd448a204`

Premise 1/2 of the cut `L-goldbach-cut-40c3028e42775952983f6668`.

Method.  The counted set consists of pairs `p = (a, b)` of triples from `x9³` with
`∑ᵢ x1(aᵢ) = ∑ᵢ x1(bᵢ)` (and `b` not a permutation of `a`; that condition only shrinks the
set, so it is never used).  Fix the five coordinates `a`, `b 0`, `b 1`: the equality of the two
sums then prescribes the value `x1(b 2)`, and a polynomial of degree `d = x1.natDegree` takes a
prescribed value at at most `d` points of `x9`.  Hence the number of pairs is at most
`d · (x9.card)³ · (x9.card)² = d · (x9.card)⁵`.

The hypothesis `(x9.card : ℝ) ≤ x7 ^ (x4 / 2)` gives `(x9.card)² ≤ x7 ^ x4` (as `x7 ≥ 2 > 0`),
so `d · (x9.card)⁵ ≤ d · x7 ^ x4 · (x9.card)³`, and the witness `x6 = x1.natDegree > 0` works
for every `x7` and every `x9` at once.  Self-contained: Mathlib only.
-/

open scoped BigOperators

namespace Conjectures.Cuts.Task65b5d299c3682c2cd448a204_aux

/-- A polynomial of positive degree takes a prescribed value at at most `natDegree` points of a
finset of natural numbers. -/
private lemma card_filter_eval_le (P : Polynomial ℤ) (hP : 0 < P.natDegree) (C : ℤ)
    (s : Finset ℕ) :
    (s.filter (fun n : ℕ => P.eval (n : ℤ) = C)).card ≤ P.natDegree := by
  have hdeg : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hP
  have hsub : ((s.filter (fun n : ℕ => P.eval (n : ℤ) = C)).image (Nat.cast : ℕ → ℤ)).val ⊆
      (P - Polynomial.C C).roots := by
    intro z hz
    rcases Finset.mem_image.mp (Finset.mem_def.mp hz) with ⟨n, hn, rfl⟩
    have hn' : P.eval (n : ℤ) = C := (Finset.mem_filter.mp hn).2
    rw [Polynomial.mem_roots_sub_C hdeg]
    exact hn'
  have hle : ((s.filter (fun n : ℕ => P.eval (n : ℤ) = C)).image (Nat.cast : ℕ → ℤ)).card ≤
      P.natDegree := by
    have hnd : (P - Polynomial.C C).natDegree = P.natDegree := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      simpa using hP
    have h := Polynomial.card_le_degree_of_subset_roots hsub
    omega
  have himg : ((s.filter (fun n : ℕ => P.eval (n : ℤ) = C)).image (Nat.cast : ℕ → ℤ)).card =
      (s.filter (fun n : ℕ => P.eval (n : ℤ) = C)).card :=
    Finset.card_image_of_injective _ Nat.cast_injective
  omega

end Conjectures.Cuts.Task65b5d299c3682c2cd448a204_aux

theorem Conjectures.Cuts.Task65b5d299c3682c2cd448a204 :
    ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     (↑x7 : ℝ) ^ (x4 / (4 : ℝ)) < (↑x9.card : ℝ) →                       (↑x9.card : ℝ) ≤ (↑x7 : ℝ) ^ (x4 / (2 : ℝ)) →                         have x13 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x13 : Fin (3 : ℕ)) => x9;                         have x14 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x14 : Fin (3 : ℕ) → ℕ) => ∑ x15 : Fin (3 : ℕ), Polynomial.eval (↑(x14 x15) : ℤ) x1;                         (↑{x15 ∈ x13.product x13 | x14 x15.1 = x14 x15.2 ∧ ∀ (x16 : Equiv.Perm (Fin (3 : ℕ))), x15.2 ≠ x15.1 ∘ (⇑x16 : Fin (3 : ℕ) → Fin (3 : ℕ))}.card : ℝ) ≤ x6 * (↑x7 : ℝ) ^ x4 * (↑x9.card : ℝ) ^ (3 : ℕ) := by
  intro x1 _hdeg3 _hdegne x4 _hx4
  have hdegpos : 0 < x1.natDegree := by omega
  refine ⟨(x1.natDegree : ℝ), by exact_mod_cast hdegpos, ?_⟩
  intro x7 hx7 x9 _hsub _hlo hhi
  dsimp only
  set B : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun _ : Fin (3 : ℕ) => x9
  set f : (Fin (3 : ℕ) → ℕ) → ℤ := fun b => ∑ i : Fin (3 : ℕ), Polynomial.eval (↑(b i) : ℤ) x1
  set S := (B.product B).filter
    (fun p => f p.1 = f p.2 ∧
      ∀ σ : Equiv.Perm (Fin (3 : ℕ)), p.2 ≠ p.1 ∘ (⇑σ : Fin (3 : ℕ) → Fin (3 : ℕ)))
  let fiber : ((Fin (3 : ℕ) → ℕ) × ℕ × ℕ) → Finset ((Fin (3 : ℕ) → ℕ) × (Fin (3 : ℕ) → ℕ)) :=
    fun t => (B.product B).filter
      (fun p => p.1 = t.1 ∧ p.2 0 = t.2.1 ∧ p.2 1 = t.2.2 ∧ f p.1 = f p.2)
  -- for each of the five free coordinates, the sixth is determined up to `natDegree` roots
  have hfiber : ∀ t ∈ B.product (x9.product x9), (fiber t).card ≤ x1.natDegree := by
    intro t _
    set C : ℤ := f t.1 - Polynomial.eval (↑(t.2.1) : ℤ) x1 - Polynomial.eval (↑(t.2.2) : ℤ) x1
    have hmap : Set.MapsTo (fun p : (Fin (3 : ℕ) → ℕ) × (Fin (3 : ℕ) → ℕ) => p.2 2) (fiber t)
        (x9.filter (fun z : ℕ => Polynomial.eval (↑z : ℤ) x1 = C)) := by
      intro p hp
      have hp' : p ∈ (B.product B).filter
          (fun p => p.1 = t.1 ∧ p.2 0 = t.2.1 ∧ p.2 1 = t.2.2 ∧ f p.1 = f p.2) := hp
      have hpf := Finset.mem_filter.mp hp'
      have hp2 : p.2 ∈ B := (Finset.mem_product.mp hpf.1).2
      have hmem2 : p.2 2 ∈ x9 := Fintype.mem_piFinset.mp hp2 2
      refine Finset.mem_filter.mpr ⟨hmem2, ?_⟩
      have hsum : f p.2 = Polynomial.eval (↑(p.2 0) : ℤ) x1 +
          Polynomial.eval (↑(p.2 1) : ℤ) x1 + Polynomial.eval (↑(p.2 2) : ℤ) x1 := by
        simp [f, Fin.sum_univ_three]
      have hfeq : f p.2 = f t.1 := hpf.2.2.2.2.symm.trans (congrArg f hpf.2.1)
      rw [hpf.2.2.1, hpf.2.2.2.1] at hsum
      rw [hfeq] at hsum
      dsimp only [C]
      omega
    have hinj : Set.InjOn (fun p : (Fin (3 : ℕ) → ℕ) × (Fin (3 : ℕ) → ℕ) => p.2 2) (fiber t) := by
      intro p hp q hq hEq
      have hp' : p ∈ (B.product B).filter
          (fun p => p.1 = t.1 ∧ p.2 0 = t.2.1 ∧ p.2 1 = t.2.2 ∧ f p.1 = f p.2) := hp
      have hq' : q ∈ (B.product B).filter
          (fun p => p.1 = t.1 ∧ p.2 0 = t.2.1 ∧ p.2 1 = t.2.2 ∧ f p.1 = f p.2) := hq
      have hpf := Finset.mem_filter.mp hp'
      have hqf := Finset.mem_filter.mp hq'
      have h1 : p.1 = q.1 := hpf.2.1.trans hqf.2.1.symm
      have h2 : p.2 = q.2 := by
        funext i
        fin_cases i
        · exact hpf.2.2.1.trans hqf.2.2.1.symm
        · exact hpf.2.2.2.1.trans hqf.2.2.2.1.symm
        · exact hEq
      exact Prod.ext h1 h2
    exact (Finset.card_le_card_of_injOn
      (fun p : (Fin (3 : ℕ) → ℕ) × (Fin (3 : ℕ) → ℕ) => p.2 2) hmap hinj).trans
      (Conjectures.Cuts.Task65b5d299c3682c2cd448a204_aux.card_filter_eval_le x1 hdegpos C x9)
  have hSsub : S ⊆ (B.product (x9.product x9)).biUnion fiber := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp1 : p.1 ∈ B := (Finset.mem_product.mp hp'.1).1
    have hp2 : p.2 ∈ B := (Finset.mem_product.mp hp'.1).2
    have h0 : p.2 0 ∈ x9 := Fintype.mem_piFinset.mp hp2 0
    have h1 : p.2 1 ∈ x9 := Fintype.mem_piFinset.mp hp2 1
    refine Finset.mem_biUnion.mpr ⟨(p.1, (p.2 0, p.2 1)),
      Finset.mem_product.mpr ⟨hp1, Finset.mem_product.mpr ⟨h0, h1⟩⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hp'.1, rfl, rfl, rfl, hp'.2.1⟩
  have hScard : S.card ≤ (B.product (x9.product x9)).card * x1.natDegree := by
    calc S.card ≤ ((B.product (x9.product x9)).biUnion fiber).card := Finset.card_le_card hSsub
      _ ≤ ∑ t ∈ B.product (x9.product x9), (fiber t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ B.product (x9.product x9), x1.natDegree :=
          Finset.sum_le_sum (fun t ht => hfiber t ht)
      _ = (B.product (x9.product x9)).card * x1.natDegree := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul]
  have hBcard : B.card = x9.card ^ (3 : ℕ) := Fintype.card_piFinset_const x9 3
  have hTcard : (B.product (x9.product x9)).card = x9.card ^ (5 : ℕ) := by
    rw [Finset.product_eq_sprod, Finset.card_product, Finset.product_eq_sprod,
      Finset.card_product, hBcard]
    ring
  have hmain : (S.card : ℝ) ≤ (x1.natDegree : ℝ) * (x9.card : ℝ) ^ (5 : ℕ) := by
    calc (S.card : ℝ) ≤ (((B.product (x9.product x9)).card * x1.natDegree : ℕ) : ℝ) := by
          exact_mod_cast hScard
      _ = (x1.natDegree : ℝ) * (x9.card : ℝ) ^ (5 : ℕ) := by
          rw [hTcard]; push_cast; ring
  have hk2 : (x9.card : ℝ) ^ (2 : ℕ) ≤ (x7 : ℝ) ^ x4 := by
    have hbase : (0 : ℝ) < (x7 : ℝ) := by exact_mod_cast (by omega : 0 < x7)
    calc (x9.card : ℝ) ^ (2 : ℕ) ≤ ((x7 : ℝ) ^ (x4 / (2 : ℝ))) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 2
      _ = (x7 : ℝ) ^ (x4 / (2 : ℝ)) * (x7 : ℝ) ^ (x4 / (2 : ℝ)) := by ring
      _ = (x7 : ℝ) ^ (x4 / (2 : ℝ) + x4 / (2 : ℝ)) := (Real.rpow_add hbase _ _).symm
      _ = (x7 : ℝ) ^ x4 := by ring_nf
  have hk3 : (0 : ℝ) ≤ (x9.card : ℝ) ^ (3 : ℕ) := by positivity
  calc (S.card : ℝ) ≤ (x1.natDegree : ℝ) * (x9.card : ℝ) ^ (5 : ℕ) := hmain
    _ = (x1.natDegree : ℝ) * ((x9.card : ℝ) ^ (2 : ℕ) * (x9.card : ℝ) ^ (3 : ℕ)) := by ring
    _ ≤ (x1.natDegree : ℝ) * ((x7 : ℝ) ^ x4 * (x9.card : ℝ) ^ (3 : ℕ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right hk2 hk3
    _ = (x1.natDegree : ℝ) * (x7 : ℝ) ^ x4 * (x9.card : ℝ) ^ (3 : ℕ) := by ring
