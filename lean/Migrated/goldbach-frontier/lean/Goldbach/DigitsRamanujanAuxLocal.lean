import Goldbach.DigitsRamanujanAuxModel

/-!
# Goldbach.DigitsRamanujanAuxLocal (module M4, part 3)

Peeling the lowest digit of `digitSet`: the recursion
`A_{k+1} = {d + g a' : a' ∈ A_k, d < g, d ≠ b}` is injective in `(a', d)`, and `gcd(N - (d + g a'), g)`
does not depend on `a'`.  Hence a sum over `A_{k+1}` of a function of `Nat.Coprime (N - a) g` is
`#A_k` times the corresponding sum over the lowest digit `d ∈ [0, g) \ {b}`.
-/

namespace Goldbach

open Finset
open scoped Classical

namespace Digits
namespace Ram

/-- The recursion of `digitSet`, unfolded. -/
lemma digitSet_succ (g b k : ℕ) :
    digitSet g b (k + 1) =
      ((digitSet g b k) ×ˢ ((range g).erase b)).image (fun p => p.2 + g * p.1) := rfl

/-- `(a', d) ↦ d + g a'` is injective on `A_k × ([0, g) \ {b})`. -/
lemma digit_step_injOn (g b k : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => p.2 + g * p.1)
      (((digitSet g b k) ×ˢ ((range g).erase b) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨a, d⟩ hp ⟨a', d'⟩ hp' h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_erase,
    Finset.mem_range] at hp hp'
  have hd : d < g := hp.2.2
  have hd' : d' < g := hp'.2.2
  have h' : d + g * a = d' + g * a' := h
  have hmod : d = d' := by
    have h1 := congrArg (· % g) h'
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd'] at h1
    exact h1
  subst hmod
  have hmul : g * a = g * a' := Nat.add_left_cancel h'
  have hg : 0 < g := by omega
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hg hmul) rfl

/-- The residue of `N - (d + g a)` modulo `g` does not depend on `a`. -/
lemma coprime_sub_add_mul (N d g a : ℕ) (h : d + g * a ≤ N) :
    Nat.Coprime (N - (d + g * a)) g ↔ Nat.Coprime (N - d) g := by
  have hsub : N - d = (N - (d + g * a)) + g * a := by omega
  rw [hsub]
  exact (Nat.coprime_add_mul_left_left _ _ _).symm

/-- A sum over `A_{k'+1}` of a coprimality-dependent term: `#A_{k'}` times the lowest-digit sum. -/
lemma sum_digitSet_succ_coprime (g b k' N : ℕ) (c : ℝ)
    (hA : (digitSet g b k').card = (g - 1) ^ k')
    (hsub : ∀ a ∈ digitSet g b (k' + 1), a < N) :
    ∑ a ∈ digitSet g b (k' + 1), (if (N - a).Coprime g then c else 0)
      = ((g - 1 : ℕ) : ℝ) ^ k' *
          (((((range g).erase b).filter (fun l => Nat.Coprime (N - l) g)).card : ℝ) * c) := by
  rw [digitSet_succ, Finset.sum_image (digit_step_injOn g b k'), Finset.sum_product]
  have h1 : ∀ a' ∈ digitSet g b k', ∑ d ∈ (range g).erase b,
      (if (N - (d + g * a')).Coprime g then c else 0)
      = (((((range g).erase b).filter (fun l => Nat.Coprime (N - l) g)).card : ℝ) * c) := by
    intro a' ha'
    have h2 : ∀ d ∈ (range g).erase b, (if (N - (d + g * a')).Coprime g then c else 0)
        = (if (N - d).Coprime g then c else 0) := by
      intro d hd
      have hmem : d + g * a' ∈ digitSet g b (k' + 1) := by
        rw [digitSet_succ]
        exact Finset.mem_image.mpr ⟨(a', d), Finset.mem_product.mpr ⟨ha', hd⟩, rfl⟩
      have hlt := hsub _ hmem
      simp only [coprime_sub_add_mul N d g a' hlt.le]
    rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp only []
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hA]
  push_cast
  ring

end Ram
end Digits

end Goldbach
