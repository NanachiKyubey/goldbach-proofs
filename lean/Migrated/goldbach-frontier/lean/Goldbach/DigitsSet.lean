import Goldbach.DigitsDefs
import Goldbach.ModelMajorAux2

/-!
# Goldbach.DigitsSet (module M1): the digit sets `A_{g,b,k}` and the digit recursion

Deliverables (namespace `Goldbach`, no hypotheses):

* `dg_digits_of : dg_digits`: `#A = (g-1)^k`, `A ⊆ [0, g^k)`, no element of `A` has the digit `b`,
  and `‖S_A(α)‖ ≤ (g-1)^k`;
* `dg_split_of : dg_split`: `S_{j+l}(α) = S_j(α) · S_l(g^j α)` and `S_1 = f`, for **all** `g b j l α`.

Method.  The digit sets are built lowest digit first, `A_{k+1} = {d + g a : a ∈ A_k, d < g, d ≠ b}`.
For `d < g` the map `(a, d) ↦ d + g a` is injective (`Nat.add_mul_mod_self_left`,
`Nat.add_mul_div_left`), so the sum over `A_{k+1}` is a double sum, and `e` is a character:

  `S_{k+1}(α) = f(α) · S_k(g α)`   (`DigitsSet.digitSum_succ`).

Everything else is induction on `j`, resp. `k`.  Helper lemmas live in `Goldbach.DigitsSet`.
-/
namespace Goldbach

open Finset Filter
open scoped Classical

noncomputable section

namespace DigitsSet

open Goldbach.Digits

/-- The defining recursion of the digit sets, as an equation. -/
theorem digitSet_succ (g b k : ℕ) :
    digitSet g b (k + 1) =
      ((digitSet g b k) ×ˢ ((range g).erase b)).image (fun p : ℕ × ℕ => p.2 + g * p.1) := rfl

theorem digitSet_zero (g b : ℕ) : digitSet g b 0 = {0} := rfl

/-- `(a, d) ↦ d + g a` is injective on `A × {d < g, d ≠ b}`; no hypothesis on `g` is needed (for
`g = 0` the product is empty). -/
theorem inj_step (g b : ℕ) (A : Finset ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => p.2 + g * p.1) ((A ×ˢ ((range g).erase b) : Finset (ℕ × ℕ)) :
      Set (ℕ × ℕ)) := by
  rintro ⟨a, d⟩ hp ⟨a', d'⟩ hq h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_erase,
    Finset.mem_range] at hp hq
  have hg : 0 < g := by omega
  have h' : d + g * a = d' + g * a' := h
  have hmod : d = d' := by
    have h1 := congrArg (fun x => x % g) h'
    simp only [Nat.add_mul_mod_self_left] at h1
    rwa [Nat.mod_eq_of_lt hp.2.2, Nat.mod_eq_of_lt hq.2.2] at h1
  subst hmod
  have hdiv : a = a' := Nat.eq_of_mul_eq_mul_left hg (Nat.add_left_cancel h')
  rw [hdiv]

/-- `S_0 = 1`: `A_0 = {0}`. -/
theorem digitSum_zero (g b : ℕ) (α : ℝ) : digitSum g b 0 α = 1 := by
  simp [digitSum, digitSet_zero, e]

/-- **The digit step**: `S_{k+1}(α) = f(α) S_k(g α)`. -/
theorem digitSum_succ (g b k : ℕ) (α : ℝ) :
    digitSum g b (k + 1) α = digitPoly g b α * digitSum g b k ((g : ℝ) * α) := by
  have h1 : digitSum g b (k + 1) α =
      ∑ p ∈ (digitSet g b k) ×ˢ ((range g).erase b), e (((p.2 + g * p.1 : ℕ) : ℝ) * α) := by
    unfold digitSum
    rw [digitSet_succ, Finset.sum_image (inj_step g b (digitSet g b k))]
  rw [h1, Finset.sum_product]
  unfold digitPoly digitSum
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun a ha => ?_))
  rw [← Goldbach.Fourier.e_add]
  congr 1
  push_cast
  ring

/-- The cardinality: `#A_k = (g-1)^k` (for `b < g`). -/
theorem card_digitSet (g b : ℕ) (hb : b < g) (k : ℕ) : (digitSet g b k).card = (g - 1) ^ k := by
  induction k with
  | zero => simp [digitSet_zero]
  | succ k ih =>
    rw [digitSet_succ, Finset.card_image_of_injOn (inj_step g b (digitSet g b k)),
      Finset.card_product, ih, Finset.card_erase_of_mem (Finset.mem_range.2 hb),
      Finset.card_range, pow_succ]

/-- `A_k ⊆ [0, g^k)`. -/
theorem digitSet_subset (g b k : ℕ) : digitSet g b k ⊆ range (g ^ k) := by
  induction k with
  | zero =>
    intro a ha
    rw [digitSet_zero, Finset.mem_singleton] at ha
    simp [ha]
  | succ k ih =>
    intro a ha
    rw [digitSet_succ, Finset.mem_image] at ha
    obtain ⟨⟨a', d⟩, hp, rfl⟩ := ha
    simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_range] at hp ⊢
    obtain ⟨ha', _, hdg⟩ := hp
    have ha'' : a' < g ^ k := Finset.mem_range.1 (ih ha')
    calc d + g * a' < g * (a' + 1) := by nlinarith
      _ ≤ g * g ^ k := Nat.mul_le_mul_left g ha''
      _ = g ^ (k + 1) := (pow_succ' g k).symm

/-- No element of `A_k` has the digit `b` (leading zeros are not listed by `Nat.digits`). -/
theorem digits_digitSet (g b : ℕ) (hg : 1 < g) (k : ℕ) :
    ∀ a ∈ digitSet g b k, b ∉ Nat.digits g a := by
  induction k with
  | zero =>
    intro a ha
    rw [digitSet_zero, Finset.mem_singleton] at ha
    simp [ha]
  | succ k ih =>
    intro a ha
    rw [digitSet_succ, Finset.mem_image] at ha
    obtain ⟨⟨a', d⟩, hp, rfl⟩ := ha
    simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_range] at hp
    obtain ⟨ha', hd, hdg⟩ := hp
    show b ∉ Nat.digits g (d + g * a')
    by_cases h0 : d + g * a' = 0
    · rw [h0]
      simp
    · have hpos : 0 < d + g * a' := Nat.pos_of_ne_zero h0
      rw [Nat.digits_def' hg hpos]
      have hmod : (d + g * a') % g = d := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdg]
      have hdiv : (d + g * a') / g = a' := by
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hdg, zero_add]
      rw [hmod, hdiv, List.mem_cons]
      rintro (h | h)
      · exact hd h.symm
      · exact ih a' ha' h

/-- The trivial bound `‖S_A(α)‖ ≤ #A = (g-1)^k`. -/
theorem norm_digitSum_le (g b : ℕ) (hg : 1 ≤ g) (hb : b < g) (k : ℕ) (α : ℝ) :
    ‖digitSum g b k α‖ ≤ ((g : ℝ) - 1) ^ k := by
  calc ‖digitSum g b k α‖ ≤ ∑ a ∈ digitSet g b k, ‖e ((a : ℝ) * α)‖ := norm_sum_le _ _
    _ = ∑ a ∈ digitSet g b k, (1 : ℝ) :=
        Finset.sum_congr rfl (fun a _ => Goldbach.ModelMajor.norm_e _)
    _ = ((digitSet g b k).card : ℝ) := by simp
    _ = ((g : ℝ) - 1) ^ k := by
        rw [card_digitSet g b hb k, Nat.cast_pow, Nat.cast_sub hg, Nat.cast_one]

end DigitsSet

open Digits

/-- **M1, part 1.** Cardinality, range, digits and the trivial bound of the digit sets. -/
theorem dg_digits_of : dg_digits := by
  intro g b k hg hb
  exact ⟨DigitsSet.card_digitSet g b hb k, DigitsSet.digitSet_subset g b k,
    DigitsSet.digits_digitSet g b hg k, DigitsSet.norm_digitSum_le g b (by omega) hb k⟩

/-- **M1, part 2.** `S_{j+l}(α) = S_j(α) S_l(g^j α)` and `S_1 = f`, for all `g b j l α`. -/
theorem dg_split_of : dg_split := by
  intro g b j l α
  refine ⟨?_, ?_⟩
  · induction j generalizing α with
    | zero => simp [DigitsSet.digitSum_zero]
    | succ j ih =>
      have h1 : j + 1 + l = (j + l) + 1 := by omega
      rw [h1, DigitsSet.digitSum_succ, ih, DigitsSet.digitSum_succ g b j α]
      have h2 : (g : ℝ) ^ j * ((g : ℝ) * α) = (g : ℝ) ^ (j + 1) * α := by ring
      rw [h2, mul_assoc]
  · have h := DigitsSet.digitSum_succ g b 0 α
    simpa [DigitsSet.digitSum_zero] using h

end

end Goldbach
