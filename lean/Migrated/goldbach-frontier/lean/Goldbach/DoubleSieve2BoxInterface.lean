import Goldbach.DoubleSieve2Defs
import Goldbach.DoubleSieveBoxInterface

/-!
# Double sieve 2, module B2, part 3: the frozen two-fold counting functions as chains

With `boxList2 lo hi = [(lo 0, hi 0), (lo 1, hi 1)]`:

* `ds2BoxCont2_eq`: `ds2BoxCont2 lo hi y = cont (boxList2 lo hi) y` (all `lo i > 0`);
* `sum_ds2BoxCount2_eq`: `Σ_{s < n ≤ s + h} ds2BoxCount2 χ lo hi n =
  atom χ (boxList2 lo hi) (s + h) - atom χ (boxList2 lo hi) s`.

Two-level copies of `DSBox.dsBoxCont_eq`, `DSBox.dsBoxCount_eq`, `DSBox.sum_dsBoxCount_eq`
(`Goldbach/DoubleSieveBoxInterface.lean`, imported).
-/

open Finset

namespace Goldbach.DS2Box

open Goldbach.DSBox

noncomputable section

/-- The box of `ds2BoxCount2` and `ds2BoxCont2` as a list of intervals. -/
def boxList2 (lo hi : Fin 2 → ℝ) : List (ℝ × ℝ) := [(lo 0, hi 0), (lo 1, hi 1)]

/-! ### The continuous side -/

theorem ds2BoxCont2_eq {lo hi : Fin 2 → ℝ} (hlo : ∀ i, 0 < lo i ∧ lo i ≤ hi i) (y : ℝ) :
    ds2BoxCont2 lo hi y = cont (boxList2 lo hi) y := by
  simp only [boxList2, cont_cons, cont_nil, ds2BoxCont2, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t₁ h₁ => ?_
  refine intervalIntegral.integral_congr fun t₂ h₂ => ?_
  rw [Set.uIcc_of_le (hlo 0).2] at h₁
  rw [Set.uIcc_of_le (hlo 1).2] at h₂
  have p₁ : 0 < t₁ := (hlo 0).1.trans_le h₁.1
  have p₂ : 0 < t₂ := (hlo 1).1.trans_le h₂.1
  have hcond : (1 ≤ y / t₁ / t₂) ↔ t₁ * t₂ ≤ y := by
    rw [le_div_iff₀ p₂, le_div_iff₀ p₁]
    have e : 1 * t₂ * t₁ = t₁ * t₂ := by ring
    rw [e]
  by_cases hc : t₁ * t₂ ≤ y
  · rw [if_pos hc, if_pos (hcond.mpr hc), div_div]
    congr 1
    ring
  · rw [if_neg hc, if_neg (fun h => hc (hcond.mp h))]
    simp

/-! ### The atomic side -/

theorem atom_boxList2 {d : ℕ} (χ : DirichletCharacter ℂ d) (lo hi : Fin 2 → ℝ) (y : ℝ) :
    atom χ (boxList2 lo hi) y =
      ∑ p₁ ∈ primesIn (lo 0) (hi 0), ∑ p₂ ∈ primesIn (lo 1) (hi 1),
        if ((p₁ * p₂ : ℕ) : ℝ) ≤ y then χ ((p₁ * p₂ : ℕ) : ZMod d) else 0 := by
  simp only [boxList2, atom_cons, atom_nil, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₁ h₁ => ?_
  refine Finset.sum_congr rfl fun p₂ h₂ => ?_
  have q₁ : (0 : ℝ) < p₁ := by exact_mod_cast (mem_primesIn.mp h₁).1.pos
  have q₂ : (0 : ℝ) < p₂ := by exact_mod_cast (mem_primesIn.mp h₂).1.pos
  have hcond : (1 ≤ y / p₁ / p₂) ↔ ((p₁ * p₂ : ℕ) : ℝ) ≤ y := by
    rw [le_div_iff₀ q₂, le_div_iff₀ q₁]
    have e : (1 : ℝ) * p₂ * p₁ = ((p₁ * p₂ : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e]
  by_cases hc : ((p₁ * p₂ : ℕ) : ℝ) ≤ y
  · rw [if_pos hc, if_pos (hcond.mpr hc)]
    push_cast
    simp only [map_mul, mul_one]
  · rw [if_neg hc, if_neg (fun h => hc (hcond.mp h))]
    simp

/-- `ds2BoxCount2` as a sum over the primes of the two intervals. -/
theorem ds2BoxCount2_eq {d : ℕ} (χ : DirichletCharacter ℂ d) (lo hi : Fin 2 → ℝ) {n : ℕ}
    (hn : n ≠ 0) :
    ds2BoxCount2 χ lo hi n =
      ∑ p₁ ∈ primesIn (lo 0) (hi 0), ∑ p₂ ∈ primesIn (lo 1) (hi 1),
        if p₁ * p₂ = n then χ (n : ZMod d) else 0 := by
  unfold ds2BoxCount2
  have hpr : ∀ {p : ℕ}, p ∈ n.primeFactors → p.Prime := fun hp => (Nat.mem_primeFactors.mp hp).1
  have hin : ∀ {p : ℕ}, p.Prime → p ∣ n → p ∈ n.primeFactors :=
    fun hp hd => Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
  -- level 1
  refine sum_swap_support (fun p₁ hp₁ hnp₁ => ?_) (fun p₁ hp₁ hnp₁ => ?_) (fun p₁ hp₁ hP₁ => ?_)
  · refine Finset.sum_eq_zero fun p₂ _ => ?_
    rw [if_neg]
    rintro ⟨_, hb⟩
    exact hnp₁ (mem_primesIn.mpr ⟨hpr hp₁, (hb 0).1, (hb 0).2⟩)
  · refine Finset.sum_eq_zero fun p₂ _ => ?_
    rw [if_neg]
    intro hprod
    exact hnp₁ (hin (mem_primesIn.mp hp₁).1 (Dvd.intro p₂ hprod))
  -- level 2
  refine sum_swap_support (fun p₂ hp₂ hnp₂ => ?_) (fun p₂ hp₂ hnp₂ => ?_) (fun p₂ hp₂ hP₂ => ?_)
  · rw [if_neg]
    rintro ⟨_, hb⟩
    exact hnp₂ (mem_primesIn.mpr ⟨hpr hp₂, (hb 1).1, (hb 1).2⟩)
  · rw [if_neg]
    intro hprod
    exact hnp₂ (hin (mem_primesIn.mp hp₂).1 (Dvd.intro_left p₁ hprod))
  · have b₁ := (mem_primesIn.mp hP₁).2
    have b₂ := (mem_primesIn.mp hP₂).2
    have hall : ∀ i : Fin 2, lo i < (![(p₁ : ℝ), p₂] i) ∧ (![(p₁ : ℝ), p₂] i) ≤ hi i := by
      intro i
      fin_cases i
      · exact b₁
      · exact b₂
    by_cases hprod : p₁ * p₂ = n
    · rw [if_pos ⟨hprod, hall⟩, if_pos hprod]
    · rw [if_neg (fun h => hprod h.1), if_neg hprod]

theorem sum_ds2BoxCount2_eq {d : ℕ} (χ : DirichletCharacter ℂ d) (lo hi : Fin 2 → ℝ)
    (s h : ℕ) :
    ∑ n ∈ Ioc s (s + h), ds2BoxCount2 χ lo hi n =
      atom χ (boxList2 lo hi) ((s : ℝ) + h) - atom χ (boxList2 lo hi) s := by
  rw [atom_boxList2, atom_boxList2]
  rw [Finset.sum_congr rfl fun n hn => ds2BoxCount2_eq χ lo hi
    (show n ≠ 0 by have := (Finset.mem_Ioc.mp hn).1; omega)]
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  rw [Finset.sum_ite_eq]
  have e1 : (((p₁ * p₂ : ℕ) : ℝ) ≤ (s : ℝ) + h) ↔ p₁ * p₂ ≤ s + h := by
    rw [← Nat.cast_add, Nat.cast_le]
  have e2 : (((p₁ * p₂ : ℕ) : ℝ) ≤ (s : ℝ)) ↔ p₁ * p₂ ≤ s := Nat.cast_le
  by_cases h1 : p₁ * p₂ ≤ s
  · rw [if_neg (fun hm => by have := (Finset.mem_Ioc.mp hm).1; omega),
      if_pos (e1.mpr (by omega)), if_pos (e2.mpr h1), sub_self]
  · by_cases h2 : p₁ * p₂ ≤ s + h
    · rw [if_pos (Finset.mem_Ioc.mpr ⟨by omega, h2⟩), if_pos (e1.mpr h2),
        if_neg (fun hh => h1 (e2.mp hh)), sub_zero]
    · rw [if_neg (fun hm => h2 (Finset.mem_Ioc.mp hm).2), if_neg (fun hh => h2 (e1.mp hh)),
        if_neg (fun hh => h1 (e2.mp hh)), sub_zero]

end

end Goldbach.DS2Box
