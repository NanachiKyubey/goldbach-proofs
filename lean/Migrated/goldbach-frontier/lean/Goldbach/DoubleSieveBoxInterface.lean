import Goldbach.DoubleSieveDefs
import Goldbach.DoubleSieveBoxDyadic

/-!
# Double sieve, module B, stage 5b: the frozen counting functions as chains

With `boxList lo hi = [(lo 0, hi 0), …, (lo 4, hi 4)]`:

* `dsBoxCont_eq`: `dsBoxCont lo hi y = cont (boxList lo hi) y` (all `lo i > 0`);
* `sum_dsBoxCount_eq`: `Σ_{s < n ≤ s + h} dsBoxCount χ lo hi n = atom χ (boxList lo hi) (s + h) -
  atom χ (boxList lo hi) s`;
* `window_eq_Wbox`: the summand of `ds_box_window` is `Wbox χ (boxList lo hi) (s + h) -
  Wbox χ (boxList lo hi) s`.
-/

open Finset

namespace Goldbach.DSBox

noncomputable section

/-- The box of `dsBoxCount` and `dsBoxCont` as a list of intervals. -/
def boxList (lo hi : Fin 5 → ℝ) : List (ℝ × ℝ) :=
  [(lo 0, hi 0), (lo 1, hi 1), (lo 2, hi 2), (lo 3, hi 3), (lo 4, hi 4)]

/-! ### The continuous side -/

theorem dsBoxCont_eq {lo hi : Fin 5 → ℝ} (hlo : ∀ i, 0 < lo i ∧ lo i ≤ hi i) (y : ℝ) :
    dsBoxCont lo hi y = cont (boxList lo hi) y := by
  simp only [boxList, cont_cons, cont_nil, dsBoxCont, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t₁ h₁ => ?_
  refine intervalIntegral.integral_congr fun t₂ h₂ => ?_
  refine intervalIntegral.integral_congr fun t₃ h₃ => ?_
  refine intervalIntegral.integral_congr fun t₄ h₄ => ?_
  refine intervalIntegral.integral_congr fun t₅ h₅ => ?_
  rw [Set.uIcc_of_le (hlo 0).2] at h₁
  rw [Set.uIcc_of_le (hlo 1).2] at h₂
  rw [Set.uIcc_of_le (hlo 2).2] at h₃
  rw [Set.uIcc_of_le (hlo 3).2] at h₄
  rw [Set.uIcc_of_le (hlo 4).2] at h₅
  have p₁ : 0 < t₁ := (hlo 0).1.trans_le h₁.1
  have p₂ : 0 < t₂ := (hlo 1).1.trans_le h₂.1
  have p₃ : 0 < t₃ := (hlo 2).1.trans_le h₃.1
  have p₄ : 0 < t₄ := (hlo 3).1.trans_le h₄.1
  have p₅ : 0 < t₅ := (hlo 4).1.trans_le h₅.1
  have hcond : (1 ≤ y / t₁ / t₂ / t₃ / t₄ / t₅) ↔ t₁ * t₂ * t₃ * t₄ * t₅ ≤ y := by
    rw [le_div_iff₀ p₅, le_div_iff₀ p₄, le_div_iff₀ p₃, le_div_iff₀ p₂, le_div_iff₀ p₁]
    have e : 1 * t₅ * t₄ * t₃ * t₂ * t₁ = t₁ * t₂ * t₃ * t₄ * t₅ := by ring
    rw [e]
  by_cases hc : t₁ * t₂ * t₃ * t₄ * t₅ ≤ y
  · rw [if_pos hc, if_pos (hcond.mpr hc), div_div, div_div, div_div, div_div]
    congr 1
    ring
  · rw [if_neg hc, if_neg (fun h => hc (hcond.mp h))]
    simp

/-! ### The atomic side -/

theorem atom_boxList {d : ℕ} (χ : DirichletCharacter ℂ d) (lo hi : Fin 5 → ℝ) (y : ℝ) :
    atom χ (boxList lo hi) y =
      ∑ p₁ ∈ primesIn (lo 0) (hi 0), ∑ p₂ ∈ primesIn (lo 1) (hi 1),
        ∑ p₃ ∈ primesIn (lo 2) (hi 2), ∑ p₄ ∈ primesIn (lo 3) (hi 3),
          ∑ p₅ ∈ primesIn (lo 4) (hi 4),
            if ((p₁ * p₂ * p₃ * p₄ * p₅ : ℕ) : ℝ) ≤ y then
              χ ((p₁ * p₂ * p₃ * p₄ * p₅ : ℕ) : ZMod d) else 0 := by
  simp only [boxList, atom_cons, atom_nil, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₁ h₁ => ?_
  refine Finset.sum_congr rfl fun p₂ h₂ => ?_
  refine Finset.sum_congr rfl fun p₃ h₃ => ?_
  refine Finset.sum_congr rfl fun p₄ h₄ => ?_
  refine Finset.sum_congr rfl fun p₅ h₅ => ?_
  have q₁ : (0 : ℝ) < p₁ := by exact_mod_cast (mem_primesIn.mp h₁).1.pos
  have q₂ : (0 : ℝ) < p₂ := by exact_mod_cast (mem_primesIn.mp h₂).1.pos
  have q₃ : (0 : ℝ) < p₃ := by exact_mod_cast (mem_primesIn.mp h₃).1.pos
  have q₄ : (0 : ℝ) < p₄ := by exact_mod_cast (mem_primesIn.mp h₄).1.pos
  have q₅ : (0 : ℝ) < p₅ := by exact_mod_cast (mem_primesIn.mp h₅).1.pos
  have hcond : (1 ≤ y / p₁ / p₂ / p₃ / p₄ / p₅) ↔ ((p₁ * p₂ * p₃ * p₄ * p₅ : ℕ) : ℝ) ≤ y := by
    rw [le_div_iff₀ q₅, le_div_iff₀ q₄, le_div_iff₀ q₃, le_div_iff₀ q₂, le_div_iff₀ q₁]
    have e : (1 : ℝ) * p₅ * p₄ * p₃ * p₂ * p₁ = ((p₁ * p₂ * p₃ * p₄ * p₅ : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e]
  by_cases hc : ((p₁ * p₂ * p₃ * p₄ * p₅ : ℕ) : ℝ) ≤ y
  · rw [if_pos hc, if_pos (hcond.mpr hc)]
    push_cast
    simp only [map_mul, mul_one]
    ring
  · rw [if_neg hc, if_neg (fun h => hc (hcond.mp h))]
    simp

theorem sum_swap_support {S T : Finset ℕ} {g g' : ℕ → ℂ} (h1 : ∀ p ∈ S, p ∉ T → g p = 0)
    (h2 : ∀ p ∈ T, p ∉ S → g' p = 0) (h3 : ∀ p ∈ S, p ∈ T → g p = g' p) :
    ∑ p ∈ S, g p = ∑ p ∈ T, g' p := by
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := S) (s₂ := T))
      (fun p hp hnp => h1 p hp (fun hT => hnp (Finset.mem_inter.mpr ⟨hp, hT⟩))),
    ← Finset.sum_subset (Finset.inter_subset_right (s₁ := S) (s₂ := T))
      (fun p hp hnp => h2 p hp (fun hS => hnp (Finset.mem_inter.mpr ⟨hS, hp⟩)))]
  exact Finset.sum_congr rfl fun p hp =>
    h3 p (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hp).2

/-- `dsBoxCount` as a sum over the primes of the five intervals. -/
theorem dsBoxCount_eq {d : ℕ} (χ : DirichletCharacter ℂ d) (lo hi : Fin 5 → ℝ) {n : ℕ}
    (hn : n ≠ 0) :
    dsBoxCount χ lo hi n =
      ∑ p₁ ∈ primesIn (lo 0) (hi 0), ∑ p₂ ∈ primesIn (lo 1) (hi 1),
        ∑ p₃ ∈ primesIn (lo 2) (hi 2), ∑ p₄ ∈ primesIn (lo 3) (hi 3),
          ∑ p₅ ∈ primesIn (lo 4) (hi 4),
            if p₁ * p₂ * p₃ * p₄ * p₅ = n then χ (n : ZMod d) else 0 := by
  unfold dsBoxCount
  have hpr : ∀ {p : ℕ}, p ∈ n.primeFactors → p.Prime := fun hp => (Nat.mem_primeFactors.mp hp).1
  have hin : ∀ {p : ℕ}, p.Prime → p ∣ n → p ∈ n.primeFactors :=
    fun hp hd => Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
  -- level 1
  refine sum_swap_support (fun p₁ hp₁ hnp₁ => ?_) (fun p₁ hp₁ hnp₁ => ?_) (fun p₁ hp₁ hP₁ => ?_)
  · refine Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun p₃ _ =>
      Finset.sum_eq_zero fun p₄ _ => Finset.sum_eq_zero fun p₅ _ => ?_
    rw [if_neg]
    rintro ⟨_, hb⟩
    exact hnp₁ (mem_primesIn.mpr ⟨hpr hp₁, (hb 0).1, (hb 0).2⟩)
  · refine Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun p₃ _ =>
      Finset.sum_eq_zero fun p₄ _ => Finset.sum_eq_zero fun p₅ _ => ?_
    rw [if_neg]
    intro hprod
    exact hnp₁ (hin (mem_primesIn.mp hp₁).1 ⟨p₂ * p₃ * p₄ * p₅, by rw [← hprod]; ring⟩)
  -- level 2
  refine sum_swap_support (fun p₂ hp₂ hnp₂ => ?_) (fun p₂ hp₂ hnp₂ => ?_) (fun p₂ hp₂ hP₂ => ?_)
  · refine Finset.sum_eq_zero fun p₃ _ => Finset.sum_eq_zero fun p₄ _ =>
      Finset.sum_eq_zero fun p₅ _ => ?_
    rw [if_neg]
    rintro ⟨_, hb⟩
    exact hnp₂ (mem_primesIn.mpr ⟨hpr hp₂, (hb 1).1, (hb 1).2⟩)
  · refine Finset.sum_eq_zero fun p₃ _ => Finset.sum_eq_zero fun p₄ _ =>
      Finset.sum_eq_zero fun p₅ _ => ?_
    rw [if_neg]
    intro hprod
    exact hnp₂ (hin (mem_primesIn.mp hp₂).1 ⟨p₁ * p₃ * p₄ * p₅, by rw [← hprod]; ring⟩)
  -- level 3
  refine sum_swap_support (fun p₃ hp₃ hnp₃ => ?_) (fun p₃ hp₃ hnp₃ => ?_) (fun p₃ hp₃ hP₃ => ?_)
  · refine Finset.sum_eq_zero fun p₄ _ => Finset.sum_eq_zero fun p₅ _ => ?_
    rw [if_neg]
    rintro ⟨_, hb⟩
    exact hnp₃ (mem_primesIn.mpr ⟨hpr hp₃, (hb 2).1, (hb 2).2⟩)
  · refine Finset.sum_eq_zero fun p₄ _ => Finset.sum_eq_zero fun p₅ _ => ?_
    rw [if_neg]
    intro hprod
    exact hnp₃ (hin (mem_primesIn.mp hp₃).1 ⟨p₁ * p₂ * p₄ * p₅, by rw [← hprod]; ring⟩)
  -- level 4
  refine sum_swap_support (fun p₄ hp₄ hnp₄ => ?_) (fun p₄ hp₄ hnp₄ => ?_) (fun p₄ hp₄ hP₄ => ?_)
  · refine Finset.sum_eq_zero fun p₅ _ => ?_
    rw [if_neg]
    rintro ⟨_, hb⟩
    exact hnp₄ (mem_primesIn.mpr ⟨hpr hp₄, (hb 3).1, (hb 3).2⟩)
  · refine Finset.sum_eq_zero fun p₅ _ => ?_
    rw [if_neg]
    intro hprod
    exact hnp₄ (hin (mem_primesIn.mp hp₄).1 ⟨p₁ * p₂ * p₃ * p₅, by rw [← hprod]; ring⟩)
  -- level 5
  refine sum_swap_support (fun p₅ hp₅ hnp₅ => ?_) (fun p₅ hp₅ hnp₅ => ?_) (fun p₅ hp₅ hP₅ => ?_)
  · rw [if_neg]
    rintro ⟨_, hb⟩
    exact hnp₅ (mem_primesIn.mpr ⟨hpr hp₅, (hb 4).1, (hb 4).2⟩)
  · rw [if_neg]
    intro hprod
    exact hnp₅ (hin (mem_primesIn.mp hp₅).1 ⟨p₁ * p₂ * p₃ * p₄, by rw [← hprod]; ring⟩)
  · have b₁ := (mem_primesIn.mp hP₁).2
    have b₂ := (mem_primesIn.mp hP₂).2
    have b₃ := (mem_primesIn.mp hP₃).2
    have b₄ := (mem_primesIn.mp hP₄).2
    have b₅ := (mem_primesIn.mp hP₅).2
    have hall : ∀ i : Fin 5, lo i < (![(p₁ : ℝ), p₂, p₃, p₄, p₅] i) ∧
        (![(p₁ : ℝ), p₂, p₃, p₄, p₅] i) ≤ hi i := by
      intro i
      fin_cases i
      · exact b₁
      · exact b₂
      · exact b₃
      · exact b₄
      · exact b₅
    by_cases hprod : p₁ * p₂ * p₃ * p₄ * p₅ = n
    · rw [if_pos ⟨hprod, hall⟩, if_pos hprod]
    · rw [if_neg (fun h => hprod h.1), if_neg hprod]

theorem sum_dsBoxCount_eq {d : ℕ} (χ : DirichletCharacter ℂ d) (lo hi : Fin 5 → ℝ) (s h : ℕ) :
    ∑ n ∈ Ioc s (s + h), dsBoxCount χ lo hi n =
      atom χ (boxList lo hi) ((s : ℝ) + h) - atom χ (boxList lo hi) s := by
  rw [atom_boxList, atom_boxList]
  rw [Finset.sum_congr rfl fun n hn => dsBoxCount_eq χ lo hi
    (show n ≠ 0 by have := (Finset.mem_Ioc.mp hn).1; omega)]
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₃ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₄ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₅ _ => ?_
  rw [Finset.sum_ite_eq]
  have e1 : (((p₁ * p₂ * p₃ * p₄ * p₅ : ℕ) : ℝ) ≤ (s : ℝ) + h) ↔ p₁ * p₂ * p₃ * p₄ * p₅ ≤ s + h := by
    rw [← Nat.cast_add, Nat.cast_le]
  have e2 : (((p₁ * p₂ * p₃ * p₄ * p₅ : ℕ) : ℝ) ≤ (s : ℝ)) ↔ p₁ * p₂ * p₃ * p₄ * p₅ ≤ s :=
    Nat.cast_le
  by_cases h1 : p₁ * p₂ * p₃ * p₄ * p₅ ≤ s
  · rw [if_neg (fun hm => by have := (Finset.mem_Ioc.mp hm).1; omega),
      if_pos (e1.mpr (by omega)), if_pos (e2.mpr h1), sub_self]
  · by_cases h2 : p₁ * p₂ * p₃ * p₄ * p₅ ≤ s + h
    · rw [if_pos (Finset.mem_Ioc.mpr ⟨by omega, h2⟩), if_pos (e1.mpr h2),
        if_neg (fun hh => h1 (e2.mp hh)), sub_zero]
    · rw [if_neg (fun hm => h2 (Finset.mem_Ioc.mp hm).2), if_neg (fun hh => h2 (e1.mp hh)),
        if_neg (fun hh => h1 (e2.mp hh)), sub_zero]

/-- The summand of `ds_box_window`. -/
theorem window_eq_Wbox {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {lo hi : Fin 5 → ℝ}
    (hlo : χ = 1 → ∀ i, 0 < lo i ∧ lo i ≤ hi i) (s h : ℕ) :
    (∑ n ∈ Ioc s (s + h), dsBoxCount χ lo hi n) -
        (if χ = 1 then ((dsBoxCont lo hi ((s : ℝ) + h) - dsBoxCont lo hi s : ℝ) : ℂ) else 0) =
      Wbox χ (boxList lo hi) ((s : ℝ) + h) - Wbox χ (boxList lo hi) s := by
  rw [sum_dsBoxCount_eq]
  by_cases h1 : χ = 1
  · rw [if_pos h1, Wbox_of_one h1, Wbox_of_one h1, dsBoxCont_eq (hlo h1), dsBoxCont_eq (hlo h1)]
    push_cast
    ring
  · rw [if_neg h1, Wbox_of_ne h1, Wbox_of_ne h1, sub_zero]

end

end Goldbach.DSBox
