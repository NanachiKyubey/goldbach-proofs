import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset

theorem Conjectures.Cuts.Cutfff2ecdcefa1f569e71e2ec7
    -- child 1 zh: 给出截断数字集中每个低位剩余类的精确大小，并区分零商与正商下的补零条件。
    -- child 1 en: Count each low-digit residue fiber exactly up to an arbitrary cutoff, including zero quotients and padding when zero is forbidden.
    (hCount : ∀ b : ℕ, 2 ≤ b → ∀ (D : Finset ℕ) (k X : ℕ),
      let ok := fun n : ℕ => (b.digits n).all (fun d => decide (d ∈ D))
      let P := b^k
      let A := (Icc 1 X).filter (fun n => ok n = true)
      let W := fun r : ℕ => if ok r = true then
        (if 0 < r ∧ r ≤ X then 1 else 0) +
        (if (b.digits r).length = k ∨ 0 ∈ D then
          ((Icc 1 ((X-r)/P)).filter (fun q => ok q = true)).card else 0) else 0
      ∀ r ∈ range P, (A.filter (fun n => n % P = r)).card = W r)
    -- child 2 zh: 按约一半低位分成剩余类，以各类内的实际例外密度为基准，控制数字集在类内的总偏差。
    -- child 2 en: Bound the sum of the within-fiber discrepancies using the actual exceptional density in each low-digit residue class.
    (hInside : ∀ b : ℕ, 2 ≤ b → ∀ D ⊆ range b, 2 ≤ D.card →
      ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ X ≥ T, ∀ E : Finset ℕ,
      (∀ n, n ∈ E ↔ n ∈ Icc 1 X ∧ Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) →
      let ok := fun n : ℕ => (b.digits n).all (fun d => decide (d ∈ D))
      let A := (Icc 1 X).filter (fun n => ok n = true)
      let P := b^(Nat.log b X / 2)
      let cnt := fun (S : Finset ℕ) (r : ℕ) => ((S.filter (fun n => n % P = r)).card : ℝ)
      let pred := ∑ r ∈ range P, cnt A r * (cnt E r / cnt (range (X+1)) r)
      ((A ∩ E).card:ℝ) - pred ≤ C*Real.sqrt A.card)
    -- child 3 zh: 用短前缀的精确数字权重控制各剩余类例外密度相对于全区间密度的总偏差。
    -- child 3 en: Control the between-fiber bias with explicit weights from shorter digit prefixes, using the entire interval as the reference population.
    (hBetween : ∀ b : ℕ, 2 ≤ b → ∀ D ⊆ range b, 2 ≤ D.card →
      ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ X ≥ T, ∀ E : Finset ℕ,
      (∀ n, n ∈ E ↔ n ∈ Icc 1 X ∧ Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) →
      let k := Nat.log b X / 2
      let P := b^k
      let ok := fun n : ℕ => (b.digits n).all (fun d => decide (d ∈ D))
      let W := fun r : ℕ => if ok r = true then
        (if 0 < r ∧ r ≤ X then 1 else 0) +
        (if (b.digits r).length = k ∨ 0 ∈ D then
          ((Icc 1 ((X-r)/P)).filter (fun q => ok q = true)).card else 0) else 0
      let cnt := fun (S : Finset ℕ) (r : ℕ) => ((S.filter (fun n => n % P = r)).card : ℝ)
      let total := ∑ r ∈ range P, W r
      (∑ r ∈ range P, (W r:ℝ)*(cnt E r / cnt (range (X+1)) r)) -
        (total:ℝ)*E.card/(X+1:ℕ) ≤ C*Real.sqrt total) :
    (have x1 : ℕ → Prop := fun (x1 : ℕ) => Even x1 ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∀ (x2 : ℕ),   (2 : ℕ) ≤ x2 →     ∀ x4 ⊆ Finset.range x2,       (2 : ℕ) ≤ x4.card →         ∃ (x7 : ℝ),           (0 : ℝ) < x7 ∧             ∃ (x8 : ℕ),               ∀ (x9 : ℕ),                 x8 ≤ x9 →                   have x11 : Finset ℕ := {x11 ∈ Finset.Icc (1 : ℕ) x9 | ((x2.digits x11).all fun (x12 : ℕ) => Decidable.decide (x12 ∈ x4)) = Bool.true};                   have x12 : ℕ := x9 + (1 : ℕ);                   ∀ (x13 : Finset ℕ),                     (∀ (x14 : ℕ), x14 ∈ x13 ↔ x14 ∈ Finset.Icc (1 : ℕ) x9 ∧ x1 x14) →                       have x15 : ℕ → ℕ := fun (x15 : ℕ) => ∑ x16 ∈ x11, ∑ x17 ∈ x13, if (x16 + x12 - x17) % x12 = x15 then (1 : ℕ) else (0 : ℕ);                       ↑(x15 (0 : ℕ)) - ↑(∑ x16 ∈ Finset.range x12, x15 x16) / ↑x12 ≤ x7 * √↑x11.card) := by
  classical
  intro bad b hb D hDb hD
  obtain ⟨Ci,hCi,Ti,hI⟩ := hInside b hb D hDb hD
  obtain ⟨Co,hCo,To,hO⟩ := hBetween b hb D hDb hD
  refine ⟨Ci+Co,add_pos hCi hCo,max Ti To,?_⟩
  intro X hX A M E hE corr
  let k := Nat.log b X / 2
  let P := b^k
  let ok := fun n : ℕ => (b.digits n).all (fun d => decide (d ∈ D))
  let W := fun r : ℕ => if ok r = true then
        (if 0 < r ∧ r ≤ X then 1 else 0) +
        (if (b.digits r).length = k ∨ 0 ∈ D then
          ((Icc 1 ((X-r)/P)).filter (fun q => ok q = true)).card else 0) else 0
  let cnt := fun (S : Finset ℕ) (r : ℕ) => ((S.filter (fun n => n % P = r)).card : ℝ)
  have hP : 0 < P := by dsimp [P]; positivity
  have hM : 0 < M := by dsimp [M]; omega
  have hc (r : ℕ) (hr : r ∈ range P) : (A.filter (fun n => n % P = r)).card = W r :=
    hCount b hb D k X r hr
  have hs : (∑ r ∈ range P, W r) = A.card := by
    calc
      _ = ∑ r ∈ range P, (A.filter (fun n => n % P = r)).card := sum_congr rfl fun r hr => (hc r hr).symm
      _ = A.card := (card_eq_sum_card_fiberwise (f:=fun n => n % P)
        (fun n (_ : n ∈ A) => mem_range.mpr (Nat.mod_lt n hP))).symm
  have hpred : (∑ r ∈ range P, (W r:ℝ)*(cnt E r / cnt (range (X+1)) r)) =
      ∑ r ∈ range P, cnt A r*(cnt E r / cnt (range (X+1)) r) := by
    apply sum_congr rfl
    intro r hr
    rw [← hc r hr]
  have hi : ((A ∩ E).card:ℝ) - (∑ r ∈ range P, cnt A r*(cnt E r / cnt (range (X+1)) r)) ≤
      Ci*Real.sqrt A.card := hI X (by omega) E hE
  have ho := hO X (by omega) E hE
  change (∑ r ∈ range P, (W r:ℝ)*(cnt E r / cnt (range (X+1)) r)) -
    ((∑ r ∈ range P, W r):ℕ)* (E.card:ℝ) / (M:ℝ) ≤ Co*Real.sqrt (∑ r ∈ range P, W r : ℕ) at ho
  rw [hs,hpred] at ho
  have smallA (n : ℕ) (hn : n ∈ A) : n < M := by
    have h := (mem_Icc.mp (mem_filter.mp hn).1).2
    dsimp [M]
    omega
  have smallE (n : ℕ) (hn : n ∈ E) : n < M := by
    have h := (mem_Icc.mp ((hE n).mp hn).1).2
    dsimp [M]
    omega
  have zeroAt (x y : ℕ) (hx : x < M) (hy : y < M) : (x+M-y) % M = 0 ↔ x=y := by
    by_cases h : x < y
    · rw [Nat.mod_eq_of_lt (by omega : x+M-y < M)]
      omega
    · rw [show x+M-y = (x-y)+M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x-y < M)]
      omega
  have hz : corr 0 = (A ∩ E).card := by
    change (∑ x ∈ A, ∑ y ∈ E, if (x+M-y) % M = 0 then 1 else 0) = _
    calc
      _ = ∑ x ∈ A, ∑ y ∈ E, if x=y then 1 else 0 := by
        apply sum_congr rfl
        intro x hx
        apply sum_congr rfl
        intro y hy
        simp only [zeroAt x y (smallA x hx) (smallE y hy)]
      _ = _ := by simp
  have ht : (∑ s ∈ range M, corr s) = A.card*E.card := by
    change (∑ s ∈ range M, ∑ x ∈ A, ∑ y ∈ E, if (x+M-y) % M = s then 1 else 0) = _
    rw [sum_comm]
    calc
      _ = ∑ x ∈ A, ∑ y ∈ E, ∑ s ∈ range M, if (x+M-y) % M = s then 1 else 0 := by
        apply sum_congr rfl
        intro x _
        rw [sum_comm]
      _ = _ := by simp [Nat.mod_lt _ hM]
  rw [hz,ht,Nat.cast_mul]
  linarith only [hi,ho]
