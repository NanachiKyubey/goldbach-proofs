import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 下半窗孪素计数：最终对每个 X，区间 (X, (3X+1)/2] 中与 X+2 同为素数的素数 p 至少有一半的 X/log(X)^2 个。
-- child 1 en: Lower half-window twin count: eventually for every X the primes p in (X, (3X+1)/2] with p+2 also prime number at least half of X/log(X)^2.
-- child 2 zh: 上半窗孪素计数：最终对每个 X，区间 ((3X+1)/2, 2X] 中与 X+2 同为素数的素数 p 同样至少有一半的 X/log(X)^2 个。
-- child 2 en: Upper half-window twin count: eventually for every X the primes p in ((3X+1)/2, 2X] with p+2 also prime again number at least half of X/log(X)^2.

theorem Conjectures.Cuts.Cut10546c34c6bee72efc93959e
    (h₁ : ∃ (M₁ : ℕ), ∀ (X : ℕ), M₁ ≤ X → ((X : ℝ) / 2) / Real.log (↑X : ℝ) ^ (2 : ℕ) ≤ ↑{x4 ∈ Finset.Ioc X ((3 * X + 1) / 2) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card)
    (h₂ : ∃ (M₂ : ℕ), ∀ (X : ℕ), M₂ ≤ X → ((X : ℝ) / 2) / Real.log (↑X : ℝ) ^ (2 : ℕ) ≤ ↑{x4 ∈ Finset.Ioc ((3 * X + 1) / 2) (2 * X) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → ↑x2 / Real.log ↑x2 ^ (2 : ℕ) ≤ ↑{x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) := by
  obtain ⟨M₁, hM₁⟩ := h₁
  obtain ⟨M₂, hM₂⟩ := h₂
  refine ⟨max M₁ M₂ + 2, ?_⟩
  intro X hX
  have h1 : M₁ ≤ max M₁ M₂ := Nat.le_max_left M₁ M₂
  have h2 : M₂ ≤ max M₁ M₂ := Nat.le_max_right M₁ M₂
  have hX2 : (2 : ℕ) ≤ X := by omega
  have hXM₁ : M₁ ≤ X := by omega
  have hXM₂ : M₂ ≤ X := by omega
  have ha1 := hM₁ X hXM₁
  have ha2 := hM₂ X hXM₂
  have hXpos : (1 : ℝ) < (↑X : ℝ) := by
    have h2' : (2 : ℝ) ≤ (↑X : ℝ) := by exact_mod_cast hX2
    linarith
  have hlog : (0 : ℝ) < Real.log (↑X : ℝ) := Real.log_pos hXpos
  set m : ℕ := (3 * X + 1) / 2 with hmdef
  rw [hmdef] at ha1 ha2
  have hmX : X < m := by omega
  have hm2 : m < 2 * X := by omega
  have hsplit : ((Finset.Ioc X m).filter (fun x4 => Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ)))) ∪
      ((Finset.Ioc m (2 * X)).filter (fun x4 => Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ)))) =
      (Finset.Ioc X (2 * X)).filter (fun x4 => Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))) := by
    rw [← Finset.filter_union]
    congr 1
    ext n
    simp only [Finset.mem_union, Finset.mem_Ioc]
    apply Iff.intro
    · intro h
      omega
    · intro h
      omega
  have hdisj : Disjoint ((Finset.Ioc X m).filter (fun x4 => Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))))
      ((Finset.Ioc m (2 * X)).filter (fun x4 => Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ)))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have e1 : n ∈ Finset.Ioc X m := (Finset.mem_filter.mp hn1).1
    have e2 : n ∈ Finset.Ioc m (2 * X) := (Finset.mem_filter.mp hn2).1
    have hnle := (Finset.mem_Ioc.mp e1).2
    have hmlt := (Finset.mem_Ioc.mp e2).1
    exact absurd hmlt (by omega)
  have hsum : ((Finset.Ioc X m).filter (fun x4 => Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ)))).card +
      ((Finset.Ioc m (2 * X)).filter (fun x4 => Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ)))).card =
      ((Finset.Ioc X (2 * X)).filter (fun x4 => Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ)))).card := by
    rw [← hsplit]
    exact (Finset.card_union_of_disjoint hdisj).symm
  have harith : (↑X : ℝ) / Real.log (↑X : ℝ) ^ (2 : ℕ) = 2 * (((↑X : ℝ) / 2) / Real.log (↑X : ℝ) ^ (2 : ℕ)) := by
    field_simp [hlog.ne']
  rw [harith, ← hsum]
  simp only [Nat.cast_add]
  linarith
