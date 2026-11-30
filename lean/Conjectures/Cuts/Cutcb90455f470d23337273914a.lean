import Mathlib

open Finset

set_option maxHeartbeats 1200000 in
-- child 1 zh: 对实数权指数和，把分子 a/p 翻转到 (p-a)/p 不改变模。
-- child 1 en: Reflecting the numerator a/p to (p-a)/p preserves the norm of the real-weight exponential sum.
-- child 2 zh: 在下半分子 2a(p) 不超过 p 时，高振幅素分母的计数上界。
-- child 2 en: The high-amplitude prime-denominator count when 2a(p) is at most p.
theorem Conjectures.Cuts.Cutcb90455f470d23337273914a
    (hconj : ∀ (S : ℕ → ℝ → ℂ),
      (∀ (N : ℕ) (t : ℝ), S N t = ∑ k ∈ Finset.range N,
        ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      ∀ (N p a : ℕ), 0 < p → a < p →
        ‖S N ((a : ℝ) / (p : ℝ))‖ =
          ‖S N (((p - a : ℕ) : ℝ) / (p : ℝ))‖)
    (hlower : ∀ (S : ℕ → ℝ → ℂ),
      (∀ (N : ℕ) (t : ℝ), S N t = ∑ k ∈ Finset.range N,
        ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ a : ℕ → ℕ, (∀ p : ℕ, Nat.Prime p → a p < p ∧ Nat.Coprime (a p) p) →
      let Q := (Finset.Icc 2 N.sqrt).filter
        (fun p => Nat.Prime p ∧ N ≤ 4 * p ^ 2)
      let F := fun p : ℕ => ‖S N ((a p : ℝ) / (p : ℝ))‖
      ((Q.filter (fun p => 2 * a p ≤ p ∧
        (N : ℝ) ^ (3 / 4 : ℝ) < F p)).card : ℝ) ≤
        (N : ℝ) ^ ((19 / 60 : ℝ) + ε)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) =>
      ∑ x3 ∈ Finset.range x1,
        (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3) : ℂ) *
          Complex.exp ((↑((2 : ℝ) * Real.pi * (↑x3 : ℝ) * x2) : ℂ) * Complex.I);
      ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ),
        ∀ (x5 : ℕ), x4 ≤ x5 → (2 : ℕ) ≤ x5 →
          ∀ (x8 : ℕ → ℕ),
            (∀ (x9 : ℕ), Nat.Prime x9 → x8 x9 < x9 ∧ (x8 x9).Coprime x9) →
            have x10 : Finset ℕ := {x10 ∈ Finset.Icc (2 : ℕ) x5.sqrt |
              Nat.Prime x10 ∧ x5 ≤ (4 : ℕ) * x10 ^ (2 : ℕ)};
            have x11 : ℕ → ℝ := fun (x11 : ℕ) =>
              ‖x1 x5 ((↑(x8 x11) : ℝ) / (↑x11 : ℝ))‖;
            (↑{x12 ∈ x10 | ¬(2 : ℕ) * x8 x12 ≤ x12 ∧
              (↑x5 : ℝ) ^ (3 / 4 : ℝ) < x11 x12}.card : ℝ) ≤
              (↑x5 : ℝ) ^ ((19 / 60 : ℝ) + x2)) := by
  dsimp only
  intro ε hε
  let S : ℕ → ℝ → ℂ := fun N t =>
    ∑ k ∈ Finset.range N,
      ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I)
  have hS : ∀ (N : ℕ) (t : ℝ), S N t =
      ∑ k ∈ Finset.range N,
        ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    intro N t
    rfl
  obtain ⟨N₀, hN₀⟩ := hlower S hS ε hε
  refine ⟨N₀, ?_⟩
  intro N hN hNtwo a ha
  let b : ℕ → ℕ := fun p => if 2 * a p ≤ p then a p else p - a p
  have hb_reduced : ∀ p : ℕ, Nat.Prime p → b p < p ∧ Nat.Coprime (b p) p := by
    intro p hp
    obtain ⟨hap, hcop⟩ := ha p hp
    have hppos : 0 < p := hp.pos
    have hapos : 0 < a p := by
      by_contra hle
      have haz : a p = 0 := by omega
      have h1 : Nat.Coprime 0 p := haz ▸ hcop
      have hone : p = 1 := (Nat.coprime_zero_left p).mp h1
      exact hp.ne_one hone
    by_cases hhalf : 2 * a p ≤ p
    · simpa only [b, ite_eq_left hhalf] using And.intro hap hcop
    · have hsublt : p - a p < p := Nat.sub_lt hppos hapos
      have hsubcop : Nat.Coprime (p - a p) p :=
        (Nat.coprime_self_sub_left hap.le).mpr hcop
      simpa only [b, ite_eq_right hhalf] using And.intro hsublt hsubcop
  let Q := (Finset.Icc 2 N.sqrt).filter
    (fun p => Nat.Prime p ∧ N ≤ 4 * p ^ 2)
  let F : ℕ → ℝ := fun p => ‖S N ((a p : ℝ) / (p : ℝ))‖
  let G : ℕ → ℝ := fun p => ‖S N ((b p : ℝ) / (p : ℝ))‖
  let upperBad := Q.filter (fun p => ¬ 2 * a p ≤ p ∧
    (N : ℝ) ^ (3 / 4 : ℝ) < F p)
  let lowerBad := Q.filter (fun p => 2 * b p ≤ p ∧
    (N : ℝ) ^ (3 / 4 : ℝ) < G p)
  have hsub : upperBad ⊆ lowerBad := by
    intro p hp
    simp only [upperBad, Q, Finset.mem_filter] at hp
    obtain ⟨⟨hpI, hpprime, hpsize⟩, hpupper, hplarge⟩ := hp
    obtain ⟨hap, hcop⟩ := ha p hpprime
    have hppos : 0 < p := hpprime.pos
    have hb : b p = p - a p := by simp only [b, ite_eq_right hpupper]
    have hhalf : 2 * b p ≤ p := by rw [hb]; omega
    have hnorm : G p = F p := by
      dsimp only [G, F]
      rw [hb]
      exact (hconj S hS N p (a p) hppos hap).symm
    simp only [lowerBad, Q, Finset.mem_filter]
    exact ⟨⟨hpI, hpprime, hpsize⟩, hhalf, by simpa only [hnorm] using hplarge⟩
  have hreduce : upperBad.card ≤ lowerBad.card := Finset.card_le_card hsub
  have hbound : ((lowerBad.card : ℕ) : ℝ) ≤
      (N : ℝ) ^ ((19 / 60 : ℝ) + ε) := by
    have hraw := hN₀ N hN hNtwo b hb_reduced
    change ((lowerBad.card : ℕ) : ℝ) ≤
      (N : ℝ) ^ ((19 / 60 : ℝ) + ε) at hraw
    exact hraw
  calc
    (↑{x12 ∈ (Finset.Icc (2 : ℕ) N.sqrt).filter
        (fun p => Nat.Prime p ∧ N ≤ 4 * p ^ 2) |
        ¬2 * a x12 ≤ x12 ∧
          (N : ℝ) ^ (3 / 4 : ℝ) <
            ‖S N ((a x12 : ℝ) / (x12 : ℝ))‖}.card : ℝ)
        = (upperBad.card : ℝ) := by rfl
    _ ≤ (lowerBad.card : ℝ) := by exact_mod_cast hreduce
    _ ≤ _ := hbound
