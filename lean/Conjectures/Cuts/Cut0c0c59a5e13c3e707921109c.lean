import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

-- child 1 zh: 对每个素分母统计所有互素分子上的大峰，控制至少有 N^(11/60) 个大峰的带内素分母数。
-- child 1 en: Count all reduced numerators with a large von Mangoldt sum and bound the number of band primes having at least N^(11/60) such numerators.
-- child 2 zh: 保留原来的互素分子选择，只统计所选分子出现大峰且大峰分子总数小于 N^(11/60) 的带内素分母。
-- child 2 en: For each admissible choice, bound the band primes where the chosen numerator has a large sum and fewer than N^(11/60) reduced numerators have large sums.

theorem Conjectures.Cuts.Cut0c0c59a5e13c3e707921109c
    (hDense :
      let S (N : ℕ) (t : ℝ) : ℂ :=
          ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I)
        ∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ N : ℕ, T ≤ N → 2 ≤ N →
          let band := (Finset.Icc 2 N.sqrt).filter fun q => Nat.Prime q ∧ N ≤ 4*q^2
          let bad (q : ℕ) := ((Finset.range q).filter fun a => a.Coprime q).filter
              fun (a : ℕ) => (N : ℝ)^(3/4 : ℝ) < ‖S N ((a : ℝ) / q)‖
          ((band.filter fun q => (N : ℝ)^(11/60 : ℝ) ≤ ((bad q).card : ℝ)).card : ℝ)
            ≤ (N : ℝ)^((19/60 : ℝ) + δ))
    (hSparse :
      let S (N : ℕ) (t : ℝ) : ℂ :=
          ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I)
        ∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ N : ℕ, T ≤ N → 2 ≤ N →
          ∀ chosen : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → chosen q < q ∧ (chosen q).Coprime q) →
          let band := (Finset.Icc 2 N.sqrt).filter fun q => Nat.Prime q ∧ N ≤ 4*q^2
          let bad (q : ℕ) := ((Finset.range q).filter fun a => a.Coprime q).filter
              fun (a : ℕ) => (N : ℝ)^(3/4 : ℝ) < ‖S N ((a : ℝ) / q)‖
          ((band.filter fun q => (N : ℝ)^(3/4 : ℝ) < ‖S N ((chosen q : ℝ) / q)‖ ∧
            ((bad q).card : ℝ) < (N : ℝ)^(11/60 : ℝ)).card : ℝ)
            ≤ (N : ℝ)^((19/60 : ℝ) + δ)) : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * (↑x3 : ℝ) * x2) : ℂ) * Complex.I); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         x4 ≤ x5 →           (2 : ℕ) ≤ x5 →             ∀ (x8 : ℕ → ℕ),               (∀ (x9 : ℕ), Nat.Prime x9 → x8 x9 < x9 ∧ (x8 x9).Coprime x9) →                 have x10 : Finset ℕ := {x10 ∈ Finset.Icc (2 : ℕ) x5.sqrt | Nat.Prime x10 ∧ x5 ≤ (4 : ℕ) * x10 ^ (2 : ℕ)};                 have x11 : ℕ → ℝ := fun (x11 : ℕ) => ‖x1 x5 ((↑(x8 x11) : ℝ) / (↑x11 : ℝ))‖;                 (↑{x12 ∈ x10 | (↑x5 : ℝ) ^ (3 / 4 : ℝ) < x11 x12}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((19 / 60 : ℝ) + x2)) := by
  classical
  let S (N : ℕ) (t : ℝ) : ℂ :=
      ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I)
  intro _ δ hδ
  have hh : 0 < δ / 2 := half_pos hδ
  obtain ⟨Td, hd⟩ := hDense (δ/2) hh
  obtain ⟨Ts, hs⟩ := hSparse (δ/2) hh
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (δ/2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hh).comp tendsto_natCast_atTop_atTop
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hlim) (2 : ℝ))
  refine ⟨max (max Td Ts) T₀, ?_⟩
  intro N hN hN2 chosen hchosen
  let band := (Finset.Icc 2 N.sqrt).filter fun q => Nat.Prime q ∧ N ≤ 4*q^2
  let bad (q : ℕ) := ((Finset.range q).filter fun a => a.Coprime q).filter
        fun (a : ℕ) => (N : ℝ)^(3/4 : ℝ) < ‖S N ((a : ℝ) / q)‖
  let hit (q : ℕ) := (N : ℝ)^(3/4 : ℝ) < ‖S N ((chosen q : ℝ) / q)‖
  let dense := band.filter fun q => (N : ℝ)^(11/60 : ℝ) ≤ ((bad q).card : ℝ)
  let sparse := band.filter fun q => hit q ∧ ((bad q).card : ℝ) < (N : ℝ)^(11/60 : ℝ)
  let allHits := band.filter hit
  have hTN : max Td Ts ≤ N := (le_max_left _ _).trans hN
  have hd' : (dense.card : ℝ) ≤ (N : ℝ)^((19/60 : ℝ) + δ/2) :=
    hd N ((le_max_left _ _).trans hTN) hN2
  have hs' : (sparse.card : ℝ) ≤ (N : ℝ)^((19/60 : ℝ) + δ/2) :=
    hs N ((le_max_right _ _).trans hTN) hN2 chosen hchosen
  have cover : allHits ⊆ dense ∪ sparse := by
    intro q hq
    obtain ⟨hband, hhit⟩ := Finset.mem_filter.mp hq
    by_cases h : (N : ℝ)^(11/60 : ℝ) ≤ ((bad q).card : ℝ)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hband, h⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hband, hhit, lt_of_not_ge h⟩))
  have hc : allHits.card ≤ dense.card + sparse.card :=
    (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have hbase : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have htwo : (2 : ℝ) ≤ (N : ℝ)^(δ/2) := hT₀ N ((le_max_right _ _).trans hN)
  let A : ℝ := (N : ℝ)^((19/60 : ℝ) + δ/2)
  change (allHits.card : ℝ) ≤ (N : ℝ)^((19/60 : ℝ) + δ)
  calc
    _ ≤ (dense.card : ℝ) + sparse.card := by exact_mod_cast hc
    _ ≤ A + A := by exact add_le_add hd' hs'
    _ = A * 2 := (mul_two A).symm
    _ ≤ A * (N : ℝ)^(δ/2) := mul_le_mul_of_nonneg_left htwo (Real.rpow_nonneg hbase.le _)
    _ = (N : ℝ)^((19/60 : ℝ) + δ) := by
      dsimp only [A]
      rw [← Real.rpow_add hbase]
      congr 1
      ring
