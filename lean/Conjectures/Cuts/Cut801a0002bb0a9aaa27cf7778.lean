import Mathlib

-- child 1 zh: 三一致超图概率删点界：对任意网格点集 T ⊆ [0, q)² 与抽样权重 p ∈ [0, 1]，存在无三点共线子集 S ⊆ T，满足 p·|T| - p³·E(T) ≤ |S|，其中 E(T) 为 T 中严格字典序共线三元组数。
-- child 1 en: 3-uniform hypergraph alteration bound: for any grid subset T in [0, q)^2 and sampling weight p in [0, 1], there is a no-three-in-line subset S of T with p*|T| - p^3*E(T) <= |S|, where E(T) is the number of strictly lexicographically ordered collinear triples in T.
-- child 2 zh: 过采样网格构造：存在 d > 0 与 M，使对每个充分大的模四余一素数 q ≥ M，存在网格点集 T ⊆ [0, q)² 满足 3·(3/2 + d)·q ≤ 2·|T| 且 27·E(T)·((3/2 + d)·q)² ≤ 4·|T|³。
-- child 2 en: Oversampled grid construction: there exist d > 0 and M such that every prime q >= M congruent to 1 mod 4 admits a grid subset T in [0, q)^2 with 3*(3/2 + d)*q <= 2*|T| and 27*E(T)*((3/2 + d)*q)^2 <= 4*|T|^3.

theorem Conjectures.Cuts.Cut801a0002bb0a9aaa27cf7778
    (hAlteration :
      ∀ (q : ℕ) (T : Finset (ℕ × ℕ)) (p : ℝ),
        (∀ z ∈ T, z.1 < q ∧ z.2 < q) →
        (0 : ℝ) ≤ p → p ≤ (1 : ℝ) →
        ∃ S : Finset (ℕ × ℕ), S ⊆ T ∧
          (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
            ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠
              ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))) ∧
          p * (T.card : ℝ) - p ^ (3 : ℕ) *
            ((((T ×ˢ T) ×ˢ T).filter (fun t =>
              (t.1.1.1 < t.1.2.1 ∨ t.1.1.1 = t.1.2.1 ∧ t.1.1.2 < t.1.2.2) ∧
              (t.1.2.1 < t.2.1 ∨ t.1.2.1 = t.2.1 ∧ t.1.2.2 < t.2.2) ∧
              ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
                ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ)))).card : ℝ) ≤
            (S.card : ℝ))
    (hOversampled :
      ∃ d : ℝ, (0 : ℝ) < d ∧ ∃ M : ℕ, ∀ q : ℕ, M ≤ q → Nat.Prime q →
        (∃ k : ℕ, q = (4 : ℕ) * k + (1 : ℕ)) →
        ∃ T : Finset (ℕ × ℕ), (∀ z ∈ T, z.1 < q ∧ z.2 < q) ∧
          (3 : ℝ) * (((3 / 2 : ℝ) + d) * (q : ℝ)) ≤ (2 : ℝ) * (T.card : ℝ) ∧
          (27 : ℝ) *
            ((((T ×ˢ T) ×ˢ T).filter (fun t =>
              (t.1.1.1 < t.1.2.1 ∨ t.1.1.1 = t.1.2.1 ∧ t.1.1.2 < t.1.2.2) ∧
              (t.1.2.1 < t.2.1 ∨ t.1.2.1 = t.2.1 ∧ t.1.2.2 < t.2.2) ∧
              ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
                ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ)))).card : ℝ) *
            (((3 / 2 : ℝ) + d) * (q : ℝ)) ^ (2 : ℕ) ≤
            (4 : ℝ) * (T.card : ℝ) ^ (3 : ℕ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Nat.Prime x3 → (∃ (x6 : ℕ), x3 = (4 : ℕ) * x6 + (1 : ℕ)) → ∃ (x7 : Finset (ℕ × ℕ)), ((∀ x8 ∈ x7, x8.1 < x3 ∧ x8.2 < x3) ∧ ∀ x8 ∈ x7, ∀ x10 ∈ x7, ∀ x12 ∈ x7, x8 ≠ x10 → x8 ≠ x12 → x10 ≠ x12 → ((↑x10.1 : ℤ) - (↑x8.1 : ℤ)) * ((↑x12.2 : ℤ) - (↑x8.2 : ℤ)) ≠ ((↑x10.2 : ℤ) - (↑x8.2 : ℤ)) * ((↑x12.1 : ℤ) - (↑x8.1 : ℤ))) ∧ ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) ≤ (↑x7.card : ℝ)) := by
  obtain ⟨d, hd, M, hbuild⟩ := hOversampled
  refine ⟨d, hd, M, ?_⟩
  intro q hqM hqPrime hqMod
  obtain ⟨T, hGrid, hSize, hCubic⟩ := hbuild q hqM hqPrime hqMod
  let E : ℝ :=
    ((((T ×ˢ T) ×ˢ T).filter (fun t =>
      (t.1.1.1 < t.1.2.1 ∨ t.1.1.1 = t.1.2.1 ∧ t.1.1.2 < t.1.2.2) ∧
      (t.1.2.1 < t.2.1 ∨ t.1.2.1 = t.2.1 ∧ t.1.2.2 < t.2.2) ∧
      ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
        ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ)))).card : ℝ)
  let X : ℝ := ((3 / 2 : ℝ) + d) * (q : ℝ)
  let t : ℝ := (T.card : ℝ)
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqPrime.pos
  have hXpos : (0 : ℝ) < X := by
    dsimp [X]
    nlinarith only [hd, hqPos]
  have htpos : (0 : ℝ) < t := by
    change (3 : ℝ) * X ≤ (2 : ℝ) * t at hSize
    linarith only [hXpos, hSize]
  have hEnonneg : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  by_cases hSparse : (3 : ℝ) * E ≤ t
  · obtain ⟨S, hSub, hNoThree, hCard⟩ := hAlteration q T (1 : ℝ) hGrid (by norm_num) le_rfl
    refine ⟨S, ⟨fun z hz => hGrid z (hSub hz), hNoThree⟩, ?_⟩
    change (1 : ℝ) * t - (1 : ℝ) ^ (3 : ℕ) * E ≤ (S.card : ℝ) at hCard
    change (3 : ℝ) * X ≤ (2 : ℝ) * t at hSize
    change X ≤ (S.card : ℝ)
    linarith only [hSparse, hSize, hCard]
  · push Not at hSparse
    have hEpos : (0 : ℝ) < E := by linarith only [htpos, hSparse]
    have h3Epos : (0 : ℝ) < (3 : ℝ) * E := by linarith only [hEpos]
    let p : ℝ := Real.sqrt (t / ((3 : ℝ) * E))
    have hp0 : (0 : ℝ) ≤ p := Real.sqrt_nonneg _
    have hfrac_le : t / ((3 : ℝ) * E) ≤ (1 : ℝ) := (div_le_one h3Epos).mpr (le_of_lt hSparse)
    have hp1 : p ≤ (1 : ℝ) := by
      calc
        p = Real.sqrt (t / ((3 : ℝ) * E)) := rfl
        _ ≤ Real.sqrt (1 : ℝ) := Real.sqrt_le_sqrt hfrac_le
        _ = (1 : ℝ) := Real.sqrt_one
    obtain ⟨S, hSub, hNoThree, hCard⟩ := hAlteration q T p hGrid hp0 hp1
    refine ⟨S, ⟨fun z hz => hGrid z (hSub hz), hNoThree⟩, ?_⟩
    change p * t - p ^ (3 : ℕ) * E ≤ (S.card : ℝ) at hCard
    change (27 : ℝ) * E * X ^ (2 : ℕ) ≤ (4 : ℝ) * t ^ (3 : ℕ) at hCubic
    change X ≤ (S.card : ℝ)
    have hp_sq : p ^ (2 : ℕ) = t / ((3 : ℝ) * E) := Real.sq_sqrt (div_nonneg htpos.le h3Epos.le)
    have hval : p * t - p ^ (3 : ℕ) * E = ((2 / 3 : ℝ) * t) * p := by
      have hp3 : p ^ (3 : ℕ) = p * p ^ (2 : ℕ) := by ring
      rw [hp3, hp_sq]
      field_simp [hEpos.ne']
      ring
    have hrhs_nonneg : (0 : ℝ) ≤ ((2 / 3 : ℝ) * t) * p := by
      exact mul_nonneg (mul_nonneg (by norm_num) htpos.le) hp0
    have hsq_eq : (((2 / 3 : ℝ) * t) * p) ^ (2 : ℕ) = (4 : ℝ) * t ^ (3 : ℕ) / ((27 : ℝ) * E) := by
      calc
        (((2 / 3 : ℝ) * t) * p) ^ (2 : ℕ) = ((4 / 9 : ℝ) * t ^ (2 : ℕ)) * p ^ (2 : ℕ) := by ring
        _ = ((4 / 9 : ℝ) * t ^ (2 : ℕ)) * (t / ((3 : ℝ) * E)) := by rw [hp_sq]
        _ = (4 : ℝ) * t ^ (3 : ℕ) / ((27 : ℝ) * E) := by field_simp [hEpos.ne']; ring
    have hsq_le : X ^ (2 : ℕ) ≤ (((2 / 3 : ℝ) * t) * p) ^ (2 : ℕ) := by
      rw [hsq_eq, le_div_iff₀ (by linarith only [hEpos] : (0 : ℝ) < (27 : ℝ) * E)]
      linarith only [hCubic]
    have hXle : X ≤ ((2 / 3 : ℝ) * t) * p := by
      nlinarith only [hsq_le, hXpos, hrhs_nonneg]
    linarith only [hXle, hval, hCard]
