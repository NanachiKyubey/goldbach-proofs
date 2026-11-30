import Mathlib

/-- Comparison factor: the Euler factor shape at every index from three on. -/
private noncomputable def ssCmp (n : ℕ) : ℝ :=
  if 3 ≤ n then (1 : ℝ) - (1 : ℝ) / ((n : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)

private theorem cmp_pos (n : ℕ) : 0 < ssCmp n := by
  unfold ssCmp
  split_ifs with h
  · have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    have h4 : (4 : ℝ) ≤ ((n : ℝ) - 1) ^ (2 : ℕ) := by nlinarith
    have h5 : (1 : ℝ) / ((n : ℝ) - 1) ^ (2 : ℕ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) h4
    linarith
  · norm_num

private theorem cmp_le_one (n : ℕ) : ssCmp n ≤ 1 := by
  unfold ssCmp
  split_ifs with h
  · have h0 : (0 : ℝ) ≤ (1 : ℝ) / ((n : ℝ) - 1) ^ (2 : ℕ) := by positivity
    linarith
  · exact le_refl _

/-- Telescoping closed form of the comparison product. -/
private theorem cmp_prod (m : ℕ) :
    ∏ n ∈ Finset.range (m + 3), ssCmp n = ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1)) := by
  induction m with
  | zero =>
    simp [Finset.prod_range_succ, ssCmp]
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 from rfl, Finset.prod_range_succ, ih]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h3 : 3 ≤ k + 3 := by omega
    unfold ssCmp
    rw [ite_eq_left h3]
    push_cast
    have h1 : ((k : ℝ) + 3 - 1) ≠ 0 := by linarith
    have h2 : ((k : ℝ) + 1) ≠ 0 := by linarith
    have h4 : ((k : ℝ) + 1 + 1) ≠ 0 := by linarith
    field_simp
    ring

/-- The Euler factor of the singular-series constant. -/
private noncomputable def ssEul (n : ℕ) : ℝ :=
  if Nat.Prime n ∧ (2 : ℕ) < n then (1 : ℝ) - (1 : ℝ) / ((n : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)

private theorem factor_pos (n : ℕ) : 0 < ssEul n := by
  unfold ssEul
  split_ifs with h
  · have h3 : 3 ≤ n := h.2
    have hc := cmp_pos n
    unfold ssCmp at hc
    rwa [ite_eq_left h3] at hc
  · norm_num

private theorem factor_le_one (n : ℕ) : ssEul n ≤ 1 := by
  unfold ssEul
  split_ifs with h
  · have h0 : (0 : ℝ) ≤ (1 : ℝ) / ((n : ℝ) - 1) ^ (2 : ℕ) := by positivity
    linarith
  · exact le_refl _

private theorem cmp_le_factor (n : ℕ) : ssCmp n ≤ ssEul n := by
  unfold ssEul
  split_ifs with h
  · have h3 : 3 ≤ n := h.2
    unfold ssCmp
    rw [ite_eq_left h3]
  · exact cmp_le_one n

/-- Every finite product lies between one half and one. -/
private theorem finite_bounds (s : Finset ℕ) :
    (1 / 2 : ℝ) ≤ ∏ n ∈ s, ssEul n ∧ ∏ n ∈ s, ssEul n ≤ 1 := by
  constructor
  · obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
    have hsub : s ⊆ Finset.range (N + 3) :=
      hN.trans (Finset.range_subset_range.mpr (by omega))
    have hsplit : (∏ n ∈ Finset.range (N + 3) \ s, ssCmp n) * ∏ n ∈ s, ssCmp n
        = ∏ n ∈ Finset.range (N + 3), ssCmp n := Finset.prod_sdiff hsub
    have hrest : ∏ n ∈ Finset.range (N + 3) \ s, ssCmp n ≤ 1 := by
      have h : ∏ n ∈ Finset.range (N + 3) \ s, ssCmp n ≤ ∏ _n ∈ Finset.range (N + 3) \ s, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun n _ => (cmp_pos n).le) (fun n _ => cmp_le_one n)
      simpa using h
    have hspos : 0 < ∏ n ∈ s, ssCmp n := Finset.prod_pos (fun n _ => cmp_pos n)
    have hfull : (1 / 2 : ℝ) ≤ ∏ n ∈ Finset.range (N + 3), ssCmp n := by
      rw [cmp_prod N]
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hcmp : (1 / 2 : ℝ) ≤ ∏ n ∈ s, ssCmp n := by nlinarith
    exact hcmp.trans (Finset.prod_le_prod₀ (fun n _ => (cmp_pos n).le) (fun n _ => cmp_le_factor n))
  · have h : ∏ n ∈ s, ssEul n ≤ ∏ _n ∈ s, (1 : ℝ) :=
      Finset.prod_le_prod₀ (fun n _ => (factor_pos n).le) (fun n _ => factor_le_one n)
    simpa using h

theorem Conjectures.Cuts.Taskfe1606f283ce207e2339c7a1 : (have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / (↑x1 - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); (0 : ℝ) < x1 ∧ x1 ≤ (2 : ℝ)) := by
  show (0 : ℝ) < (∏' (n : ℕ), ssEul n) ∧ (∏' (n : ℕ), ssEul n) ≤ (2 : ℝ)
  by_cases hm : Multipliable ssEul
  · have hp := hm.hasProd
    have hlo : (1 / 2 : ℝ) ≤ ∏' (n : ℕ), ssEul n :=
      ge_of_tendsto' hp (fun s => (finite_bounds s).1)
    have hhi : (∏' (n : ℕ), ssEul n) ≤ 1 :=
      le_of_tendsto' hp (fun s => (finite_bounds s).2)
    constructor <;> linarith
  · rw [tprod_eq_one_of_not_multipliable hm]
    norm_num
