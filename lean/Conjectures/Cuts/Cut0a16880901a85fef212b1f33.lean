import Mathlib

-- Cut of L-goldbach-farey-matched-semiprime-cofactors (farey-inverse-sieve route).
-- Bottleneck (task brief): the matched least-factor strip has exponent width about
-- 1/log n, thinner than fixed factor rectangles, so fixed-rectangle asymptotics do
-- not apply directly. Discussion 3819 records the farey line as a 2D sieve problem.
-- This cut separates the two independent difficulties:
-- child 1 zh: 去掉最小因子匹配条件后，基础粗糙半素数表示的幂节省例外集估计。
-- child 1 en: Power-saving exceptional set for base rough semiprime representations,
--   dropping the matched least-factor condition.
-- child 2 zh: 充分大偶数上，匹配表示数占基础表示数的一个正比例（比例转移）。
-- child 2 en: For large even targets, matched representations form a positive
--   proportion of the base representations (proportion transfer).
-- Assembly: scale the child 1 constant by the child 2 proportion; beyond both
-- thresholds the matched exceptional set is contained in the base exceptional set.
-- Sources: task brief and discussion 3819 (farey 2D sieve context). No outside
-- proof modules are imported; the assembly is elementary counting and real bounds.

theorem Conjectures.Cuts.Cut0a16880901a85fef212b1f33 (h₁ : ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, ((((Finset.Icc X (2*X)).filter Even).filter (fun (n : ℕ) => (((Finset.Icc ((n+2)/3) ((2*n)/3)).filter (fun (u : ℕ) => u.Coprime n ∧ ⌊(n:ℝ)^(1/3:ℝ)⌋₊ < (u*(n-u)).minFac ∧ u.primeFactorsList.length = 2 ∧ (n-u).primeFactorsList.length = 2)).card:ℝ) < κ*(n:ℝ)/(Real.log (n:ℝ))^3)).card:ℝ) ≤ (X:ℝ)^(1-δ)) (h₂ : ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ n ≥ T, Even n → (((Finset.Icc ((n+2)/3) ((2*n)/3)).filter (fun (u : ℕ) => u.Coprime n ∧ ⌊(n:ℝ)^(1/3:ℝ)⌋₊ < (u*(n-u)).minFac ∧ u.primeFactorsList.length = 2 ∧ (n-u).primeFactorsList.length = 2 ∧ u.minFac ≤ 2*(n-u).minFac ∧ (n-u).minFac ≤ 2*u.minFac)).card:ℝ) ≥ c * (((Finset.Icc ((n+2)/3) ((2*n)/3)).filter (fun (u : ℕ) => u.Coprime n ∧ ⌊(n:ℝ)^(1/3:ℝ)⌋₊ < (u*(n-u)).minFac ∧ u.primeFactorsList.length = 2 ∧ (n-u).primeFactorsList.length = 2)).card:ℝ)) : (by
  classical
  exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B := fun X : ℕ => (Finset.Icc X (2*X)).filter Even; let good := fun n u : ℕ => u.Coprime n ∧ (Z₁ n) < (u*(n-u)).minFac ∧ u.primeFactorsList.length=2 ∧ (n-u).primeFactorsList.length=2 ∧ u.minFac ≤ 2*(n-u).minFac ∧ (n-u).minFac ≤ 2*u.minFac; ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, (((B X).filter (fun n => (((I n).filter (good n)).card:ℝ) < κ*(n:ℝ)/(Real.log (n:ℝ))^3)).card:ℝ) ≤ (X:ℝ)^(1-δ)) := by
  classical
  dsimp only
  rcases h₁ with ⟨κ, δ, hκ, hδ, hδ1, T₁, hT₁⟩
  rcases h₂ with ⟨c, hc, T₂, hT₂⟩
  refine ⟨c * κ, δ, mul_pos hc hκ, hδ, hδ1, max T₁ T₂, ?_⟩
  intro X hX
  have hX1 : T₁ ≤ X := le_trans (le_max_left T₁ T₂) hX
  have hX2 : T₂ ≤ X := le_trans (le_max_right T₁ T₂) hX
  refine le_trans ?_ (hT₁ X hX1)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  have hmem := Finset.mem_filter.mp hn
  have hBX : n ∈ (Finset.Icc X (2*X)).filter Even := hmem.1
  have hmem2 := Finset.mem_filter.mp hBX
  have heven : Even n := hmem2.2
  have hnX : X ≤ n := (Finset.mem_Icc.mp hmem2.1).1
  have hlt : (((Finset.Icc ((n+2)/3) ((2*n)/3)).filter (fun (u : ℕ) => u.Coprime n ∧ ⌊(n:ℝ)^(1/3:ℝ)⌋₊ < (u*(n-u)).minFac ∧ u.primeFactorsList.length = 2 ∧ (n-u).primeFactorsList.length = 2 ∧ u.minFac ≤ 2*(n-u).minFac ∧ (n-u).minFac ≤ 2*u.minFac)).card:ℝ) < (c * κ)*(n:ℝ)/(Real.log (n:ℝ))^3 := hmem.2
  apply Finset.mem_filter.mpr
  refine ⟨hBX, ?_⟩
  have hge := hT₂ n (le_trans hX2 hnX) heven
  have hrewrite : (c * κ) * (n:ℝ) / (Real.log (n:ℝ))^3 = c * (κ * (n:ℝ) / (Real.log (n:ℝ))^3) := by ring
  have hchain : c * (((Finset.Icc ((n+2)/3) ((2*n)/3)).filter (fun (u : ℕ) => u.Coprime n ∧ ⌊(n:ℝ)^(1/3:ℝ)⌋₊ < (u*(n-u)).minFac ∧ u.primeFactorsList.length = 2 ∧ (n-u).primeFactorsList.length = 2)).card:ℝ) < c * (κ * (n:ℝ) / (Real.log (n:ℝ))^3) := by
    refine lt_of_le_of_lt hge ?_
    rw [← hrewrite]
    exact hlt
  exact lt_of_mul_lt_mul_left hchain (le_of_lt hc)
