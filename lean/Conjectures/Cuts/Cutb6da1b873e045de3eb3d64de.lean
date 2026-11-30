import Mathlib

/-!
# Cut: split L-goldbach-bulk-fixed-288 by the residue class of n modulo 4

The frozen target asserts, for every sufficiently large even n, the signed
floor `-(n)/288 <= Re(I n (high n) (high n))` at the original frequency. An
even n is either divisible by 4 or congruent to 2 modulo 4, so the target is
recovered from two residue-class-restricted statements by a case split on
`n % 4`. Each premise is a closed proposition strictly weaker than the frozen
statement on its class, and neither alone covers every even n, so this is a
genuine two-premise reduction.

This differs from the existing 10^12-window cut: that one splits the *size* of
n into a finite initial segment and a tail, whereas this one splits the *residue
class* of n. The two splittings are independent dimensions.
-/

-- child 1 zh: 被 4 整除的偶数：存在阈值 N，使每个不小于 N 且被 4 整除的 n 都满足 -(n/288) 不超过原频率高高项深次弧积分实部。
-- child 1 en: Even n divisible by 4: there is a threshold N such that every n >= N with 4 | n satisfies -(n/288) <= Re(I n (high n) (high n)).
-- child 2 zh: 模 4 余 2 的偶数：存在阈值 N，使每个不小于 N 且模 4 余 2 的 n 都满足同一单侧下界。
-- child 2 en: Even n congruent to 2 modulo 4: there is a threshold N such that every n >= N with n % 4 = 2 satisfies the same one-sided floor.

theorem Conjectures.Cuts.Cutb6da1b873e045de3eb3d64de
    (h₁ : let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let low := fun (n k : ℕ) => if k^3≤n then w k else 0; let high := fun (n k : ℕ) => w k-low n k; let I := fun (n:ℕ) (a b:ℕ→ℝ) => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume; ∃ N : ℕ, ∀ n ≥ N, 4 ∣ n → -(n:ℝ)/288 ≤ (I n (high n) (high n)).re)
    (h₂ : let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let low := fun (n k : ℕ) => if k^3≤n then w k else 0; let high := fun (n k : ℕ) => w k-low n k; let I := fun (n:ℕ) (a b:ℕ→ℝ) => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume; ∃ N : ℕ, ∀ n ≥ N, n % 4 = 2 → -(n:ℝ)/288 ≤ (I n (high n) (high n)).re) :
    (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let low := fun (n k : ℕ) => if k^3≤n then w k else 0; let high := fun (n k : ℕ) => w k-low n k; let I := fun (n:ℕ) (a b:ℕ→ℝ) => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume; ∃ N : ℕ, ∀ n ≥ N, Even n → -(n:ℝ)/288 ≤ (I n (high n) (high n)).re) := by
  dsimp only
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn hEven
  have hmod : n % 4 = 0 ∨ n % 4 = 2 := by
    rw [even_iff_two_dvd] at hEven
    obtain ⟨k, rfl⟩ := hEven
    omega
  rcases hmod with h0 | h2
  · have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
    exact hN₁ n hn₁ (Nat.dvd_of_mod_eq_zero h0)
  · have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
    exact hN₂ n hn₂ h2
