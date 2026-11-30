import Mathlib

-- child 1 zh: 对充分大的偶数，按对数四次方精度向下取整的削峰权，其带符号积分在原下界上保留 n 除以对数尺度的余量。
-- child 1 en: On large even targets the signed integral of the quantized capped weight exceeds the target floor by n divided by the logarithmic scale.
-- child 2 zh: 对任意连续实权按同一权值网格向下取整时，积分的变化绝对值最终至多为 n 除以对数尺度。
-- child 2 en: For every continuous real weight, quantization on the same value grid eventually changes the signed integral by at most n divided by the logarithmic scale, uniformly over weights.

theorem Conjectures.Cuts.Cut1d800208b2be367da46aaf59
    (hGrid :
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0
      let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t))
      let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
      let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}
      let low := fun (n k : ℕ) => if k^3≤n then w k else 0
      let high := fun (n k : ℕ) => w k-low n k
      let L := fun n : ℕ => max 1 (Nat.log 2 n / 2)
      let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ)
      let J := fun (n : ℕ) (v : ℝ → ℝ) => (intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => (v u:ℂ)*S n (high n) u*S n (high n) u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume).re
      let A := fun n : ℕ => 1 + (Nat.log 2 (n+2) : ℝ)
      ∃ N : ℕ, ∀ n ≥ N, Even n →
        -(n : ℝ) / 1152 + (n : ℝ) / A n ≤
          J n (fun t => (⌊(A n)^4 * min (K n t) (1/2)⌋ : ℝ) / (A n)^4))
    (hError :
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0
      let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t))
      let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
      let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}
      let low := fun (n k : ℕ) => if k^3≤n then w k else 0
      let high := fun (n k : ℕ) => w k-low n k
      let J := fun (n : ℕ) (v : ℝ → ℝ) => (intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => (v u:ℂ)*S n (high n) u*S n (high n) u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume).re
      let A := fun n : ℕ => 1 + (Nat.log 2 (n+2) : ℝ)
      ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℝ → ℝ, Continuous v →
        |J n v - J n (fun t => (⌊(A n)^4 * v t⌋ : ℝ) / (A n)^4)| ≤
          (n : ℝ) / A n) :
    (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let low := fun (n k : ℕ) => if k^3≤n then w k else 0; let high := fun (n k : ℕ) => w k-low n k; let I := fun (n:ℕ) (a b:ℕ→ℝ) => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume; let L := fun n : ℕ => max 1 (Nat.log 2 n / 2); let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ); let J := fun (n : ℕ) (v : ℝ → ℝ) => (intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => (v u:ℂ)*S n (high n) u*S n (high n) u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume).re; ∃ N : ℕ, ∀ n ≥ N, Even n → -(n:ℝ)/1152 ≤ J n (fun t => min (K n t) (1/2))) := by
  intro w E S Q arcs low high I L K J
  let A := fun n : ℕ => 1 + (Nat.log 2 (n+2) : ℝ)
  obtain ⟨N₁, h₁⟩ := hGrid
  obtain ⟨N₂, h₂⟩ := hError
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn heven
  let v := fun t : ℝ => min (K n t) (1/2)
  let vGrid := fun t : ℝ => (⌊(A n)^4 * v t⌋ : ℝ) / (A n)^4
  have hv : Continuous v := by
    dsimp only [v, K]
    simp only [div_eq_mul_inv]
    fun_prop
  have hfloor : -(n : ℝ) / 1152 + (n : ℝ) / A n ≤ J n vGrid :=
    h₁ n ((le_max_left N₁ N₂).trans hn) heven
  have hdiff : |J n v - J n vGrid| ≤ (n : ℝ) / A n :=
    h₂ n ((le_max_right N₁ N₂).trans hn) v hv
  change -(n : ℝ) / 1152 ≤ J n v
  linarith only [hfloor, (abs_le.mp hdiff).1]
