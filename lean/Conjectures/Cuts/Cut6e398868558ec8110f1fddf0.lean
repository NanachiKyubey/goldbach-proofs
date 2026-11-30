import Mathlib
import Conjectures.Goldbach.BulkBinaryPartition

-- child 1 zh: 完整高段素数次弧积分的最终带符号下界，预算为 −n/1152。
-- child 1 en: Eventual signed floor for the full high-prime minor-arc integral with budget −n/1152.
-- child 2 zh: 互补二次幂频包积分的最终上界，预算为 n/1152。
-- child 2 en: Eventual upper bound for the complementary binary packet with budget n/1152.

theorem Conjectures.Cuts.Cut6e398868558ec8110f1fddf0
    (h₁ : let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0;
      let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I);
      let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t));
      let Q := fun n : ℕ => (Nat.log 2 (n+2))^2;
      let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))};
      let low := fun (n k : ℕ) => if k^3≤n then w k else 0;
      let high := fun (n k : ℕ) => w k-low n k;
      let I := fun (n:ℕ) (a b:ℕ→ℝ) => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume;
      let L := fun n : ℕ => max 1 (Nat.log 2 n / 2);
      let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ);
      let J := fun (n : ℕ) (v : ℝ → ℝ) => (intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => (v u:ℂ)*S n (high n) u*S n (high n) u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume).re;
      ∃ N : ℕ, ∀ n ≥ N, Even n → -(n:ℝ)/1152 ≤ (I n (high n) (high n)).re)
    (h₂ : let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0;
      let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I);
      let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t));
      let Q := fun n : ℕ => (Nat.log 2 (n+2))^2;
      let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))};
      let low := fun (n k : ℕ) => if k^3≤n then w k else 0;
      let high := fun (n k : ℕ) => w k-low n k;
      let I := fun (n:ℕ) (a b:ℕ→ℝ) => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume;
      let L := fun n : ℕ => max 1 (Nat.log 2 n / 2);
      let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ);
      let J := fun (n : ℕ) (v : ℝ → ℝ) => (intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => (v u:ℂ)*S n (high n) u*S n (high n) u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume).re;
      ∃ N : ℕ, ∀ n ≥ N, Even n → J n (fun t => 1-K n t) ≤ (n:ℝ)/1152) :
    (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0;
      let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I);
      let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t));
      let Q := fun n : ℕ => (Nat.log 2 (n+2))^2;
      let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))};
      let low := fun (n k : ℕ) => if k^3≤n then w k else 0;
      let high := fun (n k : ℕ) => w k-low n k;
      let I := fun (n:ℕ) (a b:ℕ→ℝ) => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume;
      let L := fun n : ℕ => max 1 (Nat.log 2 n / 2);
      let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ);
      let J := fun (n : ℕ) (v : ℝ → ℝ) => (intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => (v u:ℂ)*S n (high n) u*S n (high n) u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume).re;
      ∃ N : ℕ, ∀ n ≥ N, Even n → -(n:ℝ)/576 ≤ J n (K n)) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn heven
  have hfull := hN₁ n (le_trans (le_max_left N₁ N₂) hn) heven
  have hcomp := hN₂ n (le_trans (le_max_right N₁ N₂) hn) heven
  have split := Conjectures.Goldbach.BulkBinaryPartition
  linarith only [hfull, hcomp, split n]
