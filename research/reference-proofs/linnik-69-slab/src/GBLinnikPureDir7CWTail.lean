import GBLinnikTransferDP
namespace GBLinnikTransfer
open Finset

theorem iterate_add {σ : Type*} (l r : σ → σ) (w : σ → ℝ) (m n : ℕ) (u : σ → ℝ) :
    iterate l r w (m+n) u = iterate l r w m (iterate l r w n u) := by
  induction m with
  | zero => simp [iterate]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [iterate,ih]

/-- One finite prefix plus a subeigenvector inequality and a positive homogeneous
observable certify every remaining pure truncation length. -/
theorem pureTail_observable {σ : Type*} (l r : σ → σ) (w u v : σ → ℝ)
    (n₀ : ℕ) (lam : ℝ) (hLam : 0 ≤ lam) (hw : ∀ i, 0 ≤ w i)
    (hPrefix : ∀ j, iterate l r w n₀ u j ≤ v j)
    (hV : ∀ j, step l r w v j ≤ lam*v j)
    (eval : (σ → ℝ) → ℝ)
    (heval : ∀ f g, (∀ j, f j ≤ g j) → eval f ≤ eval g)
    (hom : ∀ (a : ℝ) (g : σ → ℝ), 0 ≤ a → eval (fun j => a*g j) = a*eval g) (n : ℕ) :
    eval (iterate l r w (n+n₀) u) ≤ lam^n*eval v := by
  rw [iterate_add, ← hom _ _ (pow_nonneg hLam _)]
  apply heval
  intro j
  have h := iterate_le_witness l r w (iterate l r w n₀ u) v 1 lam
    zero_le_one hLam hw (fun j => by simpa only [one_mul] using hPrefix j) hV n j
  simpa only [one_mul] using h

theorem twoFejer_finalize_tail {σ : Type*} [Fintype σ]
    (l r : σ → σ) (w₁ w₂ w u v : σ → ℝ) (n₀ : ℕ) (lam : ℝ)
    (hLam : 0 ≤ lam) (hw₁ : ∀ j, 0 ≤ w₁ j) (hw₂ : ∀ j, 0 ≤ w₂ j)
    (hw : ∀ j, 0 ≤ w j)
    (hPrefix : ∀ j, iterate l r w n₀ u j ≤ v j)
    (hV : ∀ j, step l r w v j ≤ lam*v j) (n : ℕ) :
    (∑ j, step l r w₁ (step l r w₂ (iterate l r w (n+n₀) u)) j) ≤
      lam^n * ∑ j, step l r w₁ (step l r w₂ v) j := by
  apply pureTail_observable l r w u v n₀ lam hLam hw hPrefix hV
    (fun f => ∑ j, step l r w₁ (step l r w₂ f) j)
  · intro f g hfg
    exact Finset.sum_le_sum fun j _ => step_mono l r w₁ _ _ hw₁ (step_mono l r w₂ f g hw₂ hfg) j
  · intro a f ha
    have he (z g : σ → ℝ) (j : σ) :
        step l r z (fun i => a*g i) j = a*step l r z g j := by unfold step; ring
    have he₂ : step l r w₂ (fun i => a*f i) = fun j => a*step l r w₂ f j := funext (he _ _)
    rw [he₂]
    simp_rw [he w₁, ← Finset.mul_sum]

#print axioms twoFejer_finalize_tail
end GBLinnikTransfer

