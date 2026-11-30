import GBLinnikGateFreeMomentGeneral
import GBLinnikPureDir7CWTail

namespace GBLinnikGateFree
open Finset GBLinnikTransfer

public theorem schedule_append {σ : Type*} (l r : σ → σ) (a b : List (σ → ℝ)) (f : σ → ℝ) :
    schedule l r (a++b) f = schedule l r a (schedule l r b f) := by
  induction a with
  | nil => rfl
  | cons w a ih => simp [schedule,ih]

public theorem schedule_rep {σ : Type*} (l r : σ → σ) (w : σ → ℝ) (n : ℕ) (f : σ → ℝ) :
    schedule l r (List.replicate n w) f = iterate l r w n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,schedule,iterate,ih]

private theorem capSound {B : ℕ} {p q a : ℚ} {w : List ℕ}
    (h : cap B p q a w) :
    Continuous (osc p q a) ∧ Function.Periodic (osc p q a) 1 ∧ (∀ x, 0 ≤ osc p q a x) ∧
    (∀ (j : Fin (2^(B+1))), 0 ≤ ((readPow w j:ℝ)/scale)) ∧
    ∀ (j : Fin (2^(B+1))) (x : ℝ), (j.val:ℝ)/(2:ℝ)^(B+1) ≤ x →
      x ≤ ((j.val:ℝ)+1)/(2:ℝ)^(B+1) → osc p q a x ≤ 2*((readPow w j:ℝ)/scale) := by
  refine ⟨?_,?_,fun _ => (Real.exp_pos _).le,fun _ => by positivity,h⟩
  · unfold osc; fun_prop
  · intro x
    unfold osc
    rw [show 2*Real.pi*(x+1)=2*Real.pi*x+2*Real.pi by ring,Real.cos_add_two_pi,Real.sin_add_two_pi]

noncomputable def row {B : ℕ} (w : List ℕ) (i : Fin (2^(B+1))) : ℝ :=
    (readPow w i:ℝ)/scale

theorem moment_le_cw {B n n₀ : ℕ} {p q t : ℚ} {W₁ W₂ W₃ : List ℕ}
    {v : Fin (2^(B+1)) → ℝ} {lam Q : ℝ}
    (h1 : cap B p q (t/3) W₁) (h2 : cap B p q (2*t/3) W₂) (h3 : cap B p q t W₃)
    (hlam : 0≤lam)
    (hPrefix : ∀ j,
      iterate (nextB (B+1) false) (nextB (B+1) true) (row W₃) n₀
        (step (nextB (B+1) false) (nextB (B+1) true) (row W₂)
          (step (nextB (B+1) false) (nextB (B+1) true) (row W₁) (fun _ => 1))) j ≤ v j)
    (hEig : ∀ j, step (nextB (B+1) false) (nextB (B+1) true) (row W₃) v j ≤ lam*v j)
    (hQ : (∑ j, step (nextB (B+1) false) (nextB (B+1) true) (row W₁)
        (step (nextB (B+1) false) (nextB (B+1) true) (row W₂) v) j) /(2:ℝ)^(B+1) ≤ Q) :
    moment p q t (n+n₀) ≤ lam^n*Q := by
  let l := nextB (B+1) false
  let r := nextB (B+1) true
  let u := step l r (row W₂) (step l r (row W₁) (fun _ => 1))
  have hH (w : List ℕ) (j : Fin (2^(B+1))) : 0 ≤ row w j := by unfold row; positivity
  have hG (m : ℕ) :
      List.Forall₂ (fun g (w : Fin (2^(B+1)) → ℝ) =>
          Continuous g ∧ Function.Periodic g 1 ∧ (∀ x, 0 ≤ g x) ∧ (∀ j, 0 ≤ w j) ∧
          ∀ j x, (j.val:ℝ)/(2:ℝ)^(B+1) ≤ x → x ≤ ((j.val:ℝ)+1)/(2:ℝ)^(B+1) → g x ≤ 2*w j)
        (oscillators p q t m) (row W₁ :: row W₂ :: List.replicate m (row W₃) ++ [row W₂,row W₁]) := by
    have H1 := capSound h1
    have H2 := capSound h2
    have H3 := capSound h3
    unfold oscillators
    simp only [List.cons_append,List.nil_append]
    refine List.Forall₂.cons H1 (List.Forall₂.cons H2 ?_)
    induction m with
    | zero => exact List.Forall₂.cons H2 (List.Forall₂.cons H1 List.Forall₂.nil)
    | succ m ih =>
      simp only [List.replicate_succ,List.cons_append]
      exact List.Forall₂.cons H3 ih
  unfold moment
  refine (orbitIntegral_le (hG (n+n₀))).trans ?_
  simp only [schedule, schedule_append, schedule_rep, l, r, u]
  change (∑ j, step l r (row W₁) (step l r (row W₂) (iterate l r (row W₃) (n+n₀) u)) j) /
      (2:ℝ)^(B+1) ≤ _
  have h := twoFejer_finalize_tail l r (row W₁) (row W₂) (row W₃) u v n₀ lam hlam
    (hH W₁) (hH W₂) (hH W₃) hPrefix hEig n
  exact (div_le_div_of_nonneg_right h (by positivity)).trans (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hQ (pow_nonneg hlam _))

end GBLinnikGateFree
#print axioms GBLinnikGateFree.moment_le_cw
