import GBLinnikGatedForwardRun

namespace GBLinnikGatedForward
open Finset GBLinnikTransfer
noncomputable section

def pushNat {σ : Type*} [DecidableEq σ] (d : ℕ) (s : Finset σ)
    (g : Guards σ) (w p : σ→ℕ) (b : σ) : ℕ :=
  ∑ a ∈ s, ((if g.left a=some b then ceilDiv (w a*p a) d else 0) +
    (if g.right a=some b then ceilDiv (w a*p a) d else 0))

theorem pushNat_upper {σ : Type*} [DecidableEq σ] {d scale : ℕ}
    (hd : 0<d) (hs : 0<scale) (s : Finset σ) (g : Guards σ)
    (w p : σ→ℝ) (W P : σ→ℕ) (hw : ∀ a ∈ s, 0≤w a ∧ w a≤(W a:ℝ)/d)
    (hp : ∀ a ∈ s, p a≤(P a:ℝ)/scale) (b : σ) :
    push s g w p b ≤ (pushNat d s g W P b:ℝ)/scale := by
  have hs' : (0:ℝ)<scale := by exact_mod_cast hs
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  unfold push pushNat
  rw [Nat.cast_sum,Finset.sum_div]
  apply sum_le_sum
  intro a ha
  have hm : w a*p a ≤ ((ceilDiv (W a*P a) d : ℕ):ℝ)/scale := by
    have h1 := mul_le_mul_of_nonneg_left (hp a ha) (hw a ha).1
    have h2 := mul_le_mul_of_nonneg_right (hw a ha).2 (by positivity : 0≤(P a:ℝ)/scale)
    refine h1.trans (h2.trans ?_)
    rw [div_mul_div_comm,←div_div]
    apply div_le_div_of_nonneg_right _ hs'.le
    exact_mod_cast div_le_ceilDiv (W a*P a) d hd
  simp only [Nat.cast_add,add_div]
  apply add_le_add
  · split <;> simp_all
  · split <;> simp_all

def forwardNat {σ : Type*} [DecidableEq σ] (d : ℕ) (s : Finset σ) :
    List (Guards σ × (σ→ℕ)) → (σ→ℕ) → (σ→ℕ)
  | [],p => p
  | x::xs,p => forwardNat d s xs (pushNat d s x.1 x.2 p)

theorem forwardNat_upper {σ : Type*} [DecidableEq σ] {d scale : ℕ}
    (hd : 0<d) (hs : 0<scale) (s : Finset σ)
    {xs : List (Guards σ × (σ→ℝ))} {ys : List (Guards σ × (σ→ℕ))}
    (h : List.Forall₂ (fun x y => x.1=y.1 ∧
      ∀ a∈s, 0≤x.2 a ∧ x.2 a≤(y.2 a:ℝ)/d) xs ys)
    {p : σ→ℝ} {P : σ→ℕ} (hp : ∀ a∈s, p a≤(P a:ℝ)/scale) :
    ∀ a∈s, forward s xs p a ≤ (forwardNat d s ys P a:ℝ)/scale := by
  induction h generalizing p P with
  | nil => exact hp
  | @cons x y xs ys hxy h ih =>
    rcases x with ⟨g,w⟩
    rcases y with ⟨G,W⟩
    have hg : g=G := hxy.1
    subst G
    exact ih (fun b _ => pushNat_upper hd hs s g w p W P hxy.2 hp b)

theorem dot_scaled_upper {σ : Type*} {d e : ℕ} (s : Finset σ)
    {p f : σ→ℝ} {P F : σ→ℕ}
    (hp : ∀ a∈s, p a≤(P a:ℝ)/d) (hf0 : ∀ a∈s, 0≤f a)
    (hf : ∀ a∈s, f a≤(F a:ℝ)/e) :
    dot s p f ≤ ((∑ a∈s, P a*F a : ℕ):ℝ)/((d:ℝ)*e) := by
  unfold dot
  rw [Nat.cast_sum,Finset.sum_div]
  apply sum_le_sum
  intro a ha
  exact (mul_le_mul (hp a ha) (hf a ha) (hf0 a ha) (by positivity)).trans_eq (by push_cast; rw [div_mul_div_comm])

#print axioms forwardNat_upper
end
end GBLinnikGatedForward
