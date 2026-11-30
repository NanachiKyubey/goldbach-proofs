import GBLinnikTransferRunIntegral

namespace GBLinnikGatedForward
open Finset GBLinnikTransfer
noncomputable section

def dot {σ : Type*} (s : Finset σ) (p f : σ→ℝ) : ℝ :=
  ∑ j ∈ s,p j*f j

def closed {σ : Type*} (s : Finset σ) (g : Guards σ) : Prop :=
  ∀ a∈s, ∀ b, g.left a = some b ∨ g.right a = some b → b∈s

def push {σ : Type*} [DecidableEq σ] (s : Finset σ) (g : Guards σ) (w p : σ→ℝ) (b : σ) : ℝ :=
  ∑ a ∈ s, ((if g.left a=some b then w a*p a else 0) +
    (if g.right a=some b then w a*p a else 0))

private theorem sum_orZero {σ : Type*} [DecidableEq σ] (s : Finset σ) (f : σ→ℝ)
    (o : Option σ) (ho : ∀ b, o=some b → b∈s) :
    ∑ b ∈ s, (if o=some b then f b else 0) = orZero f o := by
  cases o with
  | none => simp [orZero]
  | some u =>
    have h := ho u rfl
    simp [orZero,h]

theorem dot_push {σ : Type*} [DecidableEq σ] (s : Finset σ) (g : Guards σ)
    (hg : closed s g) (w p f : σ→ℝ) :
    dot s (push s g w p) f =
      dot s p (fun a => w a*(orZero f (g.left a)+orZero f (g.right a))) := by
  unfold dot push
  simp_rw [Finset.sum_mul,add_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a ha
  have ht (o : Option σ) (hc : ∀ b, o=some b → b∈s) :
      (∑ b ∈ s, (if o=some b then w a*p a else 0)*f b) =
        (w a*p a)*orZero f o := by
    rw [←sum_orZero s f o hc,mul_sum]
    apply sum_congr rfl
    intro b hb
    split <;> simp_all only [zero_mul,mul_zero]
  rw [sum_add_distrib, ht (g.left a) (fun b h => hg a ha b (Or.inl h)),
    ht (g.right a) (fun b h => hg a ha b (Or.inr h))]
  ring

def forward {σ : Type*} [DecidableEq σ] (s : Finset σ) :
    List (Guards σ × (σ→ℝ)) → (σ→ℝ) → (σ→ℝ)
  | [],p => p
  | x::xs,p => forward s xs (push s x.1 x.2 p)

theorem dot_forward {σ : Type*} [DecidableEq σ] (s : Finset σ)
    (xs : List (Guards σ × (σ→ℝ))) (p f : σ→ℝ)
    (hx : ∀ x∈xs, closed s x.1) :
    dot s (forward s xs p) f = dot s p (guardedSchedule xs f) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨g,w⟩ := x
    rw [forward,ih _ (fun x h => hx x (by simp [h])),guardedSchedule,dot_push]
    exact hx _ (by simp)

theorem schedule_append {σ : Type*} (xs ys : List (Guards σ × (σ→ℝ))) (f : σ→ℝ) :
    guardedSchedule (xs++ys) f = guardedSchedule xs (guardedSchedule ys f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨g,w⟩; simp only [List.cons_append,guardedSchedule,ih]

theorem common_prefix {σ : Type*} [DecidableEq σ] (s : Finset σ)
    (xs ys : List (Guards σ × (σ→ℝ))) (p f : σ→ℝ)
    (hx : ∀ x∈xs, closed s x.1) :
    dot s p (guardedSchedule (xs++ys) f) =
      dot s (forward s xs p) (guardedSchedule ys f) := by
  rw [schedule_append, dot_forward s xs p _ hx]

#print axioms common_prefix
end
end GBLinnikGatedForward
