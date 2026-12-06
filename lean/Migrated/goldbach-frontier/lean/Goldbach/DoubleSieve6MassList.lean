import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Real.Basic

namespace Goldbach.DS6.Finite

/-! List identities used to keep the computational sums in streaming form. -/

theorem sum_flatMap {α : Type} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem mul_sum_list {α : Type} (l : List α) (f : α → ℝ) (x : ℝ) :
    x * (l.map f).sum = (l.map fun a => x * f a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [mul_add, ih]

theorem sum_list_mul {α : Type} (l : List α) (f : α → ℝ) (x : ℝ) :
    (l.map f).sum * x = (l.map fun a => f a * x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [add_mul, ih]

theorem sum_list_sub {α : Type} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, sub_add_sub_comm]

end Goldbach.DS6.Finite
