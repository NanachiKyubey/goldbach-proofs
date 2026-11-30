
import GBLinnikGatedForwardNat

open Finset
namespace GBLinnikGatedForward
open GBLinnikTransfer

private theorem rows_scaled {B M K d : ℕ} (s : ℕ) (xs : List (RunState→ℕ)) :
    List.Forall₂ (fun (x : Guards RunState × (RunState→ℝ)) (y : Guards RunState × (RunState→ℕ)) =>
        x.1=y.1 ∧ ∀ a∈runSet B (M-B+1), 0≤x.2 a ∧ x.2 a≤(y.2 a:ℝ)/d)
      (runRows B M K s (xs.map (fun f v => (f v:ℝ)/d))) (runRows B M K s xs) := by
  induction xs generalizing s with
  | nil => exact .nil
  | cons f fs ih =>
    simp only [List.map_cons,runRows]
    exact .cons ⟨rfl,fun _ _ => ⟨by positivity,le_rfl⟩⟩ (ih _)

theorem sum_guardedSchedule_forwardUpper {B M K s d Z : ℕ}
    (hd : 0<d) (hZ : 0<Z) (xs : List (RunState→ℕ)) (f P : RunState→ℕ)
    (hp : ∀ a ∈ runSet B (M-B+1), initial B a≤(P a:ℝ)/Z) :
    (∑ j∈range (2^B), guardedSchedule
      (runRows B M K s (xs.map (fun f v => (f v:ℝ)/d))) (fun v => (f v:ℝ)) (runInit B j)) ≤
    ((∑ a∈runSet B (M-B+1),
      (forwardNat d (runSet B (M-B+1)) (runRows B M K s xs) P a)*f a : ℕ):ℝ)/Z := by
  have he := physical_prefix B M K s (xs.map (fun f v => (f v:ℝ)/d)) [] (fun v => (f v:ℝ))
  simp only [List.append_nil,runRows,guardedSchedule] at he
  rw [he]
  have hP := forwardNat_upper hd hZ _ (rows_scaled (B:=B) (M:=M) (K:=K) (d:=d) s xs) hp
  have hg := dot_scaled_upper (e:=1) (f:=fun v => (f v:ℝ)) (F:=f) _ hP (fun _ _ => by positivity)
      (fun _ _ => by norm_num)
  simpa only [Nat.cast_one,mul_one] using hg

theorem uniform_initial_scale {B M z : ℕ} (hz : 0<z) :
    ∀ a ∈ runSet B (M-B+1), initial B a ≤ ((if a∈initSet B then z else 0 : ℕ):ℝ)/z := by
  intro a ha
  have hzr : (0:ℝ) < z := by exact_mod_cast hz
  unfold initial
  by_cases h : a∈initSet B
  · simp [h,hzr.ne']
  · simp [h]

end GBLinnikGatedForward

