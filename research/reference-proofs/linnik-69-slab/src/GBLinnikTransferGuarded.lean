import GBLinnikTransferDP
import GBLinnikTransferRun

namespace GBLinnikTransfer
open Finset

/-- Each row records its own next-state edges and its own weights; a rejected
edge is represented by none and contributes exactly zero. -/
structure Guards (σ : Type*) where
  left : σ → Option σ
  right : σ → Option σ

def orZero {σ A : Type*} [Zero A] (f : σ → A) (o : Option σ) : A :=
  o.elim 0 f

def guardedSchedule {σ : Type*} :
    List (Guards σ × (σ → ℝ)) → (σ → ℝ) → (σ → ℝ)
  | [], f => f
  | (G,w)::xs, f => fun j => w j *
    (orZero (guardedSchedule xs f) (G.left j) +
      orZero (guardedSchedule xs f) (G.right j))

def guardedScore {σ : Type*} :
    (xs : List (Guards σ × (σ → ℝ))) → (σ → ℝ) → σ → ℕ → ℝ
  | [], f, j, _ => f j
  | (G,w)::xs, f, j, k => w j *
    if k < 2^xs.length then orZero (fun i => guardedScore xs f i k) (G.left j)
    else orZero (fun i => guardedScore xs f i (k-2^xs.length)) (G.right j)

def guardedScheduleNat {σ : Type*} (d : ℕ) :
    List (Guards σ × (σ → ℕ)) → (σ → ℕ) → (σ → ℕ)
  | [], f => f
  | (G,w)::xs, f => fun j => ceilDiv (w j *
    (orZero (guardedScheduleNat d xs f) (G.left j) +
      orZero (guardedScheduleNat d xs f) (G.right j))) d

theorem guarded_eq_word_sum {σ : Type*} (xs : List (Guards σ × (σ → ℝ)))
    (f : σ → ℝ) (j : σ) :
    guardedSchedule xs f j =
      ∑ k ∈ Finset.range (2^xs.length), guardedScore xs f j k := by
  induction xs generalizing j with
  | nil => simp [guardedSchedule,guardedScore]
  | cons gw xs ih =>
    rcases gw with ⟨G,w⟩
    rw [guardedSchedule, List.length_cons, pow_succ, Nat.mul_two,
      Finset.sum_range_add]
    dsimp only
    rw [mul_add]
    have hL : orZero (guardedSchedule xs f) (G.left j) =
        ∑ k ∈ range (2^xs.length), orZero (fun i => guardedScore xs f i k) (G.left j) := by
      cases h : G.left j <;> simp [orZero, ih]
    have hR : orZero (guardedSchedule xs f) (G.right j) =
        ∑ k ∈ range (2^xs.length), orZero (fun i => guardedScore xs f i k) (G.right j) := by
      cases h : G.right j <;> simp [orZero, ih]
    rw [hL,hR,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      simp [guardedScore, Finset.mem_range.mp hk]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [guardedScore, ite_eq_right (by omega)]
      simp

theorem guarded_le_nat {σ : Type*} (d : ℕ) (hd : 0 < d)
    {xs : List (Guards σ × (σ → ℝ))} {ys : List (Guards σ × (σ → ℕ))}
    {f : σ → ℝ} {fI : σ → ℕ}
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ ∀ j, 0 ≤ p.2 j ∧ p.2 j ≤ (q.2 j : ℝ)/d) xs ys)
    (hf : ∀ j, f j ≤ fI j) :
    ∀ j, guardedSchedule xs f j ≤ guardedScheduleNat d ys fI j := by
  induction h with
  | nil => exact hf
  | @cons p q as_ bs_ hh ht ih =>
    rcases p with ⟨G,w⟩
    rcases q with ⟨H,u⟩
    have he : G=H := hh.1
    subst H
    intro j
    rw [guardedSchedule,guardedScheduleNat]
    have ho (o : Option σ) :
        orZero (guardedSchedule as_ f) o ≤ ((orZero (guardedScheduleNat d bs_ fI) o : ℕ) : ℝ) := by
      cases o with
      | none => norm_num [orZero]
      | some i => exact ih i
    have hs := (mul_le_mul_of_nonneg_left (add_le_add (ho (G.left j)) (ho (G.right j))) (hh.2 j).1).trans
      (mul_le_mul_of_nonneg_right (hh.2 j).2 (by positivity))
    apply hs.trans
    rw [div_mul_eq_mul_div]
    exact_mod_cast div_le_ceilDiv
      (u j * (orZero (guardedScheduleNat d bs_ fI) (G.left j) +
        orZero (guardedScheduleNat d bs_ fI) (G.right j))) d hd

#print axioms guarded_eq_word_sum
#print axioms guarded_le_nat

private theorem sum_rect {A : Type*} [AddCommMonoid A] (a b : ℕ) (f : ℕ → A) :
    (∑ k ∈ range (a*b), f k) =
      ∑ j ∈ range a, ∑ r ∈ range b, f (j*b+r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

open MeasureTheory
/-- Integrate the exact accepted-word envelope. In any concrete use, prove the
pointwise hypothesis once by following the actual bits; no independence or
uniform-sign assumption about the event or weights is needed. -/
theorem guarded_cylinder_integral {σ : Type*} {B : ℕ}
    (xs : List (Guards σ × (σ → ℝ))) (f : σ → ℝ) (init : ℕ → σ)
    {E : Set ℝ} (hE : MeasurableSet E) (hsub : E ⊆ Set.Ico 0 1)
    (g : ℝ → ℝ) (hI : Integrable g (volume.restrict E))
    (hn : ∀ j < 2^B, ∀ r < 2^xs.length, 0 ≤ guardedScore xs f (init j) r)
    (hpoint : ∀ x ∈ E, ∀ (k : ℕ), k < 2^(B+xs.length) → x ∈ cell (B+xs.length) k →
      g x ≤ (2:ℝ)^xs.length *
        guardedScore xs f (init (k / 2^xs.length)) (k % 2^xs.length)) :
    (∫ x in E, g x) ≤
      (∑ j ∈ range (2^B), guardedSchedule xs f (init j)) / (2:ℝ)^B := by
  let G (k : ℕ) := (2:ℝ)^xs.length *
    guardedScore xs f (init (k/2^xs.length)) (k%2^xs.length)
  have hn2 (k : ℕ) (hk : k < 2^(B+xs.length)) : 0 ≤ G k := by
    have hpow : 0 < 2^xs.length := by positivity
    apply mul_nonneg (by positivity)
    rw [pow_add] at hk
    exact hn _ ((Nat.div_lt_iff_lt_mul hpow).mpr hk) _ (Nat.mod_lt _ hpow)
  have hh := integrate_cell_envelope (B+xs.length) hE hsub g G hI hn2 hpoint
  apply hh.trans_eq
  rw [pow_add, sum_rect]
  have he (j r : ℕ) (hr : r < 2^xs.length) :
      G (j*2^xs.length+r) = (2:ℝ)^xs.length * guardedScore xs f (init j) r := by
    have hp : 0 < 2^xs.length := by positivity
    unfold G
    rw [Nat.mul_comm j, Nat.mul_add_div hp, Nat.mul_add_mod_self_left,
      Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, add_zero]
  have hguard (j : ℕ) : ∑ r ∈ range (2^xs.length), G (j*2^xs.length+r) =
      (2:ℝ)^xs.length * guardedSchedule xs f (init j) := by
    rw [guarded_eq_word_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr => he _ _ (Finset.mem_range.mp hr)
  simp_rw [hguard]
  rw [← Finset.mul_sum, pow_add]
  field_simp

#print axioms guarded_cylinder_integral
end GBLinnikTransfer
