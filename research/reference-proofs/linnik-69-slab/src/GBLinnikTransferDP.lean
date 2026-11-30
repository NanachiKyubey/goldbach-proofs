import GBLinnikTransfer
import GBLinnikTransferChernoff

namespace GBLinnikTransfer
open Finset MeasureTheory

/-- Exact backward real transfer with time-varying nonnegative weights. -/
def schedule {σ : Type*} (l r : σ → σ) :
    List (σ → ℝ) → (σ → ℝ) → (σ → ℝ)
  | [], f => f
  | w :: ws, f => step l r w (schedule l r ws f)

/-- Integer backward transfer in the same order, rounding upward at each step. -/
def scheduleNat {σ : Type*} (d : ℕ) (l r : σ → σ) :
    List (σ → ℕ) → (σ → ℕ) → (σ → ℕ)
  | [], f => f
  | w :: ws, f => roundedStep d l r w (scheduleNat d l r ws f)

theorem schedule_le_scheduleNat {σ : Type*} (d : ℕ) (hd : 0 < d) (l r : σ → σ)
    {ws : List (σ → ℝ)} {wI : List (σ → ℕ)} {f : σ → ℝ} {fI : σ → ℕ}
    (hw : List.Forall₂ (fun w u => ∀ j, 0 ≤ w j ∧ w j ≤ (u j : ℝ) / d) ws wI)
    (hf : ∀ j, f j ≤ fI j) :
    ∀ j, schedule l r ws f j ≤ scheduleNat d l r wI fI j := by
  induction hw with
  | nil => exact hf
  | cons h hw ih =>
    exact step_le_roundedStep d hd l r _ _ _ _ (fun j => (h j).1) (fun j => (h j).2) ih

-- Exact sum of integer output, divided upward by the number of states.
def avgNat (B : ℕ) (f : ℕ → ℕ) : ℕ :=
  ceilDiv (∑ j ∈ range (2^B), f j) (2^B)

theorem schedule_real_average_le {ws : List (ℕ → ℝ)} {wI : List (ℕ → ℕ)}
    {f : ℕ → ℝ} {fI : ℕ → ℕ} {B d : ℕ} (hd : 0 < d)
    (hw : List.Forall₂ (fun w u => ∀ j, 0 ≤ w j ∧ w j ≤ (u j : ℝ) / d) ws wI)
    (hf : ∀ j, f j ≤ fI j)
    {l r : ℕ → ℕ} :
    (∑ j ∈ range (2^B), schedule l r ws f j) / (2^B : ℝ) ≤
      avgNat B (scheduleNat d l r wI fI) := by
  refine (div_le_div_of_nonneg_right
    (sum_le_sum fun j _ => schedule_le_scheduleNat d hd l r hw hf j) (by positivity)).trans ?_
  unfold avgNat
  exact_mod_cast div_le_ceilDiv (∑ j ∈ range (2^B), scheduleNat d l r wI fI j) (2^B) (by positivity)

/-- Finite-instance numerical certificate, with a strictly rational check and no
floating point. A certificate for the moment immediately yields the stated tail. -/
theorem bound_direction_by_scaled_average {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → ℝ) (t c : ℝ) (ht : 0 < t)
    {ws : List (ℕ → ℝ)} {wI : List (ℕ → ℕ)}
    {f : ℕ → ℝ} {fI : ℕ → ℕ} {B d scale U : ℕ} (hd : 0 < d) (hscale : 0 < scale)
    {l r : ℕ → ℕ}
    (hw : List.Forall₂ (fun w u => ∀ j, 0 ≤ w j ∧ w j ≤ (u j : ℝ) / d) ws wI)
    (hf : ∀ j, f j ≤ fI j)
    (hI : Integrable (fun x => Real.exp (t*g x)) μ)
    (hM : (∫ x, Real.exp (t*g x) ∂μ) * scale ≤
      (∑ j ∈ range (2^B), schedule l r ws f j) / (2^B : ℝ))
    (hU : avgNat B (scheduleNat d l r wI fI) ≤ U) :
    μ.real {x | c ≤ g x} ≤ ((U : ℝ) / scale) * Real.exp (-t*c) := by
  apply chernoff μ g t c ((U : ℝ) / scale) ht hI
  apply (le_div_iff₀ (by positivity)).mpr
  exact hM.trans ((schedule_real_average_le hd hw hf).trans (by exact_mod_cast hU))

#print axioms schedule_le_scheduleNat
#print axioms bound_direction_by_scaled_average

/-- Path weight in lexicographic order of appended bits, highest bit first. -/
def wordScore {σ : Type*} (l r : σ → σ) :
    (ws : List (σ → ℝ)) → (σ → ℝ) → σ → ℕ → ℝ
  | [], f, j, _ => f j
  | w :: ws, f, j, k =>
    w j * if k < 2^ws.length then wordScore l r ws f (l j) k
         else wordScore l r ws f (r j) (k - 2^ws.length)

/-- The transfer output is exactly the sum over all appended words, not an
independence approximation. -/
theorem schedule_eq_word_sum {σ : Type*} (l r : σ → σ) (ws : List (σ → ℝ))
    (f : σ → ℝ) (j : σ) :
    schedule l r ws f j = ∑ k ∈ range (2^ws.length), wordScore l r ws f j k := by
  induction ws generalizing j with
  | nil => simp [schedule, wordScore]
  | cons w ws ih =>
    simp only [schedule, step, ih, List.length_cons, pow_succ, Nat.mul_two]
    rw [Finset.sum_range_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      simp [wordScore, Finset.mem_range.mp hk]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [wordScore, ite_eq_right (by omega)]
      simp

#print axioms schedule_eq_word_sum

/-- Integer-only state witness for a Collatz–Wielandt upper bound. Every
numerical row is a comparison of products of natural numbers. -/
theorem scaled_witness_sound {σ : Type*} (l r : σ → σ) (w v : σ → ℕ)
    {d C N : ℕ} (hd : 0 < d) (hN : 0 < N)
    (h : ∀ j, w j * (v (l j) + v (r j)) * N ≤ C*d*v j) :
    ∀ j, step l r (fun j => (w j : ℝ)/d) (fun j => v j) j ≤
      ((C:ℝ)/N)*(v j : ℝ) := by
  intro j
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hR : ((w j:ℝ) * ((v (l j):ℝ) + (v (r j):ℝ))) * (N:ℝ) ≤
      (C:ℝ)*(d:ℝ)*(v j:ℝ) := by exact_mod_cast h j
  unfold step
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hdR hNR]
  convert hR using 1 <;> ring

#print axioms scaled_witness_sound
end GBLinnikTransfer
