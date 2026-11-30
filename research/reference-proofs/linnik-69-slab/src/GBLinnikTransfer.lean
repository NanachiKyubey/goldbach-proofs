import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GBLinnikTransfer

/-- Successors of the binary window with appended low bit 0 or 1. -/
def next (B j : ℕ) (bit : Bool) : ℕ :=
  (2*j + if bit then 1 else 0) % (2^B)

def step {σ : Type*} (l r : σ → σ) (w f : σ → ℝ) (j : σ) : ℝ :=
  w j * (f (l j) + f (r j))

theorem step_mono {σ : Type*} (l r : σ → σ) (w f g : σ → ℝ)
    (hw : ∀ j, 0 ≤ w j) (h : ∀ j, f j ≤ g j) :
    ∀ j, step l r w f j ≤ step l r w g j := by
  intro j
  exact mul_le_mul_of_nonneg_left (add_le_add (h (l j)) (h (r j))) (hw j)

/-- Multiplication by a signed cosine needs a sign-dependent weight endpoint. -/
theorem exponent_le (t a aLo aHi c cHi : ℝ) (ht : 0 ≤ t)
    (hlo : 0 ≤ aLo) (ha : aLo ≤ a) (ha' : a ≤ aHi) (hc : c ≤ cHi) :
    Real.exp (t*a*c) ≤ Real.exp (t*(if 0 ≤ cHi then aHi else aLo)*cHi) := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hc (hlo.trans ha)
  have h' : a*cHi ≤ (if 0 ≤ cHi then aHi else aLo)*cHi := by
    split_ifs with hn
    · exact mul_le_mul_of_nonneg_right ha' hn
    · exact mul_le_mul_of_nonpos_right ha (le_of_not_ge hn)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h.trans h') ht

/-- Exact upward division `(n+d-1)/d`, expressed without nat-subtraction loss. -/
def ceilDiv (n d : ℕ) := (n + (d - 1)) / d

theorem le_mul_ceilDiv (n d : ℕ) (hd : 0 < d) : n ≤ d * ceilDiv n d := by
  unfold ceilDiv
  have hh := Nat.mod_add_div (n + (d - 1)) d
  have hm := Nat.mod_lt (n + (d - 1)) hd
  omega

theorem div_le_ceilDiv (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) / d ≤ ceilDiv n d := by
  apply (div_le_iff₀ (by exact_mod_cast hd)).2
  rw [mul_comm]
  exact_mod_cast le_mul_ceilDiv n d hd

def roundedStep {σ : Type*} (d : ℕ) (l r : σ → σ) (w f : σ → ℕ) (j : σ) :
    ℕ := ceilDiv (w j * (f (l j) + f (r j))) d

/-- Soundness of the exact scaled integer transition, independent of floating point. -/
theorem step_le_roundedStep {σ : Type*} (d : ℕ) (hd : 0 < d)
    (l r : σ → σ) (wI fI : σ → ℕ) (w f : σ → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hwI : ∀ j, w j ≤ (wI j : ℝ) / d)
    (hf : ∀ j, f j ≤ fI j) :
    ∀ j, step l r w f j ≤ roundedStep d l r wI fI j := by
  intro j
  unfold roundedStep
  refine (step_mono l r w f (fun i => (fI i : ℝ)) hw hf j).trans ?_
  unfold step
  refine (mul_le_mul_of_nonneg_right (hwI j) (by positivity)).trans ?_
  push_cast [Nat.cast_mul, Nat.cast_add] at *
  rw [div_mul_eq_mul_div]
  exact_mod_cast div_le_ceilDiv (wI j * (fI (l j) + fI (r j))) d hd

/-- Right-shift re-normalization is sound even if the accumulated rounding error is large. -/
theorem renorm (x shift : ℕ) : x ≤ 2^shift * ceilDiv x (2^shift) :=
  le_mul_ceilDiv _ _ (by positivity)

def iterate {σ : Type*} (l r : σ → σ) (w : σ → ℝ) :
    ℕ → (σ → ℝ) → σ → ℝ
  | 0, f => f
  | n+1, f => step l r w (iterate l r w n f)

/-- Collatz–Wielandt pointwise iteration via the supersolution inequality only. -/
theorem iterate_le_witness {σ : Type*} (l r : σ → σ) (w u v : σ → ℝ)
    (C lam : ℝ) (hC : 0 ≤ C) (hLam : 0 ≤ lam) (hW : ∀ j, 0 ≤ w j)
    (hu : ∀ j, u j ≤ C*v j) (hv : ∀ j, step l r w v j ≤ lam*v j) :
    ∀ n j, iterate l r w n u j ≤ C*lam^n*v j := by
  intro n
  induction n with
  | zero => simpa [iterate] using hu
  | succ n ih =>
    intro j
    rw [iterate, pow_succ]
    refine (step_mono l r w _ _ hW ih j).trans ?_
    calc
      step l r w (fun i => C*lam^n*v i) j = (C*lam^n) * step l r w v j := by
        unfold step
        ring
      _ ≤ (C*lam^n) * (lam*v j) :=
        mul_le_mul_of_nonneg_left (hv j) (mul_nonneg hC (pow_nonneg hLam _))
      _ = C*(lam^n*lam)*v j := by ring

#print axioms exponent_le
#print axioms step_le_roundedStep
#print axioms iterate_le_witness

end GBLinnikTransfer
