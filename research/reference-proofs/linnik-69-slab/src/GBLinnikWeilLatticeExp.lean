import GBLinnikWeilFastExp
import Mathlib.Data.Nat.BinaryRec
namespace GBLinnikWeilLatticeExp
open GBLinnikWeilFastExp

theorem down_nonneg {x : ℚ} (h : 0 ≤ x) : 0 ≤ down x := by
  unfold down
  apply div_nonneg _ (by norm_num [scale])
  have h1 : (0:ℤ) ≤ ⌊scale*x⌋ := Int.le_floor.mpr (by
    norm_num [scale]; positivity)
  exact_mod_cast h1

def binStep (p q : ℚ × ℚ) (b : Bool) : ℚ × ℚ :=
  let s := down (q.1*q.1)
  let t := up (q.2*q.2)
  if b then (down (s*p.1),up (t*p.2)) else (s,t)

def powOut (p : ℚ × ℚ) (n : ℕ) : ℚ × ℚ :=
  Nat.binaryRec (1,1) (fun b _ q => binStep p q b) n

theorem binStep_spec {p q : ℚ × ℚ} {X Y : ℝ} {b : Bool}
    (p₀ : 0 ≤ p.1) (q₀ : 0 ≤ q.1)
    (pl : (p.1:ℝ) ≤ X) (ph : X ≤ (p.2:ℝ))
    (ql : (q.1:ℝ) ≤ Y) (qh : Y ≤ (q.2:ℝ)) :
    0 ≤ (binStep p q b).1 ∧
      ((binStep p q b).1:ℝ) ≤ (if b then Y^2*X else Y^2) ∧
      (if b then Y^2*X else Y^2) ≤ ((binStep p q b).2:ℝ) := by
  have hpR : 0 ≤ (p.1:ℝ) := by exact_mod_cast p₀
  have hqR : 0 ≤ (q.1:ℝ) := by exact_mod_cast q₀
  have hX := hpR.trans pl
  have hY := hqR.trans ql
  have hda := (Rat.cast_le (K:=ℝ)).mpr (down_le (q.1*q.1))
  have hua := (Rat.cast_le (K:=ℝ)).mpr (le_up (q.2*q.2))
  push_cast at hda hua
  have hs0 := down_nonneg (mul_nonneg q₀ q₀)
  have hs0' : 0 ≤ ((down (q.1*q.1)):ℝ) := by exact_mod_cast hs0
  have hl : ((down (q.1*q.1)):ℝ) ≤ Y^2 := by
    exact hda.trans (by simpa [pow_two] using mul_le_mul ql ql hqR hY)
  have hh : Y^2 ≤ ((up (q.2*q.2)):ℝ) := by
    exact (by simpa [pow_two] using mul_le_mul qh qh hY (hY.trans qh) :
      Y^2 ≤ (q.2:ℝ)*(q.2:ℝ)).trans hua
  cases b
  · simpa only [binStep,Bool.false_eq_true,ite_false] using ⟨hs0,hl,hh⟩
  · simp only [binStep,ite_true]
    refine ⟨down_nonneg (mul_nonneg hs0 p₀), ?_, ?_⟩
    · have hd := (Rat.cast_le (K:=ℝ)).mpr (down_le (down (q.1*q.1)*p.1))
      push_cast at hd
      exact hd.trans (mul_le_mul hl pl hpR (by positivity))
    · have hd := (Rat.cast_le (K:=ℝ)).mpr (le_up (up (q.2*q.2)*p.2))
      push_cast at hd
      exact (mul_le_mul hh ph hX ((sq_nonneg _).trans hh)).trans hd

theorem powOut_spec {p : ℚ × ℚ} {X : ℝ} (p₀ : 0 ≤ p.1)
    (pl : (p.1:ℝ) ≤ X) (ph : X ≤ (p.2:ℝ)) (n : ℕ) :
    0 ≤ (powOut p n).1 ∧ ((powOut p n).1:ℝ) ≤ X^n ∧ X^n ≤ ((powOut p n).2:ℝ) := by
  induction n using Nat.binaryRec' with
  | zero => simp [powOut]
  | bit b n hn ih =>
    unfold powOut
    rw [Nat.binaryRec_eq _ _ (Or.inr hn)]
    have h := binStep_spec (b:=b) p₀ ih.1 pl ph ih.2.1 ih.2.2
    have he : X^Nat.bit b n = if b then (X^n)^2*X else (X^n)^2 := by
      cases b
      · simp only [Nat.bit_false,Bool.false_eq_true,ite_false,pow_mul,mul_comm 2 n]
      · simp only [Nat.bit_true,ite_true,pow_add,pow_one,pow_mul,mul_comm 2 n]
    exact he ▸ h

theorem lattice_exp_spec {p : ℚ × ℚ} {x : ℝ} (p₀ : 0 ≤ p.1)
    (pl : (p.1:ℝ) ≤ Real.exp x) (ph : Real.exp x ≤ (p.2:ℝ)) (n : ℕ) :
    ((powOut p n).1:ℝ) ≤ Real.exp (n*x) ∧ Real.exp (n*x) ≤ ((powOut p n).2:ℝ) := by
  rw [Real.exp_nat_mul]
  exact (powOut_spec p₀ pl ph n).2

#print axioms lattice_exp_spec
end GBLinnikWeilLatticeExp
