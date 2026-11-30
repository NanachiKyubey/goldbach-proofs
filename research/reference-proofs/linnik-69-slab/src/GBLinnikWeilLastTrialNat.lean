import GBLinnikWeilLastTrialFast
import GBLinnikWeilNatLatticeExp
open Finset
namespace GBLinnikWeilLastTrialNat
open GBLinnikWeilLastTrialFast GBLinnikWeilLastTrial
open GBLinnikWeilFastExp GBLinnikWeilNatLatticeExp GBLinnikWeilJointShape

def basisNat (i : ℕ) : ℕ × ℕ :=
  ([⟨999650994965,999650995165⟩, ⟨999850068709,999850068909⟩, ⟨999650994965,999650995165⟩, ⟨999451960859,999451961059⟩, ⟨998604710820,998604711020⟩] : List (ℕ×ℕ))[i]?.getD (0,0)
theorem base_eq : ∀ i ∈ range 5, denormal (basisNat i) = basis i := by decide +kernel

def plus (b : Bool) (n : ℕ) := asRat ((powNat (basisNat (if b then 1 else 0)) n).1)
def minus (b : Bool) (n : ℕ) := asRat ((powNat (basisNat (if b then 3 else 2)) n).1)
def denHi (n : ℕ) := asRat ((powNat (basisNat 4) n).2)
def eval (n : ℕ) (b : Bool) : ℚ :=
  down (amplitude b * (plus b n+minus b n)/sqrtHi (1+denHi n))
def trial (T : ℚ) : ℚ := max 0 (max (eval (idx T) false) (eval (idx T) true))

theorem powNat_point (i n : ℕ) (hi : i < 5) :
    denormal (powNat (basisNat i) n) = GBLinnikWeilLatticeExp.powOut (basis i) n := by
  rw [powNat_eq,base_eq i (Finset.mem_range.mpr hi)]

theorem plus_eq (b : Bool) (n : ℕ) : plus b n = GBLinnikWeilLastTrialFast.plus b n := by
  exact congrArg Prod.fst (powNat_point (if b then 1 else 0) n (by cases b <;> decide))
theorem minus_eq (b : Bool) (n : ℕ) : minus b n = GBLinnikWeilLastTrialFast.minus b n := by
  exact congrArg Prod.fst (powNat_point (if b then 3 else 2) n (by cases b <;> decide))
theorem denHi_eq (n : ℕ) : denHi n = GBLinnikWeilLastTrialFast.denHi n := by
  exact congrArg Prod.snd (powNat_point 4 n (by decide))
theorem trial_eq (T : ℚ) : trial T = GBLinnikWeilLastTrialFast.trial T := by
  simp only [trial,eval,GBLinnikWeilLastTrialFast.trial,GBLinnikWeilLastTrialFast.eval,plus_eq,minus_eq,denHi_eq]

theorem trialNat_spec {T : ℚ} (h : 0 ≤ T) : (trial T:ℝ) ≤ maxJoint (U:ℝ) (T:ℝ) := by
  rw [trial_eq]
  exact trial_fast_spec h

#print axioms trialNat_spec
end GBLinnikWeilLastTrialNat
