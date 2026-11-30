import GBLinnikWeilLatticeExp
namespace GBLinnikWeilNatLatticeExp
open GBLinnikWeilFastExp GBLinnikWeilLatticeExp

def M : ℕ := 1000000000000
def asRat (x : ℕ) : ℚ := x/(M:ℚ)
def lowMul (x y : ℕ) : ℕ := x*y/M
def upMul (x y : ℕ) : ℕ := (-(-(↑(x*y:ℕ):ℤ)/(M:ℤ))).toNat

theorem lowMul_eq (x y : ℕ) : asRat (lowMul x y) = down (asRat x * asRat y) := by
  have h : (scale:ℚ)*((x:ℚ)/(M:ℚ)*((y:ℚ)/(M:ℚ))) = ((x:ℚ)*(y:ℚ))/(M:ℚ) := by
    norm_num [scale,M]
    ring
  unfold asRat lowMul down
  rw [h,show scale=(M:ℚ) by norm_num [M,scale]]
  have he : (⌊((x:ℚ)*(y:ℚ))/(M:ℚ)⌋ : ℤ) = (x*y/M:ℕ) := by
    rw [← Nat.cast_mul]
    rw [Rat.floor_natCast_div_natCast,Int.natCast_div]
  rw [he,Int.cast_natCast]

theorem upMul_eq (x y : ℕ) : asRat (upMul x y) = up (asRat x * asRat y) := by
  have h : (scale:ℚ)*((x:ℚ)/(M:ℚ)*((y:ℚ)/(M:ℚ))) = ((x:ℚ)*(y:ℚ))/(M:ℚ) := by
    norm_num [scale,M]
    ring
  unfold asRat upMul up
  rw [h,show scale=(M:ℚ) by norm_num [M,scale]]
  have hCeil : ⌈((x:ℚ)*(y:ℚ))/(M:ℚ)⌉ = -(-(↑(x*y:ℕ):ℤ)/(M:ℤ)) := by
    rw [← Nat.cast_mul, Rat.ceil_natCast_div_natCast]
  have hn : 0 ≤ -(-(↑(x*y:ℕ):ℤ)/(M:ℤ)) := by
    rw [← hCeil]
    have hh := (show (0:ℚ) ≤ ((x:ℚ)*(y:ℚ))/(M:ℚ) by positivity).trans (Int.le_ceil _)
    exact_mod_cast hh
  have he : (⌈((x:ℚ)*(y:ℚ))/(M:ℚ)⌉ : ℤ) = ((-(-(↑(x*y:ℕ):ℤ)/(M:ℤ))).toNat:ℤ) := by
    rw [Int.toNat_of_nonneg hn,hCeil]
  rw [he,Int.cast_natCast]

def step (p q : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  let s := lowMul q.1 q.1
  let t := upMul q.2 q.2
  if b then (lowMul s p.1,upMul t p.2) else (s,t)

def powNat (p : ℕ × ℕ) (n : ℕ) : ℕ × ℕ :=
  Nat.binaryRec (M,M) (fun b _ q => step p q b) n

def denormal (p : ℕ × ℕ) : ℚ × ℚ := (asRat p.1,asRat p.2)

theorem step_eq (p q : ℕ × ℕ) (b : Bool) :
    denormal (step p q b) = binStep (denormal p) (denormal q) b := by
  cases b <;> simp [denormal,step,binStep, lowMul_eq,upMul_eq]

theorem powNat_eq (p : ℕ × ℕ) (n : ℕ) : denormal (powNat p n) = powOut (denormal p) n := by
  induction n using Nat.binaryRec' with
  | zero => simp [powNat,powOut,denormal,asRat,M]
  | bit b n hn ih =>
    unfold powNat powOut
    rw [Nat.binaryRec_eq _ _ (Or.inr hn),Nat.binaryRec_eq _ _ (Or.inr hn)]
    exact (step_eq p (powNat p n) b).trans (congrArg (fun q => binStep (denormal p) q b) ih)

#print axioms powNat_eq
end GBLinnikWeilNatLatticeExp
