import GBLinnikWeilExpCertificate

namespace GBLinnikWeilFastExp

def scale : ℚ := 1000000000000

def down (x : ℚ) : ℚ := (⌊scale*x⌋:ℤ)/scale

def up (x : ℚ) : ℚ := (⌈scale*x⌉:ℤ)/scale

theorem down_le (x : ℚ) : down x ≤ x := by
  unfold down
  exact (div_le_iff₀ (by norm_num [scale])).2 (by rw [mul_comm]; exact Int.floor_le _)

theorem le_up (x : ℚ) : x ≤ up x := by
  unfold up
  exact (le_div_iff₀ (by norm_num [scale])).2 (by rw [mul_comm]; exact Int.le_ceil _)

theorem down_one {x : ℚ} (h : 1 ≤ x) : 1 ≤ down x := by
  unfold down
  apply (le_div_iff₀ (by norm_num [scale])).2
  have hx : scale ≤ scale*x := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (by norm_num [scale])
  have hy : (1000000000000:ℤ) ≤ ⌊scale*x⌋ := (Int.le_floor).2 (by
    norm_num [scale] at hx ⊢
    exact hx)
  norm_num [scale] at hy ⊢
  exact_mod_cast hy

def step (p : ℚ × ℚ) : ℚ × ℚ := (down (p.1*p.1),up (p.2*p.2))

def recur (p : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => p
  | n+1 => step (recur p n)

theorem square_bounds {p : ℚ × ℚ} {X : ℝ} (h1 : 1 ≤ p.1)
    (hl : (p.1:ℝ) ≤ X) (hu : X ≤ (p.2:ℝ)) :
    1 ≤ (step p).1 ∧ ((step p).1:ℝ) ≤ X*X ∧ X*X ≤ ((step p).2:ℝ) := by
  have hl₀ : 0 ≤ (p.1:ℝ) := by exact_mod_cast (show 0≤p.1 by linarith)
  have hX₀ : 0 ≤ X := hl₀.trans hl
  have hc₁ := (Rat.cast_le (K:=ℝ)).mpr (down_le (p.1*p.1))
  have hc₂ := (Rat.cast_le (K:=ℝ)).mpr (le_up (p.2*p.2))
  push_cast at hc₁ hc₂
  have hP : 1 ≤ p.1*p.1 := by nlinarith
  exact ⟨down_one hP,hc₁.trans (mul_le_mul hl hl hl₀ hX₀),
    (mul_le_mul hu hu hX₀ (hX₀.trans hu)).trans hc₂⟩

theorem recur_spec {p : ℚ × ℚ} {X : ℝ} (h1 : 1 ≤ p.1)
    (hl : (p.1:ℝ) ≤ X) (hu : X ≤ (p.2:ℝ)) (n : ℕ) :
    1 ≤ (recur p n).1 ∧ ((recur p n).1:ℝ) ≤ X^(2^n:ℕ) ∧
      X^(2^n:ℕ) ≤ ((recur p n).2:ℝ) := by
  induction n with
  | zero => simpa [recur] using (And.intro h1 (And.intro hl hu))
  | succ n ih =>
    rcases ih with ⟨h,l,u⟩
    simpa only [recur,pow_succ (2:ℕ),pow_mul,pow_two] using square_bounds h l u

def init (x : ℚ) : ℚ × ℚ :=
  let z := x/32
  let q := GBLinnikWeilExpCertificate.qSum z 12
  (down q,up (q+GBLinnikWeilExpCertificate.remainder z 12))

def pos (x : ℚ) : ℚ × ℚ := recur (init x) 5

theorem pos_spec {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 32) :
    1 ≤ (pos x).1 ∧ ((pos x).1:ℝ) ≤ Real.exp (x:ℝ) ∧
      Real.exp (x:ℝ) ≤ ((pos x).2:ℝ) := by
  let z : ℚ := x/32
  have hz : 0 ≤ z := div_nonneg hx (by norm_num)
  have hz' : z ≤ 1 := (div_le_iff₀ (by norm_num)).2 (by simpa using hx')
  have hZ : 0 ≤ (z:ℝ) := by exact_mod_cast hz
  have hZ' : (z:ℝ) ≤ 1 := by exact_mod_cast hz'
  have hs := Real.sum_le_exp_of_nonneg hZ 12
  have hh := Real.exp_bound' hZ hZ' (show 0<12 by decide)
  have h1 : 1 ≤ GBLinnikWeilExpCertificate.qSum z 12 := by
    have h := Finset.single_le_sum (s:=Finset.range 12)
      (f:=fun i => z^i/(i.factorial:ℚ)) (fun j _ => by positivity)
      (show 0∈Finset.range 12 by decide)
    simpa [GBLinnikWeilExpCertificate.qSum] using h
  have hl := (Rat.cast_le (K:=ℝ)).mpr (down_le (GBLinnikWeilExpCertificate.qSum z 12))
  have hu := (Rat.cast_le (K:=ℝ)).mpr
    (le_up (GBLinnikWeilExpCertificate.qSum z 12 + GBLinnikWeilExpCertificate.remainder z 12))
  have hl' : ((init x).1:ℝ) ≤ Real.exp (z:ℝ) :=
    hl.trans (by simpa only [GBLinnikWeilExpCertificate.sum_cast] using hs)
  have hu' : Real.exp (z:ℝ) ≤ ((init x).2:ℝ) :=
    (by simpa [GBLinnikWeilExpCertificate.sum_cast,GBLinnikWeilExpCertificate.remainder] using hh :
      Real.exp (z:ℝ) ≤ ((GBLinnikWeilExpCertificate.qSum z 12 +
        GBLinnikWeilExpCertificate.remainder z 12:ℚ):ℝ)).trans hu
  have H := recur_spec (p:=init x) (down_one h1) hl' hu' 5
  have eq : (Real.exp (z:ℝ))^(2^5:ℕ) = Real.exp (x:ℝ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num [z] <;> ring
  rw [eq] at H
  exact H

def bounds (x : ℚ) : ℚ × ℚ :=
  if 0 ≤ x then pos x
  else let p := pos (-x); (p.2⁻¹,p.1⁻¹)

theorem bounds_spec {x : ℚ} (hx : |x| ≤ 32) :
    ((bounds x).1:ℝ) ≤ Real.exp (x:ℝ) ∧ Real.exp (x:ℝ) ≤ ((bounds x).2:ℝ) := by
  unfold bounds
  split
  · rename_i hx₀
    exact (pos_spec hx₀ ((le_abs_self _).trans hx)).2
  · rename_i h
    have hx₀ : 0 ≤ -x := by linarith
    obtain ⟨h1,hl,hu⟩ := pos_spec hx₀ ((neg_le_abs _).trans hx)
    have hp : 0 < ((pos (-x)).1:ℝ) := by exact_mod_cast (show 0<(pos (-x)).1 by linarith)
    have hpr := Real.exp_pos ((-x:ℚ):ℝ)
    have he : Real.exp (x:ℝ) = (Real.exp ((-x:ℚ):ℝ))⁻¹ := by simp [Real.exp_neg]
    simpa only [Rat.cast_inv, he] using
      And.intro ((inv_le_inv₀ (hpr.trans_le hu) hpr).mpr hu)
        ((inv_le_inv₀ hpr hp).mpr hl)

#print axioms bounds_spec
end GBLinnikWeilFastExp
