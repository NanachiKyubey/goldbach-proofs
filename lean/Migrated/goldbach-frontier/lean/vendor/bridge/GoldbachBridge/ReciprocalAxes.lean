import GoldbachBridge.RamanujanClip

namespace GoldbachBridge.RoughReflection
open Finset

/-- The local Ramanujan sum, indexed by its root in a residue field. -/
def rootMode {ι : Type*} [DecidableEq ι] (p : ℤ) (z k : ι) : ℤ :=
  if k = z then p-1 else -1

theorem rootMode_pair {ι : Type*} [DecidableEq ι] (p : ℤ) (x y k : ι) :
    rootMode p x k * rootMode p y k =
      if x=y then (p-1) + (p-2)*rootMode p x k
      else -1 - rootMode p x k - rootMode p y k := by
  by_cases h : x=y
  · subst y
    by_cases hx : k=x <;> simp [rootMode, hx]
    ring
  · by_cases hx : k=x
    · subst k
      simp [rootMode, h]
      ring
    · by_cases hy : k=y <;> simp [rootMode, h, Ne.symm h, hx, hy]

theorem wheel_rootModes {ι : Type*} [DecidableEq ι] (p : ℤ) (x y k : ι) :
    (if k ≠ x ∧ k ≠ y then p else 0) =
      if x=y then p-1-rootMode p x k
      else p-2-rootMode p x k-rootMode p y k := by
  by_cases h : x=y
  · subst y
    by_cases hx : k=x <;> simp [rootMode, hx]
  · by_cases hx : k=x
    · subst k
      simp [rootMode, h]
    · by_cases hy : k=y <;> simp [rootMode, h, Ne.symm h, hx, hy] <;> ring

/-- All local dispositions can be assigned to disjoint prime sets on the
two sides, even when a prime belongs to both original Fourier conductors. -/
theorem disjoint_mode_expansion {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a b c : ι → ℤ) :
    (∏ i ∈ S, (a i+(b i+c i))) =
    ∑ t ∈ S.powerset, (∏ i ∈ t, a i) *
      ∑ u ∈ (S \ t).powerset, (∏ i ∈ u, b i) * ∏ i ∈ (S \ t) \ u, c i := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_add]

def anchorWindow (x : ℝ) : Prop :=
  (3285/10000 ≤ x ∧ x ≤ 3305/10000) ∨ (3335/10000 ≤ x ∧ x ≤ 3345/10000)

/-- A genuine uniform gap, also for the two mixed cutoff choices. -/
theorem anchor_twice_divisor_gap {a b x y : ℝ} (ha : anchorWindow a) (hb : anchorWindow b)
    (hx : |x-a| ≤ 1/50000) (hy : |y-(1/2-b)| ≤ 1/50000) :
    1/2500 ≤ |x-2*y| := by
  rw [abs_le] at hx hy
  rw [le_abs]
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases ha with ⟨_,_⟩ <;>
    rcases hb with ⟨_,_⟩ <;> first | (left; linarith) | (right; linarith)

/-- Both Bourgain–Garaev losses cannot be small at once. This is uniform over
all grid points, including a reduced composite modulus sharing factors with N. -/
theorem reciprocal_grid_gap (x y t : ℝ) (a b : ℕ)
    (hx : 328/1000 ≤ x ∧ x ≤ 335/1000) (hy : 165/1000 ≤ y ∧ y ≤ 172/1000)
    (ht : 6/100 ≤ t ∧ t ≤ 59/100) (hgap : 1/2500 ≤ |x-2*y|) :
    1/2500 ≤ |t-a*x| + |t-b*y| := by
  by_contra! h
  have ha : |t-a*x| < 1/2500 := by linarith [abs_nonneg (t-b*y)]
  have hb : |t-b*y| < 1/2500 := by linarith [abs_nonneg (t-a*x)]
  rw [abs_lt] at ha hb
  have hapos : a ≠ 0 := by
    rintro rfl
    norm_num at ha
    linarith [ht.1]
  have haone : a=1 := by
    by_contra hne
    have htwo : (2:ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr htwo) (show 0 ≤ x by linarith [hx.1]), hx.1, ht.2]
  subst a
  simp only [Nat.cast_one, one_mul] at ha h
  have hbtwo : b=2 := by
    by_contra hne
    by_cases hlow : b≤1
    · have hh : (b:ℝ) ≤ 1 := by exact_mod_cast hlow
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ y by linarith [hy.1]), hx.1, hy.2]
    · have hh : (3:ℝ) ≤ b := by exact_mod_cast (show 3≤b by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ y by linarith [hy.1]), hx.2, hy.1]
  subst b
  norm_num only [Nat.cast_ofNat] at h
  have he : |x - 2*y| ≤ |t-x|+|t-2*y| := by
    simpa [abs_sub_comm t x] using (abs_sub_le x t (2*y))
  linarith

/-- Reciprocity modulo one, for any composite coprime conductors for which the
displayed inverse exists. The integral multiple is constructed in the proof. -/
theorem rational_reciprocal_root {N r s U V t z inv : ℤ}
    (hr : r ≠ 0) (hu : U ≠ 0) (hv : V ≠ 0)
    (h₁ : r*t-N = U*z) (h₂ : V ∣ s*t-N)
    (hinv : r*V ∣ s*U*inv-1) :
    ∃ j : ℤ, (t : ℚ)/(U*V) = N/(r*U*V : ℚ) -
      (N : ℚ)*(s-r)*inv/(r*V) + j := by
  obtain ⟨b, hb⟩ := reciprocal_phase_congruence h₁ h₂
  obtain ⟨c, hc⟩ := hinv
  have he : r*t - N + U*N*(s-r)*inv = r*U*V*(b*inv-z*c) := by
    linear_combination h₁ + U*inv*hb - U*z*hc
  refine ⟨b*inv-z*c, ?_⟩
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have hu' : (U : ℚ) ≠ 0 := by exact_mod_cast hu
  have hv' : (V : ℚ) ≠ 0 := by exact_mod_cast hv
  have he' : (r : ℚ)*t - N + U*N*((s : ℚ)-r)*inv = r*U*V*((b : ℚ)*inv-z*c) := by
    exact_mod_cast he
  push_cast
  field_simp
  linear_combination he'

/-- The exponent width left by the asymmetric character bound. -/
theorem numerator_strip_width (rho u v : ℝ) :
    (u+v+rho-1) - (u-v-rho) = 2*(rho+v-1/2) := by ring

theorem exact_grid_collision : |(1/3 : ℝ)-1/3| + |(1/3 : ℝ)-2*(1/6)| = 0 := by norm_num

/-- Finite independent random signs, evaluated by their two equally weighted
branches. These moments also apply to non-real reciprocal phases. -/
noncomputable def signAverage (f : ℂ → ℝ) : List ℂ → ℂ → ℝ
  | [], z => f z
  | w :: ws, z => (signAverage f ws (z+w) + signAverage f ws (z-w))/2

noncomputable def signVariance (ws : List ℂ) : ℝ := (ws.map Complex.normSq).sum

theorem sign_step_two (z w : ℂ) :
    Complex.normSq (z+w) + Complex.normSq (z-w) =
      2*(Complex.normSq z + Complex.normSq w) := by
  simp [Complex.normSq_apply]
  ring

theorem sign_step_four (z w : ℂ) :
    (Complex.normSq (z+w)^2 + Complex.normSq (z-w)^2)/2 =
      Complex.normSq z^2 + 6*Complex.normSq z*Complex.normSq w + Complex.normSq w^2 -
      4*(z.re*w.im-z.im*w.re)^2 := by
  simp [Complex.normSq_apply]
  ring

theorem sign_average_two (ws : List ℂ) (z : ℂ) :
    signAverage Complex.normSq ws z = Complex.normSq z + signVariance ws := by
  induction ws generalizing z with
  | nil => simp [signAverage, signVariance]
  | cons w ws ih =>
    simp only [signAverage, ih]
    have hv : signVariance (w::ws) = Complex.normSq w + signVariance ws := rfl
    rw [hv]
    linarith [sign_step_two z w]

theorem sign_average_four (ws : List ℂ) (z : ℂ) :
    signAverage (fun t => Complex.normSq t^2) ws z ≤
      Complex.normSq z^2 + 6*Complex.normSq z*signVariance ws + 3*signVariance ws^2 := by
  induction ws generalizing z with
  | nil => simp [signAverage, signVariance]
  | cons w ws ih =>
    simp only [signAverage]
    have hv : signVariance (w::ws) = Complex.normSq w + signVariance ws := rfl
    rw [hv]
    have ht := congrArg (fun a : ℝ => a * signVariance ws) (sign_step_two z w)
    nlinarith [ih (z+w), ih (z-w), sign_step_four z w, sq_nonneg (Complex.normSq w),
      sq_nonneg (z.re*w.im-z.im*w.re)]

/-- Private prime factors make the modular products distinct when their
ordinary products are below the modulus. -/
theorem private_prime_products {p q t v m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ht : q ≠ p → ¬q ∣ t) (hsmall : p*t < m) (hsmall' : q*v < m)
    (he : p*t ≡ q*v [MOD m]) : p=q ∧ t=v := by
  have h : p*t=q*v := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt hsmall'] using he
  have hd : q ∣ p*t := h ▸ dvd_mul_right q v
  have hqp : q=p := by
    rcases hq.dvd_mul.mp hd with ha | hb
    · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp ha
    · by_contra hne
      exact ht hne hb
  subst q
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos h⟩

end GoldbachBridge.RoughReflection
