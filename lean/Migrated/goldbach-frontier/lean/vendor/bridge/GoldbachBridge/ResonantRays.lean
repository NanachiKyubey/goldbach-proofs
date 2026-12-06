import GoldbachBridge.DefectFibers
import GoldbachBridge.RamanujanClip

namespace GoldbachBridge.RoughReflection

/-- After switching to the physical cofactor, the two conductor divisors
are functions of the row, the rational denominator and a single integer lift. -/
theorem physical_lift_divisors (n r s U V C q a : ℤ)
    (hr : U ∣ r*C-1) (hs : V ∣ s*C-1) :
    let w := q*n*C - a*(U*V)
    U ∣ q*n-r*w ∧ V ∣ q*n-s*w := by
  obtain ⟨x, hx⟩ := hr
  obtain ⟨y, hy⟩ := hs
  dsimp
  exact ⟨⟨r*a*V-q*n*x, by linear_combination -q*n*hx⟩,
         ⟨s*a*U-q*n*y, by linear_combination -q*n*hy⟩⟩

/-- A divisor contributing off the physical diagonal lies in a progression
and is bounded by the nonzero displacement, including for negative lifts. -/
theorem physical_off_diagonal_divisor (l M c q a k : ℤ) (hl : 0 < l)
    (hM : l ∣ M) (hc : l ∣ c-k) :
    let w := q*c-a*M
    w ≠ q*k → l ∣ q*k-w ∧ l ≤ |q*k-w| := by
  obtain ⟨x, hx⟩ := hM
  obtain ⟨y, hy⟩ := hc
  intro w h
  have hd : l ∣ q*k-w := ⟨a*x-q*y, by
    dsimp [w]
    linear_combination a*hx-q*hy⟩
  refine ⟨hd, ?_⟩
  by_contra! hsmall
  exact h (by have hz := small_multiple_zero hl hd hsmall; omega)

/-- The cost of an entire nonzero residue progression has no additive
loss proportional to its modulus, even for a window shorter than one step. -/
theorem weighted_off_diagonal_progression (S : Finset ℤ) (x W l : ℤ)
    (hW : 0 ≤ W) (hl : 0 < l)
    (hS : ∀ w ∈ S, |w| ≤ W ∧ w ≠ x ∧ l ∣ w-x) :
    (S.card : ℤ)*l ≤ 2*(W+|x|) := by
  let D := (W+|x|)/l
  have hD : 0 ≤ D := Int.ediv_nonneg (by positivity) hl.le
  let T := (Finset.Icc (-D) D).erase 0
  have hcount : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun w => (w-x)/l)
    · intro w hw
      obtain ⟨hb, hne, hd⟩ := hS w hw
      have heq := Int.ediv_mul_cancel hd
      have hzero : (w-x)/l ≠ 0 := by intro h; rw [h, zero_mul] at heq; omega
      have hscale : |(w-x)/l| * l ≤ W+|x| := calc
        _ = |(w-x)/l*l| := by rw [abs_mul, abs_of_pos hl]
        _ = |w-x| := by rw [heq]
        _ ≤ _ := (abs_sub w x).trans (add_le_add_left hb _)
      have hin : |(w-x)/l| ≤ D := (Int.le_ediv_iff_mul_le hl).mpr hscale
      obtain ⟨hlo, hhi⟩ := abs_le.mp hin
      exact Finset.mem_erase.mpr ⟨hzero, Finset.mem_Icc.mpr ⟨hlo, hhi⟩⟩
    · intro w hw z hz he
      have heq := congrArg (fun j : ℤ => j*l) he
      dsimp at heq
      rw [Int.ediv_mul_cancel (hS w hw).2.2, Int.ediv_mul_cancel (hS z hz).2.2] at heq
      omega
  have hm : (0 : ℤ) ∈ Finset.Icc (-D) D := Finset.mem_Icc.mpr ⟨by omega, hD⟩
  have herase : T.card + 1 = (Finset.Icc (-D) D).card := Finset.card_erase_add_one hm
  have hcard := Int.card_Icc_of_le (a := -D) (b := D) (by omega)
  have hsc : (S.card : ℤ) ≤ 2*D := by omega
  calc
    _ ≤ (2*D)*l := mul_le_mul_of_nonneg_right hsc hl.le
    _ = 2*(D*l) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Int.ediv_mul_le (W+|x|) hl.ne') (by decide)

/-- On a physical hit, its reduced denominator divides the complement of
every contributing Ramanujan divisor. -/
theorem physical_hit_complement (l e c k b q a : ℤ) (hl : l ≠ 0)
    (hq : IsCoprime q a) (hk : c-k = l*b) (hhit : q*(c-k) = a*(l*e)) :
    q ∣ e := by
  have h : l*(q*b) = l*(a*e) := by linear_combination hhit - q*hk
  exact hq.dvd_of_dvd_mul_left ⟨b, (mul_left_cancel₀ hl h).symm⟩

/-- The reduced physical denominator is the least multiplier that
clears the cofactor residue. The statement includes residue zero. -/
theorem physical_order_dvd_iff (M x j : ℕ) (hM : 0 < M) :
    M / M.gcd x ∣ j ↔ M ∣ j*x := by
  let g := M.gcd x
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hM
  have hm : M/g*g = M := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hx : x/g*g = x := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hc : (M/g).Coprime (x/g) := Nat.coprime_div_gcd_div_gcd hg
  change M/g ∣ j ↔ M ∣ j*x
  have hclear : (M/g*g ∣ (j*(x/g))*g) ↔ M ∣ j*x := by rw [hm, mul_assoc, hx]
  rw [← hclear, mul_dvd_mul_iff_right hg.ne']
  exact ⟨fun h => dvd_mul_of_dvd_left h _, hc.dvd_of_dvd_mul_right⟩

theorem divisorRamanujan_multiplicative (m : ℕ) :
    (divisorRamanujan m).IsMultiplicative := by
  have h : (divisorHit m).IsMultiplicative := by
    refine ⟨by simp [divisorHit], ?_⟩
    intro a b hab
    have hprod : a*b ∣ m ↔ a ∣ m ∧ b ∣ m := ⟨fun h =>
      ⟨(dvd_mul_right a b).trans h, (dvd_mul_left b a).trans h⟩,
      fun ⟨ha,hb⟩ => hab.mul_dvd_of_dvd_of_dvd ha hb⟩
    by_cases ha : a ∣ m <;> by_cases hb : b ∣ m <;> simp [divisorHit, hprod, ha, hb]
  exact h.mul ArithmeticFunction.isMultiplicative_moebius

/-- For a squarefree private conductor d*e with d dividing the reflected
integer and e coprime to it, the missing factor e has no remaining sign. -/
theorem private_ramanujan_hit (m d e : ℕ) (hd : Squarefree d) (he : Squarefree e)
    (hde : d.Coprime e) (hdm : d ∣ m) (hem : e.Coprime m) :
    ArithmeticFunction.moebius (d*e) * divisorRamanujan m (d*e) =
      ArithmeticFunction.moebius d * (d.totient : ℤ) := by
  let φ : ArithmeticFunction ℤ := ⟨fun k => (k.totient : ℤ), by simp⟩
  have hφ : φ.IsMultiplicative :=
    ⟨by simp [φ], fun {a b} h => by simp [φ, Nat.totient_mul h]⟩
  have hR := divisorRamanujan_multiplicative m
  have h₁ : divisorRamanujan m d = φ d := by
    rw [← hR.prod_primeFactors hd, ← hφ.prod_primeFactors hd]
    apply Finset.prod_congr rfl
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpdiv := (Nat.dvd_of_mem_primeFactors hp).trans hdm
    simp [ramanujan_prime m p hprime, hpdiv, φ, Nat.totient_prime hprime,
      Nat.cast_sub hprime.one_le]
  have h₂ : divisorRamanujan m e = ArithmeticFunction.moebius e := by
    rw [← hR.prod_primeFactors he, ← ArithmeticFunction.isMultiplicative_moebius.prod_primeFactors he]
    apply Finset.prod_congr rfl
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hnd : ¬ p ∣ m := fun h => (Nat.not_coprime_of_dvd_of_dvd hprime.one_lt
      (Nat.dvd_of_mem_primeFactors hp) h) hem
    simp [ramanujan_prime m p hprime, hnd, ArithmeticFunction.moebius_apply_prime hprime]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hde,
    hR.map_mul_of_coprime hde, h₁, h₂]
  change _ * _ * ((d.totient : ℤ) * _) = _
  linear_combination ArithmeticFunction.moebius d * (d.totient : ℤ) *
    ArithmeticFunction.moebius_sq_eq_one_of_squarefree he

/-- Distinct admissible fractions with different denominators in the full
Dirichlet window are neighbors, including at the boundary of the window. -/
theorem dirichlet_window_neighbors (M S Z d f a b : ℤ)
    (hM : 0 < M) (hZ : 0 < Z) (hd : 0 < d) (hf : 0 < f)
    (hsum : d+f < 2*Z) (hneq : f*a ≠ d*b)
    (hv : |d*S-a*M| * Z ≤ M) (hw : |f*S-b*M| * Z ≤ M) :
    |f*a-d*b| = 1 := by
  let v := d*S-a*M
  let w := f*S-b*M
  have hid : (f*a-d*b)*M = d*w-f*v := by dsimp [v,w]; ring
  have hbound : |f*a-d*b| * (M*Z) ≤ (d+f)*M := calc
    _ = |d*w-f*v| * Z := by rw [← hid, abs_mul, abs_of_pos hM]; ring
    _ ≤ (|d*w| + |f*v|)*Z := mul_le_mul_of_nonneg_right (abs_sub ..) hZ.le
    _ = d*(|w| * Z)+f*(|v| * Z) := by rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_pos hf]; ring
    _ ≤ d*M+f*M := add_le_add (mul_le_mul_of_nonneg_left hw hd.le)
                              (mul_le_mul_of_nonneg_left hv hf.le)
    _ = _ := by ring
  have hprod : |f*a-d*b| * (M*Z) < 2*(M*Z) := calc
    _ ≤ _ := hbound
    _ < (2*Z)*M := mul_lt_mul_of_pos_right hsum hM
    _ = _ := by ring
  have hsmall : |f*a-d*b| < 2 := lt_of_mul_lt_mul_right hprod (by positivity)
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hneq)
  omega

/-- Two distinct Farey neighbors give coprime scales whenever the slope
is a unit modulo their lifted determinant (either sign of the conductor). -/
theorem farey_neighbor_scales {t v w d f g j : ℤ}
    (hu : IsCoprime t (d*w-f*v)) (hgt : g ∣ t) (hjt : j ∣ t)
    (hgv : g ∣ v) (hjw : j ∣ w) : IsCoprime g j ∧ g*j ∣ t := by
  obtain ⟨A, B, hbez⟩ := hu
  obtain ⟨x, hx⟩ := hgt
  obtain ⟨y, hy⟩ := hgv
  obtain ⟨z, hz⟩ := hjw
  have h : IsCoprime g j := ⟨A*x-B*f*y, B*d*z, by
    rw [hx, hy, hz] at hbez
    linear_combination hbez⟩
  exact ⟨h, h.mul_dvd ⟨x, hx⟩ hjt⟩

/-- Collinearity at fixed outer conductor even as the approximation
denominator varies. Here D is the approximation denominator times the
slope component of a primitive pair. -/
theorem variable_modulus_collinearity {M C D v E w : ℤ} (hM : 0 < M)
    (hD : M ∣ D*C-v) (hE : M ∣ E*C-w) (hbox : |D*w-E*v| < M) :
    D*w = E*v := by
  obtain ⟨x, hx⟩ := hD
  obtain ⟨y, hy⟩ := hE
  apply sub_eq_zero.mp
  exact small_multiple_zero hM ⟨E*x-D*y, by linear_combination E*hx-D*hy⟩ hbox

/-- The common divisors of the two new coordinates are precisely the
common divisors of the approximation denominator and the outer conductor. -/
theorem ray_direction_divisors (d t v S a M j : ℤ)
    (htv : IsCoprime t v) (hda : IsCoprime d a) (hv : v = d*S-a*M) :
    (j ∣ d*t ∧ j ∣ v) ↔ (j ∣ d ∧ j ∣ M) := by
  constructor
  · rintro ⟨hdt, hjv⟩
    have hjd := (htv.symm.of_isCoprime_of_dvd_left hjv).dvd_of_dvd_mul_right hdt
    have hja : j ∣ a*M := by
      rw [show a*M = d*S-v by rw [hv]; ring]
      exact dvd_sub (dvd_mul_of_dvd_left hjd _) hjv
    exact ⟨hjd, (hda.of_isCoprime_of_dvd_left hjd).dvd_of_dvd_mul_left hja⟩
  · rintro ⟨hjd, hjM⟩
    exact ⟨dvd_mul_of_dvd_left hjd _, hv ▸ dvd_sub (dvd_mul_of_dvd_left hjd _)
      (dvd_mul_of_dvd_right hjM _)⟩

/-- A line with nonzero first coordinate has one oriented primitive
integer direction with positive first coordinate. -/
theorem primitive_ray_unique {D v E w : ℤ} (hD : 0 < D) (hE : 0 < E)
    (hv : IsCoprime D v) (hw : IsCoprime E w) (h : D*w = E*v) :
    D = E ∧ v = w := by
  have h₁ : D ∣ E := hv.dvd_of_dvd_mul_right ⟨w, h.symm⟩
  have h₂ : E ∣ D := hw.dvd_of_dvd_mul_right ⟨v, h⟩
  have heq := Int.dvd_antisymm hD.le hE.le h₁ h₂
  subst E
  exact ⟨rfl, (mul_left_cancel₀ hD.ne' h).symm⟩

@[ext] structure RayBase where
  modulus : ℕ
  numerator : ℕ
  defect : ℤ
  deriving DecidableEq

/-- At one conductor pair the short divisor lists index *all* occupied
positive bases on a common direction, across the moving moduli. -/
theorem ray_base_card (S : Finset RayBase) (M D : ℕ) (W : ℤ)
    (hM : M ≠ 0) (hD : D ≠ 0)
    (hS : ∀ z ∈ S, 0 < z.numerator ∧
      z.modulus / z.modulus.gcd M * z.numerator = D ∧
      z.defect = (z.modulus.gcd M : ℤ)*W) :
    S.card ≤ M.divisors.card * D.divisors.card := by
  let T := M.divisors ×ˢ D.divisors
  suffices S.card ≤ T.card by simpa [T] using this
  apply Finset.card_le_card_of_injOn (fun z : RayBase => (z.modulus.gcd M, z.numerator))
  · intro z hz
    obtain ⟨_, hd, _⟩ := hS z hz
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right .., hM⟩,
       Nat.mem_divisors.mpr ⟨⟨_, hd.symm.trans (Nat.mul_comm ..)⟩, hD⟩⟩
  · intro z hz y hy he
    have he₁ : z.modulus.gcd M = y.modulus.gcd M := congrArg Prod.fst he
    have he₂ : z.numerator = y.numerator := congrArg Prod.snd he
    obtain ⟨_, hd, hv⟩ := hS z hz
    obtain ⟨ht', hd', hv'⟩ := hS y hy
    rw [he₂] at hd
    have hquot := Nat.eq_of_mul_eq_mul_right ht' (hd.trans hd'.symm)
    have hmod : z.modulus = y.modulus := calc
      z.modulus = _ := (Nat.div_mul_cancel (Nat.gcd_dvd_left z.modulus M)).symm
      _ = _ := by rw [hquot, he₁]
      _ = y.modulus := Nat.div_mul_cancel (Nat.gcd_dvd_left y.modulus M)
    exact RayBase.ext hmod he₂ (by rw [hv, hv', he₁])

end GoldbachBridge.RoughReflection
