import GoldbachBridge.SharpReflection

namespace GoldbachBridge.RoughReflection

open Finset ArithmeticFunction

theorem log_prime_list_prod (s : List ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    Real.log (s.prod : ℝ) = (s.map (fun p : ℕ => Real.log (p : ℝ))).sum := by
  rw [Nat.cast_list_prod, Real.log_list_prod]
  · simp only [List.map_map, Function.comp_def]
  · intro t ht
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ht
    exact Nat.cast_ne_zero.mpr (hp p hp').ne_zero

/-- Extracting the prime factors kills every polynomial of smaller degree. -/
theorem divisor_polynomial_zero (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime)
    (hd : ps.Nodup) (P : Polynomial ℝ) (hdeg : P.natDegree < ps.length) :
    divisorFunctional ps.prod P.eval = 0 := by
  have h := divisorFunctional_prime_list ps (n := 1) one_ne_zero hp hd
    (fun p _ => Nat.coprime_one_right p) P.eval
  have h₁ (f : ℝ → ℝ) : divisorFunctional 1 f = f 0 := by simp [divisorFunctional, muReal]
  rw [Nat.mul_one, h₁] at h
  exact h.trans (iterDiff_polynomial_zero _ P (by simpa using hdeg) 0)

/-- Above the polynomial degree, adjoining any prime moves the entire
square-root fold onto divisors of the cofactor below the shorter cutoff. -/
theorem short_cofactor_fold (ps : List ℕ) {q j : ℕ} (hq : q.Prime)
    (hp : ∀ p ∈ ps, p.Prime) (hd : ps.Nodup) (hs : Squarefree ps.prod)
    (hc : q.Coprime ps.prod) (hj : 0 < j) (hsize : j < ps.length) (c : ℝ)
    (hcenter : 2*c = Real.log q + Real.log ps.prod) :
    divisorFunctional (q * ps.prod) (fun x => (max (c-x) 0)^j) =
      -(1 + (-1:ℝ)^j * muReal ps.prod) *
        divisorFunctional ps.prod (fun x => (max (c-Real.log q-x) 0)^j) := by
  let f := fun x : ℝ => (max (c-x) 0)^j
  let g := fun x : ℝ => (max (c-Real.log q-x) 0)^j
  let P : Polynomial ℝ := (Polynomial.C c - Polynomial.X)^j
  have hdeg : (Polynomial.C c - Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hz : divisorFunctional ps.prod (fun x => (c-x)^j) = 0 := by
    simpa [P, divisorFunctional] using divisor_polynomial_zero ps hp hd P
      ((Polynomial.natDegree_pow_le_of_le j hdeg).trans_lt (by simpa using hsize))
  have hpoint (x : ℝ) :
      (c-x)^j = f x + (-1:ℝ)^j * g (Real.log ps.prod-x) := by
    have he : c-Real.log q-(Real.log ps.prod-x) = -(c-x) := by linarith
    dsimp [f, g]
    rw [he]
    rcases le_total 0 (c-x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_pow hj.ne', mul_zero, add_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_pow hj.ne', zero_add,
        ← mul_pow]
      simp
  have hf : divisorFunctional ps.prod f +
      (-1:ℝ)^j * divisorFunctional ps.prod (fun x => g (Real.log ps.prod-x)) = 0 := by
    unfold divisorFunctional at hz ⊢
    simp_rw [hpoint, mul_add, mul_left_comm (muReal _) ((-1:ℝ)^j),
      sum_add_distrib, ← mul_sum] at hz
    exact hz
  rw [divisor_functional_reflection hs] at hf
  have hshift : stepDiff (Real.log q) f = fun x => f x - g x := by
    funext x
    simp only [stepDiff, f, g, show c-(x+Real.log q)=c-Real.log q-x by ring]
  change divisorFunctional (q*ps.prod) f = _ * divisorFunctional ps.prod g
  rw [divisorFunctional_adjoin hq hs.ne_zero hc, hshift]
  have hsub : divisorFunctional ps.prod (fun x => f x-g x) =
      divisorFunctional ps.prod f - divisorFunctional ps.prod g := by
    unfold divisorFunctional
    simp_rw [mul_sub, sum_sub_distrib]
  rw [hsub]
  linear_combination hf

private noncomputable def clip (a t : ℝ) : ℝ := min (max t 0) a

private noncomputable def secondSquare (a b t : ℝ) : ℝ :=
  (max t 0)^2 - (max (t-a) 0)^2 - (max (t-b) 0)^2 + (max (t-a-b) 0)^2

private theorem second_square_profile {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (t : ℝ) :
    secondSquare a b t =
      (clip a t)^2 + 2*a*clip (b-a) (t-a) + a^2 - (clip a (a+b-t))^2 := by
  unfold secondSquare clip
  rcases le_total t 0 with lo0 | hi0
  · simp only [max_eq_right (show t ≤ 0 by linarith),
      max_eq_right (show t-a ≤ 0 by linarith),
      max_eq_right (show t-b ≤ 0 by linarith),
      max_eq_right (show t-a-b ≤ 0 by linarith),
      max_eq_left (show 0 ≤ a+b-t by linarith),
      min_eq_left (show 0 ≤ a by linarith),
      min_eq_left (show 0 ≤ b-a by linarith),
      min_eq_right (show a ≤ a+b-t by linarith)]
    ring
  rcases le_total t a with lo1 | hi1
  · simp only [max_eq_left (show 0 ≤ t by linarith),
      max_eq_right (show t-a ≤ 0 by linarith),
      max_eq_right (show t-b ≤ 0 by linarith),
      max_eq_right (show t-a-b ≤ 0 by linarith),
      max_eq_left (show 0 ≤ a+b-t by linarith),
      min_eq_left (show t ≤ a by linarith),
      min_eq_left (show 0 ≤ b-a by linarith),
      min_eq_right (show a ≤ a+b-t by linarith)]
    ring
  rcases le_total t b with lo2 | hi2
  · simp only [max_eq_left (show 0 ≤ t by linarith),
      max_eq_left (show 0 ≤ t-a by linarith),
      max_eq_right (show t-b ≤ 0 by linarith),
      max_eq_right (show t-a-b ≤ 0 by linarith),
      max_eq_left (show 0 ≤ a+b-t by linarith),
      min_eq_right (show a ≤ t by linarith),
      min_eq_left (show t-a ≤ b-a by linarith),
      min_eq_right (show a ≤ a+b-t by linarith)]
    ring
  rcases le_total t (a+b) with lo3 | hi3
  · simp only [max_eq_left (show 0 ≤ t by linarith),
      max_eq_left (show 0 ≤ t-a by linarith),
      max_eq_left (show 0 ≤ t-b by linarith),
      max_eq_right (show t-a-b ≤ 0 by linarith),
      max_eq_left (show 0 ≤ a+b-t by linarith),
      min_eq_right (show a ≤ t by linarith),
      min_eq_right (show b-a ≤ t-a by linarith),
      min_eq_left (show a+b-t ≤ a by linarith)]
    ring
  simp only [max_eq_left (show 0 ≤ t by linarith),
    max_eq_left (show 0 ≤ t-a by linarith),
    max_eq_left (show 0 ≤ t-b by linarith),
    max_eq_left (show 0 ≤ t-a-b by linarith),
    max_eq_right (show a+b-t ≤ 0 by linarith),
    min_eq_right (show a ≤ t by linarith),
    min_eq_right (show b-a ≤ t-a by linarith),
    min_eq_left (show 0 ≤ a by linarith)]
  ring

/-- A quadratic truncated power has a nonnegative third backward difference
at every translate, including at every knot of the cofactor profile. -/
theorem third_short_square_nonnegative {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 0 ≤ c) (t : ℝ) :
    0 ≤ (max t 0)^2 - (max (t-a) 0)^2 - (max (t-b) 0)^2 + (max (t-a-b) 0)^2 -
      ((max (t-c) 0)^2 - (max (t-c-a) 0)^2 - (max (t-c-b) 0)^2 +
        (max (t-c-a-b) 0)^2) := by
  change 0 ≤ secondSquare a b t - secondSquare a b (t-c)
  have mono (d : ℝ) : Monotone (clip d) := by
    intro x y hxy
    exact min_le_min_right _ (max_le_max_right _ hxy)
  have nonneg (v : ℝ) : 0 ≤ clip a v := le_min (le_max_right ..) ha
  have h₁ := pow_le_pow_left₀ (nonneg (t-c)) (mono a (by linarith : t-c ≤ t)) 2
  have h₂ := mul_le_mul_of_nonneg_left (mono (b-a) (by linarith : t-c-a ≤ t-a))
    (by linarith : 0 ≤ 2*a)
  have h₃ := pow_le_pow_left₀ (nonneg (a+b-t))
    (mono a (by linarith : a+b-t ≤ a+b-(t-c))) 2
  rw [second_square_profile ha hab, second_square_profile ha hab]
  linarith

/-- For a symmetric unimodal section, its difference across a fourth step
is nonnegative on the left half of the four-step span. -/
theorem fourth_difference_left (g : ℝ → ℝ) (hg : AntitoneOn g (Set.Ici 0))
    {span a x : ℝ} (ha : 0 ≤ a) (hx : 2*x ≤ span+a) :
    0 ≤ g |2*x-span| - g |2*(x-a)-span| := by
  apply sub_nonneg.mpr
  apply hg (show 0 ≤ |2*x-span| from abs_nonneg _) (show 0 ≤ |2*(x-a)-span| from abs_nonneg _)
  apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs, sq_abs]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hx)]

/-- Every subset of the three least shares at or below their midpoint has
exponent at most the reciprocal of the number of factors minus one. -/
theorem three_least_divisor_level {a b c t R : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hR : 0 ≤ R)
    (ht : t = 0 ∨ t = a ∨ t = b ∨ t = c ∨ t = a+b ∨ t = a+c ∨ t = b+c ∨ t = a+b+c)
    (hshort : 2*t ≤ a+b+c) (htotal : a+b+R*c ≤ 1) :
    (R+1)*t ≤ 1 := by
  have hbounds : t ≤ c ∧ t ≤ a+b := by
    rcases ht with h | h | h | h | h | h | h | h <;> constructor <;> linarith
  linarith [mul_le_mul_of_nonneg_left hbounds.1 hR, hbounds.2,
    show (R+1)*t = R*t+t by ring]

/-- The closest balanced pairing among four ordered shares uses the two
outer shares against the two inner shares. -/
theorem closest_pair_partition {w x y z : ℝ} (hw : w ≤ x) (hx : x ≤ y) (hy : y ≤ z) :
    |(z+w)-(x+y)| ≤ |(z+x)-(w+y)| ∧ |(z+x)-(w+y)| ≤ |(z+y)-(w+x)| := by
  have h₁ : 0 ≤ (z+x)-(w+y) := by linarith
  have h₂ : 0 ≤ (z+y)-(w+x) := by linarith
  rw [abs_of_nonneg h₁, abs_of_nonneg h₂]
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

private noncomputable def positiveSquare (t : ℝ) : ℝ := (max t 0)^2

private theorem positiveSquare_neg (t : ℝ) : positiveSquare (-t) = t^2-positiveSquare t := by
  unfold positiveSquare
  rcases le_total 0 t with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring

/-- The three-step section before centering it at one half the sum of its steps. -/
noncomputable def threeSection (a b c t : ℝ) : ℝ :=
  positiveSquare t - positiveSquare (t-a) - positiveSquare (t-b) - positiveSquare (t-c) +
  positiveSquare (t-a-b) + positiveSquare (t-a-c) + positiveSquare (t-b-c) -
  positiveSquare (t-a-b-c)

theorem three_section_nonnegative {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c)
    (t : ℝ) : 0 ≤ threeSection a b c t := by
  have h := third_short_square_nonnegative ha hab hc t
  unfold threeSection positiveSquare
  ring_nf at h ⊢
  exact h

theorem three_section_mirror (a b c t : ℝ) :
    threeSection a b c (a+b+c-t) = threeSection a b c t := by
  calc
    _ = positiveSquare (-(t-a-b-c)) - positiveSquare (-(t-b-c)) -
        positiveSquare (-(t-a-c)) - positiveSquare (-(t-a-b)) +
        positiveSquare (-(t-c)) + positiveSquare (-(t-b)) + positiveSquare (-(t-a)) -
        positiveSquare (-t) := by
      unfold threeSection
      ring_nf
    _ = _ := by simp only [positiveSquare_neg, threeSection]; ring

theorem three_section_at_translate (a b c t x : ℝ) :
    iterDiff [a,b,c] (fun y => (max (t-y) 0)^2) x = threeSection a b c (t-x) := by
  simp only [iterDiff, stepDiff, threeSection, positiveSquare]
  ring_nf

theorem three_section_first_interval {a b c t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (ht : t ≤ a) :
    threeSection a b c t = (max t 0)^2 := by
  unfold threeSection positiveSquare
  simp (disch := linarith) only [max_eq_right (show t-a ≤ 0 by linarith),
    max_eq_right (show t-b ≤ 0 by linarith), max_eq_right (show t-c ≤ 0 by linarith),
    max_eq_right (show t-a-b ≤ 0 by linarith), max_eq_right (show t-a-c ≤ 0 by linarith),
    max_eq_right (show t-b-c ≤ 0 by linarith), max_eq_right (show t-a-b-c ≤ 0 by linarith)]
  ring

private theorem three_section_center (a b c B y : ℝ) :
    iterDiff [a,b,c] (fun x => positiveSquare ((a+b+c+B)/2-x)) y =
      threeSection a b c ((a+b+c-|B-2*y|)/2) := by
  let t := (a+b+c+B)/2-y
  calc
    _ = threeSection a b c t := by
      simp only [iterDiff, stepDiff, threeSection, t]
      ring_nf
    _ = _ := by
      rcases le_total 0 (B-2*y) with h | h
      · rw [abs_of_nonneg h, ← three_section_mirror a b c t]
        congr 1
        dsimp [t]
        ring
      · rw [abs_of_nonpos h]
        congr 1
        dsimp [t]
        ring

/-- Extract three actual distinct primes. The remaining arithmetic divisor
sum sees each complementary pair only through its logarithmic distance. -/
theorem complementary_divisor_kernel (p q r v : ℕ) (hv : v ≠ 0)
    (hp : ∀ n ∈ [p,q,r], Nat.Prime n) (hd : [p,q,r].Nodup)
    (hc : ∀ n ∈ [p,q,r], n.Coprime v) :
    let a := Real.log p
    let b := Real.log q
    let c := Real.log r
    let B := Real.log v
    divisorFunctional ([p,q,r].prod*v) (fun x => (max ((a+b+c+B)/2-x) 0)^2) =
      divisorFunctional v (fun y => threeSection a b c ((a+b+c-|B-2*y|)/2)) := by
  intro a b c B
  rw [divisorFunctional_prime_list _ hv hp hd hc]
  apply congrArg (divisorFunctional v)
  funext y
  exact three_section_center a b c B y

/-- The signed statistic in (347) combines the dominant two- and three-factor
rows with the compact five-, seven-, nine- and eleven-factor remainder. -/
noncomputable def squareRootCompositeTest (Y W m : ℕ) : ℝ := by
  classical
  let rank := m.primeFactors.card
  let dominant := (rank = 2 ∨ rank = 3) ∧
    ∃ q ∈ m.primeFactors, Real.log m / 2 < Real.log q
  let compact := (rank = 5 ∨ rank = 7 ∨ rank = 9 ∨ rank = 11) ∧
    ∀ q ∈ m.primeFactors, (2:ℝ)/10^8 * Real.log m ≤ Real.log q ∧
      Real.log q ≤ (495:ℝ)/1000 * Real.log m
  exact if Squarefree m ∧ m.Coprime (Y*W) ∧ (dominant ∨ compact) then
    divisorFunctional m (fun t => rootWeight 2 (t / Real.log m)) else 0

/-- The remaining pointwise upper estimate, together with (347), produces
two central prime summands of the specified natural-number target. -/
theorem goldbach_of_square_root_test {Y W : ℕ} {H : ℝ}
    (hlower : (4 * Real.log 2 + 2484/1000000) * H <
      reflectedSum Y primeIndicator primeIndicator +
        reflectedSum Y primeIndicator (squareRootCompositeTest Y W))
    (hupper : reflectedSum Y primeIndicator (squareRootCompositeTest Y W) ≤
      (4 * Real.log 2 + 2484/1000000) * H) :
    ∃ p q : ℕ, p ∈ central Y ∧ q ∈ central Y ∧ p.Prime ∧ q.Prime ∧ p+q = Y := by
  apply goldbach_of_reflected_pos
  linarith

end GoldbachBridge.RoughReflection
