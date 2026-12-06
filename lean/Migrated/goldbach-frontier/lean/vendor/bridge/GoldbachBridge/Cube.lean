import GoldbachBridge.Detector
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Nat.GCD.BigOperators

namespace GoldbachBridge

open Finset
open scoped BigOperators

section FiniteDifferences

noncomputable def stepDiff (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x => f x - f (x + a)

noncomputable def iterDiff : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | a :: as, f => iterDiff as (stepDiff a f)

theorem stepDiff_affine (a u v : ℝ) :
    stepDiff a (fun x => u * x + v) = fun _ => -(u * a) := by
  funext x
  dsimp [stepDiff]
  ring

theorem stepDiff_const (a c : ℝ) :
    stepDiff a (fun _ => c) = fun _ => 0 := by
  funext x
  simp [stepDiff]

theorem iterDiff_zero (steps : List ℝ) (x : ℝ) :
    iterDiff steps (fun _ => 0) x = 0 := by
  induction steps with
  | nil => rfl
  | cons a as ih =>
    simpa only [iterDiff, stepDiff_const] using ih

theorem iterDiff_singleton_affine (a u v x : ℝ) :
    iterDiff [a] (fun t => u * t + v) x = -(u * a) := by
  change stepDiff a (fun t => u * t + v) x = -(u * a)
  rw [stepDiff_affine]

theorem iterDiff_two_or_more_affine (a b u v x : ℝ) (rest : List ℝ) :
    iterDiff (a :: b :: rest) (fun t => u * t + v) x = 0 := by
  change iterDiff rest (stepDiff b (stepDiff a (fun t => u * t + v))) x = 0
  rw [stepDiff_affine, stepDiff_const]
  exact iterDiff_zero rest x

/-- An iterated difference with nonnegative steps uses only function values
between its base point and the sum of its steps. -/
theorem iterDiff_congr_on_span (steps : List ℝ) (hn : ∀ a ∈ steps, 0 ≤ a)
    (f g : ℝ → ℝ) (x : ℝ)
    (he : ∀ t ∈ Set.Icc x (x + steps.sum), f t = g t) :
    iterDiff steps f x = iterDiff steps g x := by
  induction steps generalizing f g with
  | nil => exact he x (by simp)
  | cons a rest ih =>
    have ha := hn a List.mem_cons_self
    apply ih (fun b hb => hn b (List.mem_cons_of_mem _ hb))
    intro t ht
    obtain ⟨hl, hu⟩ := ht
    simp only [List.sum_cons] at he
    change f t - f (t+a) = g t - g (t+a)
    rw [he t ⟨hl, by linarith⟩, he (t+a) ⟨by linarith, by linarith⟩]

theorem iterDiff_zero_on_affine_span (a b : ℝ) (rest : List ℝ)
    (hn : ∀ h ∈ a :: b :: rest, 0 ≤ h) (f : ℝ → ℝ) (x slope intercept : ℝ)
    (he : ∀ t ∈ Set.Icc x (x + (a :: b :: rest).sum), f t = slope*t + intercept) :
    iterDiff (a :: b :: rest) f x = 0 := by
  rw [iterDiff_congr_on_span _ hn _ (fun t => slope*t + intercept) x he]
  exact iterDiff_two_or_more_affine a b slope intercept x rest

end FiniteDifferences

private lemma step_derivative {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (a x : ℝ) : HasDerivAt (stepDiff a f) (stepDiff a f' x) x := by
  have ht : HasDerivAt (fun y : ℝ => f (y + a)) (f' (x + a)) x := by
    simpa [Function.comp_def] using
      (hf (x + a)).comp x ((hasDerivAt_id x).add_const a)
  exact (hf x).sub ht

private lemma step_bound {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    {M : ℝ} (hb : ∀ x, |f' x| ≤ M) (a x : ℝ) :
    |stepDiff a f x| ≤ M * |a| := by
  have hx : x ∈ (Set.univ : Set ℝ) := Set.mem_univ _
  have hxa : x + a ∈ (Set.univ : Set ℝ) := Set.mem_univ _
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hf y).hasDerivWithinAt) (fun y _ => (show ‖f' y‖ ≤ M from hb y)) hxa hx
  have hneg : x - (x + a) = -a := by ring
  simpa only [stepDiff, Real.norm_eq_abs, hneg, abs_neg] using h

/-- The alternating sum over the eight placements of three marked prime
factors is bounded by the product of their log steps and a third-derivative bound. -/
theorem three_step_bound {f f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : ∀ x, HasDerivAt f (f₁ x) x) (h₂ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h₃ : ∀ x, HasDerivAt f₂ (f₃ x) x) {M : ℝ} (hM : ∀ x, |f₃ x| ≤ M)
    (a b c x : ℝ) :
    |stepDiff c (stepDiff b (stepDiff a f)) x| ≤ M * |a| * |b| * |c| := by
  apply step_bound (step_derivative (step_derivative h₁ a) b)
  intro y
  exact step_bound (step_derivative h₂ a) (step_bound h₃ hM a) b y

/-- The order can be chosen freely: each additional difference contributes
its step length, provided the next derivative has a uniform bound. -/
theorem iterDiff_bound (steps : List ℝ) (F : ℕ → ℝ → ℝ)
    (hF : ∀ i < steps.length, ∀ x, HasDerivAt (F i) (F (i+1) x) x)
    {M : ℝ} (hM : ∀ x, |F steps.length x| ≤ M) (x : ℝ) :
    |iterDiff steps (F 0) x| ≤ M * (steps.map abs).prod := by
  induction steps generalizing F M with
  | nil => simpa [iterDiff] using hM x
  | cons a rest ih =>
    let G (i : ℕ) := stepDiff a (F i)
    have hG (i : ℕ) (hi : i < rest.length) (t : ℝ) :
        HasDerivAt (G i) (G (i+1) t) t :=
      step_derivative (hF i (by simp; omega)) a t
    have hb (t : ℝ) : |G rest.length t| ≤ M * |a| :=
      step_bound (hF rest.length (by simp)) (fun s => by simpa using hM s) a t
    simpa only [iterDiff, G, List.map_cons, List.prod_cons, mul_assoc] using ih G hG hb

/-- Möbius-weighted sum over divisors of a single fiber. -/
noncomputable def divisorFunctional (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ d ∈ n.divisors, muReal d * f (Real.log (d : ℝ))

private lemma divisors_adjoin {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    (p * n).divisors = n.divisors ∪ n.divisors.image (p * ·) := by
  ext d
  simp only [mem_union, mem_image]
  constructor
  · intro h
    have hdiv := (Nat.mem_divisors.mp h).1
    by_cases hd : p ∣ d
    · obtain ⟨k, rfl⟩ := hd
      exact Or.inr ⟨k, Nat.mem_divisors.mpr
        ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hdiv, hn⟩, rfl⟩
    · exact Or.inl (Nat.mem_divisors.mpr
        ⟨(hp.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left hdiv, hn⟩)
  · intro h
    refine Nat.mem_divisors.mpr ⟨?_, mul_ne_zero hp.ne_zero hn⟩
    rcases h with h | ⟨k, hk, rfl⟩
    · exact (Nat.mem_divisors.mp h).1.trans (dvd_mul_left _ _)
    · exact Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hk).1

/-- Adjoining a prime to a coprime integer takes one finite difference.
Iteration gives the exact divisor grouping used in the paper. -/
theorem divisorFunctional_adjoin {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hc : p.Coprime n) (f : ℝ → ℝ) :
    divisorFunctional (p * n) f = divisorFunctional n (stepDiff (Real.log (p : ℝ)) f) := by
  classical
  have hdis : Disjoint n.divisors (n.divisors.image (p * ·)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx himg
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp himg
    exact (hp.coprime_iff_not_dvd.mp hc) ((dvd_mul_right _ _).trans (Nat.mem_divisors.mp hx).1)
  unfold divisorFunctional
  rw [divisors_adjoin hp hn, sum_union hdis, sum_image (fun a _ b _ h => Nat.mul_left_cancel hp.pos h),
    ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hdc := hc.coprime_dvd_right (Nat.mem_divisors.mp hd).1
  have hmu : muReal (p * d) = -muReal d := by
    simp [muReal, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hdc,
      ArithmeticFunction.moebius_apply_prime hp]
  have hd0 := Nat.pos_of_mem_divisors hd
  rw [hmu, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr hd0.ne')]
  simp only [stepDiff, add_comm (Real.log (p : ℝ)) (Real.log (d : ℝ))]
  ring

/-- Group the divisors by the placements of any finite list of distinct
primes, all coprime to the unmarked part. -/
theorem divisorFunctional_prime_list (ps : List ℕ) {n : ℕ} (hn : n ≠ 0)
    (hp : ∀ p ∈ ps, Nat.Prime p) (hd : ps.Nodup)
    (hc : ∀ p ∈ ps, p.Coprime n) (f : ℝ → ℝ) :
    divisorFunctional (ps.prod * n) f =
      divisorFunctional n (iterDiff (ps.map (fun p => Real.log (p : ℝ))) f) := by
  induction ps generalizing f with
  | nil => simp [iterDiff]
  | cons p ps ih =>
    have hp₀ := hp p List.mem_cons_self
    have hpt (q : ℕ) (hq : q ∈ ps) := hp q (List.mem_cons_of_mem _ hq)
    have hct (q : ℕ) (hq : q ∈ ps) := hc q (List.mem_cons_of_mem _ hq)
    obtain ⟨hnot, hdt⟩ := List.nodup_cons.mp hd
    have hprod : p.Coprime ps.prod := Nat.coprime_list_prod_right_iff.mpr (by
      intro q hq
      exact (Nat.coprime_primes hp₀ (hpt q hq)).mpr fun he => hnot (he ▸ hq))
    have hne : ps.prod ≠ 0 := List.prod_ne_zero fun hz => (hpt 0 hz).ne_zero rfl
    simp only [List.prod_cons, mul_assoc]
    rw [divisorFunctional_adjoin hp₀ (mul_ne_zero hne hn)
      (hprod.mul_right (hc p List.mem_cons_self))]
    exact ih hpt hdt hct _

/-- Apply the single-prime identity to all three selected primes. -/
theorem divisorFunctional_three_primes {p q r n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hn : n ≠ 0) (hc₁ : p.Coprime (q * (r * n)))
    (hc₂ : q.Coprime (r * n)) (hc₃ : r.Coprime n) (f : ℝ → ℝ) :
    divisorFunctional (p * (q * (r * n))) f =
      divisorFunctional n (stepDiff (Real.log r)
        (stepDiff (Real.log q) (stepDiff (Real.log p) f))) := by
  rw [divisorFunctional_adjoin hp (mul_ne_zero hq.ne_zero (mul_ne_zero hr.ne_zero hn)) hc₁,
    divisorFunctional_adjoin hq (mul_ne_zero hr.ne_zero hn) hc₂,
    divisorFunctional_adjoin hr hn hc₃]

/-- A divisor group vanishes when all eight log-divisors are in a single
interval on which the test function is affine. -/
theorem three_step_zero_on_affine {f : ℝ → ℝ} {a b c x v slope : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ z ∈ Set.Icc x (x + a + b + c), f z = slope * z + v) :
    stepDiff c (stepDiff b (stepDiff a f)) x = 0 := by
  simp only [stepDiff]
  have ev (y : ℝ) (hlo : x ≤ y) (hhi : y ≤ x + a + b + c) := h y ⟨hlo, hhi⟩
  rw [ev x (le_refl x) (by linarith), ev (x + a) (by linarith) (by linarith),
    ev (x + b) (by linarith) (by linarith), ev (x + b + a) (by linarith) (by linarith),
    ev (x + c) (by linarith) (by linarith), ev (x + c + a) (by linarith) (by linarith),
    ev (x + c + b) (by linarith) (by linarith),
    ev (x + c + b + a) (by linarith) (by linarith)]
  ring

/-- The contribution of an entire squarefree divisor fiber with three marked
primes is controlled by the number of base divisors whose log intervals meet
the transition. This version also works if the unmarked part is squareful. -/
theorem divisorFunctional_three_primes_local_bound {p q r n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hn : n ≠ 0)
    (hc₁ : p.Coprime (q * (r * n))) (hc₂ : q.Coprime (r * n)) (hc₃ : r.Coprime n)
    {f f₁ f₂ f₃ : ℝ → ℝ} (h₁ : ∀ x, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x, HasDerivAt f₁ (f₂ x) x) (h₃ : ∀ x, HasDerivAt f₂ (f₃ x) x)
    {M : ℝ} (hM : ∀ x, |f₃ x| ≤ M) {lo hi s₁ b₁ s₂ b₂ : ℝ}
    (left : ∀ x ≤ lo, f x = s₁ * x + b₁) (right : ∀ x ≥ hi, f x = s₂ * x + b₂) :
    let a := Real.log (p : ℝ)
    let b := Real.log (q : ℝ)
    let c := Real.log (r : ℝ)
    let possible := n.divisors.filter (fun (d : ℕ) =>
      lo ≤ Real.log (d : ℝ) + a + b + c ∧ Real.log (d : ℝ) ≤ hi)
    |divisorFunctional (p * (q * (r * n))) f| ≤
      (possible.card : ℝ) * (M * |a| * |b| * |c|) := by
  classical
  intro a b c possible
  have ha : 0 ≤ a := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hb : 0 ≤ b := Real.log_nonneg (by exact_mod_cast hq.one_le)
  have hc : 0 ≤ c := Real.log_nonneg (by exact_mod_cast hr.one_le)
  let F := stepDiff c (stepDiff b (stepDiff a f))
  have hz (d : ℕ) (hd : d ∈ n.divisors) (h : d ∉ possible) : F (Real.log d) = 0 := by
    by_cases hl : lo ≤ Real.log (d : ℝ) + a + b + c
    · have hh : hi < Real.log (d : ℝ) := by
        by_contra! he
        exact h (mem_filter.mpr ⟨hd, hl, he⟩)
      exact three_step_zero_on_affine ha hb hc fun z hmem => right z (hh.le.trans hmem.1)
    · exact three_step_zero_on_affine ha hb hc fun z hmem =>
        left z (hmem.2.trans (le_of_not_ge hl))
  rw [divisorFunctional_three_primes hp hq hr hn hc₁ hc₂ hc₃, divisorFunctional]
  change |∑ d ∈ n.divisors, muReal d * F (Real.log (d : ℝ))| ≤ _
  calc
    _ ≤ ∑ d ∈ n.divisors, |muReal d * F (Real.log (d : ℝ))| := abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ possible, |muReal d * F (Real.log (d : ℝ))| := by
      refine (sum_subset (filter_subset ..) (fun d hd hh => ?_)).symm
      simp [hz d hd hh]
    _ ≤ ∑ _d ∈ possible, M * |a| * |b| * |c| := by
      refine sum_le_sum fun d _ => ?_
      have hm : |muReal d| ≤ 1 := by
        unfold muReal
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      rw [abs_mul]
      calc
        _ ≤ 1 * |F (Real.log (d : ℝ))| := mul_le_mul_of_nonneg_right hm (abs_nonneg _)
        _ ≤ _ := by
          rw [one_mul]
          exact three_step_bound h₁ h₂ h₃ hM a b c _
    _ = _ := by simp

end GoldbachBridge
