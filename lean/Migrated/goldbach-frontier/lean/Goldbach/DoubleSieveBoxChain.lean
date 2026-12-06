import Goldbach.DoubleSieveBoxFourier

/-!
# Double sieve, module B, stage 3: the two counting functions of a prime box

A box is a list of intervals `(a_i, b_i]`. By recursion on the list:

* `atom χ l y`: the sum of `χ (∏ p_i)` over the tuples of primes `p_i ∈ (a_i, b_i]` with `∏ p_i ≤ y`;
* `cont l y`: the same with the prime measures replaced by `dt / log t` (the nested integral of
  `dsBoxCont`).

In logarithmic coordinates (`atomL`, `contL`) both are `Tame`, and their window transforms are
`Fprod χ l ξ · kap θ ξ` and `Mprod l ξ · kap θ ξ`: the products of the prime polynomials
`primePoly χ a b ξ = Σ_{a < p ≤ b} χ(p) p^{-iξ}` and of the integrals
`mainInt a b ξ = ∫_a^b t^{-iξ} dt / log t`.
-/

open MeasureTheory Finset

namespace Goldbach.DSBox

noncomputable section

/-- Primes in `(a, b]`. -/
def primesIn (a b : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊b⌋₊).filter fun p => p.Prime ∧ a < (p : ℝ)

theorem mem_primesIn {a b : ℝ} {p : ℕ} :
    p ∈ primesIn a b ↔ p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
  unfold primesIn
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp, ha⟩
    exact ⟨hp, ha, (Nat.le_floor_iff' (by omega)).mp h2⟩
  · rintro ⟨hp, ha, hb⟩
    exact ⟨⟨hp.one_le, (Nat.le_floor_iff' hp.ne_zero).mpr hb⟩, hp, ha⟩

theorem primesIn_eq_empty {a b : ℝ} (h : b ≤ a) : primesIn a b = ∅ := by
  ext p
  simp only [mem_primesIn, Finset.notMem_empty, iff_false, not_and, not_le]
  intro _ h1
  linarith

theorem card_primesIn_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((primesIn a b).card : ℝ) ≤ b - a + 1 := by
  have hsub : primesIn a b ⊆ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    intro p hp
    obtain ⟨hpp, h1, h2⟩ := mem_primesIn.mp hp
    rw [Finset.mem_Ioc]
    exact ⟨(Nat.floor_lt ha).mpr h1, (Nat.le_floor_iff' hpp.ne_zero).mpr h2⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at hcard
  have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hab
  have h1 : ((primesIn a b).card : ℝ) ≤ ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) := by exact_mod_cast hcard
  rw [Nat.cast_sub hfl] at h1
  have h2 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (ha.trans hab)
  have h3 : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
  linarith

variable {q : ℕ}

/-- Twisted count of the tuples of primes of a box with product `≤ y`. -/
def atom (χ : DirichletCharacter ℂ q) : List (ℝ × ℝ) → ℝ → ℂ
  | [], y => if 1 ≤ y then 1 else 0
  | e :: l, y => ∑ p ∈ primesIn e.1 e.2, χ (p : ZMod q) * atom χ l (y / p)

/-- Continuous counting function of a box. -/
def cont : List (ℝ × ℝ) → ℝ → ℝ
  | [], y => if 1 ≤ y then 1 else 0
  | e :: l, y => ∫ t in e.1..e.2, cont l (y / t) / Real.log t

theorem atom_nil (χ : DirichletCharacter ℂ q) (y : ℝ) :
    atom χ [] y = if 1 ≤ y then 1 else 0 := by rw [atom]

theorem atom_cons (χ : DirichletCharacter ℂ q) (e : ℝ × ℝ) (l : List (ℝ × ℝ)) (y : ℝ) :
    atom χ (e :: l) y = ∑ p ∈ primesIn e.1 e.2, χ (p : ZMod q) * atom χ l (y / p) := by
  rw [atom]

theorem cont_nil (y : ℝ) : cont [] y = if 1 ≤ y then 1 else 0 := by rw [cont]

theorem cont_cons (e : ℝ × ℝ) (l : List (ℝ × ℝ)) (y : ℝ) :
    cont (e :: l) y = ∫ t in e.1..e.2, cont l (y / t) / Real.log t := by rw [cont]

/-- The chains in logarithmic coordinates. -/
def atomL (χ : DirichletCharacter ℂ q) (l : List (ℝ × ℝ)) (y : ℝ) : ℂ := atom χ l (Real.exp y)

def contL (l : List (ℝ × ℝ)) (y : ℝ) : ℂ := ((cont l (Real.exp y) : ℝ) : ℂ)

/-- Sums of the logarithms of the lower and of the upper endpoints. -/
def lo0 (l : List (ℝ × ℝ)) : ℝ := (l.map fun e => Real.log e.1).sum

def lo1 (l : List (ℝ × ℝ)) : ℝ := (l.map fun e => Real.log e.2).sum

/-- Total masses of the two measures. -/
def massA (l : List (ℝ × ℝ)) : ℝ := (l.map fun e => ((primesIn e.1 e.2).card : ℝ)).prod

def massC (l : List (ℝ × ℝ)) : ℝ := (l.map fun e => (e.2 - e.1) / Real.log e.1).prod

/-- The prime polynomial `Σ_{a < p ≤ b} χ(p) p^{-iξ}`. -/
def primePoly (χ : DirichletCharacter ℂ q) (a b ξ : ℝ) : ℂ :=
  ∑ p ∈ primesIn a b, χ (p : ZMod q) * osc ξ (Real.log p)

/-- The density `1 / log t`. -/
def gl (t : ℝ) : ℂ := (((Real.log t)⁻¹ : ℝ) : ℂ)

/-- The main term `∫_a^b t^{-iξ} dt / log t`. -/
def mainInt (a b ξ : ℝ) : ℂ := ∫ t in a..b, gl t * osc ξ (Real.log t)

def Fprod (χ : DirichletCharacter ℂ q) (l : List (ℝ × ℝ)) (ξ : ℝ) : ℂ :=
  (l.map fun e => primePoly χ e.1 e.2 ξ).prod

def Mprod (l : List (ℝ × ℝ)) (ξ : ℝ) : ℂ := (l.map fun e => mainInt e.1 e.2 ξ).prod

theorem measurable_gl : Measurable gl :=
  Complex.measurable_ofReal.comp Real.measurable_log.inv

theorem norm_gl_le {a t : ℝ} (ha : 1 < a) (ht : a ≤ t) : ‖gl t‖ ≤ (Real.log a)⁻¹ := by
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlt : Real.log a ≤ Real.log t := Real.log_le_log (by linarith) ht
  unfold gl
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hla.trans_le hlt))]
  exact inv_anti₀ hla hlt

/-! ### Tameness and transforms of the atomic chain -/

theorem atomL_nil (χ : DirichletCharacter ℂ q) : atomL χ [] = a0 := by
  funext y
  simp only [atomL, atom_nil, a0, Real.one_le_exp_iff]

theorem atomL_cons (χ : DirichletCharacter ℂ q) (e : ℝ × ℝ) (l : List (ℝ × ℝ)) :
    atomL χ (e :: l) = fun y => ∑ p ∈ primesIn e.1 e.2,
      χ (p : ZMod q) * atomL χ l (y - Real.log p) := by
  funext y
  simp only [atomL, atom_cons]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_primesIn.mp hp).1.pos
  rw [Real.exp_sub, Real.exp_log hp0]

theorem tame_atomL (χ : DirichletCharacter ℂ q) {l : List (ℝ × ℝ)} (hl : ∀ e ∈ l, 0 < e.1) :
    Tame (atomL χ l) (lo0 l) (lo1 l) (massA l) := by
  induction l with
  | nil =>
    rw [atomL_nil]
    simpa [lo0, lo1, massA] using tame_a0
  | cons e l ih =>
    have ih' := ih fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    have he : 0 < e.1 := hl e List.mem_cons_self
    rw [atomL_cons]
    have h := ih'.atom_step (primesIn e.1 e.2) (fun p => χ (p : ZMod q))
      (fun p => Real.log p) (l₀ := Real.log e.1) (l₁ := Real.log e.2) (fun p hp => by
        obtain ⟨hpp, h1, h2⟩ := mem_primesIn.mp hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        exact ⟨Real.log_le_log he h1.le, Real.log_le_log hp0 h2⟩)
    refine h.mono ?_ ?_ ?_
    · simp only [lo0, List.map_cons, List.sum_cons]
      linarith
    · simp only [lo1, List.map_cons, List.sum_cons]
      linarith
    · simp only [massA, List.map_cons, List.prod_cons]
      apply mul_le_mul_of_nonneg_right _ ih'.B_nonneg
      calc ∑ p ∈ primesIn e.1 e.2, ‖χ (p : ZMod q)‖ ≤ ∑ _p ∈ primesIn e.1 e.2, (1 : ℝ) :=
            Finset.sum_le_sum fun p _ => DirichletCharacter.norm_le_one χ _
        _ = ((primesIn e.1 e.2).card : ℝ) := by simp

theorem wtr_atomL (χ : DirichletCharacter ℂ q) {l : List (ℝ × ℝ)} (hl : ∀ e ∈ l, 0 < e.1)
    {θ : ℝ} (hθ : 0 ≤ θ) (ξ : ℝ) : wtr (atomL χ l) θ ξ = Fprod χ l ξ * kap θ ξ := by
  induction l with
  | nil =>
    rw [atomL_nil, wtr_a0 hθ]
    simp [Fprod]
  | cons e l ih =>
    have hl' : ∀ e' ∈ l, 0 < e'.1 := fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    rw [atomL_cons, wtr_atom_step _ _ _ (tame_atomL χ hl') hθ, ih hl']
    simp only [Fprod, List.map_cons, List.prod_cons, primePoly]
    ring

/-! ### Tameness and transforms of the continuous chain -/

theorem contL_nil : contL [] = a0 := by
  funext y
  simp only [contL, cont_nil, a0, Real.one_le_exp_iff]
  split_ifs <;> simp

theorem contL_cons (e : ℝ × ℝ) (l : List (ℝ × ℝ)) (he : 0 < e.1) (hee : e.1 ≤ e.2) :
    contL (e :: l) = fun y => ∫ t in e.1..e.2, contL l (y - Real.log t) * gl t := by
  funext y
  simp only [contL, cont_cons]
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hee] at ht
  have ht0 : 0 < t := he.trans_le ht.1
  simp only [gl]
  rw [Real.exp_sub, Real.exp_log ht0]
  push_cast
  rw [div_eq_mul_inv]

theorem tame_contL {l : List (ℝ × ℝ)} (hl : ∀ e ∈ l, 1 < e.1 ∧ e.1 ≤ e.2) :
    Tame (contL l) (lo0 l) (lo1 l) (massC l) := by
  induction l with
  | nil =>
    rw [contL_nil]
    simpa [lo0, lo1, massC] using tame_a0
  | cons e l ih =>
    have ih' := ih fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    obtain ⟨he1, hee⟩ := hl e List.mem_cons_self
    have he0 : 0 < e.1 := by linarith
    rw [contL_cons e l he0 hee]
    have h := ih'.cont_step he0 hee measurable_gl (G := (Real.log e.1)⁻¹)
      (fun t ht => norm_gl_le he1 ht.1.le)
    refine h.mono ?_ ?_ ?_
    · simp only [lo0, List.map_cons, List.sum_cons]
      linarith
    · simp only [lo1, List.map_cons, List.sum_cons]
      linarith
    · simp only [massC, List.map_cons, List.prod_cons]
      apply le_of_eq
      rw [div_eq_mul_inv]
      ring

theorem wtr_contL {l : List (ℝ × ℝ)} (hl : ∀ e ∈ l, 1 < e.1 ∧ e.1 ≤ e.2) {θ : ℝ} (hθ : 0 ≤ θ)
    (ξ : ℝ) : wtr (contL l) θ ξ = Mprod l ξ * kap θ ξ := by
  induction l with
  | nil =>
    rw [contL_nil, wtr_a0 hθ]
    simp [Mprod]
  | cons e l ih =>
    have hl' : ∀ e' ∈ l, 1 < e'.1 ∧ e'.1 ≤ e'.2 :=
      fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    obtain ⟨he1, hee⟩ := hl e List.mem_cons_self
    have he0 : 0 < e.1 := by linarith
    rw [contL_cons e l he0 hee, wtr_cont_step he0 hee measurable_gl (G := (Real.log e.1)⁻¹)
      (fun t ht => norm_gl_le he1 ht.1.le) (tame_contL hl') hθ, ih hl']
    simp only [Mprod, List.map_cons, List.prod_cons, mainInt]
    ring

/-! ### Differences -/

theorem Tame.sub_const_mul {a b : ℝ → ℂ} {c₀ c₁ B B' : ℝ} (ha : Tame a c₀ c₁ B)
    (hb : Tame b c₀ c₁ B') (δ : ℂ) :
    Tame (fun y => a y - δ * b y) c₀ c₁ (B + ‖δ‖ * B') where
  meas := ha.meas.sub (hb.meas.const_mul δ)
  bound y := by
    calc ‖a y - δ * b y‖ ≤ ‖a y‖ + ‖δ * b y‖ := norm_sub_le _ _
      _ ≤ B + ‖δ‖ * B' := by
        rw [norm_mul]
        exact add_le_add (ha.bound y) (mul_le_mul_of_nonneg_left (hb.bound y) (norm_nonneg _))
  left y hy := by
    rw [ha.left y hy, hb.left y hy, mul_zero, sub_zero]
  right y hy := by
    rw [ha.right y hy, hb.right y hy]

theorem wtr_sub_const_mul {a b : ℝ → ℂ} {c₀ c₁ B B' : ℝ} (ha : Tame a c₀ c₁ B)
    (hb : Tame b c₀ c₁ B') (δ : ℂ) {θ : ℝ} (hθ : 0 ≤ θ) (ξ : ℝ) :
    wtr (fun y => a y - δ * b y) θ ξ = wtr a θ ξ - δ * wtr b θ ξ := by
  unfold wtr
  rw [← integral_const_mul, ← integral_sub (ha.integrable_osc_win hθ ξ)
    ((hb.integrable_osc_win hθ ξ).const_mul δ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [win]
  ring

end

end Goldbach.DSBox
