import Goldbach.DoubleSieveBoxMellin
import Goldbach.DoubleSieveBoxAdditive

/-!
# Double sieve, module B, stage 5a: one dyadic box, one dyadic range of windows

* `Wbox`: measurable, bounded, zero below `2 ^ length` and below the product of the lower
  endpoints, zero if an interval is empty; `Wbox_comp`: integer windows against real ones.
* `Var χ l S h`: the sum over `s ∈ S` of `|Wbox (s + h) - Wbox s|²`.
* `Var_split_le`: cutting one interval of the list at `K` points costs a factor `K²`
  (Cauchy–Schwarz).
* `dyadic_range`: Steps 2–4 for a box of five dyadic intervals and `s ∈ [Y, 2Y)`.
* `range_arith`: the resulting bound in terms of `X`, `h`, `Z`.
-/

open MeasureTheory Finset

namespace Goldbach.DSBox

noncomputable section

variable {q : ℕ} [NeZero q]

/-! ### Basic properties of `Wbox` -/

theorem Wbox_of_one {χ : DirichletCharacter ℂ q} (h1 : χ = 1) (l : List (ℝ × ℝ)) (x : ℝ) :
    Wbox χ l x = atom χ l x - ((cont l x : ℝ) : ℂ) := by
  simp only [Wbox, if_pos h1]

theorem Wbox_of_ne {χ : DirichletCharacter ℂ q} (h1 : χ ≠ 1) (l : List (ℝ × ℝ)) (x : ℝ) :
    Wbox χ l x = atom χ l x := by
  simp only [Wbox, if_neg h1, sub_zero]

theorem measurable_Wbox (χ : DirichletCharacter ℂ q) {l : List (ℝ × ℝ)}
    (hχ : χ = 1 → ∀ e ∈ l, 1 < e.1 ∧ e.1 ≤ e.2) : Measurable (Wbox χ l) := by
  by_cases h1 : χ = 1
  · have e : Wbox χ l = fun x => atom χ l x - ((cont l x : ℝ) : ℂ) := funext (Wbox_of_one h1 l)
    rw [e]
    exact (measurable_atom χ l).sub (Complex.measurable_ofReal.comp (measurable_cont (hχ h1)))
  · have e : Wbox χ l = atom χ l := funext (Wbox_of_ne h1 l)
    rw [e]
    exact measurable_atom χ l

theorem norm_Wbox_le (χ : DirichletCharacter ℂ q) {l : List (ℝ × ℝ)}
    (hχ : χ = 1 → ∀ e ∈ l, 1 < e.1 ∧ e.1 ≤ e.2) (x : ℝ) :
    ‖Wbox χ l x‖ ≤ massA l + |massC l| := by
  have hA := norm_atom_le χ l x
  have hC := abs_nonneg (massC l)
  by_cases h1 : χ = 1
  · rw [Wbox_of_one h1]
    obtain ⟨_, h0, hM⟩ := cont_props (hχ h1)
    calc ‖atom χ l x - ((cont l x : ℝ) : ℂ)‖ ≤ ‖atom χ l x‖ + ‖((cont l x : ℝ) : ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ massA l + |massC l| := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 x)]
          linarith [hM x, le_abs_self (massC l)]
  · rw [Wbox_of_ne h1]
    linarith

theorem two_pow_le_aprod {l : List (ℝ × ℝ)} (hl : ∀ e ∈ l, 2 ≤ e.1) :
    (2 : ℝ) ^ l.length ≤ aprod l := by
  induction l with
  | nil => simp [aprod]
  | cons e l ih =>
    rw [aprod_cons, List.length_cons, pow_succ]
    have h1 := hl e List.mem_cons_self
    have h2 := ih fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    have h3 : (0 : ℝ) ≤ 2 ^ l.length := by positivity
    nlinarith

theorem Wbox_eq_zero_of_empty (χ : DirichletCharacter ℂ q) {l : List (ℝ × ℝ)}
    (hl : ∀ e ∈ l, e.1 ≤ e.2) (h : ∃ e ∈ l, e.2 ≤ e.1) (x : ℝ) : Wbox χ l x = 0 := by
  unfold Wbox
  rw [atom_eq_zero_of_empty χ h, cont_eq_zero_of_empty hl h]
  split_ifs <;> simp

theorem Wbox_eq_zero_of_lt (χ : DirichletCharacter ℂ q) {l : List (ℝ × ℝ)}
    (hl : ∀ e ∈ l, 0 < e.1 ∧ e.1 ≤ e.2) {x : ℝ} (hx : x < aprod l) : Wbox χ l x = 0 := by
  unfold Wbox
  rw [atom_eq_zero_of_lt χ (fun e he => (hl e he).1.le) hx, cont_eq_zero_of_lt hl hx]
  split_ifs <;> simp

theorem Wbox_eq_zero_of_lt_pow (χ : DirichletCharacter ℂ q) {l : List (ℝ × ℝ)}
    (hl : ∀ e ∈ l, e.1 ≤ e.2) (hχ : χ = 1 → ∀ e ∈ l, 2 ≤ e.1) {x : ℝ}
    (hx : x < 2 ^ l.length) : Wbox χ l x = 0 := by
  by_cases h1 : χ = 1
  · rw [Wbox_of_one h1, atom_eq_zero_of_lt_pow χ l hx,
      cont_eq_zero_of_lt (fun e he => ⟨by linarith [hχ h1 e he], hl e he⟩)
        (lt_of_lt_of_le hx (two_pow_le_aprod (hχ h1)))]
    simp
  · rw [Wbox_of_ne h1, atom_eq_zero_of_lt_pow χ l hx]

/-- Integer windows against real windows with the same integer part. -/
theorem Wbox_comp (χ : DirichletCharacter ℂ q) {l : List (ℝ × ℝ)} (hne : l ≠ [])
    (hχ : χ = 1 → ∀ e ∈ l, 2 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1) (s h : ℕ) {x : ℝ}
    (hx1 : (s : ℝ) ≤ x) (hx2 : x < (s : ℝ) + 1) :
    ‖(Wbox χ l ((s : ℝ) + h) - Wbox χ l s) - (Wbox χ l (x + h) - Wbox χ l x)‖ ≤
      (1 / Real.log 2) ^ l.length := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLip0 : 0 ≤ (1 / Real.log 2) ^ l.length := by positivity
  have hx0 : 0 ≤ x := (Nat.cast_nonneg s).trans hx1
  have hfl : ⌊x⌋₊ = s := (Nat.floor_eq_iff hx0).mpr ⟨hx1, hx2⟩
  have ha1 : atom χ l x = atom χ l (s : ℝ) := by rw [atom_floor χ l hx0, hfl]
  have ha2 : atom χ l (x + h) = atom χ l ((s : ℝ) + h) := by
    rw [atom_floor χ l (by positivity : (0 : ℝ) ≤ x + h), Nat.floor_add_natCast hx0, hfl]
    push_cast
    rfl
  by_cases h1 : χ = 1
  · simp only [Wbox_of_one h1, ha1, ha2]
    have hv : ∀ e ∈ l, 1 < e.1 ∧ e.1 ≤ e.2 :=
      fun e he => ⟨by linarith [(hχ h1 e he).1], (hχ h1 e he).2.1⟩
    obtain ⟨hmono, _, _⟩ := cont_props hv
    have hL1 := cont_lipschitz (hχ h1) hne hx1
    have hL2 := cont_lipschitz (hχ h1) hne (show (s : ℝ) + h ≤ x + h by linarith)
    have hm1 := hmono hx1
    have hm2 := hmono (show (s : ℝ) + h ≤ x + h by linarith)
    have hd1 : x - s ≤ 1 := by linarith
    have hd2 : x + h - ((s : ℝ) + h) ≤ 1 := by linarith
    have hb1 : cont l x - cont l s ≤ (1 / Real.log 2) ^ l.length := by
      calc cont l x - cont l s ≤ (1 / Real.log 2) ^ l.length * (x - s) := hL1
        _ ≤ (1 / Real.log 2) ^ l.length * 1 := mul_le_mul_of_nonneg_left hd1 hLip0
        _ = _ := mul_one _
    have hb2 : cont l (x + h) - cont l ((s : ℝ) + h) ≤ (1 / Real.log 2) ^ l.length := by
      calc cont l (x + h) - cont l ((s : ℝ) + h)
          ≤ (1 / Real.log 2) ^ l.length * (x + h - ((s : ℝ) + h)) := hL2
        _ ≤ (1 / Real.log 2) ^ l.length * 1 := mul_le_mul_of_nonneg_left hd2 hLip0
        _ = _ := mul_one _
    have e : (atom χ l ((s : ℝ) + h) - ((cont l ((s : ℝ) + h) : ℝ) : ℂ) -
          (atom χ l (s : ℝ) - ((cont l (s : ℝ) : ℝ) : ℂ))) -
        (atom χ l ((s : ℝ) + h) - ((cont l (x + h) : ℝ) : ℂ) -
          (atom χ l (s : ℝ) - ((cont l x : ℝ) : ℂ))) =
        (((cont l (x + h) - cont l ((s : ℝ) + h)) - (cont l x - cont l s) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · simp only [Wbox_of_ne h1, ha1, ha2, sub_self, norm_zero]
    exact hLip0

/-! ### Splitting one interval -/

theorem Wbox_split (χ : DirichletCharacter ℂ q) (pre : List (ℝ × ℝ)) {c : ℕ → ℝ}
    (hc : Monotone c) (K : ℕ) (l : List (ℝ × ℝ))
    (hχ : χ = 1 → (∀ e ∈ pre, 1 < e.1 ∧ e.1 ≤ e.2) ∧ 1 < c 0 ∧ ∀ e ∈ l, 1 < e.1 ∧ e.1 ≤ e.2)
    (x : ℝ) :
    Wbox χ (pre ++ (c 0, c K) :: l) x = ∑ k ∈ range K, Wbox χ (pre ++ (c k, c (k + 1)) :: l) x := by
  by_cases h1 : χ = 1
  · obtain ⟨hpre, hc0, hl⟩ := hχ h1
    simp only [Wbox_of_one h1]
    rw [atom_split χ pre hc K l x, cont_split pre hpre hc hc0 K hl x, Finset.sum_sub_distrib]
    push_cast
    rfl
  · simp only [Wbox_of_ne h1]
    exact atom_split χ pre hc K l x

/-- The sum over the starting points `s ∈ S` of the squared windows of length `h`. -/
def Var (χ : DirichletCharacter ℂ q) (l : List (ℝ × ℝ)) (S : Finset ℕ) (h : ℕ) : ℝ :=
  ∑ s ∈ S, ‖Wbox χ l ((s : ℝ) + h) - Wbox χ l s‖ ^ 2

theorem Var_nonneg (χ : DirichletCharacter ℂ q) (l : List (ℝ × ℝ)) (S : Finset ℕ) (h : ℕ) :
    0 ≤ Var χ l S h := Finset.sum_nonneg fun _ _ => by positivity

theorem norm_sum_sq_le {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖∑ k ∈ s, z k‖ ^ 2 ≤ s.card * ∑ k ∈ s, ‖z k‖ ^ 2 := by
  calc ‖∑ k ∈ s, z k‖ ^ 2 ≤ (∑ k ∈ s, ‖z k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ s.card * ∑ k ∈ s, ‖z k‖ ^ 2 := sq_sum_le_card_mul_sum_sq

/-- Cutting one interval at `K` points costs `K²`. -/
theorem Var_split_le (χ : DirichletCharacter ℂ q) (pre : List (ℝ × ℝ)) {c : ℕ → ℝ}
    (hc : Monotone c) (K : ℕ) (l : List (ℝ × ℝ))
    (hχ : χ = 1 → (∀ e ∈ pre, 1 < e.1 ∧ e.1 ≤ e.2) ∧ 1 < c 0 ∧ ∀ e ∈ l, 1 < e.1 ∧ e.1 ≤ e.2)
    (S : Finset ℕ) (h : ℕ) {Bd : ℝ}
    (hB : ∀ k < K, Var χ (pre ++ (c k, c (k + 1)) :: l) S h ≤ Bd) :
    Var χ (pre ++ (c 0, c K) :: l) S h ≤ (K : ℝ) ^ 2 * Bd := by
  unfold Var
  calc ∑ s ∈ S, ‖Wbox χ (pre ++ (c 0, c K) :: l) ((s : ℝ) + h) -
        Wbox χ (pre ++ (c 0, c K) :: l) s‖ ^ 2
      ≤ ∑ s ∈ S, (K : ℝ) * ∑ k ∈ range K,
          ‖Wbox χ (pre ++ (c k, c (k + 1)) :: l) ((s : ℝ) + h) -
            Wbox χ (pre ++ (c k, c (k + 1)) :: l) s‖ ^ 2 := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [Wbox_split χ pre hc K l hχ, Wbox_split χ pre hc K l hχ, ← Finset.sum_sub_distrib]
        have h := norm_sum_sq_le (range K) fun k =>
          Wbox χ (pre ++ (c k, c (k + 1)) :: l) ((s : ℝ) + h) -
            Wbox χ (pre ++ (c k, c (k + 1)) :: l) s
        rwa [Finset.card_range] at h
    _ = (K : ℝ) * ∑ k ∈ range K, Var χ (pre ++ (c k, c (k + 1)) :: l) S h := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        rfl
    _ ≤ (K : ℝ) * ∑ _k ∈ range K, Bd := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
        exact Finset.sum_le_sum fun k hk => hB k (Finset.mem_range.mp hk)
    _ = (K : ℝ) ^ 2 * Bd := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-! ### One dyadic box, one dyadic range -/

/-- **Steps 2–4** for a box of five dyadic intervals and the windows starting in `[Y, 2Y)`. -/
theorem dyadic_range {K : ℝ} (hK : 0 < K) (hT : TwistBound K) (χ : DirichletCharacter ℂ q)
    {l : List (ℝ × ℝ)} (hlen : l.length = 5) {A amax T₀ Lg : ℝ} (hA : 1 ≤ A) (hT₀ : 1 ≤ T₀)
    (hl : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1 ∧ A ≤ e.1 ∧ e.1 ≤ amax)
    (hχ : χ = 1 → ∀ e ∈ l, 2 ≤ e.1) (hLg : Real.log (4 * q * amax * (T₀ + 2)) ≤ Lg)
    {Y h : ℕ} (hY : 1 ≤ Y) (hh : 1 ≤ h) (hhY : h ≤ 16 * Y) :
    Var χ l (Finset.Ico Y (2 * Y)) h ≤
      16 * (2 * (Y : ℝ) + h) ^ 2 / Y *
        (2 * (44 * ((9 * K + 5) * Lg ^ 2)) ^ 10 * aprod l * (2 * (h : ℝ) / Y) +
          2 * (44 * ((9 * K + 5) * Lg ^ 2)) ^ 10 * (if χ = 1 then aprod l ^ 2 / A else 0) *
            (2 * (h : ℝ) / Y) ^ 2 +
          3 * (2 * 21 ^ 5 * aprod l) ^ 2 / T₀) +
        2 * Y * ((1 / Real.log 2) ^ 5) ^ 2 := by
  have hne : l ≠ [] := by
    intro h0
    rw [h0] at hlen
    simp at hlen
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hv : χ = 1 → ∀ e ∈ l, 1 < e.1 ∧ e.1 ≤ e.2 :=
    fun h1 e he => ⟨by linarith [hχ h1 e he], (hl e he).2.1⟩
  have hPi0 : 0 ≤ aprod l := aprod_nonneg fun e he => by linarith [(hl e he).1]
  have hE0 : 0 ≤ (44 * ((9 * K + 5) * Lg ^ 2)) ^ 10 := by positivity
  have hcomp : ∀ s : ℕ, ∀ x : ℝ, (s : ℝ) ≤ x → x < (s : ℝ) + 1 →
      ‖(Wbox χ l ((s : ℝ) + h) - Wbox χ l s) - (Wbox χ l (x + h) - Wbox χ l x)‖ ≤
        (1 / Real.log 2) ^ 5 := by
    intro s x hx1 hx2
    have := Wbox_comp χ hne (fun h1 e he => ⟨hχ h1 e he, (hl e he).2.1, (hl e he).2.2.1⟩) s h
      hx1 hx2
    rwa [hlen] at this
  -- the largest ratio
  have hθmax : Real.log (1 + 2 * (h : ℝ) / Y) ≤ 5 := by
    have h1 : 2 * (h : ℝ) / Y ≤ 32 := by
      rw [div_le_iff₀ hY0]
      have : (h : ℝ) ≤ 16 * Y := by exact_mod_cast hhY
      linarith
    have h2 : Real.log (1 + 2 * (h : ℝ) / Y) ≤ Real.log 64 :=
      Real.log_le_log (by positivity) (by linarith)
    have h3 : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_lt_d9
    linarith
  have hpipe := window_pipeline (W := Wbox χ l) (measurable_Wbox χ hv) (norm_Wbox_le χ hv)
    hY hh (Lip := (1 / Real.log 2) ^ 5)
    (Q₁ := 2 * (44 * ((9 * K + 5) * Lg ^ 2)) ^ 10 * aprod l)
    (Q₂ := 2 * (44 * ((9 * K + 5) * Lg ^ 2)) ^ 10 * (if χ = 1 then aprod l ^ 2 / A else 0))
    (Q₃ := 3 * (2 * 21 ^ 5 * aprod l) ^ 2 / T₀) (by positivity)
    (by split_ifs <;> positivity) hcomp
    (fun θ hθ hθle => by
      have hb := box_energy hK hT χ hne (by omega) hA hT₀ hl hχ hLg hθ.le (hθle.trans hθmax)
      refine ⟨hb.1, hb.2.trans (le_of_eq ?_)⟩
      rw [hlen]
      ring)
  exact hpipe

/-! ### The bound in terms of `X`, `h`, `Z` -/

theorem range_arith {X h Y Pi Z G T₀ lam io : ℝ} (hX : 1 ≤ X) (hh1 : 1 ≤ h) (hhX : h ≤ X)
    (hY1 : X / 16 ≤ Y) (hY2 : Y ≤ 11 * X) (hPi0 : 0 ≤ Pi) (hPi : Pi ≤ 4 * X) (hZ : 2 ≤ Z)
    (hG : 0 ≤ G) (hT₀ : T₀ = X ^ 3) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 58) (hio0 : 0 ≤ io) :
    16 * (2 * Y + h) ^ 2 / Y *
        (2 * G * Pi * (2 * h / Y) + 2 * G * (io * (Pi ^ 2 / (Z / 2))) * (2 * h / Y) ^ 2 +
          3 * (2 * 21 ^ 5 * Pi) ^ 2 / T₀) + 2 * Y * lam ≤
      (82944 * G + 10948608 * 21 ^ 10 + 1276) * (X * h) +
        21233664 * G * (io * (X * h ^ 2 / Z)) := by
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := by linarith
  have hY0 : 0 < Y := by linarith [div_pos hX0 (by norm_num : (0 : ℝ) < 16)]
  have hZ0 : 0 < Z := by linarith
  have h16 : h ≤ 16 * Y := by linarith
  have hXY : X ≤ 16 * Y := by linarith
  have hXh : 1 ≤ X * h := by nlinarith
  subst hT₀
  -- the prefactor
  have key1 : 16 * (2 * Y + h) ^ 2 / Y ≤ 5184 * Y := by
    rw [div_le_iff₀ hY0]
    nlinarith
  set M : ℝ := 2 * G * Pi * (2 * h / Y) + 2 * G * (io * (Pi ^ 2 / (Z / 2))) * (2 * h / Y) ^ 2 +
      3 * (2 * 21 ^ 5 * Pi) ^ 2 / X ^ 3 with hM
  have hM0 : 0 ≤ M := by positivity
  have step1 : 16 * (2 * Y + h) ^ 2 / Y * M ≤ 5184 * Y * M := mul_le_mul_of_nonneg_right key1 hM0
  -- the three terms
  have t1 : 5184 * Y * (2 * G * Pi * (2 * h / Y)) ≤ 82944 * G * (X * h) := by
    have e : 5184 * Y * (2 * G * Pi * (2 * h / Y)) = 20736 * (G * h) * Pi := by
      field_simp
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hPi (show 0 ≤ 20736 * (G * h) by positivity)
    linarith
  have t2 : 5184 * Y * (2 * G * (io * (Pi ^ 2 / (Z / 2))) * (2 * h / Y) ^ 2) ≤
      21233664 * G * (io * (X * h ^ 2 / Z)) := by
    have e : 5184 * Y * (2 * G * (io * (Pi ^ 2 / (Z / 2))) * (2 * h / Y) ^ 2) =
        82944 * (G * io * h ^ 2 / Z) * (Pi ^ 2 / Y) := by
      field_simp
      ring
    have e2 : 21233664 * G * (io * (X * h ^ 2 / Z)) = 82944 * (G * io * h ^ 2 / Z) * (256 * X) := by
      field_simp
      ring
    rw [e, e2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ hY0]
    have hPi2 : Pi ^ 2 ≤ (4 * X) ^ 2 := pow_le_pow_left₀ hPi0 hPi 2
    nlinarith
  have t3 : 5184 * Y * (3 * (2 * 21 ^ 5 * Pi) ^ 2 / X ^ 3) ≤ 10948608 * 21 ^ 10 * (X * h) := by
    have e : 5184 * Y * (3 * (2 * 21 ^ 5 * Pi) ^ 2 / X ^ 3) =
        62208 * 21 ^ 10 * (Y * Pi ^ 2 / X ^ 3) := by
      field_simp
      ring
    rw [e]
    have hfrac : Y * Pi ^ 2 / X ^ 3 ≤ 176 := by
      rw [div_le_iff₀ (by positivity)]
      have hPi2 : Pi ^ 2 ≤ (4 * X) ^ 2 := pow_le_pow_left₀ hPi0 hPi 2
      calc Y * Pi ^ 2 ≤ (11 * X) * (4 * X) ^ 2 :=
            mul_le_mul hY2 hPi2 (by positivity) (by positivity)
        _ = 176 * X ^ 3 := by ring
    calc 62208 * 21 ^ 10 * (Y * Pi ^ 2 / X ^ 3) ≤ 62208 * 21 ^ 10 * 176 :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 10948608 * 21 ^ 10 * 1 := by ring
      _ ≤ 10948608 * 21 ^ 10 * (X * h) := mul_le_mul_of_nonneg_left hXh (by positivity)
  have t4 : 2 * Y * lam ≤ 1276 * (X * h) := by
    calc 2 * Y * lam ≤ 2 * (11 * X) * 58 :=
          mul_le_mul (by linarith) hlam hlam0 (by positivity)
      _ = 1276 * (X * 1) := by ring
      _ ≤ 1276 * (X * h) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hh1 hX0.le
  have hsplit : 5184 * Y * M = 5184 * Y * (2 * G * Pi * (2 * h / Y)) +
      5184 * Y * (2 * G * (io * (Pi ^ 2 / (Z / 2))) * (2 * h / Y) ^ 2) +
      5184 * Y * (3 * (2 * 21 ^ 5 * Pi) ^ 2 / X ^ 3) := by
    rw [hM]
    ring
  linarith

end

end Goldbach.DSBox
