import Goldbach.DoubleSieveBoxPrime
import Goldbach.DoubleSieveBoxCount

/-!
# Double sieve, module B, stage 3c: the Mellin transform of a dyadic box (PLAN §2.6, Step 3)

For a box `l` of intervals `(a_i, b_i]` with `a_i ≤ b_i ≤ 2 a_i`, `Π = ∏ a_i`, `A ≤ a_i`:

* `norm_Fprod_sub_Mprod_le`: if `|F_i - M_i| ≤ ε √a_i` and `|M_i| ≤ c a_i r` (`r ≤ 1`), then
  `|∏ F_i - ∏ M_i| ≤ ((2c+2) ε)^n (√Π + r Π / √A)`. Induction on the list with
  `D' = F · D + (F - M) · ∏ M`.
* `norm_Dbox_le`, `norm_Dbox_le_triv`: the two bounds for
  `Dbox χ l ξ = ∏ F_i - [χ = 1] ∏ M_i`, from Step 1.
* `box_energy`: with `Wbox χ l = atom χ l - [χ = 1] cont l`, for `0 ≤ θ ≤ 5`,
  `∫ |Wbox(e^{y+θ}) - Wbox(e^y)|² dy ≤ θ B₁ + θ² B₂ + 3 B₃ / T₀`,
  `B₁ = 2 (44 ε)^{2n} Π`, `B₂ = 2 (44 ε)^{2n} [χ = 1] Π² / A`, `B₃ = (2·21^n Π)²`,
  `ε = (9K + 5) Lg²`, `Lg ≥ log (4 q a_max (T₀ + 2))`.
-/

open MeasureTheory Finset

namespace Goldbach.DSBox

noncomputable section

variable {q : ℕ}

/-! ### Products over a list -/

theorem one_le_aprod {l : List (ℝ × ℝ)} (hl : ∀ e ∈ l, 1 ≤ e.1) : 1 ≤ aprod l := by
  induction l with
  | nil => simp [aprod]
  | cons e l ih =>
    rw [aprod_cons]
    have h1 := hl e List.mem_cons_self
    have h2 := ih fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    nlinarith

theorem norm_prod_map_le {f : ℝ × ℝ → ℂ} {g : ℝ × ℝ → ℝ} {l : List (ℝ × ℝ)}
    (h : ∀ e ∈ l, ‖f e‖ ≤ g e) : ‖(l.map f).prod‖ ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul]
    exact mul_le_mul (h e List.mem_cons_self)
      (ih fun e' he' => h e' (List.mem_cons_of_mem _ he')) (norm_nonneg _)
      ((norm_nonneg _).trans (h e List.mem_cons_self))

theorem prod_map_const_mul (c : ℝ) (l : List (ℝ × ℝ)) :
    (l.map fun e => c * e.1).prod = c ^ l.length * aprod l := by
  induction l with
  | nil => simp [aprod]
  | cons e l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, aprod_cons, ih]
    ring

theorem prod_map_mul_sqrt (ε : ℝ) {l : List (ℝ × ℝ)} (hl : ∀ e ∈ l, 0 ≤ e.1) :
    (l.map fun e => ε * Real.sqrt e.1).prod = ε ^ l.length * Real.sqrt (aprod l) := by
  induction l with
  | nil => simp [aprod]
  | cons e l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, aprod_cons,
      ih fun e' he' => hl e' (List.mem_cons_of_mem _ he'),
      Real.sqrt_mul (hl e List.mem_cons_self)]
    ring

/-! ### The induction step -/

theorem mellin_step_aux {c ε Kn Cn P2 Q me ee dnA mlA X1 X2 X3 X4 X5 : ℝ} (hc : 1 ≤ c)
    (hε : 1 ≤ ε) (hKn : 0 ≤ Kn) (hCn : Cn ≤ Kn) (hP2 : 0 ≤ P2) (hQ : 0 ≤ Q)
    (h1 : (me + ee) * dnA ≤ Kn * (X1 + X2 + X3 + X4)) (h2 : ee * mlA ≤ ε * (Cn * X5))
    (a1 : X1 ≤ c * P2) (a2 : X2 ≤ c * P2) (a3 : X3 = ε * Q) (a4 : X4 ≤ ε * P2)
    (a5 : X5 ≤ P2) (hCn0 : 0 ≤ Cn) :
    (me + ee) * dnA + ee * mlA ≤ (2 * c + 2) * ε * Kn * (Q + P2) := by
  have hε0 : 0 ≤ ε := by linarith
  have hc0 : 0 ≤ c := by linarith
  set KP : ℝ := Kn * P2 with hKP
  set KQ : ℝ := Kn * Q with hKQ
  have hKP0 : 0 ≤ KP := mul_nonneg hKn hP2
  have hKQ0 : 0 ≤ KQ := mul_nonneg hKn hQ
  have b1 : Kn * (X1 + X2 + X3 + X4) ≤ Kn * (c * P2 + c * P2 + ε * Q + ε * P2) :=
    mul_le_mul_of_nonneg_left (by linarith) hKn
  have b1' : Kn * (c * P2 + c * P2 + ε * Q + ε * P2) = 2 * (c * KP) + ε * KQ + ε * KP := by
    rw [hKP, hKQ]
    ring
  have b2 : ε * (Cn * X5) ≤ ε * KP := by
    apply mul_le_mul_of_nonneg_left _ hε0
    calc Cn * X5 ≤ Cn * P2 := mul_le_mul_of_nonneg_left a5 hCn0
      _ ≤ Kn * P2 := mul_le_mul_of_nonneg_right hCn hP2
  have i1 : c * KP ≤ ε * (c * KP) := by
    have := mul_le_mul_of_nonneg_right hε (mul_nonneg hc0 hKP0)
    linarith
  have i2 : 0 ≤ (2 * c + 1) * (ε * KQ) := by positivity
  have i3 : ε * KP ≤ ε * (c * KP) := by
    apply mul_le_mul_of_nonneg_left _ hε0
    have := mul_le_mul_of_nonneg_right hc hKP0
    linarith
  have erhs : (2 * c + 2) * ε * Kn * (Q + P2) =
      (2 * c + 1) * (ε * KQ) + ε * KQ + 2 * (ε * (c * KP)) + 2 * (ε * KP) := by
    rw [hKP, hKQ]
    ring
  rw [erhs]
  linarith

theorem mellin_step {c ε r sa sP sA Kn Cn me ee dn ml : ℝ} (hc : 1 ≤ c) (hε : 1 ≤ ε)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hsA : 1 ≤ sA) (hsa : sA ≤ sa) (hsP : sA ≤ sP) (hKn : 0 ≤ Kn)
    (hCn0 : 0 ≤ Cn) (hCn : Cn ≤ Kn) (hdn0 : 0 ≤ dn) (hml0 : 0 ≤ ml)
    (hme : me ≤ c * sa ^ 2 * r) (hee : ee ≤ ε * sa)
    (hdn : dn ≤ Kn * (sP + r * sP ^ 2 / sA)) (hml : ml ≤ Cn * sP ^ 2 * r) :
    (me + ee) * dn + ee * ml ≤
      (2 * c + 2) * ε * Kn * (sa * sP + r * (sa ^ 2 * sP ^ 2) / sA) := by
  have hsA0 : 0 < sA := by linarith
  have hsa0 : 0 < sa := by linarith
  have hsP0 : 0 < sP := by linarith
  have hsa1 : 1 ≤ sa := by linarith
  have hε0 : 0 ≤ ε := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hsa2 : 0 ≤ sa ^ 2 := sq_nonneg sa
  have hsP2 : 0 ≤ sP ^ 2 := sq_nonneg sP
  -- clear the denominator
  have hdn' : dn * sA ≤ Kn * (sP * sA + r * sP ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hdn hsA0.le
    have e : Kn * (sP + r * sP ^ 2 / sA) * sA = Kn * (sP * sA + r * sP ^ 2) := by
      field_simp
    linarith
  have hgoal : (2 * c + 2) * ε * Kn * (sa * sP + r * (sa ^ 2 * sP ^ 2) / sA) * sA =
      (2 * c + 2) * ε * Kn * (sa * sP * sA + r * (sa ^ 2 * sP ^ 2)) := by
    field_simp
  have hcr : 0 ≤ c * sa ^ 2 * r := mul_nonneg (mul_nonneg hc0 hsa2) hr0
  have hεsa : 0 ≤ ε * sa := mul_nonneg hε0 hsa0.le
  have hsum0 : 0 ≤ c * sa ^ 2 * r + ε * sa := add_nonneg hcr hεsa
  have h1 : (me + ee) * (dn * sA) ≤
      (c * sa ^ 2 * r + ε * sa) * (Kn * (sP * sA + r * sP ^ 2)) :=
    mul_le_mul (add_le_add hme hee) hdn' (mul_nonneg hdn0 hsA0.le) hsum0
  have hexp : (c * sa ^ 2 * r + ε * sa) * (Kn * (sP * sA + r * sP ^ 2)) =
      Kn * (c * sa ^ 2 * r * (sP * sA) + c * sa ^ 2 * r * (r * sP ^ 2) +
        ε * (sa * sP * sA) + ε * sa * (r * sP ^ 2)) := by ring
  rw [hexp] at h1
  have h2 : ee * (ml * sA) ≤ ε * (Cn * (sa * sA * (sP ^ 2 * r))) := by
    have h := mul_le_mul hee (mul_le_mul_of_nonneg_right hml hsA0.le)
      (mul_nonneg hml0 hsA0.le) hεsa
    have e : ε * sa * (Cn * sP ^ 2 * r * sA) = ε * (Cn * (sa * sA * (sP ^ 2 * r))) := by ring
    linarith
  have a1 : c * sa ^ 2 * r * (sP * sA) ≤ c * (r * (sa ^ 2 * sP ^ 2)) := by
    have h3 : sP * sA ≤ sP * sP := mul_le_mul_of_nonneg_left hsP hsP0.le
    have h := mul_le_mul_of_nonneg_left h3 hcr
    have e : c * sa ^ 2 * r * (sP * sP) = c * (r * (sa ^ 2 * sP ^ 2)) := by ring
    linarith
  have a2 : c * sa ^ 2 * r * (r * sP ^ 2) ≤ c * (r * (sa ^ 2 * sP ^ 2)) := by
    have h3 : r * sP ^ 2 ≤ 1 * sP ^ 2 := mul_le_mul_of_nonneg_right hr1 hsP2
    have h := mul_le_mul_of_nonneg_left h3 hcr
    have e : c * sa ^ 2 * r * (1 * sP ^ 2) = c * (r * (sa ^ 2 * sP ^ 2)) := by ring
    linarith
  have a4 : ε * sa * (r * sP ^ 2) ≤ ε * (r * (sa ^ 2 * sP ^ 2)) := by
    have h3 : sa * 1 ≤ sa * sa := mul_le_mul_of_nonneg_left hsa1 hsa0.le
    have h := mul_le_mul_of_nonneg_left h3 (mul_nonneg hε0 (mul_nonneg hr0 hsP2))
    have e1 : ε * (r * sP ^ 2) * (sa * 1) = ε * sa * (r * sP ^ 2) := by ring
    have e2 : ε * (r * sP ^ 2) * (sa * sa) = ε * (r * (sa ^ 2 * sP ^ 2)) := by ring
    linarith
  have a5 : sa * sA * (sP ^ 2 * r) ≤ r * (sa ^ 2 * sP ^ 2) := by
    have h3 : sa * sA ≤ sa * sa := mul_le_mul_of_nonneg_left hsa hsa0.le
    have h := mul_le_mul_of_nonneg_right h3 (mul_nonneg hsP2 hr0)
    have e : sa * sa * (sP ^ 2 * r) = r * (sa ^ 2 * sP ^ 2) := by ring
    linarith
  have hP2 : 0 ≤ r * (sa ^ 2 * sP ^ 2) := mul_nonneg hr0 (mul_nonneg hsa2 hsP2)
  have hQ : 0 ≤ sa * sP * sA := mul_nonneg (mul_nonneg hsa0.le hsP0.le) hsA0.le
  have hmain := mellin_step_aux hc hε hKn hCn hP2 hQ h1 h2 a1 a2 rfl a4 a5 hCn0
  rw [← mul_le_mul_iff_left₀ hsA0, hgoal]
  have e : ((me + ee) * dn + ee * ml) * sA = (me + ee) * (dn * sA) + ee * (ml * sA) := by ring
  rw [e]
  exact hmain

/-- **Step 3**, principal character: the product of the prime polynomials against the product
of the main terms. -/
theorem norm_Fprod_sub_Mprod_le (χ : DirichletCharacter ℂ q) (ξ : ℝ) {c ε r A : ℝ}
    (hc : 1 ≤ c) (hε : 1 ≤ ε) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hA : 1 ≤ A) {l : List (ℝ × ℝ)}
    (hne : l ≠ [])
    (hl : ∀ e ∈ l, A ≤ e.1 ∧ ‖primePoly χ e.1 e.2 ξ - mainInt e.1 e.2 ξ‖ ≤ ε * Real.sqrt e.1 ∧
      ‖mainInt e.1 e.2 ξ‖ ≤ c * e.1 * r) :
    ‖Fprod χ l ξ - Mprod l ξ‖ ≤
        ((2 * c + 2) * ε) ^ l.length * (Real.sqrt (aprod l) + r * aprod l / Real.sqrt A) ∧
      ‖Mprod l ξ‖ ≤ c ^ l.length * aprod l * r := by
  have hc0 : 0 ≤ c := by linarith
  have hε0 : 0 ≤ ε := by linarith
  have hsA1 : 1 ≤ Real.sqrt A := Real.one_le_sqrt.mpr hA
  have hsA0 : 0 < Real.sqrt A := by linarith
  induction l with
  | nil => exact absurd rfl hne
  | cons e l ih =>
    have hl' := fun e' (he' : e' ∈ l) => hl e' (List.mem_cons_of_mem _ he')
    obtain ⟨hAe, hEe, hMe⟩ := hl e List.mem_cons_self
    have he1 : 1 ≤ e.1 := hA.trans hAe
    have he0 : 0 ≤ e.1 := by linarith
    by_cases hl0 : l = []
    · subst hl0
      have hF : Fprod χ [e] ξ = primePoly χ e.1 e.2 ξ := by simp [Fprod]
      have hM : Mprod [e] ξ = mainInt e.1 e.2 ξ := by simp [Mprod]
      have hP : aprod [e] = e.1 := by simp [aprod]
      rw [hF, hM, hP]
      refine ⟨?_, by simpa using hMe⟩
      simp only [List.length_cons, List.length_nil, zero_add, pow_one]
      have h1 : 0 ≤ r * e.1 / Real.sqrt A := by positivity
      have h2 : 0 ≤ ε * Real.sqrt e.1 := by positivity
      calc ‖primePoly χ e.1 e.2 ξ - mainInt e.1 e.2 ξ‖ ≤ ε * Real.sqrt e.1 := hEe
        _ ≤ (2 * c + 2) * (ε * Real.sqrt e.1) := by nlinarith
        _ ≤ (2 * c + 2) * ε * (Real.sqrt e.1 + r * e.1 / Real.sqrt A) := by
            have : 0 ≤ (2 * c + 2) * ε * (r * e.1 / Real.sqrt A) := by positivity
            nlinarith
    · obtain ⟨ihD, ihM⟩ := ih hl0 hl'
      have hl1 : ∀ e' ∈ l, 1 ≤ e'.1 := fun e' he' => hA.trans (hl' e' he').1
      have hPi1 : 1 ≤ aprod l := one_le_aprod hl1
      have hPi0 : 0 ≤ aprod l := by linarith
      have hAPi : A ≤ aprod l := by
        obtain ⟨e', l', rfl⟩ := List.exists_cons_of_ne_nil hl0
        rw [aprod_cons]
        have h1 := (hl' e' List.mem_cons_self).1
        have h2 : 1 ≤ aprod l' := one_le_aprod fun e'' he'' => hl1 e'' (List.mem_cons_of_mem _ he'')
        nlinarith
      set sa := Real.sqrt e.1 with hsa
      set sP := Real.sqrt (aprod l) with hsP
      have hsa2 : sa ^ 2 = e.1 := Real.sq_sqrt he0
      have hsP2 : sP ^ 2 = aprod l := Real.sq_sqrt hPi0
      have hsAsa : Real.sqrt A ≤ sa := Real.sqrt_le_sqrt hAe
      have hsAsP : Real.sqrt A ≤ sP := Real.sqrt_le_sqrt hAPi
      have hF : Fprod χ (e :: l) ξ = primePoly χ e.1 e.2 ξ * Fprod χ l ξ := by simp [Fprod]
      have hM : Mprod (e :: l) ξ = mainInt e.1 e.2 ξ * Mprod l ξ := by simp [Mprod]
      have hMe' : ‖mainInt e.1 e.2 ξ‖ ≤ c * e.1 := by
        calc ‖mainInt e.1 e.2 ξ‖ ≤ c * e.1 * r := hMe
          _ ≤ c * e.1 * 1 := mul_le_mul_of_nonneg_left hr1 (by positivity)
          _ = c * e.1 := mul_one _
      constructor
      · have hdec : Fprod χ (e :: l) ξ - Mprod (e :: l) ξ =
            primePoly χ e.1 e.2 ξ * (Fprod χ l ξ - Mprod l ξ) +
              (primePoly χ e.1 e.2 ξ - mainInt e.1 e.2 ξ) * Mprod l ξ := by
          rw [hF, hM]
          ring
        have hFe : ‖primePoly χ e.1 e.2 ξ‖ ≤
            ‖mainInt e.1 e.2 ξ‖ + ‖primePoly χ e.1 e.2 ξ - mainInt e.1 e.2 ξ‖ := by
          have := norm_add_le (mainInt e.1 e.2 ξ) (primePoly χ e.1 e.2 ξ - mainInt e.1 e.2 ξ)
          rwa [add_sub_cancel] at this
        have hstep := mellin_step (c := c) (ε := ε) (r := r) (sa := sa) (sP := sP)
          (sA := Real.sqrt A) (Kn := ((2 * c + 2) * ε) ^ l.length) (Cn := c ^ l.length)
          (me := ‖mainInt e.1 e.2 ξ‖) (ee := ‖primePoly χ e.1 e.2 ξ - mainInt e.1 e.2 ξ‖)
          (dn := ‖Fprod χ l ξ - Mprod l ξ‖) (ml := ‖Mprod l ξ‖) hc hε hr0 hr1 hsA1 hsAsa hsAsP
          (by positivity) (by positivity)
          (pow_le_pow_left₀ hc0 (by nlinarith) _) (norm_nonneg _) (norm_nonneg _)
          (by rw [hsa2]; exact hMe) hEe (by rw [hsP2]; exact ihD) (by rw [hsP2]; exact ihM)
        rw [hdec]
        calc ‖primePoly χ e.1 e.2 ξ * (Fprod χ l ξ - Mprod l ξ) +
              (primePoly χ e.1 e.2 ξ - mainInt e.1 e.2 ξ) * Mprod l ξ‖
            ≤ ‖primePoly χ e.1 e.2 ξ‖ * ‖Fprod χ l ξ - Mprod l ξ‖ +
                ‖primePoly χ e.1 e.2 ξ - mainInt e.1 e.2 ξ‖ * ‖Mprod l ξ‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul]
          _ ≤ (‖mainInt e.1 e.2 ξ‖ + ‖primePoly χ e.1 e.2 ξ - mainInt e.1 e.2 ξ‖) *
                ‖Fprod χ l ξ - Mprod l ξ‖ +
                ‖primePoly χ e.1 e.2 ξ - mainInt e.1 e.2 ξ‖ * ‖Mprod l ξ‖ := by
              have := mul_le_mul_of_nonneg_right hFe (norm_nonneg (Fprod χ l ξ - Mprod l ξ))
              linarith
          _ ≤ (2 * c + 2) * ε * ((2 * c + 2) * ε) ^ l.length *
                (sa * sP + r * (sa ^ 2 * sP ^ 2) / Real.sqrt A) := hstep
          _ = ((2 * c + 2) * ε) ^ (e :: l).length *
                (Real.sqrt (aprod (e :: l)) + r * aprod (e :: l) / Real.sqrt A) := by
              rw [aprod_cons, Real.sqrt_mul he0, hsa2, hsP2, List.length_cons, pow_succ]
              ring
      · rw [hM, norm_mul, aprod_cons, List.length_cons, pow_succ]
        calc ‖mainInt e.1 e.2 ξ‖ * ‖Mprod l ξ‖ ≤ (c * e.1) * (c ^ l.length * aprod l * r) :=
              mul_le_mul hMe' ihM (norm_nonneg _) (by positivity)
          _ = c ^ l.length * c * (e.1 * aprod l) * r := by ring

/-! ### The transform of a box -/

variable [NeZero q]

/-- `∏ F_i - [χ = 1] ∏ M_i`. -/
def Dbox (χ : DirichletCharacter ℂ q) (l : List (ℝ × ℝ)) (ξ : ℝ) : ℂ :=
  Fprod χ l ξ - (if χ = 1 then Mprod l ξ else 0)

/-- The trivial bound. -/
theorem norm_Dbox_le_triv (χ : DirichletCharacter ℂ q) {l : List (ℝ × ℝ)}
    (hl : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1) (hχ : χ = 1 → ∀ e ∈ l, 2 ≤ e.1)
    (ξ : ℝ) : ‖Dbox χ l ξ‖ ≤ 2 * 21 ^ l.length * aprod l := by
  have hPi : 0 ≤ aprod l := aprod_nonneg fun e he => by linarith [(hl e he).1]
  have hF : ‖Fprod χ l ξ‖ ≤ 2 ^ l.length * aprod l := by
    rw [← prod_map_const_mul]
    exact norm_prod_map_le fun e he =>
      norm_primePoly_le χ (hl e he).1 (hl e he).2.1 (hl e he).2.2 ξ
  have h221 : (2 : ℝ) ^ l.length ≤ 21 ^ l.length := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hF' : ‖Fprod χ l ξ‖ ≤ 21 ^ l.length * aprod l :=
    hF.trans (mul_le_mul_of_nonneg_right h221 hPi)
  unfold Dbox
  by_cases h1 : χ = 1
  · rw [if_pos h1]
    have hM : ‖Mprod l ξ‖ ≤ 21 ^ l.length * aprod l := by
      rw [← prod_map_const_mul]
      refine norm_prod_map_le fun e he => ?_
      have h2 := norm_mainInt_le (hχ h1 e he) (hl e he).2.1 (hl e he).2.2 ξ
      refine h2.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ 21 * e.1 * |ξ| := by
        have := (hl e he).1
        positivity
      linarith
    calc ‖Fprod χ l ξ - Mprod l ξ‖ ≤ ‖Fprod χ l ξ‖ + ‖Mprod l ξ‖ := norm_sub_le _ _
      _ ≤ 2 * 21 ^ l.length * aprod l := by linarith
  · rw [if_neg h1, sub_zero]
    have : 0 ≤ 21 ^ l.length * aprod l := by positivity
    linarith

/-- The bound up to height `T₀`. -/
theorem norm_Dbox_le {K : ℝ} (hK : 0 < K) (hT : TwistBound K)
    (χ : DirichletCharacter ℂ q) {l : List (ℝ × ℝ)} (hne : l ≠ []) {A amax T₀ Lg : ℝ}
    (hA : 1 ≤ A) (hl : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1 ∧ A ≤ e.1 ∧ e.1 ≤ amax)
    (hχ : χ = 1 → ∀ e ∈ l, 2 ≤ e.1) (hLg : Real.log (4 * q * amax * (T₀ + 2)) ≤ Lg) {ξ : ℝ}
    (hξ : |ξ| ≤ T₀) :
    ‖Dbox χ l ξ‖ ≤ (44 * ((9 * K + 5) * Lg ^ 2)) ^ l.length *
      (Real.sqrt (aprod l) + (if χ = 1 then (1 + |ξ|)⁻¹ * aprod l / Real.sqrt A else 0)) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hξ0 := abs_nonneg ξ
  -- the logarithm
  have hlog : ∀ e ∈ l, 0 ≤ Real.log (4 * q * e.1 * (|ξ| + 2)) ∧
      Real.log (4 * q * e.1 * (|ξ| + 2)) ≤ Lg := by
    intro e he
    obtain ⟨h1, _, _, _, h5⟩ := hl e he
    have harg : (1 : ℝ) ≤ 4 * q * e.1 * (|ξ| + 2) := by
      have : (1 : ℝ) ≤ q * e.1 := by nlinarith
      nlinarith
    refine ⟨Real.log_nonneg harg, (Real.log_le_log (by linarith) ?_).trans hLg⟩
    have h6 : (4 : ℝ) * q * e.1 ≤ 4 * q * amax := by nlinarith
    have h7 : (0 : ℝ) ≤ 4 * q * e.1 := by positivity
    have h8 : (0 : ℝ) ≤ T₀ + 2 := by linarith
    calc 4 * q * e.1 * (|ξ| + 2) ≤ 4 * q * e.1 * (T₀ + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) h7
      _ ≤ 4 * q * amax * (T₀ + 2) := mul_le_mul_of_nonneg_right h6 h8
  have hLg1 : 1 ≤ Lg := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil l hne
    obtain ⟨h1, _, _, _, h5⟩ := hl e he
    have h16 : (8 : ℝ) ≤ 4 * q * amax * (T₀ + 2) := by
      have h0 : (0 : ℝ) ≤ T₀ := hξ0.trans hξ
      have : (1 : ℝ) ≤ q * amax := by nlinarith
      nlinarith
    have h8 : Real.log 8 ≤ Lg := (Real.log_le_log (by norm_num) h16).trans hLg
    have e8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have := log_two_ge
    linarith
  set ε : ℝ := (9 * K + 5) * Lg ^ 2 with hε
  have hε5 : 5 ≤ ε := by
    have : 1 ≤ Lg ^ 2 := by nlinarith
    nlinarith
  have hε1 : 1 ≤ ε := by linarith
  have hPi0 : 0 ≤ aprod l := aprod_nonneg fun e he => by linarith [(hl e he).1]
  unfold Dbox
  by_cases h1 : χ = 1
  · rw [if_pos h1, if_pos h1]
    have hr0 : 0 ≤ (1 + |ξ|)⁻¹ := by positivity
    have hr1 : (1 + |ξ|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h := (norm_Fprod_sub_Mprod_le χ ξ (c := 21) (ε := ε) (r := (1 + |ξ|)⁻¹) (A := A)
      (by norm_num) hε1 hr0 hr1 hA hne (fun e he => by
        obtain ⟨_, h3, h4, h5, _⟩ := hl e he
        have h2 := hχ h1 e he
        refine ⟨h5, ?_, ?_⟩
        · have hb := primePoly_bound hK hT χ h2 h3 h4 ξ
          rw [if_pos h1, one_mul] at hb
          refine hb.trans ?_
          rw [hε]
          have hsq : Real.log (4 * q * e.1 * (|ξ| + 2)) ^ 2 ≤ Lg ^ 2 :=
            pow_le_pow_left₀ (hlog e he).1 (hlog e he).2 2
          have hs := Real.sqrt_nonneg e.1
          have hK9 : 0 ≤ (9 * K + 5) * Real.sqrt e.1 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hsq hK9]
        · have hm := norm_mainInt_le h2 h3 h4 ξ
          rw [div_eq_mul_inv] at hm
          exact hm)).1
    have e44 : (2 * (21 : ℝ) + 2) * ε = 44 * ε := by ring
    rw [e44] at h
    exact h
  · rw [if_neg h1, if_neg h1, sub_zero, add_zero]
    have hF : ‖Fprod χ l ξ‖ ≤ ε ^ l.length * Real.sqrt (aprod l) := by
      rw [← prod_map_mul_sqrt ε fun e he => by linarith [(hl e he).1]]
      refine norm_prod_map_le fun e he => ?_
      obtain ⟨h2, h3, h4, _, _⟩ := hl e he
      have hs1 : 1 ≤ Real.sqrt e.1 := Real.one_le_sqrt.mpr h2
      by_cases h22 : 2 ≤ e.1
      · have hb := primePoly_bound hK hT χ h22 h3 h4 ξ
        rw [if_neg h1, zero_mul, sub_zero] at hb
        refine hb.trans ?_
        rw [hε]
        have hsq : Real.log (4 * q * e.1 * (|ξ| + 2)) ^ 2 ≤ Lg ^ 2 :=
          pow_le_pow_left₀ (hlog e he).1 (hlog e he).2 2
        have hK9 : 0 ≤ (9 * K + 5) * Real.sqrt e.1 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsq hK9]
      · have hb := norm_primePoly_le χ h2 h3 h4 ξ
        have : e.1 < 2 := not_le.mp h22
        nlinarith
    have h44 : ε ^ l.length ≤ (44 * ε) ^ l.length :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    exact hF.trans (mul_le_mul_of_nonneg_right h44 (Real.sqrt_nonneg _))

/-! ### The energy of the multiplicative windows of a box -/

/-- The centred counting function of a box. -/
def Wbox (χ : DirichletCharacter ℂ q) (l : List (ℝ × ℝ)) (x : ℝ) : ℂ :=
  atom χ l x - (if χ = 1 then ((cont l x : ℝ) : ℂ) else 0)

theorem lo1_sub_lo0_le {l : List (ℝ × ℝ)} (hl : ∀ e ∈ l, 0 < e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1) :
    lo1 l - lo0 l ≤ l.length * Real.log 2 := by
  induction l with
  | nil => simp [lo0, lo1]
  | cons e l ih =>
    obtain ⟨h0, h1, h2⟩ := hl e List.mem_cons_self
    have ih' := ih fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    simp only [lo0, lo1, List.map_cons, List.sum_cons, List.length_cons] at ih' ⊢
    have h3 : Real.log e.2 ≤ Real.log 2 + Real.log e.1 := by
      rw [← Real.log_mul (by norm_num) h0.ne']
      exact Real.log_le_log (by linarith) h2
    push_cast
    linarith

theorem WboxL_eq_of_one {χ : DirichletCharacter ℂ q} (h1 : χ = 1) (l : List (ℝ × ℝ)) :
    (fun y => Wbox χ l (Real.exp y)) = fun y => atomL χ l y - 1 * contL l y := by
  funext y
  simp only [Wbox, atomL, contL, if_pos h1, one_mul]

theorem WboxL_eq_of_ne {χ : DirichletCharacter ℂ q} (h1 : χ ≠ 1) (l : List (ℝ × ℝ)) :
    (fun y => Wbox χ l (Real.exp y)) = atomL χ l := by
  funext y
  simp only [Wbox, atomL, if_neg h1, sub_zero]

theorem tame_WboxL (χ : DirichletCharacter ℂ q) {l : List (ℝ × ℝ)}
    (hl : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2) (hχ : χ = 1 → ∀ e ∈ l, 2 ≤ e.1) :
    ∃ B, Tame (fun y => Wbox χ l (Real.exp y)) (lo0 l) (lo1 l) B := by
  have hpos : ∀ e ∈ l, 0 < e.1 := fun e he => by linarith [(hl e he).1]
  by_cases h1 : χ = 1
  · rw [WboxL_eq_of_one h1]
    exact ⟨_, (tame_atomL χ hpos).sub_const_mul
      (tame_contL fun e he => ⟨by linarith [hχ h1 e he], (hl e he).2⟩) 1⟩
  · rw [WboxL_eq_of_ne h1]
    exact ⟨_, tame_atomL χ hpos⟩

theorem wtr_WboxL (χ : DirichletCharacter ℂ q) {l : List (ℝ × ℝ)}
    (hl : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2) (hχ : χ = 1 → ∀ e ∈ l, 2 ≤ e.1) {θ : ℝ} (hθ : 0 ≤ θ)
    (ξ : ℝ) : wtr (fun y => Wbox χ l (Real.exp y)) θ ξ = Dbox χ l ξ * kap θ ξ := by
  have hpos : ∀ e ∈ l, 0 < e.1 := fun e he => by linarith [(hl e he).1]
  unfold Dbox
  by_cases h1 : χ = 1
  · have hv : ∀ e ∈ l, 1 < e.1 ∧ e.1 ≤ e.2 :=
      fun e he => ⟨by linarith [hχ h1 e he], (hl e he).2⟩
    rw [WboxL_eq_of_one h1, wtr_sub_const_mul (tame_atomL χ hpos) (tame_contL hv) 1 hθ,
      wtr_atomL χ hpos hθ, wtr_contL hv hθ, if_pos h1]
    ring
  · rw [WboxL_eq_of_ne h1, wtr_atomL χ hpos hθ, if_neg h1, sub_zero]

/-- **Steps 2 and 3**: the mean square of the multiplicative windows of a dyadic box. -/
theorem box_energy {K : ℝ} (hK : 0 < K) (hT : TwistBound K) (χ : DirichletCharacter ℂ q)
    {l : List (ℝ × ℝ)} (hne : l ≠ []) (hlen : l.length ≤ 5) {A amax T₀ Lg : ℝ} (hA : 1 ≤ A)
    (hT₀ : 1 ≤ T₀)
    (hl : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1 ∧ A ≤ e.1 ∧ e.1 ≤ amax)
    (hχ : χ = 1 → ∀ e ∈ l, 2 ≤ e.1) (hLg : Real.log (4 * q * amax * (T₀ + 2)) ≤ Lg) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 5) :
    Integrable (fun y => ‖win (fun y => Wbox χ l (Real.exp y)) θ y‖ ^ 2) ∧
    ∫ y, ‖win (fun y => Wbox χ l (Real.exp y)) θ y‖ ^ 2 ≤
      θ * (2 * (44 * ((9 * K + 5) * Lg ^ 2)) ^ (2 * l.length) * aprod l) +
      θ ^ 2 * (2 * (44 * ((9 * K + 5) * Lg ^ 2)) ^ (2 * l.length) *
        (if χ = 1 then aprod l ^ 2 / A else 0)) +
      3 * (2 * 21 ^ l.length * aprod l) ^ 2 / T₀ := by
  have hl2 : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2 := fun e he => ⟨(hl e he).1, (hl e he).2.1⟩
  have hl3 : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1 :=
    fun e he => ⟨(hl e he).1, (hl e he).2.1, (hl e he).2.2.1⟩
  obtain ⟨B, hB⟩ := tame_WboxL χ hl2 hχ
  refine ⟨hB.sq_integrable_win hθ, ?_⟩
  have hpi := Real.pi_gt_three
  have hlog2 : Real.log 2 ≤ 7 / 10 := by
    have := Real.log_two_lt_d9
    linarith
  have hlo := lo1_sub_lo0_le (l := l) fun e he =>
    ⟨by linarith [(hl e he).1], (hl e he).2.1, (hl e he).2.2.1⟩
  have hlen' : (l.length : ℝ) ≤ 5 := by exact_mod_cast hlen
  have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlo' : lo1 l - lo0 l ≤ 7 / 2 := by
    calc lo1 l - lo0 l ≤ l.length * Real.log 2 := hlo
      _ ≤ 5 * (7 / 10) := mul_le_mul hlen' hlog2 hlog20 (by norm_num)
      _ = 7 / 2 := by norm_num
  have hPi0 : 0 ≤ aprod l := aprod_nonneg fun e he => by linarith [(hl e he).1]
  set E : ℝ := 44 * ((9 * K + 5) * Lg ^ 2) with hE
  have hE0 : 0 ≤ E := by positivity
  have hA0 : 0 < A := by linarith
  refine win_sq_integral_le hB hθ (by linarith) (by linarith) (D := Dbox χ l)
    (fun ξ => wtr_WboxL χ hl2 hχ hθ ξ) (by positivity)
    (by split_ifs <;> positivity) (by positivity) hT₀ (fun ξ hξ => ?_) (fun ξ => ?_)
  · have h := norm_Dbox_le hK hT χ hne hA hl hχ hLg hξ
    rw [← hE] at h
    have hr : 0 < 1 + |ξ| := by positivity
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    refine hsq.trans ?_
    rw [mul_pow, ← pow_mul, mul_comm l.length 2]
    have hE2 : 0 ≤ E ^ (2 * l.length) := by positivity
    by_cases h1 : χ = 1
    · rw [if_pos h1, if_pos h1]
      have hs : Real.sqrt (aprod l) ^ 2 = aprod l := Real.sq_sqrt hPi0
      have hsA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA0.le
      have hsA0 : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA0
      have e2 : ((1 + |ξ|)⁻¹ * aprod l / Real.sqrt A) ^ 2 = aprod l ^ 2 / A / (1 + |ξ|) ^ 2 := by
        rw [div_pow, mul_pow, hsA, inv_pow]
        field_simp
      have h2 : (Real.sqrt (aprod l) + (1 + |ξ|)⁻¹ * aprod l / Real.sqrt A) ^ 2 ≤
          2 * aprod l + 2 * (aprod l ^ 2 / A / (1 + |ξ|) ^ 2) := by
        have h3 : (Real.sqrt (aprod l) + (1 + |ξ|)⁻¹ * aprod l / Real.sqrt A) ^ 2 ≤
            2 * Real.sqrt (aprod l) ^ 2 + 2 * ((1 + |ξ|)⁻¹ * aprod l / Real.sqrt A) ^ 2 := by
          nlinarith [sq_nonneg (Real.sqrt (aprod l) - (1 + |ξ|)⁻¹ * aprod l / Real.sqrt A)]
        rw [hs, e2] at h3
        exact h3
      calc E ^ (2 * l.length) * (Real.sqrt (aprod l) + (1 + |ξ|)⁻¹ * aprod l / Real.sqrt A) ^ 2
          ≤ E ^ (2 * l.length) * (2 * aprod l + 2 * (aprod l ^ 2 / A / (1 + |ξ|) ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 hE2
        _ = 2 * E ^ (2 * l.length) * aprod l +
              2 * E ^ (2 * l.length) * (aprod l ^ 2 / A) / (1 + |ξ|) ^ 2 := by ring
    · rw [if_neg h1, if_neg h1, add_zero, mul_zero, zero_div, add_zero, Real.sq_sqrt hPi0]
      nlinarith [mul_nonneg hE2 hPi0]
  · have h := norm_Dbox_le_triv χ hl3 hχ ξ
    exact pow_le_pow_left₀ (norm_nonneg _) h 2

end

end Goldbach.DSBox
