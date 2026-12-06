import Goldbach.DoubleSieve3BoxRange

/-!
# Double sieve 3, module B2, part 2: an arbitrary box of five intervals (Step 5)

`DSBox.box_window_core` (`Goldbach/DoubleSieveBox.lean`) with a general roughness `Z ≥ 2` in place
of `sr2Z X dsTheta`: the box is cut at the powers of two (`DSBox.cut`), `K₀ = Nat.log 2 X + 1`
pieces per coordinate (`Var_split_le`, five times, cost `K₀ ^ 10 ≤ (2 L) ^ 10`), and every
sub-box with five nonempty pieces is bounded by `dyadic_box_bound_le` (factor `7`).
Constant: `7168 · CK K`, exponent of `L`: `30`.
-/

open Finset

namespace Goldbach.DS3Box

open Goldbach.DSBox

noncomputable section

variable {d : ℕ} [NeZero d]

/-- **Step 5** for five intervals, general roughness `Z ≥ 2`. -/
theorem box_window_core5 {K : ℝ} (hK : 0 < K) (hT : TwistBound K) {X h : ℕ} {Z : ℝ}
    (hZ2 : 2 ≤ Z) (χ : DirichletCharacter ℂ d) (lo hi : Fin 5 → ℝ) (hX : 3 ≤ X) (hd : d ≤ X)
    (hh1 : 1 ≤ h) (hhX : h ≤ X)
    (hbox : ∀ i, Z ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X)
    (hχ : χ = 1 → ∀ i, 2 ≤ lo i) :
    Var χ (boxList lo hi) (Finset.Icc (X / 8) (3 * X)) h ≤ 7168 * CK K * L X ^ 30 *
      (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0)) := by
  have hlo1 : ∀ i, 1 ≤ lo i := fun i => by linarith [(hbox i).1]
  set K₀ : ℕ := Nat.log 2 X + 1 with hK₀
  have hK₀hi : ∀ i, hi i ≤ (2 : ℝ) ^ K₀ := by
    intro i
    refine (hbox i).2.2.trans ?_
    unfold x
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X).le
  have hc0 : ∀ i, cut lo hi i 0 = lo i := fun i => cut_zero (hlo1 i) (hbox i).2.1
  have hcK : ∀ i, cut lo hi i K₀ = hi i := fun i => cut_top (hK₀hi i)
  set S : Finset ℕ := Finset.Icc (X / 8) (3 * X) with hS
  set Bd : ℝ := 7 * (CK K * L X ^ 20 *
    (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0))) with hBd
  have hCK := CK_pos K
  have hL1 := one_le_L X (by omega)
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hx0 : (0 : ℝ) ≤ x X := by
    unfold x
    positivity
  have hrhs0 : (0 : ℝ) ≤ x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0) := by
    have : (0 : ℝ) ≤ (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0) := by
      split_ifs <;> positivity
    positivity
  have hBd0 : 0 ≤ Bd := by
    rw [hBd]
    positivity
  have hpiece : ∀ i k, cut lo hi i k ≤ cut lo hi i (k + 1) :=
    fun i k => cut_mono lo hi i (Nat.le_succ k)
  have hloc : ∀ i k, lo i ≤ cut lo hi i k := fun i k => lo_le_cut (hbox i).2.1 k
  have hD : χ = 1 → ∀ i k, 1 < (cut lo hi i k, cut lo hi i (k + 1)).1 ∧
      (cut lo hi i k, cut lo hi i (k + 1)).1 ≤ (cut lo hi i k, cut lo hi i (k + 1)).2 :=
    fun h1 i k => ⟨by linarith [hχ h1 i, hloc i k], hpiece i k⟩
  have hG : χ = 1 → ∀ i, 1 < (cut lo hi i 0, cut lo hi i K₀).1 ∧
      (cut lo hi i 0, cut lo hi i K₀).1 ≤ (cut lo hi i 0, cut lo hi i K₀).2 :=
    fun h1 i => ⟨by linarith [hχ h1 i, hloc i 0], cut_mono lo hi i (Nat.zero_le _)⟩
  have hG1 : χ = 1 → ∀ i, 1 < cut lo hi i 0 := fun h1 i => (hG h1 i).1
  -- the dyadic sub-boxes
  have key : ∀ i k, cut lo hi i k < cut lo hi i (k + 1) →
      1 ≤ (cut lo hi i k, cut lo hi i (k + 1)).1 ∧
      (cut lo hi i k, cut lo hi i (k + 1)).1 ≤ (cut lo hi i k, cut lo hi i (k + 1)).2 ∧
      (cut lo hi i k, cut lo hi i (k + 1)).2 ≤ 2 * (cut lo hi i k, cut lo hi i (k + 1)).1 ∧
      Z / 2 ≤ (cut lo hi i k, cut lo hi i (k + 1)).1 ∧
      (cut lo hi i k, cut lo hi i (k + 1)).1 ≤ x X := by
    intro i k hlt
    obtain ⟨h1, h2⟩ := cut_dyadic hlt
    have h3 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    refine ⟨h3.trans h1, hlt.le, h2, ?_, (cut_le_hi lo hi i k).trans (hbox i).2.2⟩
    have := hloc i k
    have := (hbox i).1
    show Z / 2 ≤ cut lo hi i k
    linarith
  have step5 : ∀ k₀ k₁ k₂ k₃ k₄ : ℕ,
      Var χ [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)), (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1)),
        (cut lo hi 2 k₂, cut lo hi 2 (k₂ + 1)), (cut lo hi 3 k₃, cut lo hi 3 (k₃ + 1)),
        (cut lo hi 4 k₄, cut lo hi 4 (k₄ + 1))] S h ≤ Bd := by
    intro k₀ k₁ k₂ k₃ k₄
    by_cases hdeg : cut lo hi 0 k₀ < cut lo hi 0 (k₀ + 1) ∧
        cut lo hi 1 k₁ < cut lo hi 1 (k₁ + 1) ∧ cut lo hi 2 k₂ < cut lo hi 2 (k₂ + 1) ∧
        cut lo hi 3 k₃ < cut lo hi 3 (k₃ + 1) ∧ cut lo hi 4 k₄ < cut lo hi 4 (k₄ + 1)
    · obtain ⟨d0, d1, d2, d3, d4⟩ := hdeg
      exact dyadic_box_bound_le hK hT hZ2 χ hX hd hh1 hhX (by simp) (by simp)
        (mem5 (key 0 k₀ d0) (key 1 k₁ d1) (key 2 k₂ d2) (key 3 k₃ d3) (key 4 k₄ d4))
        (fun h1 => mem5
          (show (2 : ℝ) ≤ cut lo hi 0 k₀ from (hχ h1 0).trans (hloc 0 k₀))
          (show (2 : ℝ) ≤ cut lo hi 1 k₁ from (hχ h1 1).trans (hloc 1 k₁))
          (show (2 : ℝ) ≤ cut lo hi 2 k₂ from (hχ h1 2).trans (hloc 2 k₂))
          (show (2 : ℝ) ≤ cut lo hi 3 k₃ from (hχ h1 3).trans (hloc 3 k₃))
          (show (2 : ℝ) ≤ cut lo hi 4 k₄ from (hχ h1 4).trans (hloc 4 k₄)))
    · have hempty : ∃ e ∈ [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)),
          (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1)), (cut lo hi 2 k₂, cut lo hi 2 (k₂ + 1)),
          (cut lo hi 3 k₃, cut lo hi 3 (k₃ + 1)), (cut lo hi 4 k₄, cut lo hi 4 (k₄ + 1))],
          e.2 ≤ e.1 := by
        by_contra hcon
        apply hdeg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_exists, not_and, not_le] at hcon
        exact ⟨hcon _ (Or.inl rfl), hcon _ (Or.inr (Or.inl rfl)),
          hcon _ (Or.inr (Or.inr (Or.inl rfl))), hcon _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
          hcon _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
      have hle : ∀ e ∈ [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)),
          (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1)), (cut lo hi 2 k₂, cut lo hi 2 (k₂ + 1)),
          (cut lo hi 3 k₃, cut lo hi 3 (k₃ + 1)), (cut lo hi 4 k₄, cut lo hi 4 (k₄ + 1))],
          e.1 ≤ e.2 :=
        mem5 (hpiece 0 k₀) (hpiece 1 k₁) (hpiece 2 k₂) (hpiece 3 k₃) (hpiece 4 k₄)
      have hzero : Var χ [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)),
          (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1)), (cut lo hi 2 k₂, cut lo hi 2 (k₂ + 1)),
          (cut lo hi 3 k₃, cut lo hi 3 (k₃ + 1)), (cut lo hi 4 k₄, cut lo hi 4 (k₄ + 1))] S h
          = 0 := by
        unfold Var
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [Wbox_eq_zero_of_empty χ hle hempty, Wbox_eq_zero_of_empty χ hle hempty]
        simp
      rw [hzero]
      exact hBd0
  -- undo the five cuts
  have step4 : ∀ k₀ k₁ k₂ k₃ : ℕ,
      Var χ [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)), (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1)),
        (cut lo hi 2 k₂, cut lo hi 2 (k₂ + 1)), (cut lo hi 3 k₃, cut lo hi 3 (k₃ + 1)),
        (cut lo hi 4 0, cut lo hi 4 K₀)] S h ≤ (K₀ : ℝ) ^ 2 * Bd :=
    fun k₀ k₁ k₂ k₃ => Var_split_le χ
      [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)), (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1)),
        (cut lo hi 2 k₂, cut lo hi 2 (k₂ + 1)), (cut lo hi 3 k₃, cut lo hi 3 (k₃ + 1))]
      (cut_mono lo hi 4) K₀ []
      (fun h1 => ⟨mem4 (hD h1 0 k₀) (hD h1 1 k₁) (hD h1 2 k₂) (hD h1 3 k₃), hG1 h1 4, mem0⟩)
      S h (fun k _ => step5 k₀ k₁ k₂ k₃ k)
  have step3 : ∀ k₀ k₁ k₂ : ℕ,
      Var χ [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)), (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1)),
        (cut lo hi 2 k₂, cut lo hi 2 (k₂ + 1)), (cut lo hi 3 0, cut lo hi 3 K₀),
        (cut lo hi 4 0, cut lo hi 4 K₀)] S h ≤ (K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * Bd) :=
    fun k₀ k₁ k₂ => Var_split_le χ
      [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)), (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1)),
        (cut lo hi 2 k₂, cut lo hi 2 (k₂ + 1))]
      (cut_mono lo hi 3) K₀ [(cut lo hi 4 0, cut lo hi 4 K₀)]
      (fun h1 => ⟨mem3 (hD h1 0 k₀) (hD h1 1 k₁) (hD h1 2 k₂), hG1 h1 3, mem1 (hG h1 4)⟩)
      S h (fun k _ => step4 k₀ k₁ k₂ k)
  have step2 : ∀ k₀ k₁ : ℕ,
      Var χ [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)), (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1)),
        (cut lo hi 2 0, cut lo hi 2 K₀), (cut lo hi 3 0, cut lo hi 3 K₀),
        (cut lo hi 4 0, cut lo hi 4 K₀)] S h ≤
        (K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * Bd)) :=
    fun k₀ k₁ => Var_split_le χ
      [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)), (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1))]
      (cut_mono lo hi 2) K₀ [(cut lo hi 3 0, cut lo hi 3 K₀), (cut lo hi 4 0, cut lo hi 4 K₀)]
      (fun h1 => ⟨mem2 (hD h1 0 k₀) (hD h1 1 k₁), hG1 h1 2, mem2 (hG h1 3) (hG h1 4)⟩)
      S h (fun k _ => step3 k₀ k₁ k)
  have step1 : ∀ k₀ : ℕ,
      Var χ [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)), (cut lo hi 1 0, cut lo hi 1 K₀),
        (cut lo hi 2 0, cut lo hi 2 K₀), (cut lo hi 3 0, cut lo hi 3 K₀),
        (cut lo hi 4 0, cut lo hi 4 K₀)] S h ≤
        (K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * Bd))) :=
    fun k₀ => Var_split_le χ [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1))]
      (cut_mono lo hi 1) K₀ [(cut lo hi 2 0, cut lo hi 2 K₀), (cut lo hi 3 0, cut lo hi 3 K₀),
        (cut lo hi 4 0, cut lo hi 4 K₀)]
      (fun h1 => ⟨mem1 (hD h1 0 k₀), hG1 h1 1, mem3 (hG h1 2) (hG h1 3) (hG h1 4)⟩)
      S h (fun k _ => step2 k₀ k)
  have step0 : Var χ [(cut lo hi 0 0, cut lo hi 0 K₀), (cut lo hi 1 0, cut lo hi 1 K₀),
        (cut lo hi 2 0, cut lo hi 2 K₀), (cut lo hi 3 0, cut lo hi 3 K₀),
        (cut lo hi 4 0, cut lo hi 4 K₀)] S h ≤
        (K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * Bd)))) :=
    Var_split_le χ [] (cut_mono lo hi 0) K₀
      [(cut lo hi 1 0, cut lo hi 1 K₀), (cut lo hi 2 0, cut lo hi 2 K₀),
        (cut lo hi 3 0, cut lo hi 3 K₀), (cut lo hi 4 0, cut lo hi 4 K₀)]
      (fun h1 => ⟨mem0, hG1 h1 0, mem4 (hG h1 1) (hG h1 2) (hG h1 3) (hG h1 4)⟩)
      S h (fun k _ => step1 k)
  have hlist : boxList lo hi = [(cut lo hi 0 0, cut lo hi 0 K₀), (cut lo hi 1 0, cut lo hi 1 K₀),
      (cut lo hi 2 0, cut lo hi 2 K₀), (cut lo hi 3 0, cut lo hi 3 K₀),
      (cut lo hi 4 0, cut lo hi 4 K₀)] := by
    simp only [boxList, hc0, hcK]
  rw [hlist]
  refine step0.trans ?_
  have hKL : (K₀ : ℝ) ≤ 2 * L X := natLog_le_L hX
  have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have hpow : (K₀ : ℝ) ^ 10 ≤ (2 * L X) ^ 10 := pow_le_pow_left₀ hK0 hKL 10
  calc (K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * Bd))))
      = (K₀ : ℝ) ^ 10 * Bd := by ring
    _ ≤ (2 * L X) ^ 10 * Bd := mul_le_mul_of_nonneg_right hpow hBd0
    _ = 7168 * CK K * L X ^ 30 *
          (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0)) := by
        rw [hBd]
        ring

end

end Goldbach.DS3Box
