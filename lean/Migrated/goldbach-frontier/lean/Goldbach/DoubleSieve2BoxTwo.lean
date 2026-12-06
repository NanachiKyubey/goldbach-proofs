import Goldbach.DoubleSieve2BoxRange
import Goldbach.DoubleSieve2BoxInterface

/-!
# Double sieve 2, module B2, part 4: an arbitrary box of two intervals (Step 5, `k = 2`)

The two-fold twin of `box_window_core5`: the box `boxList2 lo hi` is cut at the powers of two
(`cut2`, the `Fin 2` copy of `DSBox.cut`), `K₀ = Nat.log 2 X + 1` pieces per coordinate
(`Var_split_le`, twice, cost `K₀ ^ 4 ≤ (2 L) ^ 4`), and every sub-box with two nonempty pieces is
bounded by `dyadic_box_bound_le` (factor `7`). Constant: `112 · CK K`, exponent of `L`: `24`.
-/

open Finset

namespace Goldbach.DS2Box

open Goldbach.DSBox

noncomputable section

/-! ### Cut points (copies of the `DSBox.cut` lemmas for `Fin 2`) -/

/-- The cut points of the interval `(lo i, hi i]` at the powers of two. -/
def cut2 (lo hi : Fin 2 → ℝ) (i : Fin 2) (k : ℕ) : ℝ := min (max (lo i) (2 ^ k)) (hi i)

theorem cut2_mono (lo hi : Fin 2 → ℝ) (i : Fin 2) : Monotone (cut2 lo hi i) := by
  intro k k' hkk'
  unfold cut2
  exact min_le_min (max_le_max le_rfl (pow_le_pow_right₀ one_le_two hkk')) le_rfl

theorem cut2_zero {lo hi : Fin 2 → ℝ} {i : Fin 2} (h1 : 1 ≤ lo i) (h2 : lo i ≤ hi i) :
    cut2 lo hi i 0 = lo i := by
  unfold cut2
  rw [pow_zero, max_eq_left h1, min_eq_left h2]

theorem cut2_top {lo hi : Fin 2 → ℝ} {i : Fin 2} {K₀ : ℕ} (h : hi i ≤ 2 ^ K₀) :
    cut2 lo hi i K₀ = hi i := by
  unfold cut2
  exact min_eq_right (h.trans (le_max_right _ _))

theorem lo_le_cut2 {lo hi : Fin 2 → ℝ} {i : Fin 2} (h2 : lo i ≤ hi i) (k : ℕ) :
    lo i ≤ cut2 lo hi i k := le_min (le_max_left _ _) h2

theorem cut2_le_hi (lo hi : Fin 2 → ℝ) (i : Fin 2) (k : ℕ) : cut2 lo hi i k ≤ hi i :=
  min_le_right _ _

/-- A nonempty piece lies in a dyadic interval. -/
theorem cut2_dyadic {lo hi : Fin 2 → ℝ} {i : Fin 2} {k : ℕ}
    (hlt : cut2 lo hi i k < cut2 lo hi i (k + 1)) :
    (2 : ℝ) ^ k ≤ cut2 lo hi i k ∧ cut2 lo hi i (k + 1) ≤ 2 * cut2 lo hi i k := by
  unfold cut2 at hlt ⊢
  have h2k : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have hA : max (lo i) ((2 : ℝ) ^ k) ≤ hi i := by
    by_contra hcon
    rw [not_le] at hcon
    rw [min_eq_right hcon.le] at hlt
    exact absurd (min_le_right _ _) (not_le.mpr hlt)
  rw [min_eq_left hA] at hlt ⊢
  have h1 : (2 : ℝ) ^ k ≤ max (lo i) ((2 : ℝ) ^ k) := le_max_right _ _
  refine ⟨h1, ?_⟩
  have hB : lo i ≤ (2 : ℝ) ^ (k + 1) := by
    by_contra hcon
    rw [not_le] at hcon
    have e1 : max (lo i) ((2 : ℝ) ^ (k + 1)) = lo i := max_eq_left hcon.le
    have e2 : max (lo i) ((2 : ℝ) ^ k) = lo i := max_eq_left (by linarith)
    rw [e1, e2] at hlt
    exact absurd (min_le_left _ _) (not_le.mpr hlt)
  calc min (max (lo i) ((2 : ℝ) ^ (k + 1))) (hi i) ≤ max (lo i) ((2 : ℝ) ^ (k + 1)) :=
        min_le_left _ _
    _ = (2 : ℝ) ^ (k + 1) := max_eq_right hB
    _ = 2 * 2 ^ k := h2k
    _ ≤ 2 * max (lo i) ((2 : ℝ) ^ k) := by linarith

variable {d : ℕ} [NeZero d]

/-! ### An arbitrary box of two intervals -/

/-- **Step 5** for two intervals, general roughness `Z ≥ 2`. -/
theorem box_window_core2 {K : ℝ} (hK : 0 < K) (hT : TwistBound K) {X h : ℕ} {Z : ℝ}
    (hZ2 : 2 ≤ Z) (χ : DirichletCharacter ℂ d) (lo hi : Fin 2 → ℝ) (hX : 3 ≤ X) (hd : d ≤ X)
    (hh1 : 1 ≤ h) (hhX : h ≤ X)
    (hbox : ∀ i, Z ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X)
    (hχ : χ = 1 → ∀ i, 2 ≤ lo i) :
    Var χ (boxList2 lo hi) (Finset.Icc (X / 8) (3 * X)) h ≤ 112 * CK K * L X ^ 24 *
      (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0)) := by
  have hlo1 : ∀ i, 1 ≤ lo i := fun i => by linarith [(hbox i).1]
  set K₀ : ℕ := Nat.log 2 X + 1 with hK₀
  have hK₀hi : ∀ i, hi i ≤ (2 : ℝ) ^ K₀ := by
    intro i
    refine (hbox i).2.2.trans ?_
    unfold x
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X).le
  have hc0 : ∀ i, cut2 lo hi i 0 = lo i := fun i => cut2_zero (hlo1 i) (hbox i).2.1
  have hcK : ∀ i, cut2 lo hi i K₀ = hi i := fun i => cut2_top (hK₀hi i)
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
  have hpiece : ∀ i k, cut2 lo hi i k ≤ cut2 lo hi i (k + 1) :=
    fun i k => cut2_mono lo hi i (Nat.le_succ k)
  have hloc : ∀ i k, lo i ≤ cut2 lo hi i k := fun i k => lo_le_cut2 (hbox i).2.1 k
  have hD : χ = 1 → ∀ i k, 1 < (cut2 lo hi i k, cut2 lo hi i (k + 1)).1 ∧
      (cut2 lo hi i k, cut2 lo hi i (k + 1)).1 ≤ (cut2 lo hi i k, cut2 lo hi i (k + 1)).2 :=
    fun h1 i k => ⟨by linarith [hχ h1 i, hloc i k], hpiece i k⟩
  have hG : χ = 1 → ∀ i, 1 < (cut2 lo hi i 0, cut2 lo hi i K₀).1 ∧
      (cut2 lo hi i 0, cut2 lo hi i K₀).1 ≤ (cut2 lo hi i 0, cut2 lo hi i K₀).2 :=
    fun h1 i => ⟨by linarith [hχ h1 i, hloc i 0], cut2_mono lo hi i (Nat.zero_le _)⟩
  have hG1 : χ = 1 → ∀ i, 1 < cut2 lo hi i 0 := fun h1 i => (hG h1 i).1
  -- the dyadic sub-boxes
  have key : ∀ i k, cut2 lo hi i k < cut2 lo hi i (k + 1) →
      1 ≤ (cut2 lo hi i k, cut2 lo hi i (k + 1)).1 ∧
      (cut2 lo hi i k, cut2 lo hi i (k + 1)).1 ≤ (cut2 lo hi i k, cut2 lo hi i (k + 1)).2 ∧
      (cut2 lo hi i k, cut2 lo hi i (k + 1)).2 ≤ 2 * (cut2 lo hi i k, cut2 lo hi i (k + 1)).1 ∧
      Z / 2 ≤ (cut2 lo hi i k, cut2 lo hi i (k + 1)).1 ∧
      (cut2 lo hi i k, cut2 lo hi i (k + 1)).1 ≤ x X := by
    intro i k hlt
    obtain ⟨h1, h2⟩ := cut2_dyadic hlt
    have h3 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    refine ⟨h3.trans h1, hlt.le, h2, ?_, (cut2_le_hi lo hi i k).trans (hbox i).2.2⟩
    have := hloc i k
    have := (hbox i).1
    show Z / 2 ≤ cut2 lo hi i k
    linarith
  have step2 : ∀ k₀ k₁ : ℕ,
      Var χ [(cut2 lo hi 0 k₀, cut2 lo hi 0 (k₀ + 1)),
        (cut2 lo hi 1 k₁, cut2 lo hi 1 (k₁ + 1))] S h ≤ Bd := by
    intro k₀ k₁
    by_cases hdeg : cut2 lo hi 0 k₀ < cut2 lo hi 0 (k₀ + 1) ∧
        cut2 lo hi 1 k₁ < cut2 lo hi 1 (k₁ + 1)
    · obtain ⟨d0, d1⟩ := hdeg
      exact dyadic_box_bound_le hK hT hZ2 χ hX hd hh1 hhX (by simp) (by simp)
        (mem2 (key 0 k₀ d0) (key 1 k₁ d1))
        (fun h1 => mem2
          (show (2 : ℝ) ≤ cut2 lo hi 0 k₀ from (hχ h1 0).trans (hloc 0 k₀))
          (show (2 : ℝ) ≤ cut2 lo hi 1 k₁ from (hχ h1 1).trans (hloc 1 k₁)))
    · have hempty : ∃ e ∈ [(cut2 lo hi 0 k₀, cut2 lo hi 0 (k₀ + 1)),
          (cut2 lo hi 1 k₁, cut2 lo hi 1 (k₁ + 1))], e.2 ≤ e.1 := by
        by_contra hcon
        apply hdeg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_exists, not_and, not_le] at hcon
        exact ⟨hcon _ (Or.inl rfl), hcon _ (Or.inr rfl)⟩
      have hle : ∀ e ∈ [(cut2 lo hi 0 k₀, cut2 lo hi 0 (k₀ + 1)),
          (cut2 lo hi 1 k₁, cut2 lo hi 1 (k₁ + 1))], e.1 ≤ e.2 :=
        mem2 (hpiece 0 k₀) (hpiece 1 k₁)
      have hzero : Var χ [(cut2 lo hi 0 k₀, cut2 lo hi 0 (k₀ + 1)),
          (cut2 lo hi 1 k₁, cut2 lo hi 1 (k₁ + 1))] S h = 0 := by
        unfold Var
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [Wbox_eq_zero_of_empty χ hle hempty, Wbox_eq_zero_of_empty χ hle hempty]
        simp
      rw [hzero]
      exact hBd0
  -- undo the two cuts
  have step1 : ∀ k₀ : ℕ,
      Var χ [(cut2 lo hi 0 k₀, cut2 lo hi 0 (k₀ + 1)), (cut2 lo hi 1 0, cut2 lo hi 1 K₀)] S h ≤
        (K₀ : ℝ) ^ 2 * Bd :=
    fun k₀ => Var_split_le χ [(cut2 lo hi 0 k₀, cut2 lo hi 0 (k₀ + 1))]
      (cut2_mono lo hi 1) K₀ []
      (fun h1 => ⟨mem1 (hD h1 0 k₀), hG1 h1 1, mem0⟩)
      S h (fun k _ => step2 k₀ k)
  have step0 : Var χ [(cut2 lo hi 0 0, cut2 lo hi 0 K₀), (cut2 lo hi 1 0, cut2 lo hi 1 K₀)] S h ≤
      (K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * Bd) :=
    Var_split_le χ [] (cut2_mono lo hi 0) K₀ [(cut2 lo hi 1 0, cut2 lo hi 1 K₀)]
      (fun h1 => ⟨mem0, hG1 h1 0, mem1 (hG h1 1)⟩)
      S h (fun k _ => step1 k)
  have hlist : boxList2 lo hi =
      [(cut2 lo hi 0 0, cut2 lo hi 0 K₀), (cut2 lo hi 1 0, cut2 lo hi 1 K₀)] := by
    simp only [boxList2, hc0, hcK]
  rw [hlist]
  refine step0.trans ?_
  have hKL : (K₀ : ℝ) ≤ 2 * L X := natLog_le_L hX
  have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have hpow : (K₀ : ℝ) ^ 4 ≤ (2 * L X) ^ 4 := pow_le_pow_left₀ hK0 hKL 4
  calc (K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * Bd)
      = (K₀ : ℝ) ^ 4 * Bd := by ring
    _ ≤ (2 * L X) ^ 4 * Bd := mul_le_mul_of_nonneg_right hpow hBd0
    _ = 112 * CK K * L X ^ 24 *
          (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0)) := by
        rw [hBd]
        ring

end

end Goldbach.DS2Box
