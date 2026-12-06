import Goldbach.DoubleSieve4VarianceClasses

/-! # Double sieve 4 · V2: uniformity in the table and small `X`

As in `DoubleSieveVariance`: the parts
`(ds4R2, ds4Rho2)` and `(ds4R5, ds4Rho5)` depend on the table only through `ds4Num τ`, i.e. through
its values on the finitely many eligible cell lists (`clip`), and the tables with `ds4TableOK` that
vanish off them form a finite set (`effTables_finite`: one to four cells with sum `< 362`, integer
values in `[-5·10^8, 5·10^8]`). Hence the threshold of the frozen regularity statement can be taken
uniform (`uniform_threshold`) and below any bound the left side of `ds4StepWindow` takes finitely many
values (`small_bound`). `stepWindow_of` turns a bound for large `X` under regularity into
`ds4StepWindow`. -/

namespace Goldbach.Ds4V

open Finset Filter
open scoped Classical

noncomputable section

/-- The conclusion of `ds4RhoRegular ρ` at one table and one `X`. -/
def Reg (ρ : DSTable → ℕ → ℕ → ℝ) (Cρ : ℝ) (τ : DSTable) (X : ℕ) : Prop :=
  (∀ n : ℕ, 0 ≤ ρ τ X n ∧ ρ τ X n ≤ Cρ ∧ (ρ τ X n ≠ 0 → X / 8 < n ∧ n ≤ X)) ∧
    (∑ n ∈ Icc 1 (Y X), |ρ τ X (n + 1) - ρ τ X n|) ≤ Cρ

/-! ### Finitely many effective tables -/

/-- The effective part of a table: its values on the eligible cell lists. -/
def clip (τ : DSTable) : DSTable := fun b => if ds4Eligible b then τ b else 0

lemma ds4Num_clip (τ : DSTable) : ds4Num (clip τ) = ds4Num τ := by
  funext cells
  unfold ds4Num clip
  simp only
  split_ifs <;> rfl

lemma ds4MarkValue_clip (τ : DSTable) : ds4MarkValue (clip τ) = ds4MarkValue τ := by
  funext plus v S
  unfold ds4MarkValue
  rw [ds4Num_clip]

lemma ds4Poly_clip (τ : DSTable) : ds4Poly (clip τ) = ds4Poly τ := by
  funext plus v
  unfold ds4Poly
  rw [ds4MarkValue_clip]

lemma ds4RNum_clip (τ : DSTable) : ds4RNum (clip τ) = ds4RNum τ := by
  funext k cells
  unfold ds4RNum
  rw [ds4Poly_clip]

lemma ds4Psi_clip (τ : DSTable) : ds4Psi (clip τ) = ds4Psi τ := by
  funext X k ts
  unfold ds4Psi
  rw [ds4RNum_clip]

lemma ds4R2_clip (τ : DSTable) : ds4R2 (clip τ) = ds4R2 τ := by
  funext X n
  unfold ds4R2 ds4Ord2
  simp only [ds4Psi_clip]

lemma ds4R5_clip (τ : DSTable) : ds4R5 (clip τ) = ds4R5 τ := by
  funext X n
  unfold ds4R5 ds4Ord5
  simp only [ds4Psi_clip]

lemma ds4Rho2_clip (τ : DSTable) : ds4Rho2 (clip τ) = ds4Rho2 τ := by
  funext X n
  unfold ds4Rho2 ds4Cont2
  simp only [ds4Psi_clip]

lemma ds4Rho5_clip (τ : DSTable) : ds4Rho5 (clip τ) = ds4Rho5 τ := by
  funext X n
  unfold ds4Rho5 ds4Cont5
  simp only [ds4Psi_clip]

/-- Tables with `ds4TableOK` that vanish off the eligible cell lists. -/
def effTables : Set DSTable := {τ | ds4TableOK τ ∧ ∀ b, ds4Eligible b = false → τ b = 0}

lemma clip_ok {τ : DSTable} (hτ : ds4TableOK τ) : ds4TableOK (clip τ) := by
  intro b
  unfold clip
  split_ifs
  · exact hτ b
  · simp

lemma clip_mem {τ : DSTable} (hτ : ds4TableOK τ) : clip τ ∈ effTables := by
  refine ⟨clip_ok hτ, fun b hb => ?_⟩
  unfold clip
  rw [if_neg (by simp [hb])]

lemma eligible_finite : {b : List ℕ | ds4Eligible b = true}.Finite := by
  apply Set.Finite.subset (Finset.finite_toSet
    (((Finset.range 362).image (fun a => [a])) ∪
      ((Finset.range 362 ×ˢ Finset.range 362).image (fun p => [p.1, p.2])) ∪
      ((Finset.range 362 ×ˢ Finset.range 362 ×ˢ Finset.range 362).image
        (fun p => [p.1, p.2.1, p.2.2])) ∪
      ((Finset.range 362 ×ˢ Finset.range 362 ×ˢ Finset.range 362 ×ˢ Finset.range 362).image
        (fun p => [p.1, p.2.1, p.2.2.1, p.2.2.2]))))
  intro b hb
  have hb' : ds4Eligible b = true := hb
  have hlen : 1 ≤ b.length ∧ b.length ≤ 4 := by
    simp only [ds4Eligible, Bool.and_eq_true, decide_eq_true_eq] at hb'
    exact hb'.1.1
  have hsum : b.sum < 362 := by
    simp only [ds4Eligible, Bool.and_eq_true, decide_eq_true_eq, ds4U] at hb'
    exact of_decide_eq_true hb'.2
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
    Finset.mem_product, Finset.mem_range, Prod.exists]
  rcases b with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, l⟩⟩⟩⟩⟩
  · simp at hlen
  · simp only [List.sum_cons, List.sum_nil] at hsum
    exact Or.inl (Or.inl (Or.inl ⟨a, by omega, rfl⟩))
  · simp only [List.sum_cons, List.sum_nil] at hsum
    exact Or.inl (Or.inl (Or.inr ⟨a, b, ⟨by omega, by omega⟩, rfl⟩))
  · simp only [List.sum_cons, List.sum_nil] at hsum
    exact Or.inl (Or.inr ⟨a, b, c, ⟨by omega, by omega, by omega⟩, rfl⟩)
  · simp only [List.sum_cons, List.sum_nil] at hsum
    exact Or.inr ⟨a, b, c, e, ⟨by omega, by omega, by omega, by omega⟩, rfl⟩
  · simp only [List.length_cons] at hlen
    omega

/-- There are finitely many effective tables. -/
lemma effTables_finite : effTables.Finite := by
  have : Finite ↥{b : List ℕ | ds4Eligible b = true} := eligible_finite.to_subtype
  have hpi : (Set.pi Set.univ
      (fun _ : ↥{b : List ℕ | ds4Eligible b = true} =>
        Set.Icc (-500000000 : ℤ) 500000000)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  have himg : (fun (τ : DSTable) (b : ↥{b : List ℕ | ds4Eligible b = true}) => τ b.1) ''
      effTables ⊆ Set.pi Set.univ
        (fun _ : ↥{b : List ℕ | ds4Eligible b = true} =>
          Set.Icc (-500000000 : ℤ) 500000000) := by
    rintro _ ⟨τ, hτ, rfl⟩ b _
    have := abs_le.mp (hτ.1 b.1)
    simpa [ds4TabBound] using this
  refine Set.Finite.of_finite_image (hpi.subset himg) ?_
  intro τ₁ h₁ τ₂ h₂ heq
  funext b
  by_cases hb : ds4Eligible b = true
  · exact congrFun heq ⟨b, hb⟩
  · have hb' : ds4Eligible b = false := by simpa using hb
    rw [h₁.2 b hb', h₂.2 b hb']

/-- The left side of `ds4StepWindow R ρ` as a function of the table and of `(X, d, length)`. -/
def lhsV (R ρ : DSTable → ℕ → ℕ → ℝ) (p : DSTable × ℕ × ℕ × ℕ) : ℝ :=
  gridMean (P p.2.1) (grid (P p.2.1))
    (fun α => ds4StepRk R ρ p.1 p.2.1 p.2.2.1 α * negativeBlock p.2.2.2 ((p.2.2.1 : ℝ) * α))

lemma lhsV_clip {R ρ : DSTable → ℕ → ℕ → ℝ} (hRc : ∀ τ, R (clip τ) = R τ)
    (hρc : ∀ τ, ρ (clip τ) = ρ τ) (τ : DSTable) (X d len : ℕ) :
    lhsV R ρ (clip τ, X, d, len) = lhsV R ρ (τ, X, d, len) := by
  unfold lhsV ds4StepRk
  simp only [hRc, hρc]

/-- Below any bound for `X`, the left side is bounded uniformly in the table. -/
lemma small_bound {R ρ : DSTable → ℕ → ℕ → ℝ} (hRc : ∀ τ, R (clip τ) = R τ)
    (hρc : ∀ τ, ρ (clip τ) = ρ τ) (N : ℕ) : ∃ M : ℝ, ∀ τ : DSTable, ds4TableOK τ →
    ∀ X d len : ℕ, X < N → d < N → len < N → lhsV R ρ (τ, X, d, len) ≤ M := by
  have hfin : (lhsV R ρ '' (effTables ×ˢ (Set.Iio N ×ˢ (Set.Iio N ×ˢ Set.Iio N)))).Finite :=
    (effTables_finite.prod ((Set.finite_Iio N).prod
      ((Set.finite_Iio N).prod (Set.finite_Iio N)))).image _
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M, fun τ hτ X d len hX hd hlen => ?_⟩
  rw [← lhsV_clip hRc hρc]
  exact hM ⟨(clip τ, X, d, len), ⟨clip_mem hτ, hX, hd, hlen⟩, rfl⟩

/-- A threshold for the regularity of the profile that does not depend on the table. -/
lemma uniform_threshold {ρ : DSTable → ℕ → ℕ → ℝ} (hρc : ∀ τ, ρ (clip τ) = ρ τ) {Cρ : ℝ}
    (hreg : ∀ τ : DSTable, ds4TableOK τ → sr2Eventually fun X => Reg ρ Cρ τ X) :
    ∃ N : ℕ, ∀ τ : DSTable, ds4TableOK τ → ∀ X : ℕ, N ≤ X → Reg ρ Cρ τ X := by
  have hev : ∀ τ ∈ effTables, ∀ᶠ X in atTop, Reg ρ Cρ τ X := by
    intro τ hτ
    obtain ⟨X₁, -, h⟩ := hreg τ hτ.1
    exact eventually_atTop.mpr ⟨X₁, h⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_all_finite effTables_finite).mpr hev)
  refine ⟨N, fun τ hτ X hX => ?_⟩
  have h := hN X hX (clip τ) (clip_mem hτ)
  unfold Reg at h ⊢
  rw [hρc] at h
  exact h

/-- From a bound for `X ≥ N₀` at which the profile is regular to `ds4StepWindow R ρ`. -/
theorem stepWindow_of (R ρ : DSTable → ℕ → ℕ → ℝ) (hRc : ∀ τ, R (clip τ) = R τ)
    (hρc : ∀ τ, ρ (clip τ) = ρ τ) (hreg : ds4RhoRegular ρ)
    (hlarge : DirichletLZerosOnLine → ∀ Cρ : ℝ, ∃ (C : ℝ) (K N₀ : ℕ), 0 < C ∧
      ∀ τ : DSTable, ds4TableOK τ → ∀ X d H : ℕ, N₀ ≤ X → 1 ≤ d → 1 ≤ H → d * H ≤ X →
        Reg ρ Cρ τ X →
        gridMean (P X) (grid (P X))
            (fun α => ds4StepRk R ρ τ X d α * negativeBlock H ((d : ℝ) * α)) ≤
          C * x X * L X ^ K * (H + (H : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ))) :
    ds4StepWindow R ρ := by
  intro hGRH
  obtain ⟨Cρ, -, hregρ⟩ := hreg
  obtain ⟨C, K, N₀, hC, hbig⟩ := hlarge hGRH Cρ
  obtain ⟨N, hN⟩ := uniform_threshold hρc (Cρ := Cρ) hregρ
  obtain ⟨M, hM⟩ := small_bound hRc hρc (max N N₀)
  refine ⟨C + max M 0, K, by positivity, ?_⟩
  intro τ hτ X d len hX hd hlen hspan
  have hx : (3 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hL : 1 ≤ L X := DsV.one_le_L (by omega)
  have hLK : 1 ≤ L X ^ K := one_le_pow₀ hL
  have hlenr : (1 : ℝ) ≤ len := by exact_mod_cast hlen
  have hZ0 : (0 : ℝ) ≤ (sr2Z X ds4Theta : ℝ) := Nat.cast_nonneg _
  have hfac : (1 : ℝ) ≤ len + (len : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ) := by
    have : 0 ≤ (len : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ) := by positivity
    linarith
  have hfac0 : 0 ≤ x X * L X ^ K * (len + (len : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ)) := by
    positivity
  by_cases hXN : max N N₀ ≤ X
  · have h := hbig τ hτ X d len (le_trans (le_max_right N N₀) hXN) hd hlen hspan
      (hN τ hτ X (le_trans (le_max_left N N₀) hXN))
    refine h.trans ?_
    have hmono : C ≤ C + max M 0 := le_add_of_nonneg_right (le_max_right M 0)
    calc C * x X * L X ^ K * (len + (len : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ))
        = C * (x X * L X ^ K * (len + (len : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ))) := by ring
      _ ≤ (C + max M 0) * (x X * L X ^ K * (len + (len : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ))) :=
          mul_le_mul_of_nonneg_right hmono hfac0
      _ = _ := by ring
  · have hXlt : X < max N N₀ := not_le.mp hXN
    have hdX : d ≤ X := (Nat.le_mul_of_pos_right d hlen).trans hspan
    have hlX : len ≤ X := (Nat.le_mul_of_pos_left len hd).trans hspan
    have h := hM τ hτ X d len hXlt (lt_of_le_of_lt hdX hXlt) (lt_of_le_of_lt hlX hXlt)
    have hone : (1 : ℝ) ≤ x X * L X ^ K * (len + (len : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ)) := by
      have h1 : (1 : ℝ) ≤ x X := by linarith
      calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ x X * L X ^ K * (len + (len : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ)) :=
            mul_le_mul (mul_le_mul h1 hLK zero_le_one (by linarith)) hfac zero_le_one
              (by positivity)
    have hCM : 0 ≤ C + max M 0 := by positivity
    calc gridMean (P X) (grid (P X))
          (fun α => ds4StepRk R ρ τ X d α * negativeBlock len ((d : ℝ) * α)) =
          lhsV R ρ (τ, X, d, len) := rfl
      _ ≤ M := h
      _ ≤ C + max M 0 := by linarith [le_max_left M 0]
      _ = (C + max M 0) * 1 := (mul_one _).symm
      _ ≤ (C + max M 0) *
          (x X * L X ^ K * (len + (len : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ))) :=
          mul_le_mul_of_nonneg_left hone hCM
      _ = _ := by ring

end

end Goldbach.Ds4V
