import Goldbach.DoubleSieve5TypeI2ShellCharts
import Goldbach.DoubleSieve5TypeI2ShellDual
import Goldbach.DoubleSieve5TypeI2ShellFourth
import Goldbach.DoubleSieve5TypeI2ShellRefinement
import Goldbach.DoubleSieve5TypeI2ShellSpectrum
import Goldbach.DoubleSieve5Defs
import Goldbach.PowerSavingElementary

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset DS5Plan MeasureTheory
open scoped Classical

noncomputable section

/-- The restrictions on the smooth scales needed in the retained Poisson shell. -/
def RetainedSides (X : ℕ) (b : TwoSmoothBox) (r : ℝ) : Prop :=
  b.left ≤ x X ^ (1 / 2 - 5 * r) ∧ b.right ≤ x X ^ (1 / 2 - 5 * r) ∧
    x X ^ (20 * r) ≤ min b.left b.right

/-- The first two costs in the large-side argument, with the mass left explicit. -/
def largeSideBudget (X : ℕ) (A : Finset ℕ) (a ρ r : ℝ) : ℝ :=
  x X ^ (1 + a - 2 * r) / m A + x X * (1 / x X ^ ρ + 1 / m A)

/-- X1B (3.1). The smoothing, principal, discarded and retained costs are additive. -/
def retainedBudget (X : ℕ) (A : Finset ℕ) (b : TwoSmoothBox) (ρ r : ℝ) : ℝ :=
  x X ^ (1 - 10 * r) + x X * (1 / x X ^ ρ + 1 / m A) +
    Real.sqrt (x X) * b.short + x X ^ (1 - r) +
    x X ^ (1 + 90 * r) / Real.sqrt (m A) * (1 + b.short ^ 2 / x X ^ (1 / 4 : ℝ))

def LargeSideEstimate : Prop :=
  ∀ (a ρ level r K ε : ℝ) (family : ℕ → Set TwoSmoothBox),
    0 < a → 0 < ρ → 0 < level → 0 < r → r < 1 / 400 → 1 ≤ K → 0 < ε →
    HasMaskedTwists family → ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (A : Finset ℕ) (b : TwoSmoothBox) (arc : ℝ → ArcData),
        A ⊆ Icc X (Y X) → x X ^ a ≤ m A →
        b ∈ family X → FixedBox X b K → x X ^ ((1 - a) / 2 + r) < max b.left b.right →
        (∀ α ∈ Set.Ico (0 : ℝ) 1, ArcWide X α (arc α)) →
        MeasurableSet (DS5Plan.spectrum X A level (x X ^ ρ) arc) →
        (∫ α in DS5Plan.spectrum X A level (x X ^ ρ) arc, ‖boxSum X b α‖ ^ 2) ≤
          C * x X ^ ε * largeSideBudget X A a ρ r

def RetainedShellEstimate : Prop :=
  DirichletLZerosOnLine →
    ∀ (ρ level r K ε : ℝ) (family : ℕ → Set TwoSmoothBox),
    0 < ρ → 0 < level → 0 < r → r < 1 / 400 → 1 ≤ K → 0 < ε →
    HasMaskedTwists family → ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (A : Finset ℕ) (b : TwoSmoothBox) (arc : ℝ → ArcData),
        A ⊆ Icc X (Y X) → 0 < m A →
        b ∈ family X → FixedBox X b K → RetainedSides X b r →
        (∀ α ∈ Set.Ico (0 : ℝ) 1, ArcWide X α (arc α)) →
        MeasurableSet (DS5Plan.spectrum X A level (x X ^ ρ) arc) →
        (∫ α in DS5Plan.spectrum X A level (x X ^ ρ) arc, ‖boxSum X b α‖ ^ 2) ≤
          C * x X ^ ε * retainedBudget X A b ρ r

private theorem x_div_rpow {X : ℕ} (hp : 0 < x X) (t : ℝ) : x X / x X ^ t = x X ^ (1 - t) := by
  calc
    _ = x X ^ (1 : ℝ) / x X ^ t := by rw [Real.rpow_one]
    _ = _ := (Real.rpow_sub hp 1 t).symm

private theorem height_cost_le {X : ℕ} {A : Finset ℕ} {a ρ r : ℝ}
    (hx : 1 ≤ x X) (hm : x X ^ a ≤ m A) (har : r ≤ a) (hρr : r ≤ ρ) :
    x X * (1 / x X ^ ρ + 1 / m A) ≤ 2 * x X ^ (1 - r) := by
  have hp := zero_lt_one.trans_le hx
  have hRa := Real.rpow_pos_of_pos hp a
  have hRρ := Real.rpow_pos_of_pos hp ρ
  calc
    _ ≤ x X * (1 / x X ^ ρ + 1 / x X ^ a) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (le_refl _) (one_div_le_one_div_of_le hRa hm)) hp.le
    _ = x X ^ (1 - ρ) + x X ^ (1 - a) := by
      rw [mul_add, mul_one_div, mul_one_div, x_div_rpow hp, x_div_rpow hp]
    _ ≤ x X ^ (1 - r) + x X ^ (1 - r) := by
      exact add_le_add (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
    _ = _ := by ring

theorem largeSideBudget_le {X : ℕ} {A : Finset ℕ} {a ρ r : ℝ}
    (hx : 1 ≤ x X) (hm : x X ^ a ≤ m A) (hr : 0 ≤ r) (har : r ≤ a) (hρr : r ≤ ρ) :
    largeSideBudget X A a ρ r ≤ 3 * x X ^ (1 - r) := by
  have hx₀ := zero_lt_one.trans_le hx
  have ht : x X ^ (1 + a - 2 * r) / m A ≤ x X ^ (1 - r) := calc
    _ ≤ x X ^ (1 + a - 2 * r) / x X ^ a :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx₀ _) hm
    _ = x X ^ (1 - 2 * r) := by rw [← Real.rpow_sub hx₀]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  unfold largeSideBudget
  linarith only [ht, height_cost_le hx hm har hρr]

theorem retainedBudget_le {X : ℕ} {A : Finset ℕ} {b : TwoSmoothBox} {a σ ρ r : ℝ}
    (hx : 1 ≤ x X) (hm : x X ^ a ≤ m A) (hb : 0 ≤ b.short)
    (hshort : b.short ≤ x X ^ (1 / 8 + a / 4 - σ))
    (ha : a < 1 / 6) (hσ : 0 < σ) (hr : 0 ≤ r) (hrs : r < 1 / 400)
    (har : 2000 * r ≤ a) (hσr : 2000 * r ≤ σ) (hρr : r ≤ ρ) :
    retainedBudget X A b ρ r ≤ 7 * x X ^ (1 - r) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hpow {j : ℝ} (hj : j ≤ 1 - r) : x X ^ j ≤ x X ^ (1 - r) :=
    Real.rpow_le_rpow_of_exponent_le hx hj
  have hcenter : Real.sqrt (x X) * b.short ≤ x X ^ (1 - r) := calc
    _ ≤ Real.sqrt (x X) * x X ^ (1 / 8 + a / 4 - σ) :=
      mul_le_mul_of_nonneg_left hshort (Real.sqrt_nonneg _)
    _ = x X ^ (1 / 2 + (1 / 8 + a / 4 - σ)) := by rw [Real.sqrt_eq_rpow, Real.rpow_add hx₀]
    _ ≤ _ := hpow (by linarith)
  let V := x X ^ (1 + 90 * r - a / 2)
  have hV : x X ^ (1 + 90 * r) / Real.sqrt (m A) ≤ V := calc
    _ ≤ x X ^ (1 + 90 * r) / Real.sqrt (x X ^ a) :=
      div_le_div_of_nonneg_left (by positivity)
        (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hx₀ _)) (Real.sqrt_le_sqrt hm)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx₀.le, ← Real.rpow_sub hx₀]
      congr 1
      ring
  have htop : x X ^ (1 + 90 * r) / Real.sqrt (m A) *
      (1 + b.short ^ 2 / x X ^ (1 / 4 : ℝ)) ≤ 2 * x X ^ (1 - r) := calc
    _ ≤ V * (1 + b.short ^ 2 / x X ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right hV (by positivity)
    _ = V + V * b.short ^ 2 / x X ^ (1 / 4 : ℝ) := by ring
    _ ≤ V + V * (x X ^ (1 / 8 + a / 4 - σ)) ^ (2 : ℕ) / x X ^ (1 / 4 : ℝ) :=
      add_le_add (le_refl _) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hshort 2) (by dsimp [V]; positivity)) (by positivity))
    _ = x X ^ (1 + 90 * r - a / 2) + x X ^ (1 + 90 * r - 2 * σ) := by
      dsimp [V]
      rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀, ← Real.rpow_sub hx₀]
      push_cast
      congr 2
      ring
    _ ≤ _ := by
      have H := add_le_add (hpow (show 1 + 90 * r - a / 2 ≤ 1 - r by linarith))
        (hpow (show 1 + 90 * r - 2 * σ ≤ 1 - r by linarith))
      linarith only [H]
  unfold retainedBudget
  linarith only [hpow (show 1 - 10 * r ≤ 1 - r by linarith),
    height_cost_le hx hm (show r ≤ a by linarith) hρr, hcenter, htop]

/-- If neither smooth side is large, the product comparability forces all the
retained scale conditions. The short cutoff then forces the range below one sixth. -/
theorem retainedSides_of_cutoff {X : ℕ} {b : TwoSmoothBox} {a σ r K : ℝ}
    (hx : 1 ≤ x X) (hK : 1 ≤ K) (hbox : FixedBox X b K) (hr : 0 ≤ r)
    (har : 2000 * r ≤ a) (hσr : 2000 * r ≤ σ)
    (hsize : K + 1 ≤ x X ^ (σ / 2)) (hsize' : K + 1 ≤ x X ^ (1 / 4 : ℝ))
    (hshort : b.short ≤ x X ^ (1 / 8 + a / 4 - σ))
    (hlong : max b.left b.right ≤ x X ^ ((1 - a) / 2 + r)) :
    a < 1 / 6 ∧ RetainedSides X b r := by
  have hp := zero_lt_one.trans_le hx
  have hK₀ := zero_lt_one.trans_le hK
  have hy := zero_lt_one.trans_le hbox.1
  have hv := zero_lt_one.trans_le hbox.2.1
  have hw := zero_lt_one.trans_le hbox.2.2.1
  obtain ⟨hleft, hright⟩ := max_le_iff.mp hlong
  have hbase : x X ≤ K * b.short * b.left * b.right := by
    calc
      _ ≤ (b.short * b.left * b.right) * K := (div_le_iff₀ hK₀).mp hbox.2.2.2.1
      _ = _ := by ring
  have hshortLo : x X ^ (a - 2 * r) ≤ K * b.short := by
    have H : x X ≤ (K * b.short) * x X ^ (1 - a + 2 * r) := calc
      _ ≤ _ := hbase
      _ ≤ (K * b.short) * x X ^ ((1 - a) / 2 + r) * x X ^ ((1 - a) / 2 + r) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hleft (by positivity)) hright hw.le (by positivity)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hp]
        congr 2
        ring
    have He := (div_le_iff₀ (Real.rpow_pos_of_pos hp (1 - a + 2 * r))).mpr H
    rw [x_div_rpow hp] at He
    rwa [show 1 - (1 - a + 2 * r) = a - 2 * r by ring] at He
  have hXcut : x X ^ (3 * a / 4 - 1 / 8 + σ - 2 * r) ≤ K := by
    have H := (div_le_iff₀ (Real.rpow_pos_of_pos hp (1 / 8 + a / 4 - σ))).mpr
      (hshortLo.trans (mul_le_mul_of_nonneg_left hshort hK₀.le))
    rw [← Real.rpow_sub hp, show a - 2 * r - (1 / 8 + a / 4 - σ) =
      3 * a / 4 - 1 / 8 + σ - 2 * r by ring] at H
    exact H
  have ha : a < 1 / 6 := by
    by_contra! h
    have H := Real.rpow_le_rpow_of_exponent_le hx
      (show σ / 2 ≤ 3 * a / 4 - 1 / 8 + σ - 2 * r by linarith)
    linarith only [hsize.trans (H.trans hXcut)]
  have hu : x X ^ ((1 - a) / 2 + r) ≤ x X ^ (1 / 2 - 5 * r) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hcomplement {s t : ℝ} (ht : 0 < t) (hs : 0 < s)
      (htb : t ≤ x X ^ ((1 - a) / 2 + r)) (hmul : x X ≤ K * s * (b.short * t)) :
      x X ^ (20 * r) ≤ s := by
    have hsmall : b.short * t ≤ x X ^ (1 / 8 + a / 4 - σ + ((1 - a) / 2 + r)) := by
      rw [Real.rpow_add hp]
      exact mul_le_mul hshort htb ht.le (by positivity)
    have hlow : x X ^ (3 / 8 + a / 4 + σ - r) ≤ K * s := by
      have H := (div_le_iff₀ (Real.rpow_pos_of_pos hp
        (1 / 8 + a / 4 - σ + ((1 - a) / 2 + r)))).mpr
        (hmul.trans (mul_le_mul_of_nonneg_left hsmall (by positivity)))
      rw [x_div_rpow hp, show 1 - (1 / 8 + a / 4 - σ + ((1 - a) / 2 + r)) =
        3 / 8 + a / 4 + σ - r by ring] at H
      exact H
    have H : K * x X ^ (20 * r) ≤ K * s := calc
      _ ≤ x X ^ (1 / 4 : ℝ) * x X ^ (20 * r) :=
        mul_le_mul_of_nonneg_right (by linarith only [hsize']) (by positivity)
      _ = x X ^ (1 / 4 + 20 * r) := by rw [Real.rpow_add hp]
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [har, hσr, hr] :
        1 / 4 + 20 * r ≤ 3 / 8 + a / 4 + σ - r)).trans hlow
    exact (mul_le_mul_iff_right₀ hK₀).mp H
  refine ⟨ha, hleft.trans hu, hright.trans hu, le_min ?_ ?_⟩
  · exact hcomplement hw hv hright (hbase.trans_eq (by ring))
  · exact hcomplement hv hw hleft (hbase.trans_eq (by ring))

end

end Goldbach.DoubleSieve5TypeI2Shell

namespace Goldbach

open Finset MeasureTheory DS5Plan DoubleSieve5TypeI2Shell
open scoped Classical

noncomputable section

/-- The additive shell bounds imply the exact frozen circle statement. -/
theorem ds5_typeI2_circle_of_bounds (hLarge : LargeSideEstimate) (hShell : RetainedShellEstimate) :
    DS5Plan.typeI2Circle := by
  intro H a σ ρ level K family ha hσ hρ _ hlevel hK hf
  let r : ℝ := min a (min σ (min ρ 1)) / 2000
  have hr : 0 < r := div_pos (lt_min ha (lt_min hσ (lt_min hρ one_pos))) (by norm_num)
  have har : 2000 * r ≤ a := by
    dsimp [r]
    linarith only [min_le_left a (min σ (min ρ 1))]
  have hσr : 2000 * r ≤ σ := by
    dsimp [r]
    linarith only [(min_le_right a _).trans (min_le_left σ (min ρ 1))]
  have hρr : r ≤ ρ := by
    dsimp [r] at hr ⊢
    linarith only [(min_le_right a _).trans ((min_le_right σ _).trans (min_le_left ρ 1)), hr]
  have hrs : r < 1 / 400 := by
    dsimp [r]
    linarith only [(min_le_right a _).trans ((min_le_right σ _).trans (min_le_right ρ 1))]
  obtain ⟨C₁, hC₁, X₁, hX₁, h₁⟩ := hLarge a ρ level r K (r / 2) family
    ha hρ hlevel hr hrs hK (by positivity) hf
  obtain ⟨C₂, hC₂, X₂, _, h₂⟩ := hShell H ρ level r K (r / 2) family
    hρ hlevel hr hrs hK (by positivity) hf
  obtain ⟨X₃, _, h₃⟩ := ps_log_budget_of (K + 1) (σ / 2) 0 (by positivity)
  obtain ⟨X₄, _, h₄⟩ := ps_log_budget_of (K + 1) (1 / 4) 0 (by norm_num)
  let X₀ := max X₁ (max X₂ (max X₃ X₄))
  refine ⟨r / 2, 3 * C₁ + 7 * C₂, by positivity, by positivity, X₀, by dsimp [X₀]; omega, ?_⟩
  intro X hX A b arc hA hm hb hbox hshort harc hmeas
  have hX' : 3 ≤ X := by dsimp [X₀] at hX; omega
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hp := zero_lt_one.trans_le hx
  have hend (C : ℝ) : C * x X ^ (r / 2) * x X ^ (1 - r) = C * x X ^ (1 - r / 2) := by
    rw [mul_assoc, ← Real.rpow_add hp]
    congr 2
    ring
  by_cases hlong : x X ^ ((1 - a) / 2 + r) < max b.left b.right
  · calc
      _ ≤ C₁ * x X ^ (r / 2) * largeSideBudget X A a ρ r :=
        h₁ X (by dsimp [X₀] at hX; omega) A b arc hA hm hb hbox hlong harc hmeas
      _ ≤ C₁ * x X ^ (r / 2) * (3 * x X ^ (1 - r)) :=
        mul_le_mul_of_nonneg_left (largeSideBudget_le hx hm hr.le (by linarith) hρr) (by positivity)
      _ = 3 * C₁ * x X ^ (1 - r / 2) := by rw [← hend]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hK' : 0 ≤ K + 1 := by linarith
    have hKσ : K + 1 ≤ x X ^ (σ / 2) := by
      simpa [abs_of_nonneg hK'] using h₃ X (by dsimp [X₀] at hX; omega)
    have hK₄ : K + 1 ≤ x X ^ (1 / 4 : ℝ) := by
      simpa [abs_of_nonneg hK'] using h₄ X (by dsimp [X₀] at hX; omega)
    obtain ⟨ha', hg⟩ := retainedSides_of_cutoff hx hK hbox hr.le har hσr hKσ hK₄
      hshort (le_of_not_gt hlong)
    calc
      _ ≤ C₂ * x X ^ (r / 2) * retainedBudget X A b ρ r :=
        h₂ X (by dsimp [X₀] at hX; omega) A b arc hA ((Real.rpow_pos_of_pos hp _).trans_le hm)
          hb hbox hg harc hmeas
      _ ≤ C₂ * x X ^ (r / 2) * (7 * x X ^ (1 - r)) :=
        mul_le_mul_of_nonneg_left (retainedBudget_le hx hm (zero_le_one.trans hbox.1)
          hshort ha' hσ hr.le hrs har hσr hρr) (by positivity)
      _ = 7 * C₂ * x X ^ (1 - r / 2) := by rw [← hend]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end

end Goldbach
