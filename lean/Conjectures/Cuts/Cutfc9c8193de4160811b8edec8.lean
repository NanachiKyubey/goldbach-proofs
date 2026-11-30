import Mathlib
import Conjectures.Goldbach.DynExceptionEnergy

/-!
child 1 zh: 正的一阶矩：在冻结的短窗内，无限制素数对计数的窗口和至少是 c 乘窗内偶目标个数再乘主项 X / (log X)^2。
child 1 en: Positive first moment: inside the frozen short window the windowed sum of the unrestricted prime-pair counts is at least c times the number of even targets in the window times the main term X / (log X)^2.
child 2 zh: 局部相对二阶矩：同一短窗内，素数对计数关于其窗口均值的平方偏差和不超过 窗内偶目标个数 乘 主项平方 再乘 H 的负 d 次幂。
child 2 en: Local relative second moment: inside the same short window the squared deviations of the pair counts about their window mean are at most the number of even targets times the squared main term times H to the power minus d.
-/

theorem Conjectures.Cuts.Cutfc9c8193de4160811b8edec8
    (h₁ : ∀ (e : ℝ), 0 < e → let E := fun (X H : ℕ) => (Finset.Icc (X - H) X).filter (fun n => 4 ≤ n ∧ Even n); let R := fun n : ℕ => ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card; let S := fun (X H : ℕ) => ∑ n ∈ E X H, (R n : ℝ); let M := fun X : ℕ => (X : ℝ) / (Real.log (X : ℝ)) ^ 2; ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → H ≤ X → (X : ℝ) ^ ((7 / 120 : ℝ) + e) < (H : ℝ) → (H : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ) → c * ((E X H).card : ℝ) * M X ≤ S X H)
    (h₂ : ∀ (e : ℝ), 0 < e → let E := fun (X H : ℕ) => (Finset.Icc (X - H) X).filter (fun n => 4 ≤ n ∧ Even n); let R := fun n : ℕ => ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card; let S := fun (X H : ℕ) => ∑ n ∈ E X H, (R n : ℝ); let M := fun X : ℕ => (X : ℝ) / (Real.log (X : ℝ)) ^ 2; ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → H ≤ X → (X : ℝ) ^ ((7 / 120 : ℝ) + e) < (H : ℝ) → (H : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ) → ∑ n ∈ E X H, ((R n : ℝ) - S X H / ((E X H).card : ℝ)) ^ 2 ≤ ((E X H).card : ℝ) * (M X) ^ 2 * (H : ℝ) ^ (-d)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ (1 / 2 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3)) := by
  dsimp only at h₁ h₂ ⊢
  intro e he
  obtain ⟨c, hc, X₁, hA⟩ := h₁ e he
  obtain ⟨d, hd0, hd1, X₂, hB⟩ := h₂ e he
  refine ⟨d, 2 * (c⁻¹) ^ 2, hd0, hd1, by positivity, max (max X₁ X₂) 4, ?_⟩
  intro X H hX hH hpow1 hpow2
  have hX₁ : X₁ ≤ X := le_trans (le_trans (le_max_left X₁ X₂) (le_max_left (max X₁ X₂) 4)) hX
  have hX₂ : X₂ ≤ X := le_trans (le_trans (le_max_right X₁ X₂) (le_max_left (max X₁ X₂) 4)) hX
  have hX4 : 4 ≤ X := le_trans (le_max_right (max X₁ X₂) 4) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXone : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hMpos : 0 < (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have hl : 0 < Real.log (X : ℝ) := Real.log_pos hXone
    positivity
  have hHge : 1 ≤ H := by
    have hX1' : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hp : (1 : ℝ) ≤ (X : ℝ) ^ ((7 / 120 : ℝ) + e) := Real.one_le_rpow hX1' (by linarith)
    have hlt : (1 : ℝ) < (H : ℝ) := lt_of_le_of_lt hp hpow1
    exact_mod_cast le_of_lt hlt
  set E : Finset ℕ := (Finset.Icc (X - H) X).filter (fun n => 4 ≤ n ∧ Even n) with hE
  set r : ℕ → ℝ := fun n =>
    (((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card : ℝ) with hr
  set S : ℝ := ∑ n ∈ E, r n with hS
  set M : ℝ := (X : ℝ) / (Real.log (X : ℝ)) ^ 2 with hM
  have hScard : (0 : ℝ) < (E.card : ℝ) := by
    have hpos : 0 < E.card := by
      by_cases hXeven : Even X
      · refine Finset.card_pos.2 ⟨X, ?_⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, ⟨hX4, hXeven⟩⟩
      · have hodd : Odd X := Nat.not_even_iff_odd.1 hXeven
        obtain ⟨k, hk⟩ := hodd
        refine Finset.card_pos.2 ⟨X - 1, ?_⟩
        have hEven : Even (X - 1) := ⟨k, by omega⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ⟨by omega, hEven⟩⟩
    exact_mod_cast hpos
  have hmean : c * M ≤ S / (E.card : ℝ) := by
    have hinst : c * (E.card : ℝ) * M ≤ S := hA X H hX₁ hH hpow1 hpow2
    rw [le_div_iff₀ hScard]
    nlinarith [hinst]
  have hdev : (∑ n ∈ E, (r n - S / (E.card : ℝ)) ^ 2) ≤ (E.card : ℝ) * M ^ 2 * (H : ℝ) ^ (-d) :=
    hB X H hX₂ hH hpow1 hpow2
  have henergy := Conjectures.Goldbach.DynExceptionEnergy E r (fun _ => S / (E.card : ℝ))
    (c * M) (by positivity) (fun n _ => hmean)
  have hcombine : ((E.filter (fun n => r n = 0)).card : ℝ) * (c * M) ^ 2
      ≤ (E.card : ℝ) * M ^ 2 * (H : ℝ) ^ (-d) := le_trans henergy hdev
  have hcM : (0 : ℝ) < (c * M) ^ 2 := by positivity
  have hstep : ((E.filter (fun n => r n = 0)).card : ℝ)
      ≤ (E.card : ℝ) * (H : ℝ) ^ (-d) * (c⁻¹) ^ 2 := by
    have h1 : ((E.filter (fun n => r n = 0)).card : ℝ) * (c * M) ^ 2 / (c * M) ^ 2
        ≤ ((E.card : ℝ) * M ^ 2 * (H : ℝ) ^ (-d)) / (c * M) ^ 2 := by
      apply div_le_div_of_nonneg_right hcombine (le_of_lt hcM)
    rw [mul_div_cancel_right₀ _ (ne_of_gt hcM)] at h1
    refine le_trans h1 (le_of_eq ?_)
    have hcne : c ≠ 0 := ne_of_gt hc
    have hMne : M ≠ 0 := ne_of_gt hMpos
    field_simp
  have hcard : (E.card : ℝ) ≤ (H : ℝ) + 1 := by
    have hsub : E.card ≤ (Finset.Icc (X - H) X).card :=
      Finset.card_le_card (fun n hn => (Finset.mem_filter.1 (hE ▸ hn)).1)
    have hcc : (Finset.Icc (X - H) X).card = H + 1 := by
      rw [Nat.card_Icc]
      omega
    have hle : E.card ≤ H + 1 := by rw [← hcc]; exact hsub
    exact_mod_cast hle
  have hHone : (1 : ℝ) < (H : ℝ) := by
    have hX1' : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hp : (1 : ℝ) ≤ (X : ℝ) ^ ((7 / 120 : ℝ) + e) := Real.one_le_rpow hX1' (by linarith)
    exact lt_of_le_of_lt hp hpow1
  have hpowneg : (0 : ℝ) ≤ (H : ℝ) ^ (-d) := Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one hHone)) _
  have hcsq : (0 : ℝ) ≤ (c⁻¹) ^ 2 := by positivity
  have hrp : (H : ℝ) ^ ((1 : ℝ) - d) = (H : ℝ) ^ (1 : ℝ) * (H : ℝ) ^ (-d) := by
    rw [← Real.rpow_add (lt_trans zero_lt_one hHone)]
    ring_nf
  have hfinal : ((E.filter (fun n => r n = 0)).card : ℝ)
      ≤ 2 * (c⁻¹) ^ 2 * (H : ℝ) ^ ((1 : ℝ) - d) := by
    have hladder : (E.card : ℝ) * (H : ℝ) ^ (-d) * (c⁻¹) ^ 2
        ≤ (2 * (c⁻¹) ^ 2) * ((H : ℝ) ^ (1 : ℝ) * (H : ℝ) ^ (-d)) := by
      have h2H : (E.card : ℝ) ≤ 2 * (H : ℝ) := by
        have : (1 : ℝ) ≤ (H : ℝ) := le_of_lt hHone
        linarith
      calc (E.card : ℝ) * (H : ℝ) ^ (-d) * (c⁻¹) ^ 2
          ≤ (2 * (H : ℝ)) * (H : ℝ) ^ (-d) * (c⁻¹) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ hcsq
            exact mul_le_mul_of_nonneg_right h2H hpowneg
        _ = (2 * (c⁻¹) ^ 2) * ((H : ℝ) ^ (1 : ℝ) * (H : ℝ) ^ (-d)) := by
            rw [Real.rpow_one]
            ring
    refine le_trans hstep ?_
    rw [hrp]
    exact hladder
  have hset : E.filter (fun n => r n = 0) =
      (Finset.Icc (X - H) X).filter (fun n => 4 ≤ n ∧ Even n ∧
        ∀ p ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime (n - p))) := by
    rw [hE, hr, Finset.filter_filter]
    refine Finset.filter_congr (fun n _ => ?_)
    constructor
    · intro h
      obtain ⟨⟨h4, hev⟩, hz⟩ := h
      refine ⟨h4, hev, ?_⟩
      intro p hp hcon
      have hpos : 0 < ((Finset.range (n + 1)).filter
          (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card :=
        Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, hcon⟩⟩
      have hzero : (((Finset.range (n + 1)).filter
          (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card : ℝ) = 0 := hz
      have hnat : ((Finset.range (n + 1)).filter
          (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card = 0 := Nat.cast_eq_zero.mp hzero
      omega
    · intro h
      obtain ⟨h4, hev, hno⟩ := h
      refine ⟨⟨h4, hev⟩, ?_⟩
      have hempty : ((Finset.range (n + 1)).filter
          (fun p => Nat.Prime p ∧ Nat.Prime (n - p))) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        exact hno p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
      simp only []
      rw [hempty, Finset.card_empty]
      exact Nat.cast_zero
  rw [← hset]
  exact hfinal
