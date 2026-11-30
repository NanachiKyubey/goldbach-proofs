import Mathlib
import Conjectures.Goldbach.DynExceptionEnergy

/-!
child 1 zh: 全短窗正一阶矩：对每个 e>0，存在 c>0 与阈值，使对所有充分大 X 及满足 X^(7/120+e)<H≤X 的窗长 H（不再限制 H<√X），窗 [X-H,X] 内不小于 4 的偶目标上无限制素数对计数的窗口和至少为 c 乘窗内偶目标个数再乘主项 X/(log X)^2。
child 1 en: Full-range positive first moment: for each e>0 there are c>0 and a threshold such that for all large X and every window length H with X^(7/120+e)<H≤X (no longer restricted to H<sqrt X), the windowed sum of the unrestricted prime-pair counts over even targets at least 4 in [X-H,X] is at least c times the number of even targets times the main term X/(log X)^2.
child 2 zh: 全短窗局部相对二阶矩：同一完整短窗范围内，素数对计数关于其窗口均值的平方偏差和不超过窗内偶目标个数乘主项平方再乘 H 的负 d 次幂，其中 0<d<1。
child 2 en: Full-range local relative second moment: over the same complete short-window range, the squared deviations of the pair counts about their window mean are at most the number of even targets times the squared main term times H to the power minus d, with 0<d<1.
-/

theorem Conjectures.Cuts.Cut3a46ef02b2e5737150dd2216
    (h₁ : ∀ (e : ℝ), 0 < e → let E := fun (X H : ℕ) => (Finset.Icc (X - H) X).filter (fun n => 4 ≤ n ∧ Even n); let R := fun n : ℕ => ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card; let S := fun (X H : ℕ) => ∑ n ∈ E X H, (R n : ℝ); let M := fun X : ℕ => (X : ℝ) / (Real.log (X : ℝ)) ^ 2; ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → H ≤ X → (X : ℝ) ^ ((7 / 120 : ℝ) + e) < (H : ℝ) → c * ((E X H).card : ℝ) * M X ≤ S X H)
    (h₂ : ∀ (e : ℝ), 0 < e → let E := fun (X H : ℕ) => (Finset.Icc (X - H) X).filter (fun n => 4 ≤ n ∧ Even n); let R := fun n : ℕ => ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card; let S := fun (X H : ℕ) => ∑ n ∈ E X H, (R n : ℝ); let M := fun X : ℕ => (X : ℝ) / (Real.log (X : ℝ)) ^ 2; ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → H ≤ X → (X : ℝ) ^ ((7 / 120 : ℝ) + e) < (H : ℝ) → ∑ n ∈ E X H, ((R n : ℝ) - S X H / ((E X H).card : ℝ)) ^ 2 ≤ ((E X H).card : ℝ) * (M X) ^ 2 * (H : ℝ) ^ (-d)) :
    (∀ ε : ℝ, 0 < ε → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ N : ℕ, ∀ X H : ℕ, N ≤ X → H ≤ X → (X:ℝ)^((7:ℝ)/120 + ε) < (H:ℝ) → ((((Finset.Icc (X-H) X).filter (fun n => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card):ℝ) ≤ C*(H:ℝ)^(1-δ)) := by
  dsimp only at h₁ h₂ ⊢
  intro e he
  obtain ⟨c, hc, X₁, hA⟩ := h₁ e he
  obtain ⟨d, hd0, hd1, X₂, hB⟩ := h₂ e he
  refine ⟨d, 2 * (c⁻¹) ^ 2, hd0, hd1, by positivity, max (max X₁ X₂) 4, ?_⟩
  intro X H hX hH hpow1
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
    have hinst : c * (E.card : ℝ) * M ≤ S := hA X H hX₁ hH hpow1
    rw [le_div_iff₀ hScard]
    nlinarith [hinst]
  have hdev : (∑ n ∈ E, (r n - S / (E.card : ℝ)) ^ 2) ≤ (E.card : ℝ) * M ^ 2 * (H : ℝ) ^ (-d) :=
    hB X H hX₂ hH hpow1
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