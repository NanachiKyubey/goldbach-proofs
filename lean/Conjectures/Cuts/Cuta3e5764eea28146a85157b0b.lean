import Mathlib

-- child 1 zh: 证明偶哥德巴赫奇异级数在全体自然数上具有一致正下界 75/64。
-- child 1 en: Prove the uniform positive lower bound 75/64 for the binary Goldbach singular series over all natural numbers.
-- child 2 zh: 对有限区间截断的 Piatetski-Shapiro 素数权，证明指数取 1 时恢复普通对数素数权，并由卷积反射导出混合相关和的四项分解恒等式。
-- child 2 en: For the bounded-witness Piatetski-Shapiro prime weight, prove that exponent 1 recovers the ordinary logarithmic prime weight and deduce the reflected four-term convolution identity.
-- child 3 zh: 对单侧指数 g ∈ [9/10, 1] 与另一侧指数 1 的有限截断 Piatetski-Shapiro 素数权，证明几乎所有偶数的补偿双素数渐近式。
-- child 3 en: Establish the compensated almost-all Goldbach asymptotic for the bounded-witness Piatetski-Shapiro prime weight when one exponent lies in [9/10, 1] and the other equals 1.
-- child 4 zh: 对两侧独立指数 u, v ∈ [9/10, 1]，在减去普通对数素数权后估计双侧稀疏振荡误差交叉项的例外偶数个数。
-- child 4 en: For independent exponents u, v in [9/10, 1], bound the exceptional even count of the bilateral sparse oscillatory cross term after subtracting the ordinary logarithmic prime weight on each side.

theorem Conjectures.Cuts.Cuta3e5764eea28146a85157b0b
    (h₁ : let c₀ : ℝ := ∏' l : ℕ, if Nat.Prime l ∧ 2 < l then 1-1/((l : ℝ)-1)^2 else 1;
      let sing := fun n : ℕ => 2*c₀*∏ l ∈ n.primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2);
      ∀ n : ℕ, (75/64 : ℝ) ≤ sing n)
    (h₂ : let psf := fun (g : ℝ) (p : ℕ) => ∃ j ∈ Finset.Icc 1 p, ⌊(j : ℝ)^(1/g)⌋₊=p;
      let wf := fun (g : ℝ) (p : ℕ) => if Nat.Prime p ∧ psf g p then (p : ℝ)^(1-g)*Real.log (p : ℝ)/g else 0;
      let w₀ := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
      let δ := fun (g : ℝ) (p : ℕ) => wf g p - w₀ p;
      ∀ (u v : ℝ) (n : ℕ),
        (∑ p ∈ Finset.range (n+1), wf u p * wf v (n-p)) =
          (∑ p ∈ Finset.range (n+1), wf u p * wf 1 (n-p)) +
          (∑ p ∈ Finset.range (n+1), wf v p * wf 1 (n-p)) -
          (∑ p ∈ Finset.range (n+1), wf 1 p * wf 1 (n-p)) +
          (∑ p ∈ Finset.range (n+1), δ u p * δ v (n-p)))
    (h₃ : let psf := fun (g : ℝ) (p : ℕ) => ∃ j ∈ Finset.Icc 1 p, ⌊(j : ℝ)^(1/g)⌋₊=p;
      let c₀ : ℝ := ∏' l : ℕ, if Nat.Prime l ∧ 2 < l then 1-1/((l : ℝ)-1)^2 else 1;
      let sing := fun n : ℕ => 2*c₀*∏ l ∈ n.primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2);
      ∀ g : ℝ, 9/10 ≤ g → g ≤ 1 →
        let wf := fun (t : ℝ) (p : ℕ) => if Nat.Prime p ∧ psf t p then (p : ℝ)^(1-t)*Real.log (p : ℝ)/t else 0;
        ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          let bad₁ := fun n : ℕ => Even n ∧ ε*sing n*(n : ℝ) < |(∑ p ∈ Finset.range (n+1), wf g p*wf 1 (n-p))-sing n*(n : ℝ)|;
          (((Finset.Icc 4 X).filter bad₁).card : ℝ) ≤ ε*(X : ℝ))
    (h₄ : let psf := fun (g : ℝ) (p : ℕ) => ∃ j ∈ Finset.Icc 1 p, ⌊(j : ℝ)^(1/g)⌋₊=p;
      let wf := fun (g : ℝ) (p : ℕ) => if Nat.Prime p ∧ psf g p then (p : ℝ)^(1-g)*Real.log (p : ℝ)/g else 0;
      let w₀ := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
      let δ := fun (g : ℝ) (p : ℕ) => wf g p - w₀ p;
      ∀ u v : ℝ, 9/10 ≤ u → u ≤ 1 → 9/10 ≤ v → v ≤ 1 →
        ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          let bad₂ := fun n : ℕ => Even n ∧ ε*(n : ℝ) < |∑ p ∈ Finset.range (n+1), δ u p * δ v (n-p)|;
          (((Finset.Icc 4 X).filter bad₂).card : ℝ) ≤ ε*(X : ℝ)) :
    (let ps := fun (g : ℝ) (p : ℕ) => ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ)^(1/g)⌋₊=p; let c₀ : ℝ := ∏' l : ℕ, if Nat.Prime l ∧ 2 < l then 1-1/((l : ℝ)-1)^2 else 1; let sing := fun n : ℕ => 2*c₀*∏ l ∈ n.primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2); ∀ u v : ℝ, 9/10 ≤ u → u ≤ 1 → 9/10 ≤ v → v ≤ 1 → let w := fun (g : ℝ) (p : ℕ) => @ite ℝ (Nat.Prime p ∧ ps g p) (Classical.propDecidable _) ((p : ℝ)^(1-g)*Real.log (p : ℝ)/g) 0; ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → let bad := fun n : ℕ => Even n ∧ ε*sing n*(n : ℝ) < |(∑ p ∈ Finset.range (n+1), w u p*w v (n-p))-sing n*(n : ℝ)|; ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤ ε*(X : ℝ)) := by
  intro ps c₀ sing u v hu9 hu1 hv9 hv1 w ε hε
  let psf : ℝ → ℕ → Prop := fun g p => ∃ j ∈ Finset.Icc 1 p, ⌊(j : ℝ) ^ (1 / g)⌋₊ = p
  let wf : ℝ → ℕ → ℝ := fun g p =>
    if Nat.Prime p ∧ psf g p then (p : ℝ) ^ (1 - g) * Real.log (p : ℝ) / g else 0
  let w₀ : ℕ → ℝ := fun p => if Nat.Prime p then Real.log (p : ℝ) else 0
  let δ : ℝ → ℕ → ℝ := fun g p => wf g p - w₀ p
  have hw_eq : ∀ g : ℝ, 0 < g → g ≤ 1 → ∀ p : ℕ, w g p = wf g p := by
    intro g hg0 hg1 p
    have hiff : (Nat.Prime p ∧ ps g p) ↔ (Nat.Prime p ∧ psf g p) := by
      refine and_congr_right fun hp => ⟨?_, ?_⟩
      · rintro ⟨j, hj0, hjfl⟩
        have hjp : j ≤ p := by
          have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj0)
          have h1g : (1 : ℝ) ≤ 1 / g := (one_le_div hg0).mpr hg1
          have hrpow : (j : ℝ) ≤ (j : ℝ) ^ (1 / g) := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hj1R h1g
          have hfl : j ≤ ⌊(j : ℝ) ^ (1 / g)⌋₊ := Nat.le_floor hrpow
          omega
        exact ⟨j, Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hj0, hjp⟩, hjfl⟩
      · rintro ⟨j, hjIcc, hjfl⟩
        exact ⟨j, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hjIcc).1, hjfl⟩
    dsimp only [w, wf]
    by_cases h : Nat.Prime p ∧ psf g p
    · have h' : Nat.Prime p ∧ ps g p := hiff.mpr h
      rw [if_pos h', if_pos h]
    · have h' : ¬ (Nat.Prime p ∧ ps g p) := fun hc => h (hiff.mp hc)
      rw [if_neg h', if_neg h]
  have hwu : ∀ p : ℕ, w u p = wf u p := hw_eq u (by linarith) hu1
  have hwv : ∀ p : ℕ, w v p = wf v p := hw_eq v (by linarith) hv1
  have hη : 0 < ε / 4 := by linarith
  have h19 : (9 / 10 : ℝ) ≤ 1 := by norm_num
  obtain ⟨X₁, hX₁⟩ := h₃ u hu9 hu1 (ε / 4) hη
  obtain ⟨X₂, hX₂⟩ := h₃ v hv9 hv1 (ε / 4) hη
  obtain ⟨X₃, hX₃⟩ := h₃ 1 h19 le_rfl (ε / 4) hη
  obtain ⟨X₄, hX₄⟩ := h₄ u v hu9 hu1 hv9 hv1 (ε / 4) hη
  refine ⟨max (max X₁ X₂) (max X₃ X₄), fun X hX => ?_⟩
  intro bad
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX3 : X₃ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX4 : X₄ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  let badU : ℕ → Prop := fun n =>
    Even n ∧ (ε / 4) * sing n * (n : ℝ) < |(∑ p ∈ Finset.range (n + 1), wf u p * wf 1 (n - p)) - sing n * (n : ℝ)|
  let badV : ℕ → Prop := fun n =>
    Even n ∧ (ε / 4) * sing n * (n : ℝ) < |(∑ p ∈ Finset.range (n + 1), wf v p * wf 1 (n - p)) - sing n * (n : ℝ)|
  let bad1 : ℕ → Prop := fun n =>
    Even n ∧ (ε / 4) * sing n * (n : ℝ) < |(∑ p ∈ Finset.range (n + 1), wf 1 p * wf 1 (n - p)) - sing n * (n : ℝ)|
  let badC : ℕ → Prop := fun n =>
    Even n ∧ (ε / 4) * (n : ℝ) < |∑ p ∈ Finset.range (n + 1), δ u p * δ v (n - p)|
  let FU := (Finset.Icc 4 X).filter badU
  let FV := (Finset.Icc 4 X).filter badV
  let F1 := (Finset.Icc 4 X).filter bad1
  let FC := (Finset.Icc 4 X).filter badC
  let FB := @Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)
  have hsub : FB ⊆ (FU ∪ FV) ∪ (F1 ∪ FC) := by
    intro n hn
    have hn_mem : n ∈ Finset.Icc 4 X ∧ bad n := (@Finset.mem_filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X) n).mp hn
    obtain ⟨hnIcc, heven, hbig⟩ := hn_mem
    by_contra hnot
    simp only [Finset.mem_union, not_or] at hnot
    obtain ⟨⟨hnU, hnV⟩, ⟨hn1, hnC⟩⟩ := hnot
    have hbU : ¬ badU n := fun h => hnU (Finset.mem_filter.mpr ⟨hnIcc, h⟩)
    have hbV : ¬ badV n := fun h => hnV (Finset.mem_filter.mpr ⟨hnIcc, h⟩)
    have hb1 : ¬ bad1 n := fun h => hn1 (Finset.mem_filter.mpr ⟨hnIcc, h⟩)
    have hbC : ¬ badC n := fun h => hnC (Finset.mem_filter.mpr ⟨hnIcc, h⟩)
    have hleU : |(∑ p ∈ Finset.range (n + 1), wf u p * wf 1 (n - p)) - sing n * (n : ℝ)| ≤ (ε / 4) * sing n * (n : ℝ) :=
      not_lt.mp fun hlt => hbU ⟨heven, hlt⟩
    have hleV : |(∑ p ∈ Finset.range (n + 1), wf v p * wf 1 (n - p)) - sing n * (n : ℝ)| ≤ (ε / 4) * sing n * (n : ℝ) :=
      not_lt.mp fun hlt => hbV ⟨heven, hlt⟩
    have hle1 : |(∑ p ∈ Finset.range (n + 1), wf 1 p * wf 1 (n - p)) - sing n * (n : ℝ)| ≤ (ε / 4) * sing n * (n : ℝ) :=
      not_lt.mp fun hlt => hb1 ⟨heven, hlt⟩
    have hleC : |∑ p ∈ Finset.range (n + 1), δ u p * δ v (n - p)| ≤ (ε / 4) * (n : ℝ) :=
      not_lt.mp fun hlt => hbC ⟨heven, hlt⟩
    have hsing_ge : (1 : ℝ) ≤ sing n := le_trans (by norm_num : (1 : ℝ) ≤ 75 / 64) (h₁ n)
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hscale : (ε / 4) * (n : ℝ) ≤ (ε / 4) * sing n * (n : ℝ) := by
      have hmul : (ε / 4) * 1 ≤ (ε / 4) * sing n := mul_le_mul_of_nonneg_left hsing_ge hη.le
      nlinarith
    have hconv_eq :
        (∑ p ∈ Finset.range (n + 1), w u p * w v (n - p)) =
          ∑ p ∈ Finset.range (n + 1), wf u p * wf v (n - p) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hwu p, hwv (n - p)]
    let EU : ℝ := (∑ p ∈ Finset.range (n + 1), wf u p * wf 1 (n - p)) - sing n * (n : ℝ)
    let EV : ℝ := (∑ p ∈ Finset.range (n + 1), wf v p * wf 1 (n - p)) - sing n * (n : ℝ)
    let E1 : ℝ := (∑ p ∈ Finset.range (n + 1), wf 1 p * wf 1 (n - p)) - sing n * (n : ℝ)
    let EC : ℝ := ∑ p ∈ Finset.range (n + 1), δ u p * δ v (n - p)
    have hid :
        (∑ p ∈ Finset.range (n + 1), wf u p * wf v (n - p)) =
          (∑ p ∈ Finset.range (n + 1), wf u p * wf 1 (n - p)) +
          (∑ p ∈ Finset.range (n + 1), wf v p * wf 1 (n - p)) -
          (∑ p ∈ Finset.range (n + 1), wf 1 p * wf 1 (n - p)) + EC := h₂ u v n
    have hsplit :
        (∑ p ∈ Finset.range (n + 1), w u p * w v (n - p)) - sing n * (n : ℝ) =
          ((EU + EV) + (-E1)) + EC := by
      rw [hconv_eq]
      dsimp only [EU, EV, E1, EC]
      linarith
    have htot : |(∑ p ∈ Finset.range (n + 1), w u p * w v (n - p)) - sing n * (n : ℝ)| ≤
        ε * sing n * (n : ℝ) := by
      calc
        |(∑ p ∈ Finset.range (n + 1), w u p * w v (n - p)) - sing n * (n : ℝ)|
            = |((EU + EV) + (-E1)) + EC| := by rw [hsplit]
        _ ≤ |(EU + EV) + (-E1)| + |EC| := abs_add_le _ _
        _ ≤ (|EU + EV| + |-E1|) + |EC| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ ((|EU| + |EV|) + |E1|) + |EC| := by
          rw [abs_neg]
          exact add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ ≤ ε * sing n * (n : ℝ) := by
          change |EU| ≤ _ at hleU
          change |EV| ≤ _ at hleV
          change |E1| ≤ _ at hle1
          change |EC| ≤ _ at hleC
          linarith
    exact (not_lt_of_ge htot) hbig
  have hcard_nat : FB.card ≤ FU.card + FV.card + F1.card + FC.card := by
    calc
      FB.card ≤ ((FU ∪ FV) ∪ (F1 ∪ FC)).card := Finset.card_le_card hsub
      _ ≤ (FU ∪ FV).card + (F1 ∪ FC).card := Finset.card_union_le _ _
      _ ≤ (FU.card + FV.card) + (F1.card + FC.card) :=
        Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ = FU.card + FV.card + F1.card + FC.card := by omega
  have hcard_real : (FB.card : ℝ) ≤ (FU.card : ℝ) + (FV.card : ℝ) + (F1.card : ℝ) + (FC.card : ℝ) := by
    exact_mod_cast hcard_nat
  have hU_le : (FU.card : ℝ) ≤ (ε / 4) * (X : ℝ) := hX₁ X hX1
  have hV_le : (FV.card : ℝ) ≤ (ε / 4) * (X : ℝ) := hX₂ X hX2
  have h1_le : (F1.card : ℝ) ≤ (ε / 4) * (X : ℝ) := hX₃ X hX3
  have hC_le : (FC.card : ℝ) ≤ (ε / 4) * (X : ℝ) := hX₄ X hX4
  change (FB.card : ℝ) ≤ ε * (X : ℝ)
  linarith
