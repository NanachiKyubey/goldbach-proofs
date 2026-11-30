import Mathlib

-- child 1 zh: 对充分大偶数 n，在中等偶位移区块 L(n)² < h ≤ ⌊√n⌋ 上，高段素数对相关减去模 30 轮模型的余弦带符号加权和至多为 n/2304。
-- child 1 en: For all sufficiently large even n, over the intermediate even-lag block L(n)^2 < h <= floor(sqrt n), twice the signed cosine-weighted sum of the high-prime correlation minus the mod-30 wheel correlation is at most n/2304.
-- child 2 zh: 对充分大偶数 n，在远偶位移区块 ⌊√n⌋ < h ≤ n（且 h > L(n)²）上，高段素数对相关减去模 30 轮模型的余弦带符号加权和至多为 n/2304。
-- child 2 en: For all sufficiently large even n, over the far even-lag block max(L(n)^2 + 1, floor(sqrt n) + 1) <= h <= n, twice the signed cosine-weighted sum of the high-prime correlation minus the mod-30 wheel correlation is at most n/2304.

theorem Conjectures.Cuts.Cut782c078ee5a5a113ea8bcd89
    (hMid :
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0;
      let Q := fun n : ℕ => (Nat.log 2 (n+2))^2;
      let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))};
      let low := fun (n k : ℕ) => if k^3≤n then w k else 0;
      let high := fun (n k : ℕ) => w k-low n k;
      let L := fun n : ℕ => max 1 (Nat.log 2 n / 2);
      let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ);
      let B := fun n : ℕ => {t : ℝ | t ∉ arcs n ∧ (1:ℝ)/2 < K n t};
      let V := fun (n h : ℕ) => intervalIntegral ((B n).indicator (fun t => Real.cos (2*Real.pi*(h:ℝ)*t))) (0:ℝ) 1 MeasureTheory.volume;
      let A := fun (n h : ℕ) (a : ℕ → ℝ) => ∑ k ∈ Finset.range (n+1-h), a k * a (k+h);
      let model := fun k : ℕ => if Nat.Coprime k 30 then (30:ℝ)/8 else 0;
      ∃ N : ℕ, ∀ n ≥ N, Even n →
        2 * (∑ h ∈ (Finset.Icc ((L n)^2+1) (min n (Nat.sqrt n))).filter Even,
          (A n h (high n) - A n h model) * V n h) ≤ (n:ℝ)/2304)
    (hFar :
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0;
      let Q := fun n : ℕ => (Nat.log 2 (n+2))^2;
      let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))};
      let low := fun (n k : ℕ) => if k^3≤n then w k else 0;
      let high := fun (n k : ℕ) => w k-low n k;
      let L := fun n : ℕ => max 1 (Nat.log 2 n / 2);
      let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ);
      let B := fun n : ℕ => {t : ℝ | t ∉ arcs n ∧ (1:ℝ)/2 < K n t};
      let V := fun (n h : ℕ) => intervalIntegral ((B n).indicator (fun t => Real.cos (2*Real.pi*(h:ℝ)*t))) (0:ℝ) 1 MeasureTheory.volume;
      let A := fun (n h : ℕ) (a : ℕ → ℝ) => ∑ k ∈ Finset.range (n+1-h), a k * a (k+h);
      let model := fun k : ℕ => if Nat.Coprime k 30 then (30:ℝ)/8 else 0;
      ∃ N : ℕ, ∀ n ≥ N, Even n →
        2 * (∑ h ∈ (Finset.Icc (max ((L n)^2+1) (Nat.sqrt n + 1)) n).filter Even,
          (A n h (high n) - A n h model) * V n h) ≤ (n:ℝ)/2304) :
    (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let low := fun (n k : ℕ) => if k^3≤n then w k else 0; let high := fun (n k : ℕ) => w k-low n k; let I := fun (n:ℕ) (a b:ℕ→ℝ) => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume; let L := fun n : ℕ => max 1 (Nat.log 2 n / 2); let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ); let B := fun n : ℕ => {t : ℝ | t ∉ arcs n ∧ (1:ℝ)/2 < K n t}; let U := fun (n : ℕ) (a : ℕ → ℝ) => intervalIntegral ((B n).indicator (fun t => ‖S n a t‖^2)) (0:ℝ) 1 MeasureTheory.volume; let V := fun (n h : ℕ) => intervalIntegral ((B n).indicator (fun t => Real.cos (2*Real.pi*(h:ℝ)*t))) (0:ℝ) 1 MeasureTheory.volume; let A := fun (n h : ℕ) (a : ℕ → ℝ) => ∑ k ∈ Finset.range (n+1-h), a k * a (k+h); let model := fun k : ℕ => if Nat.Coprime k 30 then (30:ℝ)/8 else 0; let short := fun (n : ℕ) (a : ℕ → ℝ) => A n 0 a * V n 0 + 2*(∑ h ∈ Finset.Icc 1 (min n ((L n)^2)), A n h a * V n h); let long := fun (n : ℕ) (a : ℕ → ℝ) => 2*(∑ h ∈ Finset.Icc ((L n)^2+1) n, A n h a * V n h); ∃ N : ℕ, ∀ n ≥ N, Even n → long n (high n) - long n model ≤ (n:ℝ)/1152) := by
  classical
  intro w E S Q arcs low high I L K B U V A model short long
  change ∃ N : ℕ, ∀ n ≥ N, Even n →
    2 * (∑ h ∈ (Finset.Icc ((L n)^2+1) (min n (Nat.sqrt n))).filter Even,
      (A n h (high n) - A n h model) * V n h) ≤ (n:ℝ)/2304 at hMid
  change ∃ N : ℕ, ∀ n ≥ N, Even n →
    2 * (∑ h ∈ (Finset.Icc (max ((L n)^2+1) (Nat.sqrt n + 1)) n).filter Even,
      (A n h (high n) - A n h model) * V n h) ≤ (n:ℝ)/2304 at hFar
  obtain ⟨N₁, h₁⟩ := hMid
  obtain ⟨N₂, h₂⟩ := hFar
  refine ⟨max (max N₁ N₂) 8, ?_⟩
  intro n hn hEven
  have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ N₂) (le_trans (le_max_left _ 8) hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right N₁ N₂) (le_trans (le_max_left _ 8) hn)
  have hn8 : 8 ≤ n := le_trans (le_max_right _ 8) hn
  have hKill : ∀ (a : ℕ → ℝ), (∀ k : ℕ, Even k → a k = 0) → ∀ h : ℕ, Odd h → A n h a = 0 := by
    intro a ha h hh
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : Even k
    · rw [ha k hk, zero_mul]
    · have hkOdd : Odd k := Nat.not_even_iff_odd.mp hk
      rw [ha (k + h) (hkOdd.add_odd hh), mul_zero]
  have hHighEven : ∀ k : ℕ, Even k → high n k = 0 := by
    intro k hk
    by_cases hp : k.Prime
    · have hk2 : k = 2 := (Nat.Prime.even_iff hp).mp hk
      subst hk2
      simp [high, low, hn8]
    · simp only [high, low, w, hp, ite_false, ite_self, sub_self]
  have hModelEven : ∀ k : ℕ, Even k → model k = 0 := by
    intro k hk
    have hd : 2 ∣ k := even_iff_two_dvd.mp hk
    have hncp : ¬ Nat.Coprime k 30 :=
      Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hd (by decide : 2 ∣ 30)
    simp only [model, hncp, ite_false]
  let D := Finset.Icc ((L n)^2 + 1) n
  let Dmid := (Finset.Icc ((L n)^2 + 1) (min n (Nat.sqrt n))).filter Even
  let Dfar := (Finset.Icc (max ((L n)^2 + 1) (Nat.sqrt n + 1)) n).filter Even
  have hEvenSum : ∑ h ∈ D, (A n h (high n) - A n h model) * V n h =
      ∑ h ∈ D.filter Even, (A n h (high n) - A n h model) * V n h := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro h _ hnot
    have hOdd : Odd h := Nat.not_even_iff_odd.mp (fun he => hnot (Finset.mem_filter.mpr ⟨‹_›, he⟩))
    rw [hKill (high n) hHighEven h hOdd, hKill model hModelEven h hOdd, sub_self, zero_mul]
  have hDisj : Disjoint Dmid Dfar := by
    rw [Finset.disjoint_left]
    intro h hm hf
    have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    have hf1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1
    omega
  have hUnion : D.filter Even = Dmid ∪ Dfar := by
    ext h
    simp only [D, Dmid, Dfar, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hev⟩
      by_cases hs : h ≤ Nat.sqrt n
      · left; exact ⟨⟨hlo, le_min hhi hs⟩, hev⟩
      · right; exact ⟨⟨max_le hlo (by omega), hhi⟩, hev⟩
    · rintro (⟨⟨hlo, hhi⟩, hev⟩ | ⟨⟨hlo, hhi⟩, hev⟩)
      · exact ⟨⟨hlo, le_trans hhi (min_le_left _ _)⟩, hev⟩
      · exact ⟨⟨le_trans (le_max_left _ _) hlo, hhi⟩, hev⟩
  have hSplit : long n (high n) - long n model =
      2 * (∑ h ∈ Dmid, (A n h (high n) - A n h model) * V n h) +
      2 * (∑ h ∈ Dfar, (A n h (high n) - A n h model) * V n h) := by
    dsimp only [long]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsub : ∑ h ∈ D, (A n h (high n) * V n h - A n h model * V n h) =
        ∑ h ∈ D, (A n h (high n) - A n h model) * V n h := by
      apply Finset.sum_congr rfl
      intro h _
      ring
    change 2 * (∑ h ∈ D, (A n h (high n) * V n h - A n h model * V n h)) = _
    rw [hsub, hEvenSum, hUnion, Finset.sum_union hDisj, mul_add]
  have b1 := h₁ n hn1 hEven
  have b2 := h₂ n hn2 hEven
  change 2 * (∑ h ∈ Dmid, (A n h (high n) - A n h model) * V n h) ≤ (n:ℝ)/2304 at b1
  change 2 * (∑ h ∈ Dfar, (A n h (high n) - A n h model) * V n h) ≤ (n:ℝ)/2304 at b2
  linarith
