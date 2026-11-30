import Mathlib

/- The global premise is the Montgomery–Vaughan exceptional-set estimate.
Matomäki's theorem at exponent one third supplies a paper route to the local
premise. The proof below gives the quantitative transfer to backward windows.
References include doi:10.4064/aa-27-1-353-370 and doi:10.1007/s00605-008-0561-1. -/

open Finset

-- child 1 zh: 截至 2y 的偶数中，不能表示成两素数之和的例外数有固定幂次节省。
-- child 1 en: Bound the global number of ordinary Goldbach exceptions up to 2y by D times (2y) to a fixed power below one.
-- child 2 zh: 在从 y 开始、长度 B 为 y 的立方根下取整的闭区间内，例外数至多比截至 2y 的全局例外数乘 B/y 多 C B^(1-η)，其中 η 固定且为正。
-- child 2 en: On a forward cube-root block of width B, bound the excess of the local count over B/y times the global count through 2y by C times B to a fixed power below one.

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem Conjectures.Cuts.Cut4e7fdf91dbacf8aeb60c82a4
    (h₁ : ∃ δ D : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < D ∧ ∃ N : ℕ, ∀ y : ℕ, N ≤ y →
      (((Finset.range (2*y+1)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ D * (2*(y:ℝ))^(1-δ))
    (h₂ : ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧ ∃ N : ℕ, ∀ y : ℕ, N ≤ y →
      let B := ⌊(y:ℝ)^(1/3:ℝ)⌋₊
      ((((Finset.Icc y (y+B)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ C*(B:ℝ)^(1-η) +
        ((B:ℝ)/(y:ℝ))*(((Finset.range (2*y+1)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ))) : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x7 : ℝ) → (↑x6 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x7 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3)) := by
  classical
  /- Cover a closed natural window by at most `H / B + 1` closed blocks.
  The last block is shifted to end at `X`, so the estimate is used only for
  blocks contained in the original window. -/
  have closedWindowBlockCount (P : ℕ → Prop) [DecidablePred P]
      {X H B : ℕ} {M : ℝ} (hHX : H ≤ X) (hB : 0 < B) (hBH : B ≤ H)
      (hblock : ∀ s : ℕ, X - H ≤ s → s + B ≤ X →
        (((Icc s (s + B)).filter P).card : ℝ) ≤ M) :
      (((Icc (X - H) X).filter P).card : ℝ) ≤ ((H / B + 1 : ℕ) : ℝ) * M := by
    let start := fun i : ℕ => min (X - H + i * B) (X - B)
    let block := fun i : ℕ => (Icc (start i) (start i + B)).filter P
    have cover : (Icc (X - H) X).filter P ⊆ (range (H / B + 1)).biUnion block := by
      intro n hn
      obtain ⟨hin, hp⟩ := mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hin
      let i := (n - (X - H)) / B
      have hi : i ≤ H / B := Nat.div_le_div_right (by omega)
      have hleft : i * B ≤ n - (X - H) := Nat.div_mul_le_self _ _
      have hright := Nat.lt_mul_div_succ (n - (X - H)) hB
      rw [Nat.mul_comm B, Nat.add_mul, Nat.one_mul] at hright
      change n - (X - H) < i * B + B at hright
      refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_Icc.mpr ?_, hp⟩⟩
      dsimp [start]
      omega
    have hsum := (card_le_card cover).trans card_biUnion_le
    calc
      _ ≤ ((∑ i ∈ range (H / B + 1), (block i).card : ℕ) : ℝ) := by exact_mod_cast hsum
      _ = ∑ i ∈ range (H / B + 1), ((block i).card : ℝ) := by simp
      _ ≤ ∑ _i ∈ range (H / B + 1), M := by
        apply sum_le_sum
        intro i _
        apply hblock
        · dsimp [start]; omega
        · dsimp [start]; omega
      _ = _ := by simp

  /- A power saving on every `B`-block gives a power saving on the entire
  window. If `H^a ≤ B` then the saving exponent transfers from `η` to `a*η`.
  This includes blocks of size at least `X^(1/3)` since `H ≤ X`. -/
  have closedWindowPowerOfBlocks (P : ℕ → Prop) [DecidablePred P]
      {X H B : ℕ} {a η C : ℝ} (hHX : H ≤ X) (hB : 0 < B) (hBH : B ≤ H)
      (hη : 0 ≤ η) (hC : 0 ≤ C) (hscale : (H : ℝ) ^ a ≤ (B : ℝ))
      (hblock : ∀ s : ℕ, X - H ≤ s → s + B ≤ X →
        (((Icc s (s + B)).filter P).card : ℝ) ≤ C * (B : ℝ) ^ (1 - η)) :
      (((Icc (X - H) X).filter P).card : ℝ) ≤ (2 * C) * (H : ℝ) ^ (1 - a * η) := by
    have hBr : (0 : ℝ) < B := by exact_mod_cast hB
    have hHr : (0 : ℝ) < H := by exact_mod_cast (hB.trans_le hBH)
    have hblocks : ((H / B + 1 : ℕ) : ℝ) * (B : ℝ) ≤ 2 * (H : ℝ) := by
      exact_mod_cast (show (H / B + 1) * B ≤ 2 * H by
        rw [Nat.add_mul, Nat.one_mul]; have := Nat.div_mul_le_self H B; omega)
    have hdecay : (B : ℝ) ^ (-η) ≤ (H : ℝ) ^ (-(a * η)) := by
      rw [← mul_neg, Real.rpow_mul hHr.le]
      exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hHr _) hscale (neg_nonpos.mpr hη)
    have hcount := closedWindowBlockCount P hHX hB hBH hblock
    rw [sub_eq_add_neg, Real.rpow_add hBr, Real.rpow_one] at hcount
    rw [sub_eq_add_neg, Real.rpow_add hHr, Real.rpow_one]
    calc
      _ ≤ _ := hcount
      _ = (((H / B + 1 : ℕ) : ℝ) * B) * (B : ℝ) ^ (-η) * C := by ring
      _ ≤ (2 * (H : ℝ)) * (H : ℝ) ^ (-(a * η)) * C := by
        apply mul_le_mul_of_nonneg_right _ hC
        exact mul_le_mul hblocks hdecay (Real.rpow_nonneg hBr.le _) (by positivity)
      _ = _ := by ring

  /- Specialization to cube-root blocks when the window is at least square-root
  length and lies in the upper half of `[0, X]`. -/
  have upperHalfWindowOfCubeRootBlocks (P : ℕ → Prop) [DecidablePred P]
      {X H : ℕ} {η C : ℝ} (hX : 1 ≤ X) (hhalf : 2 * H ≤ X)
      (hlength : (X : ℝ) ^ (1/2 : ℝ) ≤ (H : ℝ)) (hη : 0 ≤ η) (hC : 0 ≤ C)
      (hblock : ∀ s : ℕ, X / 2 ≤ s → s + ⌈(X : ℝ) ^ (1/3 : ℝ)⌉₊ ≤ X →
        (((Icc s (s + ⌈(X : ℝ) ^ (1/3 : ℝ)⌉₊)).filter P).card : ℝ)
          ≤ C * (⌈(X : ℝ) ^ (1/3 : ℝ)⌉₊ : ℝ) ^ (1 - η)) :
      (((Icc (X - H) X).filter P).card : ℝ) ≤ (2 * C) * (H : ℝ) ^ (1 - (1/3 : ℝ) * η) := by
    have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
    have hHX : H ≤ X := by omega
    have hBp : 0 < ⌈(X : ℝ) ^ (1/3 : ℝ)⌉₊ :=
      Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)
    have hBH : ⌈(X : ℝ) ^ (1/3 : ℝ)⌉₊ ≤ H :=
      Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le hXr (by norm_num : (1/3 : ℝ) ≤ 1/2)).trans hlength)
    apply closedWindowPowerOfBlocks P hHX hBp hBH hη hC
    · exact (Real.rpow_le_rpow (Nat.cast_nonneg H) (by exact_mod_cast hHX) (by norm_num)).trans
        (Nat.le_ceil _)
    · intro s hs htop
      exact hblock s (by omega) htop

  /- The natural width of a forward cube-root window starting at `y`. -/
  let cubeWidth (y : ℕ) : ℕ := ⌈(y : ℝ) ^ (1/3 : ℝ)⌉₊

  have cubeWidth_mono : Monotone cubeWidth := by
    intro y z hyz
    exact Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hyz) (by norm_num))

  have cubeWidth_upperHalf {X s : ℕ} (hX : 2 ≤ X) (hs : X / 2 ≤ s) :
      cubeWidth X ≤ 2 * cubeWidth s := by
    have hXs : (X : ℝ) ≤ 8 * (s : ℝ) := by exact_mod_cast (show X ≤ 8 * s by omega)
    have h8 : (8 : ℝ) ^ (1/3 : ℝ) = 2 := by
      calc
        (8 : ℝ) ^ (1/3 : ℝ) = ((2 : ℝ) ^ (3 : ℝ)) ^ (1/3 : ℝ) := by norm_num
        _ = (2 : ℝ) ^ ((3 : ℝ) * (1/3 : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
        _ = 2 := by norm_num
    apply Nat.ceil_le.mpr
    calc
      _ ≤ (8 * (s : ℝ)) ^ (1/3 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hXs (by norm_num)
      _ = 2 * (s : ℝ) ^ (1/3 : ℝ) := by rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), h8]
      _ ≤ 2 * (cubeWidth s : ℝ) := by gcongr; exact Nat.le_ceil _
      _ = _ := by norm_num

  /- Two forward windows of their own natural cube-root widths cover a block
  of width `cubeWidth X` anywhere in the upper half of `[0, X]`. -/
  have cubeRootBlockOfForwardWindows (P : ℕ → Prop) [DecidablePred P]
      {X s N : ℕ} {η C : ℝ} (hX : 2 ≤ X) (hs : X / 2 ≤ s) (hNs : N ≤ s)
      (hend : s + cubeWidth X ≤ X) (hη : η ≤ 1) (hC : 0 ≤ C)
      (hforward : ∀ y : ℕ, N ≤ y → (((Icc y (y + cubeWidth y)).filter P).card : ℝ)
        ≤ C * (cubeWidth y : ℝ) ^ (1 - η)) :
      (((Icc s (s + cubeWidth X)).filter P).card : ℝ) ≤ (2 * C) * (cubeWidth X : ℝ) ^ (1 - η) := by
    let block := fun y : ℕ => (Icc y (y + cubeWidth y)).filter P
    let t := s + cubeWidth s
    have hsmall := cubeWidth_mono (show s ≤ X by omega)
    have ht : t ≤ X := by dsimp [t]; omega
    have hst : s ≤ t := Nat.le_add_right ..
    have hlarge := cubeWidth_upperHalf hX hs
    have hnext := cubeWidth_mono hst
    have hcover : (Icc s (s + cubeWidth X)).filter P ⊆ block s ∪ block t := by
      intro n hn
      obtain ⟨hin, hp⟩ := mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hin
      apply mem_union.mpr
      by_cases hnt : n ≤ t
      · exact Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, hnt⟩, hp⟩)
      · refine Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, hp⟩)
        dsimp [t] at *; omega
    have hloose (y : ℕ) (hy : N ≤ y) (hyX : y ≤ X) :
        ((block y).card : ℝ) ≤ C * (cubeWidth X : ℝ) ^ (1 - η) :=
      (hforward y hy).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast cubeWidth_mono hyX) (by linarith)) hC)
    have hsum : ((Icc s (s + cubeWidth X)).filter P).card ≤ (block s).card + (block t).card :=
      (card_le_card hcover).trans (card_union_le _ _)
    calc
      _ ≤ ((block s).card : ℝ) + ((block t).card : ℝ) := by exact_mod_cast hsum
      _ ≤ _ := by linarith [hloose s hNs (by omega), hloose t (hNs.trans hst) ht]

  /- A single power-saving estimate on the natural cube-root forward windows
  suffices for every square-root-or-longer backward window in the upper half.
  Both the implied constant and the saving exponent are uniform in `X,H`. -/
  have upperHalfWindowOfForwardCubeRoots (P : ℕ → Prop) [DecidablePred P]
      {X H N : ℕ} {η C : ℝ} (hX : 2 ≤ X) (hN : 2 * N ≤ X) (hhalf : 2 * H ≤ X)
      (hlength : (X : ℝ) ^ (1/2 : ℝ) ≤ (H : ℝ)) (hη : 0 ≤ η) (hη' : η ≤ 1) (hC : 0 ≤ C)
      (hforward : ∀ y : ℕ, N ≤ y → (((Icc y (y + cubeWidth y)).filter P).card : ℝ)
        ≤ C * (cubeWidth y : ℝ) ^ (1 - η)) :
      (((Icc (X - H) X).filter P).card : ℝ) ≤ (4 * C) * (H : ℝ) ^ (1 - (1/3 : ℝ) * η) := by
    rw [show 4 * C = 2 * (2 * C) by ring]
    apply upperHalfWindowOfCubeRootBlocks P (by omega) hhalf hlength hη (by positivity)
    intro s hs hend
    exact cubeRootBlockOfForwardWindows P hX hs (by omega : N ≤ s) hend hη' hC hforward

  /- A global power saving and an upper bound on the difference between the
  local count and its scaled global count give a power saving in a cube-root
  window. The two arithmetic estimates can have independent thresholds. -/
  have forwardCubeRootsOfDiscrepancy (P : ℕ → Prop)
      {δ η C D : ℝ} {Nglob Nloc : ℕ}
      (hδ : 0 < δ) (hη : 0 < η) (hη' : η < 1) (hC : 0 < C) (hD : 0 ≤ D)
      (globalBound : ∀ y : ℕ, Nglob ≤ y →
        (((range (2*y+1)).filter P).card : ℝ) ≤ D * (2*(y:ℝ))^(1-δ))
      (localDiscrepancy : ∀ y : ℕ, Nloc ≤ y →
        let B := ⌊(y:ℝ)^(1/3:ℝ)⌋₊
        (((Icc y (y+B)).filter P).card : ℝ) ≤
          C*(B:ℝ)^(1-η) + ((B:ℝ)/(y:ℝ))*(((range (2*y+1)).filter P).card : ℝ)) :
      ∃ ρ K : ℝ, 0 < ρ ∧ ρ < 1/3 ∧ 0 < K ∧ ∃ N : ℕ, ∀ y : ℕ, N ≤ y →
        (((Icc y (y+⌊(y:ℝ)^(1/3:ℝ)⌋₊)).filter P).card : ℝ) ≤
          K*(y:ℝ)^((1/3:ℝ)-ρ) := by
    classical
    let ρ := min (η/3) δ
    have hρ : 0 < ρ := lt_min (by linarith) hδ
    have hρη : ρ ≤ η/3 := min_le_left ..
    have hρδ : ρ ≤ δ := min_le_right ..
    let E := D * (2:ℝ)^(1-δ)
    have hE : 0 ≤ E := mul_nonneg hD (by positivity)
    refine ⟨ρ, C+E, hρ, by linarith, by linarith, max 1 (max Nglob Nloc), ?_⟩
    intro y hy
    have hy1 : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
    have hypos : (0:ℝ) < y := by linarith
    let B := ⌊(y:ℝ)^(1/3:ℝ)⌋₊
    have hB : (B:ℝ) ≤ (y:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
    have hlocal : (B:ℝ)^(1-η) ≤ (y:ℝ)^((1/3:ℝ)-ρ) := calc
      _ ≤ ((y:ℝ)^(1/3:ℝ))^(1-η) := Real.rpow_le_rpow (by positivity) hB (by linarith)
      _ = (y:ℝ)^((1/3:ℝ)*(1-η)) := (Real.rpow_mul hypos.le ..).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
    have scale : ((y:ℝ)^(1/3:ℝ) / y) * (y:ℝ)^(1-δ) =
        (y:ℝ)^((1/3:ℝ)-δ) := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hypos]
      apply (div_eq_iff hypos.ne').mpr
      rw [← Real.rpow_add_one hypos.ne']
      congr 1
      ring
    have hglobal := globalBound y (by omega)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hypos.le, ← mul_assoc] at hglobal
    have hmean : ((B:ℝ)/(y:ℝ)) * (((range (2*y+1)).filter P).card : ℝ) ≤
        E*(y:ℝ)^((1/3:ℝ)-ρ) := calc
      _ ≤ ((y:ℝ)^(1/3:ℝ)/y)*(E*(y:ℝ)^(1-δ)) :=
        mul_le_mul (div_le_div_of_nonneg_right hB hypos.le) hglobal (by positivity) (by positivity)
      _ = E*((y:ℝ)^((1/3:ℝ)-δ)) := by rw [← scale]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)) hE
    exact (localDiscrepancy y (by omega)).trans (by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hlocal hC.le) hmean)

  let P := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n
  letI : DecidablePred P := Classical.decPred P
  have eqFilter (S : Finset ℕ) : S.filter P = S.filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p))) := by
    ext n
    simp only [mem_filter, P, and_congr_right_iff]
    intro _ _ _
    constructor
    · intro hn p hp hpair
      have := mem_range.mp hp
      exact hn ⟨p, n-p, hpair.1, hpair.2, by omega⟩
    · intro hn hrepresentation
      obtain ⟨p,q,hp,hq,hpq⟩ := hrepresentation
      exact hn p (mem_range.mpr (by omega)) ⟨hp, by rwa [show n-p=q by omega]⟩
  obtain ⟨δ,D,hδ,hδlt,hD,N₁,hglob⟩ := h₁
  obtain ⟨η,C,hη,hηlt,hC,N₂,hloc⟩ := h₂
  obtain ⟨ρ,K,hρ,hρlt,hK,N,hpaper⟩ := forwardCubeRootsOfDiscrepancy P
    (Nglob := N₁) (Nloc := N₂) hδ hη hηlt hC hD.le
    (fun y hy => by rw [eqFilter]; exact hglob y hy)
    (fun y hy => by dsimp only; rw [eqFilter, eqFilter]; exact hloc y hy)
  clear forwardCubeRootsOfDiscrepancy hloc
  -- The upper endpoint changes by at most one when rounding the width upwards.
  have hforward (y : ℕ) (hy : max 1 N ≤ y) :
      (((Icc y (y + cubeWidth y)).filter P).card : ℝ) ≤
        (K+1) * (cubeWidth y : ℝ) ^ (1-3*ρ) := by
    let t := (y : ℝ) ^ (1/3 : ℝ)
    have hy1 : 1 ≤ y := (le_max_left ..).trans hy
    have ht : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast hy1) (by norm_num)
    have hc : cubeWidth y ≤ ⌊t⌋₊ + 1 :=
      Nat.ceil_le.mpr (by exact_mod_cast (Nat.lt_floor_add_one t).le)
    have cover : (Icc y (y + cubeWidth y)).filter P ⊆
        insert (y + cubeWidth y) ((Icc y (y + ⌊t⌋₊)).filter P) := by
      intro n hn
      obtain ⟨hnI,hbad⟩ := mem_filter.mp hn
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hnI
      by_cases heq : n = y + cubeWidth y
      · exact mem_insert.mpr (Or.inl heq)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo,by omega⟩,hbad⟩))
    have hcount := (card_le_card cover).trans (card_insert_le ..)
    have he : 0 ≤ 1-3*ρ := by linarith only [hρlt]
    have htB : t ≤ (cubeWidth y : ℝ) := Nat.le_ceil _
    have hpow : (y : ℝ) ^ ((1/3 : ℝ) - ρ) ≤ (cubeWidth y : ℝ) ^ (1-3*ρ) := by
      rw [show (1/3 : ℝ)-ρ = (1/3 : ℝ)*(1-3*ρ) by ring, Real.rpow_mul (Nat.cast_nonneg y)]
      exact Real.rpow_le_rpow (by positivity) htB he
    have hone := Real.one_le_rpow (ht.trans htB) he
    have hb := hpaper y ((le_max_right ..).trans hy)
    calc
      _ ≤ (((Icc y (y + ⌊t⌋₊)).filter P).card : ℝ) + 1 := by exact_mod_cast hcount
      _ ≤ K * (cubeWidth y : ℝ) ^ (1-3*ρ) + 1 := by
        linarith only [hb.trans (mul_le_mul_of_nonneg_left hpow hK.le)]
      _ ≤ _ := by rw [add_mul, one_mul]; linarith only [hone]
  clear hpaper
  let d := min ρ δ
  let G := D * (4 : ℝ) ^ (1-δ)
  let M := max N₁ (2 * max 1 N)
  intro ε _
  refine ⟨d, max (4*(K+1)) G, lt_min hρ hδ, (min_le_right ..).trans_lt hδlt,
    lt_of_lt_of_le (by positivity : 0 < 4*(K+1)) (le_max_left ..), M, ?_⟩
  intro X H hMX hHX _ hroot
  have hXN : 2 * max 1 N ≤ X := (le_max_right ..).trans hMX
  have hX2 : 2 ≤ X := by omega
  have hH : (1 : ℝ) ≤ H :=
    (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num : (0:ℝ) ≤ 1/2)).trans hroot
  have incl : (Icc (X-H) X).filter (fun n => 4 ≤ n ∧ Even n ∧
        ∀ p ∈ range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p))) ⊆
      (Icc (X-H) X).filter P := by
    exact (eqFilter _).symm.subset
  apply (Nat.cast_le.mpr (card_le_card incl)).trans
  by_cases half : 2*H ≤ X
  · have bound := upperHalfWindowOfForwardCubeRoots P hX2 hXN half hroot
      (by linarith only [hρ] : 0 ≤ 3*ρ) (by linarith only [hρlt] : 3*ρ ≤ 1)
      (by linarith only [hK] : 0 ≤ K+1) hforward
    have expLe : 1 - (1/3 : ℝ) * (3*ρ) ≤ 1-d := by
      have := min_le_left ρ δ; dsimp [d]; linarith only [this]
    exact bound.trans (mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_le hH expLe)
      (by positivity) (le_trans (by positivity : 0 ≤ 4*(K+1)) (le_max_left ..)))
  · have subset : (Icc (X-H) X).filter P ⊆ (range (2*X+1)).filter P := by
      intro n hn
      have hnX := (mem_Icc.mp (mem_filter.mp hn).1).2
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hn).2⟩
    have hXH : 2*(X:ℝ) ≤ 4*(H:ℝ) := by exact_mod_cast (show 2*X ≤ 4*H by omega)
    have expLe : 1-δ ≤ 1-d := sub_le_sub_left (min_le_right ..) 1
    calc
      _ ≤ (((range (2*X+1)).filter P).card : ℝ) := by exact_mod_cast card_le_card subset
      _ ≤ D * (2*(X:ℝ))^(1-δ) := by
        rw [eqFilter]; exact hglob X ((le_max_left ..).trans hMX)
      _ ≤ D * (4*(H:ℝ))^(1-δ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hXH (by linarith only [hδlt])) hD.le
      _ = G * (H:ℝ)^(1-δ) := by rw [Real.mul_rpow (by norm_num) (by positivity)]; dsimp [G]; ring
      _ ≤ _ := mul_le_mul (le_max_right ..) (Real.rpow_le_rpow_of_exponent_le hH expLe)
        (by positivity) (le_trans (by positivity : 0 ≤ 4*(K+1)) (le_max_left ..))
