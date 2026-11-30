import Mathlib

/-! # 任务 317eb27290fc2351737e7626 的最终形式

子题 4：remainder n ∩ inner n = shellLo n ∪ shellHi n 最终成立（阈值 N = 2^128）。

本文件自包含（只依赖 Mathlib）：把冻结命题中的 13 个局部定义用文件内 def 复现，
证明 remainder ∩ inner 按 q 阈值 A5 = 向下取整 n^(1/5) 分成 shellLo / shellHi 两段，
最后 change 到冻结原文。

主要内容：
* 半径算术与包含关系：Q1 ≥ 1、n^(1/6) ≤ 256 Q1、arcs ⊆ lowWideArcs、remainder = wideArcs 减去 lowWideArcs；
* 有理数分离（Farey 行列式界）：约分分数不同则距离 ≥ 1/(q q')；
* 分离引理：q 在 (Q n, Q1 n] 的 inner 弧段与低模宽带不交（判据 hsep）；
* 渐近：n ≥ 2^64 时 hsep 成立；n ≥ 2^128 时 Q n ≤ 向下取整 n^(1/5) ≤ Q1 n；
* 结论：∃ N, 对所有 n ≥ N，remainder n ∩ inner n = shellLo n ∪ shellHi n。
-/

namespace GoldbachCut317

noncomputable section

/-- Q n = (log2 (n+2))^2。 -/
def Q (n : ℕ) : ℕ := Nat.log 2 (n + 2) ^ 2

/-- 主弧集：q ≤ Q n、半径 Q n/(q n) 的约分圆弧之并。 -/
def arcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- Q1 n = 向下取整 n^(1/3)。 -/
def Q₁ (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊

/-- H n = 256 Q1(n) Q(n)。 -/
def H (n : ℕ) : ℕ := 256 * Q₁ n * Q n

/-- 宽弧集：q ≤ Q1 n、半径 H n/(q n)。 -/
def wideArcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- 低模宽带：q ≤ Q n、半径 H n/(q n)。 -/
def lowWideArcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- lowPart = lowWideArcs 减去 arcs。 -/
def lowPart (n : ℕ) : Set ℝ := lowWideArcs n \ arcs n

/-- remainder = (wideArcs 减去 arcs) 再减去 lowPart。 -/
def remainder (n : ℕ) : Set ℝ := (wideArcs n \ arcs n) \ lowPart n

/-- inner 半径的分子 W(n) = Q(n) n^(1/6)。 -/
def Wcut (n : ℕ) : ℝ := (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)

/-- inner：q ≤ Q1 n、半径 Q n n^(1/6)/(q n) 的约分圆弧之并。 -/
def inner (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- inner 弧段的纯径向部分。 -/
def innerPiece (n q a : ℕ) : Set ℝ :=
  {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤
    (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- 按 q 阈值切分 inner 的阈值 A5 n = 向下取整 n^(1/5)。 -/
def A5 (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊

/-- 模型区壳层：Q n < q ≤ A 的高模 inner 弧之并。 -/
def shellLo (n A : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, Q n < q ∧ q ≤ A ∧ 1 ≤ q ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ Wcut n / ((q : ℝ) * (n : ℝ))}

/-- 大筛区壳层：A < q ≤ Q1 n 的高模 inner 弧之并。 -/
def shellHi (n A : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, A < q ∧ q ≤ Q₁ n ∧ 1 ≤ q ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ Wcut n / ((q : ℝ) * (n : ℝ))}

/-- Q n ≥ 1（对任意 n）。 -/
theorem one_le_Q (n : ℕ) : 1 ≤ Q n := by
  unfold Q
  have h : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by decide : 1 < 2) (by omega)
  simpa using Nat.pow_le_pow_left h 2



theorem one_le_Q₁ {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Q₁ n := by
  apply Nat.le_floor
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc (1 : ℝ) = (1 : ℝ) ^ (1 / 3 : ℝ) := (Real.one_rpow _).symm
    _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow zero_le_one hn1 (by norm_num)


theorem rpow_sixth_le_256_Q₁ {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / 6 : ℝ) ≤ 256 * (Q₁ n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsix : (n : ℝ) ^ (1 / 6 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hfloor : (n : ℝ) ^ (1 / 3 : ℝ) < (Q₁ n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hge : (1 : ℝ) ≤ (Q₁ n : ℝ) := by exact_mod_cast one_le_Q₁ hn
  linarith


theorem H_cast (n : ℕ) : (H n : ℝ) = 256 * (Q₁ n : ℝ) * (Q n : ℝ) := by
  unfold H
  push_cast
  ring


theorem inner_num_le_H {n : ℕ} (hn : 1 ≤ n) :
    (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) ≤ (H n : ℝ) := by
  have h256 := rpow_sixth_le_256_Q₁ hn
  have hQn : (0 : ℝ) ≤ (Q n : ℝ) := Nat.cast_nonneg _
  rw [H_cast]
  nlinarith



theorem arcs_subset_lowWideArcs {n : ℕ} (hn : 1 ≤ n) : arcs n ⊆ lowWideArcs n := by
  rintro t ⟨q, a, h1, hQ, ha, hc, hrad⟩
  refine ⟨q, a, h1, hQ, ha, hc, ?_⟩
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast h1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hH : (Q n : ℝ) ≤ (H n : ℝ) := by
    have hQ1 : (1 : ℝ) ≤ (Q₁ n : ℝ) := by exact_mod_cast one_le_Q₁ hn
    have hQn : (0 : ℝ) ≤ (Q n : ℝ) := Nat.cast_nonneg _
    rw [H_cast]
    nlinarith
  exact le_trans hrad (div_le_div_of_nonneg_right hH (le_of_lt (mul_pos hq hn0)))


theorem remainder_eq {n : ℕ} (hn : 1 ≤ n) : remainder n = wideArcs n \ lowWideArcs n := by
  have hAL : arcs n ⊆ lowWideArcs n := arcs_subset_lowWideArcs hn
  ext t
  constructor
  · rintro ⟨⟨htW, htA⟩, htLP⟩
    refine ⟨htW, ?_⟩
    intro htL
    exact htLP ⟨htL, htA⟩
  · rintro ⟨htW, htL⟩
    refine ⟨⟨htW, ?_⟩, ?_⟩
    · intro htA
      exact htL (hAL htA)
    · rintro ⟨htL', _⟩
      exact htL htL'



theorem innerPiece_subset_inner {n q a : ℕ} (h1 : 1 ≤ q) (hq : q ≤ Q₁ n) (ha : a ≤ q)
    (hc : Nat.Coprime a q) : innerPiece n q a ⊆ inner n :=
  fun _ ht => ⟨q, a, h1, hq, ha, hc, ht⟩


theorem innerPiece_subset_wideArcs {n q a : ℕ} (hn : 1 ≤ n) (h1 : 1 ≤ q) (hq : q ≤ Q₁ n)
    (ha : a ≤ q) (hc : Nat.Coprime a q) : innerPiece n q a ⊆ wideArcs n := by
  intro t ht
  refine ⟨q, a, h1, hq, ha, hc, ?_⟩
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast h1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact le_trans ht (div_le_div_of_nonneg_right (inner_num_le_H hn) (le_of_lt (mul_pos hq0 hn0)))


theorem innerPiece_subset_lowWideArcs {n q a : ℕ} (hn : 1 ≤ n) (h1 : 1 ≤ q) (hq : q ≤ Q n)
    (ha : a ≤ q) (hc : Nat.Coprime a q) : innerPiece n q a ⊆ lowWideArcs n := by
  intro t ht
  refine ⟨q, a, h1, hq, ha, hc, ?_⟩
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast h1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact le_trans ht (div_le_div_of_nonneg_right (inner_num_le_H hn) (le_of_lt (mul_pos hq0 hn0)))



theorem coprime_frac_inj {a q a' q' : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (haq : Nat.Coprime a q) (ha'q' : Nat.Coprime a' q')
    (heq : (a : ℝ) / (q : ℝ) = (a' : ℝ) / (q' : ℝ)) : (a, q) = (a', q') := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hq'Z : (0 : ℤ) < (q' : ℤ) := by exact_mod_cast hq'
  have hcopZ : Nat.Coprime ((a : ℤ).natAbs) ((q : ℤ).natAbs) := by
    simpa using haq
  have hcopZ' : Nat.Coprime ((a' : ℤ).natAbs) ((q' : ℤ).natAbs) := by
    simpa using ha'q'
  have heqQ : ((a : ℚ) / (q : ℚ)) = (a' : ℚ) / (q' : ℚ) := by
    have h1 : ((a : ℚ) / (q : ℚ) : ℝ) = ((a' : ℚ) / (q' : ℚ) : ℝ) := by
      push_cast
      exact heq
    exact_mod_cast h1
  have hdiv : ((a : ℤ) : ℚ) / ((q : ℤ) : ℚ) = ((a' : ℤ) : ℚ) / ((q' : ℤ) : ℚ) := by
    push_cast
    exact heqQ
  have hres := Rat.div_int_inj hqZ hq'Z hcopZ hcopZ' hdiv
  have h1 : a = a' := by exact_mod_cast hres.1
  have h2 : q = q' := by exact_mod_cast hres.2
  rw [h1, h2]


theorem one_div_mul_le_abs_rat_sub_rat (a q a' q' : ℕ) (hq : 0 < q) (hq' : 0 < q')
    (haq : Nat.Coprime a q) (ha'q' : Nat.Coprime a' q') (hne : (a, q) ≠ (a', q')) :
    1 / ((q : ℝ) * (q' : ℝ)) ≤ |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)| := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq'R : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
  have hden : (0 : ℝ) < (q : ℝ) * (q' : ℝ) := mul_pos hqR hq'R
  set N : ℤ := (a : ℤ) * (q' : ℤ) - (a' : ℤ) * (q : ℤ) with hN
  have hNne : N ≠ 0 := by
    intro h0
    have heqZ : (a : ℤ) * (q' : ℤ) = (a' : ℤ) * (q : ℤ) := by
      have h1 : (a : ℤ) * (q' : ℤ) - (a' : ℤ) * (q : ℤ) = 0 := h0
      linarith
    have heqNat : a * q' = a' * q := by exact_mod_cast heqZ
    have hdvd : q ∣ q' := by
      have hqa : q ∣ a * q' := ⟨a', by rw [heqNat, mul_comm]⟩
      exact haq.symm.dvd_of_dvd_mul_left hqa
    have hdvd' : q' ∣ q := by
      have hqa' : q' ∣ a' * q := by
        rw [← heqNat]
        exact ⟨a, mul_comm a q'⟩
      exact ha'q'.symm.dvd_of_dvd_mul_left hqa'
    have hqq' : q = q' := Nat.dvd_antisymm hdvd hdvd'
    have haa' : a = a' := by
      rw [hqq'] at heqNat
      exact Nat.mul_right_cancel hq' heqNat
    exact hne (by rw [haa', hqq'])
  have hidentity : (a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)
      = (N : ℝ) / ((q : ℝ) * (q' : ℝ)) := by
    rw [hN]
    push_cast
    field_simp
  rw [hidentity, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right (by
    rw [← Int.cast_abs]
    have h1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hNne
    exact_mod_cast h1) (le_of_lt hden)




theorem remainder_inter_inner_subset_iUnion_innerPiece {n : ℕ} (hn : 1 ≤ n) :
    remainder n ∩ inner n ⊆
      ⋃ q ∈ Finset.Icc (Q n + 1) (Q₁ n),
        ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          innerPiece n q a := by
  rintro t ⟨htRem, htInner⟩
  have htA : t ∉ arcs n := htRem.1.2
  have htL : t ∉ lowWideArcs n := fun hL => htRem.2 ⟨hL, htA⟩
  rw [inner] at htInner
  obtain ⟨q, a, h1, hq, ha, hc, ht⟩ := htInner
  have hqQ : Q n + 1 ≤ q := by
    have hgt : Q n < q := by
      by_contra hle
      exact htL (innerPiece_subset_lowWideArcs hn h1 (Nat.le_of_not_lt hle) ha hc ht)
    omega
  refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨?_, Set.mem_iUnion.mpr
    ⟨a, Set.mem_iUnion.mpr ⟨?_, ht⟩⟩⟩⟩
  · exact Finset.mem_Icc.mpr ⟨hqQ, hq⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha), hc⟩




theorem innerPiece_disjoint_lowWideArcs {n q a : ℕ} (hn : 1 ≤ n) (hQ : Q n < q)
    (hQ₁ : q ≤ Q₁ n) (hc : Nat.Coprime a q)
    (hsep : (Q n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ)
      + 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) < (n : ℝ)) :
    Disjoint (innerPiece n q a) (lowWideArcs n) := by
  rw [Set.disjoint_left]
  intro t htI htL
  rw [innerPiece] at htI
  rw [lowWideArcs] at htL
  obtain ⟨q', a', h1', hQ', ha', hc', hrad'⟩ := htL
  have hqpos : 0 < q := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hq'R : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast h1'
  have hne : (a, q) ≠ (a', q') := by
    rintro h
    have hq : q = q' := (Prod.mk.injEq a q a' q').mp h |>.2
    omega
  have hfarey := one_div_mul_le_abs_rat_sub_rat a q a' q' hqpos h1' hc hc' hne
  have htri : |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)|
      ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))
        + (H n : ℝ) / ((q' : ℝ) * (n : ℝ)) := by
    calc |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)|
        = |(((a : ℝ) / (q : ℝ) - t) + (t - (a' : ℝ) / (q' : ℝ)))| := by ring_nf
      _ ≤ |(a : ℝ) / (q : ℝ) - t| + |t - (a' : ℝ) / (q' : ℝ)| := abs_add_le _ _
      _ = |t - (a : ℝ) / (q : ℝ)| + |t - (a' : ℝ) / (q' : ℝ)| := by
            rw [abs_sub_comm ((a : ℝ) / (q : ℝ)) t]
      _ ≤ _ := add_le_add htI hrad'
  have hbound : 1 / ((q : ℝ) * (q' : ℝ))
      ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))
        + (H n : ℝ) / ((q' : ℝ) * (n : ℝ)) := le_trans hfarey htri
  have hdenpos : (0 : ℝ) < (q : ℝ) * (q' : ℝ) := mul_pos hqR hq'R
  have hpos : (0 : ℝ) < ((q : ℝ) * (q' : ℝ)) * (n : ℝ) := mul_pos hdenpos hnR
  have hmul := mul_le_mul_of_nonneg_right hbound (le_of_lt hpos)
  have hleft : 1 / ((q : ℝ) * (q' : ℝ)) * (((q : ℝ) * (q' : ℝ)) * (n : ℝ)) = (n : ℝ) := by
    field_simp
  have hright : ((Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))
      + (H n : ℝ) / ((q' : ℝ) * (n : ℝ))) * (((q : ℝ) * (q' : ℝ)) * (n : ℝ))
      = (q' : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
        + 256 * (Q₁ n : ℝ) * (Q n : ℝ) * (q : ℝ) := by
    rw [H_cast]
    field_simp
  have hn_le : (n : ℝ) ≤ (q' : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
      + 256 * (Q₁ n : ℝ) * (Q n : ℝ) * (q : ℝ) := by
    calc (n : ℝ) = 1 / ((q : ℝ) * (q' : ℝ)) * (((q : ℝ) * (q' : ℝ)) * (n : ℝ)) :=
          hleft.symm
      _ ≤ ((Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))
            + (H n : ℝ) / ((q' : ℝ) * (n : ℝ))) * (((q : ℝ) * (q' : ℝ)) * (n : ℝ)) := hmul
      _ = (q' : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
            + 256 * (Q₁ n : ℝ) * (Q n : ℝ) * (q : ℝ) := hright
  have hq'Q : (q' : ℝ) ≤ (Q n : ℝ) := by exact_mod_cast hQ'
  have hqQ₁ : (q : ℝ) ≤ (Q₁ n : ℝ) := by exact_mod_cast hQ₁
  have hQn0 : (0 : ℝ) ≤ (Q n : ℝ) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hQ₁0 : (0 : ℝ) ≤ (Q₁ n : ℝ) := Nat.cast_nonneg _
  have hb1 : (q' : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
      ≤ (Q n : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
    have hstep : (q' : ℝ) * (Q n : ℝ) ≤ (Q n : ℝ) * (Q n : ℝ) :=
      mul_le_mul_of_nonneg_right hq'Q hQn0
    calc (q' : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
        = ((q' : ℝ) * (Q n : ℝ)) * (n : ℝ) ^ (1 / 6 : ℝ) := by ring
      _ ≤ ((Q n : ℝ) * (Q n : ℝ)) * (n : ℝ) ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right hstep hr0
      _ = (Q n : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by ring
  have hb2 : 256 * (Q₁ n : ℝ) * (Q n : ℝ) * (q : ℝ)
      ≤ 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) := by
    have hqQ₁' : (Q₁ n : ℝ) * (q : ℝ) ≤ (Q₁ n : ℝ) * (Q₁ n : ℝ) :=
      mul_le_mul_of_nonneg_left hqQ₁ hQ₁0
    calc 256 * (Q₁ n : ℝ) * (Q n : ℝ) * (q : ℝ)
        = (256 * (Q n : ℝ)) * ((Q₁ n : ℝ) * (q : ℝ)) := by ring
      _ ≤ (256 * (Q n : ℝ)) * ((Q₁ n : ℝ) * (Q₁ n : ℝ)) :=
          mul_le_mul_of_nonneg_left hqQ₁' (by positivity)
      _ = 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) := by ring
  have hsep' : (Q n : ℝ) * (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
      + 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) < (n : ℝ) := by
    simpa only [pow_two] using hsep
  linarith [hn_le, hb1, hb2, hsep']


theorem pow_succ_six_le_two_mul_pow_six (L : ℕ) (hL : 64 ≤ L) :
    (L + 1) ^ 6 ≤ 2 * L ^ 6 := by
  have hpow : (L + 1) ^ 6 =
      L ^ 6 + 6 * L ^ 5 + 15 * L ^ 4 + 20 * L ^ 3 + 15 * L ^ 2 + 6 * L + 1 := by ring
  rw [hpow]
  have h5 : L ^ 4 ≤ L ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : L ^ 3 ≤ L ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : L ^ 1 ≤ L ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : 1 ≤ L ^ 5 := Nat.one_le_pow 5 L (by omega)
  have hsum : 6 * L ^ 5 + 15 * L ^ 4 + 20 * L ^ 3 + 15 * L ^ 2 + 6 * L + 1 ≤ 63 * L ^ 5 := by
    nlinarith [h5, h4, h3, h2, h1]
  have h63 : 63 * L ^ 5 ≤ L * L ^ 5 := by
    have h : 63 ≤ L := by omega
    simpa using Nat.mul_le_mul_right (L ^ 5) h
  have hL6 : L * L ^ 5 = L ^ 6 := by ring
  linarith [hsum, h63, hL6]


theorem pow_mul_pow_six_le_pow (L : ℕ) (hL : 64 ≤ L) :
    2 ^ 28 * L ^ 6 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have hstep : (L + 1) ^ 6 ≤ 2 * L ^ 6 := pow_succ_six_le_two_mul_pow_six L (by omega)
    calc 2 ^ 28 * (L + 1) ^ 6 ≤ 2 ^ 28 * (2 * L ^ 6) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (2 ^ 28 * L ^ 6) := by ring
      _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (L + 1) := by ring


theorem pow_log_six_mul_le (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    2 ^ 27 * (Nat.log 2 (n + 2)) ^ 6 ≤ n := by
  set L : ℕ := Nat.log 2 (n + 2) with hLdef
  have hL : 64 ≤ L := by
    rw [hLdef]
    apply Nat.le_log_of_pow_le (by norm_num)
    omega
  have hpow : 2 ^ 28 * L ^ 6 ≤ 2 ^ L := pow_mul_pow_six_le_pow L hL
  have hlog : 2 ^ L ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have h1 : 2 ^ 28 * L ^ 6 ≤ n + 2 := le_trans hpow hlog
  have hn2 : n + 2 ≤ 2 * n := by omega
  have h2 : 2 * (2 ^ 27 * L ^ 6) ≤ 2 * n := by
    calc 2 * (2 ^ 27 * L ^ 6) = 2 ^ 28 * L ^ 6 := by ring
      _ ≤ n + 2 := h1
      _ ≤ 2 * n := hn2
  exact Nat.le_of_mul_le_mul_left h2 (by norm_num)


theorem Q_le_rpow_third_div (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    (Q n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) / 512 := by
  have hpoly := pow_log_six_mul_le n hn
  set L : ℕ := Nat.log 2 (n + 2) with hLdef
  have hcast : (2 : ℝ) ^ 27 * (L : ℝ) ^ 6 ≤ (n : ℝ) := by
    exact_mod_cast hpoly
  have hcube : (512 * (L : ℝ) ^ 2) ^ 3 ≤ (n : ℝ) := by
    have hid : (512 * (L : ℝ) ^ 2) ^ 3 = (2 : ℝ) ^ 27 * (L : ℝ) ^ 6 := by ring
    rw [hid]
    exact hcast
  have h512L2 : 512 * (L : ℝ) ^ 2 = ((512 * (L : ℝ) ^ 2) ^ 3) ^ (1 / 3 : ℝ) := by
    rw [show ((512 * (L : ℝ) ^ 2) ^ 3 : ℝ) = (512 * (L : ℝ) ^ 2) ^ (3 : ℝ) from
        (Real.rpow_natCast _ 3).symm,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 512 * (L : ℝ) ^ 2)]
    norm_num
  have h512 : 512 * (L : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [h512L2]
    exact Real.rpow_le_rpow (by positivity) hcube (by norm_num)
  have hQ : (Q n : ℝ) = (L : ℝ) ^ 2 := by
    rw [Q, ← hLdef]
    push_cast
    ring
  rw [hQ]
  linarith


theorem Q_le_rpow_third (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    (Q n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have h1 : (0 : ℕ) < n := by omega
    exact_mod_cast h1
  have hpos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have h := Q_le_rpow_third_div n hn
  linarith


theorem Q₁_le_rpow_third (n : ℕ) : (Q₁ n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
  unfold Q₁
  exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)


theorem two_le_rpow_sixth (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    (2 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
  have h64 : (64 : ℝ) ≤ (n : ℝ) := by
    have h1 : (64 : ℕ) ≤ n := le_trans (by norm_num) hn
    exact_mod_cast h1
  have h2 : (2 : ℝ) = (64 : ℝ) ^ (1 / 6 : ℝ) := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h2]
  exact Real.rpow_le_rpow (by norm_num) h64 (by norm_num)


theorem rpow_five_sixth_lt_half (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    (n : ℝ) ^ (5 / 6 : ℝ) < (n : ℝ) / 2 := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h : (n : ℝ) ^ (5 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hnpos]
    norm_num
  have h16 : (2 : ℝ) < (n : ℝ) ^ (1 / 6 : ℝ) := by
    rcases lt_or_eq_of_le (two_le_rpow_sixth n hn) with hlt | heq
    · exact hlt
    · exfalso
      have hx6 : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos)]
        norm_num
      rw [← heq] at hx6
      norm_num at hx6
      have h64n : (64 : ℕ) = n := by exact_mod_cast hx6
      have hlt : (64 : ℕ) < 2 ^ 64 := by norm_num
      omega
  have h56pos : (0 : ℝ) < (n : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have step : (n : ℝ) ^ (5 / 6 : ℝ) * 2 < (n : ℝ) ^ (5 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
    have hh := mul_lt_mul_of_pos_left h16 h56pos
    simpa [mul_comm] using hh
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith [step, h]


theorem Q_sq_mul_rpow_sixth_lt (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    (Q n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) < (n : ℝ) / 2 := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hQ : (Q n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Q_le_rpow_third n hn
  have hsq : (Q n : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 2
  have hthird : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos)]
    norm_num
  have hproduct : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hnpos]
    norm_num
  have hmono : (Q n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) ≤ (n : ℝ) ^ (5 / 6 : ℝ) := by
    calc (Q n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ)
        ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (le_of_lt hnpos) _)
      _ = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by rw [hthird]
      _ = (n : ℝ) ^ (5 / 6 : ℝ) := hproduct
  exact lt_of_le_of_lt hmono (rpow_five_sixth_lt_half n hn)


theorem const_mul_Q₁_sq_mul_Q_le (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) ≤ (n : ℝ) / 2 := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hQ₁ : (Q₁ n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Q₁_le_rpow_third n
  have hQ : (Q n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) / 512 := Q_le_rpow_third_div n hn
  have hQ₁0 : (0 : ℝ) ≤ (Q₁ n : ℝ) := Nat.cast_nonneg _
  have hthird : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos)]
    norm_num
  have hApos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hsq : (Q₁ n : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hQ₁0 hQ₁ 2
  have hbind : (Q₁ n : ℝ) ^ 2 * (Q n : ℝ)
      ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ) / 512) :=
    mul_le_mul hsq hQ (Nat.cast_nonneg _) (by positivity)
  have h256 : 256 * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ) / 512))
      = (n : ℝ) / 2 := by
    rw [hthird]
    have hmul : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hnpos]
      norm_num
    rw [show (n : ℝ) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ) / 512)
        = ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) / 512 from by ring, hmul]
    ring
  calc 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ)
      = 256 * ((Q₁ n : ℝ) ^ 2 * (Q n : ℝ)) := by ring
    _ ≤ 256 * (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ) / 512)) := by
        exact mul_le_mul_of_nonneg_left hbind (by norm_num)
    _ = (n : ℝ) / 2 := h256


theorem hsep_of_large (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    (Q n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ) + 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) < (n : ℝ) := by
  have h1 := Q_sq_mul_rpow_sixth_lt n hn
  have h2 := const_mul_Q₁_sq_mul_Q_le n hn
  linarith


/-! ## 按 q 阈值切分：A5 与 Q 的关系

这一节给出 Q n ≤ A5 n 的最终成立阈值（n ≥ 2^128）：核心是初等归纳 16 L^10 ≤ 2^L（L ≥ 128），
取 L = log2 (n+2) 得 Q n ≤ n^(1/5)。 -/

/-- A5 n ≤ Q1 n：n^(1/5) ≤ n^(1/3)，向下取整单调。 -/
theorem A5_le_Q₁ (n : ℕ) : A5 n ≤ Q₁ n := by
  unfold A5 Q₁
  apply Nat.le_floor
  have h1 : ((⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have h2 : (n : ℝ) ^ (1 / 5 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp
    · have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  linarith

/-- 初等幂不等式：L ≥ 16 时 (L+1)^10 ≤ 2 L^10（用 (L+1) ≤ (17/16) L 与 (17/16)^10 ≤ 2）。 -/
theorem pow_ten_succ_le_two_mul (L : ℕ) (hL : 16 ≤ L) : (L + 1) ^ 10 ≤ 2 * L ^ 10 := by
  have h16 : (16 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h1 : (L : ℝ) + 1 ≤ (17 / 16) * (L : ℝ) := by linarith
  have h2 : ((L : ℝ) + 1) ^ 10 ≤ ((17 / 16) * (L : ℝ)) ^ 10 :=
    pow_le_pow_left₀ (by positivity) h1 10
  have h3 : ((17 / 16 : ℝ) * (L : ℝ)) ^ 10 = (17 / 16 : ℝ) ^ 10 * (L : ℝ) ^ 10 := by ring
  have h4 : (17 / 16 : ℝ) ^ 10 ≤ 2 := by norm_num
  have hL0 : (0 : ℝ) ≤ (L : ℝ) ^ 10 := by positivity
  have h5 : ((L : ℝ) + 1) ^ 10 ≤ 2 * (L : ℝ) ^ 10 := by
    calc ((L : ℝ) + 1) ^ 10 ≤ ((17 / 16 : ℝ) * (L : ℝ)) ^ 10 := h2
      _ = (17 / 16 : ℝ) ^ 10 * (L : ℝ) ^ 10 := h3
      _ ≤ 2 * (L : ℝ) ^ 10 := by nlinarith [h4, hL0]
  have hcast : (((L + 1) ^ 10 : ℕ) : ℝ) ≤ ((2 * L ^ 10 : ℕ) : ℝ) := by
    push_cast
    exact h5
  exact_mod_cast hcast

/-- 阈值核心归纳：L ≥ 128 时 16 L^10 ≤ 2^L。 -/
theorem pow_mul_pow_ten_le_pow (L : ℕ) (hL : 128 ≤ L) : 16 * L ^ 10 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base =>
    have h128 : (128 : ℕ) = 2 ^ 7 := by norm_num
    have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [h128, h16, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  | succ L hL ih =>
    have hstep : (L + 1) ^ 10 ≤ 2 * L ^ 10 := pow_ten_succ_le_two_mul L (by omega)
    calc 16 * (L + 1) ^ 10 ≤ 16 * (2 * L ^ 10) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (16 * L ^ 10) := by ring
      _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (L + 1) := by ring

/-- n ≥ 2^128 时 2^3 (log2 (n+2))^10 ≤ n。 -/
theorem pow_log_ten_mul_le (n : ℕ) (hn : 2 ^ 128 ≤ n) :
    2 ^ 3 * (Nat.log 2 (n + 2)) ^ 10 ≤ n := by
  set L : ℕ := Nat.log 2 (n + 2) with hLdef
  have hL : 128 ≤ L := by
    rw [hLdef]
    apply Nat.le_log_of_pow_le (by norm_num)
    exact le_trans hn (le_trans (Nat.le_succ n) (Nat.le_succ (n + 1)))
  have hpow : 16 * L ^ 10 ≤ 2 ^ L := pow_mul_pow_ten_le_pow L hL
  have hlog : 2 ^ L ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have h1 : 16 * L ^ 10 ≤ n + 2 := le_trans hpow hlog
  have hn2 : n + 2 ≤ 2 * n := by omega
  have h2 : 2 * (2 ^ 3 * L ^ 10) ≤ 2 * n := by
    calc 2 * (2 ^ 3 * L ^ 10) = 16 * L ^ 10 := by ring
      _ ≤ n + 2 := h1
      _ ≤ 2 * n := hn2
  exact Nat.le_of_mul_le_mul_left h2 (by norm_num)

/-- n ≥ 2^128 时 Q n ≤ n^(1/5)（实数形式）。 -/
theorem Q_le_rpow_fifth (n : ℕ) (hn : 2 ^ 128 ≤ n) :
    (Q n : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
  have hpoly := pow_log_ten_mul_le n hn
  set L : ℕ := Nat.log 2 (n + 2) with hLdef
  have hcast : (8 : ℝ) * (L : ℝ) ^ 10 ≤ (n : ℝ) := by exact_mod_cast hpoly
  have hQ : (Q n : ℝ) = (L : ℝ) ^ 2 := by
    rw [Q, ← hLdef]
    push_cast
    ring
  have hX5 : ((L : ℝ) ^ 2) ^ 5 = (L : ℝ) ^ 10 := by ring
  have hX0 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  have hX5le : ((L : ℝ) ^ 2) ^ 5 ≤ (n : ℝ) := by
    rw [hX5]
    nlinarith [hcast, pow_nonneg (by positivity : (0 : ℝ) ≤ (L : ℝ)) 10]
  have hroot : (((L : ℝ) ^ 2) ^ 5) ^ (1 / 5 : ℝ) = (L : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast ((L : ℝ) ^ 2) 5, ← Real.rpow_mul hX0]
    norm_num
  calc (Q n : ℝ) = (L : ℝ) ^ 2 := hQ
    _ = (((L : ℝ) ^ 2) ^ 5) ^ (1 / 5 : ℝ) := hroot.symm
    _ ≤ (n : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hX5le (by norm_num)

/-- n ≥ 2^128 时 Q n ≤ A5 n。 -/
theorem Q_le_A5_of_large (n : ℕ) (hn : 2 ^ 128 ≤ n) : Q n ≤ A5 n :=
  Nat.le_floor (Q_le_rpow_fifth n hn)

end

end GoldbachCut317

namespace Conjectures.Cuts

open GoldbachCut317

/-- 子题 4 的冻结命题：n 充分大时 remainder n 与 inner n 的交等于
shellLo n 与 shellHi n 的并（阈值 A5 n = 向下取整 n^(1/5)）。 -/
theorem Task317eb27290fc2351737e7626 :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ); have x2 : ℕ → Set ℝ := fun (x2 : ℕ) => {x3 : ℝ | ∃ (x4 : ℕ) (x5 : ℕ), (1 : ℕ) ≤ x4 ∧ x4 ≤ x1 x2 ∧ x5 ≤ x4 ∧ x5.Coprime x4 ∧ |x3 - (↑x5 : ℝ) / (↑x4 : ℝ)| ≤ (↑(x1 x2) : ℝ) / ((↑x4 : ℝ) * (↑x2 : ℝ))}; have x3 : ℕ → ℕ := fun (x3 : ℕ) => ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x4 : ℕ → ℕ := fun (x4 : ℕ) => (256 : ℕ) * x3 x4 * x1 x4; have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x3 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑(x4 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => x6 x7 \ x2 x7; have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => (x5 x8 \ x2 x8) \ x7 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x3 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x1 x9) : ℝ) * (↑x9 : ℝ) ^ (1 / 6 : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → ℝ := fun (x10 : ℕ) => (↑(x1 x10) : ℝ) * (↑x10 : ℝ) ^ (1 / 6 : ℝ); have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => {x12 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), x1 x11 < x13 ∧ x13 ≤ ⌊(↑x11 : ℝ) ^ (1 / 5 : ℝ)⌋₊ ∧ (1 : ℕ) ≤ x13 ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x12 - (↑x14 : ℝ) / (↑x13 : ℝ)| ≤ x10 x11 / ((↑x13 : ℝ) * (↑x11 : ℝ))}; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => {x13 : ℝ | ∃ (x14 : ℕ) (x15 : ℕ), ⌊(↑x12 : ℝ) ^ (1 / 5 : ℝ)⌋₊ < x14 ∧ x14 ≤ x3 x12 ∧ (1 : ℕ) ≤ x14 ∧ x15 ≤ x14 ∧ x15.Coprime x14 ∧ |x13 - (↑x15 : ℝ) / (↑x14 : ℝ)| ≤ x10 x12 / ((↑x14 : ℝ) * (↑x12 : ℝ))}; ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → x8 x14 ∩ x9 x14 = x11 x14 ∪ x12 x14) := by
  change ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    remainder n ∩ inner n = shellLo n (A5 n) ∪ shellHi n (A5 n)
  refine ⟨2 ^ 128, fun n hn => ?_⟩
  have h264 : (2 : ℕ) ^ 64 ≤ 2 ^ 128 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h1le : (1 : ℕ) ≤ 2 ^ 128 := Nat.one_le_pow 128 2 (by norm_num)
  have hn64 : 2 ^ 64 ≤ n := le_trans h264 hn
  have hn1 : 1 ≤ n := le_trans h1le hn
  have hsep : (Q n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 6 : ℝ)
      + 256 * (Q₁ n : ℝ) ^ 2 * (Q n : ℝ) < (n : ℝ) := hsep_of_large n hn64
  have hQA : Q n ≤ A5 n := Q_le_A5_of_large n hn
  have hAQ₁ : A5 n ≤ Q₁ n := A5_le_Q₁ n
  refine Set.Subset.antisymm ?_ ?_
  · rintro t ⟨htRem, htInner⟩
    rw [remainder_eq hn1] at htRem
    have htL : t ∉ lowWideArcs n := htRem.2
    obtain ⟨q, a, h1, hq, ha, hc, ht⟩ := htInner
    have hQq : Q n < q := by
      by_contra hle
      exact htL (innerPiece_subset_lowWideArcs hn1 h1 (Nat.le_of_not_lt hle) ha hc ht)
    rw [Set.mem_union]
    by_cases hqA : q ≤ A5 n
    · exact Or.inl ⟨q, a, hQq, hqA, h1, ha, hc, ht⟩
    · exact Or.inr ⟨q, a, Nat.lt_of_not_le hqA, hq, h1, ha, hc, ht⟩
  · rintro t (hLo | hHi)
    · obtain ⟨q, a, hQq, hqA, h1, ha, hc, ht⟩ := hLo
      have hqQ₁ : q ≤ Q₁ n := le_trans hqA hAQ₁
      have htI : t ∈ inner n := innerPiece_subset_inner h1 hqQ₁ ha hc ht
      have htW : t ∈ wideArcs n := innerPiece_subset_wideArcs hn1 h1 hqQ₁ ha hc ht
      have htL : t ∉ lowWideArcs n := by
        intro hlow
        exact (Set.disjoint_left.mp (innerPiece_disjoint_lowWideArcs hn1 hQq hqQ₁ hc hsep)) ht hlow
      rw [remainder_eq hn1]
      exact ⟨⟨htW, htL⟩, htI⟩
    · obtain ⟨q, a, hAq, hqQ₁, h1, ha, hc, ht⟩ := hHi
      have hQq : Q n < q := lt_of_le_of_lt hQA hAq
      have htI : t ∈ inner n := innerPiece_subset_inner h1 hqQ₁ ha hc ht
      have htW : t ∈ wideArcs n := innerPiece_subset_wideArcs hn1 h1 hqQ₁ ha hc ht
      have htL : t ∉ lowWideArcs n := by
        intro hlow
        exact (Set.disjoint_left.mp (innerPiece_disjoint_lowWideArcs hn1 hQq hqQ₁ hc hsep)) ht hlow
      rw [remainder_eq hn1]
      exact ⟨⟨htW, htL⟩, htI⟩

end Conjectures.Cuts
