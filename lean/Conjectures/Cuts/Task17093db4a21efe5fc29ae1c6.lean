import Mathlib
import Conjectures.Cuts.Task744db76e3724fd41c764bde6

open Finset

private def candidates (n : ℕ) := (Icc 2 n).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
private def decodePrime (i : ℕ) := if i % 2 = 1 then i else i+1
private def encodeAt (n p : ℕ) := if n ≤ 2*p then p else n-p-1

private lemma candidateFacts {n p : ℕ} (hlarge : 16 ≤ n) (hev : Even n)
    (hp : p ∈ candidates n) : p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (n-p) ∧
      p % 2 = 1 ∧ (n-p) % 2 = 1 := by
  obtain ⟨hr,h1,h2⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,hp'⟩ := Finset.mem_Icc.mp hr
  have ha := h1.eq_two_or_odd
  have hb := h2.eq_two_or_odd
  obtain ⟨k,hk⟩ := hev
  exact ⟨hp',h1,h2,by omega,by omega⟩

private lemma encodeFacts {n p : ℕ} (hn : 16 ≤ n) (he : Even n) (hp : p ∈ candidates n) :
    encodeAt n p ≤ n ∧
    (let q := decodePrime (encodeAt n p)
     Nat.Prime q ∧ Nat.Prime (n-q) ∧ q ≤ n ∧ n ≤ 2*q) := by
  obtain ⟨hle,hp,hc,hpo,hco⟩ := candidateFacts hn he hp
  dsimp only
  by_cases h : n ≤ 2*p
  · simp [encodeAt, decodePrime, h, hpo, hle, hp, hc]
  · have hodd : (n-p-1) % 2 ≠ 1 := by omega
    have hplus : n-p-1+1 = n-p := by omega
    have hback : n-(n-p) = p := by omega
    simp [encodeAt, decodePrime, h, hodd, hplus, hback, hp, hc]; omega

private lemma encodeInjective {n : ℕ} (hn : 16 ≤ n) (he : Even n) :
    Set.InjOn (encodeAt n) (candidates n) := by
  intro p hp q hq heq
  obtain ⟨hpn,_,_,hpo,hpc⟩ := candidateFacts hn he hp
  obtain ⟨hqn,_,_,hqo,hqc⟩ := candidateFacts hn he hq
  unfold encodeAt at heq
  split_ifs at heq <;> omega

private lemma pickBlock (k : ℕ) : ∃ B : Finset ℕ,
    B.card ≤ 80*4^k ∧ (∀ p ∈ B, Nat.Prime p ∧ 16^k ≤ 3*p) ∧
    ∀ n, 2 ≤ n → 16^k ≤ n → n < 16^(k+1) → Even n → n^3 ≤ (candidates n).card^4 →
      ∃ p ∈ B, p ≤ n ∧ Nat.Prime (n-p) := by
  classical
  by_cases hk : k = 0
  · subst k
    let B := (range 16).filter Nat.Prime
    refine ⟨B, ?_, ?_, ?_⟩
    · have h := card_filter_le (s := range 16) (p := Nat.Prime)
      simpa [B] using (h.trans (by norm_num : (range 16).card ≤ 80))
    · intro p hp
      have h := (mem_filter.mp hp).2
      exact ⟨h,by simpa using (show 1 ≤ 3*p by have := h.two_le; omega)⟩
    · intro n hn _ hmax _ hdeg
      have hpos : (candidates n).Nonempty := card_pos.mp (by
        by_contra! he
        have hz : (candidates n).card = 0 := by omega
        rw [hz] at hdeg
        have hn' : 0 < n^3 := pow_pos (by omega) 3
        norm_num at hdeg
        omega)
      obtain ⟨p,hp⟩ := hpos
      obtain ⟨hi,hh,hc⟩ := mem_filter.mp hp
      have hle := (mem_Icc.mp hi).2
      refine ⟨p, mem_filter.mpr ⟨mem_range.mpr ?_,hh⟩,hle,hc⟩
      simpa using hle.trans_lt hmax
  let T := (range (16^(k+1))).filter (fun n => 16^k ≤ n ∧ Even n ∧
    n^3 ≤ (candidates n).card^4)
  let P := range (16^(k+1))
  let edge := fun n i => decide (Nat.Prime (decodePrime i) ∧ Nat.Prime (n-decodePrime i) ∧
    decodePrime i ≤ n ∧ n ≤ 2 * decodePrime i)
  have hdeg (n) (ht : n ∈ T) : 8^k ≤ (P.filter fun i => edge n i = true).card := by
    obtain ⟨hr,hl,he,hd⟩ := mem_filter.mp ht
    have hn : 16 ≤ n := (calc
      16 = 16^1 := by norm_num
      _ ≤ 16^k := Nat.pow_le_pow_right (by decide) (by omega)).trans hl
    have hroot : 8^k ≤ (candidates n).card := by
      by_contra! hc
      have hh := Nat.pow_lt_pow_left hc (by decide : 4 ≠ 0)
      have hid : (8^k)^4 = (16^k)^3 := by
        rw [←pow_mul, Nat.mul_comm k 4, pow_mul, ←pow_mul (16:ℕ), Nat.mul_comm k 3, pow_mul]
        norm_num
      rw [hid] at hh
      exact (not_lt_of_ge ((Nat.pow_le_pow_left hl 3).trans hd)) hh
    apply hroot.trans
    apply Finset.card_le_card_of_injOn (encodeAt n) _ (encodeInjective hn he)
    intro p hp
    have ⟨hb,hd⟩ := encodeFacts hn he hp
    exact mem_filter.mpr ⟨mem_range.mpr (hb.trans_lt (mem_range.mp hr)), decide_eq_true hd⟩
  obtain ⟨B,_,hsize,hcover⟩ := Conjectures.Cuts.Task744db76e3724fd41c764bde6 k T P edge
    ((card_filter_le ..).trans_eq (card_range _)) (card_range _).le hdeg
  let F := (B.image decodePrime).filter (fun p => Nat.Prime p ∧ 16^k ≤ 3*p)
  refine ⟨F, (card_filter_le ..).trans (card_image_le.trans hsize), fun p hp => (mem_filter.mp hp).2, ?_⟩
  intro n _ hlo hhi he hd
  obtain ⟨i,hi,hgood⟩ := hcover n (mem_filter.mpr ⟨mem_range.mpr hhi,hlo,he,hd⟩)
  have ⟨hp,hcomp,hpn,hbig⟩ := of_decide_eq_true hgood
  exact ⟨decodePrime i, mem_filter.mpr ⟨mem_image_of_mem _ hi, hp, by omega⟩, hpn,hcomp⟩

theorem Conjectures.Cuts.Task17093db4a21efe5fc29ae1c6 : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (2 : ℕ) x1 | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}; ∃ (x2 : Set ℕ), (∀ x3 ∈ x2, Nat.Prime x3) ∧ (∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∀ (x4 : ℕ), (2 : ℕ) ≤ x4 → ↑(x2 ∩ ↑(Finset.Icc (1 : ℕ) x4)).ncard ≤ x3 * √↑x4) ∧ ∀ (x3 : ℕ), (2 : ℕ) ≤ x3 → Even x3 → x3 ^ (3 : ℕ) ≤ (x1 x3).card ^ (4 : ℕ) → ∃ (x7 : ℕ) (x8 : ℕ), x7 ∈ x2 ∧ Nat.Prime x8 ∧ x7 + x8 = x3) := by
  classical
  let reservoir (B : ℕ → Finset ℕ) : Set ℕ := {p | ∃ k, p ∈ B k}
  have geom_four_bound (K : ℕ) :
      (∑ i ∈ range (K + 1), (4 : ℕ) ^ i) ≤ 2 * 4 ^ K := by
    induction K with
    | zero => norm_num
    | succ K hK =>
      rw [sum_range_succ]
      calc
        _ ≤ 2 * (4 : ℕ) ^ K + 4 ^ (K + 1) := Nat.add_le_add_right hK _
        _ ≤ _ := by rw [pow_succ]; omega

  have four_log_le_sqrt (X : ℕ) (hX : 2 ≤ X) :
      (4 : ℝ) ^ Nat.log 16 (3 * X) ≤ 2 * Real.sqrt (X : ℝ) := by
    let K := Nat.log 16 (3 * X)
    have hK : (16 : ℕ) ^ K ≤ 3 * X :=
      Nat.pow_log_le_self 16 (by omega)
    change (4 : ℝ) ^ K ≤ 2 * Real.sqrt (X : ℝ)
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      ((4 : ℝ) ^ K) ^ 2 = (16 : ℝ) ^ K := by
        rw [← pow_mul, Nat.mul_comm K 2, pow_mul]
        norm_num
      _ ≤ 3 * (X : ℝ) := by exact_mod_cast hK
      _ ≤ 4 * (X : ℝ) := by linarith only [(Nat.cast_nonneg X : 0 ≤ (X : ℝ))]
      _ = (2 * Real.sqrt (X : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg X)]
        norm_num

  -- A union of scale sets of size at most C times 4^k has square-root growth.
  have card_bound (C : ℕ) (B : ℕ → Finset ℕ)
      (hcard : ∀ k, (B k).card ≤ C * 4 ^ k)
      (hscale : ∀ k, ∀ p ∈ B k, 16 ^ k ≤ 3 * p)
      (X : ℕ) (hX : 2 ≤ X) :
      (((Icc 1 X).filter (fun p => p ∈ reservoir B)).card : ℝ) ≤
        4 * (C : ℝ) * Real.sqrt (X : ℝ) := by
    let K := Nat.log 16 (3 * X)
    let F := (Icc 1 X).filter (fun p => p ∈ reservoir B)
    have hF : F ⊆ (range (K + 1)).biUnion B := by
      intro p hp
      obtain ⟨hpIcc, hpB⟩ := mem_filter.mp hp
      obtain ⟨k, hpk⟩ := hpB
      have hpX : p ≤ X := (mem_Icc.mp hpIcc).2
      have hkBound : 16 ^ k ≤ 3 * X :=
        (hscale k p hpk).trans (Nat.mul_le_mul_left 3 hpX)
      have hk : k ≤ K := Nat.le_log_of_pow_le (by decide) hkBound
      exact mem_biUnion.mpr ⟨k, mem_range.mpr (Nat.lt_succ_of_le hk), hpk⟩
    have hNat : F.card ≤ C * (2 * 4 ^ K) := by
      calc
        _ ≤ ((range (K + 1)).biUnion B).card := card_le_card hF
        _ ≤ ∑ k ∈ range (K + 1), (B k).card := card_biUnion_le
        _ ≤ ∑ k ∈ range (K + 1), C * 4 ^ k := sum_le_sum fun k _ => hcard k
        _ = C * ∑ k ∈ range (K + 1), 4 ^ k := by rw [mul_sum]
        _ ≤ _ := Nat.mul_le_mul_left C (geom_four_bound K)
    have hReal : (F.card : ℝ) ≤ (C : ℝ) * (2 * (4 : ℝ) ^ K) :=
      by exact_mod_cast hNat
    have hRoot : (4 : ℝ) ^ K ≤ 2 * Real.sqrt (X : ℝ) := four_log_le_sqrt X hX
    calc
      (F.card : ℝ) ≤ (C : ℝ) * (2 * (4 : ℝ) ^ K) := hReal
      _ = (2 * (C : ℝ)) * (4 : ℝ) ^ K := by ring
      _ ≤ (2 * (C : ℝ)) * (2 * Real.sqrt (X : ℝ)) :=
        mul_le_mul_of_nonneg_left hRoot (by positivity)
      _ = _ := by ring
  choose B hsize hpr hhit using pickBlock
  refine ⟨reservoir B, ?_, ⟨320, by norm_num, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨k,hp⟩ := hp
    exact (hpr k p hp).1
  · intro X hX
    have h := card_bound 80 B hsize (fun k p hp => (hpr k p hp).2) X hX
    have hset : reservoir B ∩ (↑(Icc 1 X) : Set ℕ) = ↑((Icc 1 X).filter (fun p => p ∈ reservoir B)) := by
      ext p
      simp [and_comm]
    rw [hset, Set.ncard_coe_finset]
    simpa only [Nat.cast_ofNat,show (4:ℝ)*80=320 by norm_num] using h
  · intro n hn he hd
    let k := Nat.log 16 n
    obtain ⟨p,hp,hpn,hq⟩ := hhit k n hn (Nat.pow_log_le_self 16 (by omega))
      (Nat.lt_pow_succ_log_self (by decide) n) he hd
    exact ⟨p,n-p,⟨k,hp⟩,hq,by omega⟩
