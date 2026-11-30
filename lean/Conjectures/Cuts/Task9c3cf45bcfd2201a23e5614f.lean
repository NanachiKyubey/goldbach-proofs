import Mathlib

open Finset

namespace GoldbachSquareWindows

private theorem total_width (a b : ℕ) (hab : a ≤ b) :
    (∑ k ∈ Icc a b, (2*(k:ℝ)+1)) = ((b:ℝ)+1)^2 - (a:ℝ)^2 := by
  induction b, hab using Nat.le_induction with
  | base => simp; ring
  | succ b h ih =>
    have he : Icc a (b+1) = insert (b+1) (Icc a b) := by
      ext n
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, sum_insert (by simp), ih]
    push_cast
    ring

private theorem geometry (X H : ℕ) (h4 : 4 ≤ X) (hroot : X ≤ H^2) :
    (Nat.sqrt (X+H)+1)^2 ≤ (Nat.sqrt X)^2 + 10*H := by
  let a := Nat.sqrt X
  let b := Nat.sqrt (X+H)
  have ha : a^2 ≤ X := Nat.sqrt_le' _
  have hxa : X < (a+1)^2 := Nat.lt_succ_sqrt' _
  have hb : b^2 ≤ X+H := Nat.sqrt_le' _
  have haH : a ≤ H := by
    by_contra! hc
    have h := Nat.pow_le_pow_left (show H+1 ≤ a by omega) 2
    nlinarith
  have hbH : b ≤ 2*H := by
    by_contra! hc
    have h := Nat.pow_le_pow_left (show 2*H+1 ≤ b by omega) 2
    nlinarith [Nat.zero_le (H^2)]
  have hp : 1 ≤ H := by cases H <;> simp_all
  change (b+1)^2 ≤ a^2 + 10*H
  nlinarith

private theorem log_comparison (X k : ℕ) (hX : 4 ≤ X) (hk : Nat.sqrt X ≤ k) :
    (Real.log (X:ℝ))^2 ≤ 4*(Real.log ((k^2:ℕ):ℝ))^2 := by
  have hk2 : 2 ≤ k := le_trans (Nat.le_sqrt'.mpr (by omega : 2^2 ≤ X)) hk
  have hnext : Nat.sqrt X + 1 ≤ k^2 := by
    have h := Nat.mul_le_mul_right k hk2
    nlinarith
  have hpower : X ≤ (k^2)^2 := (Nat.lt_succ_sqrt' X).le.trans (Nat.pow_le_pow_left hnext 2)
  have hxR : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlog := Real.log_le_log (by linarith : (0:ℝ) < X)
    (show (X:ℝ) ≤ ((k^2:ℕ):ℝ)^2 by exact_mod_cast hpower)
  rw [Real.log_pow] at hlog
  have hs := pow_le_pow_left₀ (Real.log_pos hxR).le hlog 2
  calc
    _ ≤ (2*Real.log ((k^2:ℕ):ℝ))^2 := by exact hs
    _ = _ := by ring

end GoldbachSquareWindows

theorem Conjectures.Cuts.Task9c3cf45bcfd2201a23e5614f : (∀ (x1 : ℕ → Bool) (x2 : ℝ) (x3 : ℕ), (0 : ℝ) < x2 → (∀ (x5 : ℕ), x3 ≤ x5 → ↑{x7 ∈ Finset.Ioc (x5 ^ (2 : ℕ)) ((x5 + (1 : ℕ)) ^ (2 : ℕ)) | x1 x7 = Bool.true}.card ≤ x2 * ((2 : ℝ) * ↑x5 + (1 : ℝ)) / Real.log ↑(x5 ^ (2 : ℕ)) ^ (2 : ℕ)) → ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x7 ≤ x8 ^ (2 : ℕ) → x8 ≤ x7 → ↑{x12 ∈ Finset.Ioc x7 (x7 + x8) | x1 x12 = Bool.true}.card ≤ (40 : ℝ) * x2 * ↑x8 / Real.log ↑x7 ^ (2 : ℕ)) := by
  classical
  intro E C K hC hblock
  refine ⟨max 4 (K^2),?_⟩
  intro X H hXT hroot _
  let a := Nat.sqrt X
  let b := Nat.sqrt (X+H)
  let block (k : ℕ) := (Ioc (k^2) ((k+1)^2)).filter fun n => E n = true
  have h4 : 4 ≤ X := by omega
  have haK : K ≤ a := Nat.le_sqrt'.mpr (by omega)
  have hab : a ≤ b := Nat.sqrt_le_sqrt (Nat.le_add_right _ _)
  have cover : (Ioc X (X+H)).filter (fun n => E n = true) ⊆
      (Icc a b).biUnion block := by
    intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    obtain ⟨hxn,hnx⟩ := mem_Ioc.mp hn
    let k := Nat.sqrt (n-1)
    have hak : a ≤ k := Nat.sqrt_le_sqrt (by omega)
    have hkb : k ≤ b := Nat.sqrt_le_sqrt (by omega)
    apply mem_biUnion.mpr
    refine ⟨k, mem_Icc.mpr ⟨hak,hkb⟩, mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,he⟩⟩
    · have hk : k^2 ≤ n-1 := Nat.sqrt_le' _
      omega
    · have hk : n-1 < (k+1)^2 := Nat.lt_succ_sqrt' _
      omega
  have hcards := (card_le_card cover).trans (card_biUnion_le (s := Icc a b) (t := block))
  have hlogX : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hterm (k : ℕ) (hk : k ∈ Icc a b) :
      ((block k).card : ℝ) ≤ (2*(k:ℝ)+1)*(4*C/(Real.log (X:ℝ))^2) := by
    obtain ⟨hak,_⟩ := mem_Icc.mp hk
    have hk2 : 2 ≤ k := le_trans (Nat.le_sqrt'.mpr (by omega : 2^2 ≤ X)) hak
    have hk4 := Nat.pow_le_pow_left hk2 2
    have hlogk : 0 < Real.log ((k^2:ℕ):ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < k^2 by omega))
    have hlogs := GoldbachSquareWindows.log_comparison X k h4 hak
    refine (hblock k (haK.trans hak)).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hlogk) (sq_pos_of_pos hlogX)]
    have hmul := mul_le_mul_of_nonneg_left hlogs
      (show 0 ≤ C*(2*(k:ℝ)+1) by positivity)
    linarith only [hmul]
  have hn := GoldbachSquareWindows.geometry X H h4 hroot
  have hnR : ((b:ℝ)+1)^2 - (a:ℝ)^2 ≤ 10*(H:ℝ) := by
    apply sub_le_iff_le_add.mpr
    have h : (b+1)^2 ≤ 10*H + a^2 := by simpa [a,b,Nat.add_comm] using hn
    exact_mod_cast h
  calc
    _ ≤ ∑ k ∈ Icc a b, ((block k).card : ℝ) := by exact_mod_cast hcards
    _ ≤ ∑ k ∈ Icc a b, (2*(k:ℝ)+1)*(4*C/(Real.log (X:ℝ))^2) :=
      sum_le_sum fun k hk => hterm k hk
    _ = (((b:ℝ)+1)^2-(a:ℝ)^2)*(4*C/(Real.log (X:ℝ))^2) := by
      rw [← sum_mul, GoldbachSquareWindows.total_width a b hab]
    _ ≤ (10*(H:ℝ))*(4*C/(Real.log (X:ℝ))^2) :=
      mul_le_mul_of_nonneg_right hnR (by positivity)
    _ = _ := by ring
