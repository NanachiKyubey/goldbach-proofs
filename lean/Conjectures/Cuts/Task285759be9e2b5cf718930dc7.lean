import Mathlib
import Conjectures.Goldbach.BinaryShiftExceptionUnion

/-!
# L-goldbach-cut-285759be9e2b5cf718930dc7

Uniform power saving for wide backward windows: for every real `r` with `1 ≤ r < 5/4` and
every pair `H ≤ X` with `X ≤ H ^ r`, the number of even Goldbach exceptions in the window
`Icc (X - H) X` is at most `C * H ^ (r * 4/5)`, with constants uniform in `r`.

Method.  The window lies inside `[0, X]`, so it is enough to bound the full exceptional set
through `X` by `C * X ^ (4/5)` and then to use `X ^ (4/5) ≤ (H ^ r) ^ (4/5) = H ^ (r * 4/5)`.

The dyadic block estimate
`card {m in Ico (2^n) (2^(n+1)) : Even m and gcount m = 0} ^ 5 ≤ 64 * 16 ^ n`
is derived from the ambient binary-shift bound of the accepted module
`Conjectures.Goldbach.BinaryShiftExceptionUnion` exactly as in the fleet file
`Conjectures/Cuts/Taskaeb44c032e36f43f6c81b588` (its lemma `ambient_five`, copied here under
this file's own namespace, with the small helper `pow_five_add`).  Since the blocks have
fifth powers growing like `16 ^ n`, their counts grow like `2 ^ (4n/5)`; summing them is done
by induction on the dyadic scale with the asymmetric Young bound
`16 * (a + b) ^ 5 ≤ 81 * a ^ 5 + 1296 * b ^ 5`, whose slack `175 * K ≥ 82944` is what closes
the induction for `K ≥ 512`.
-/

namespace Conjectures.Cuts.Task285759be9e2b5cf718930dc7_aux


def gcount (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card

lemma gcount_eq_zero {m : ℕ}
    (h : ¬ ∃ p ∈ Finset.range (m + 1), Nat.Prime p ∧ Nat.Prime (m - p)) : gcount m = 0 := by
  unfold gcount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  exact fun hc => h ⟨p, hp, hc⟩

lemma noRep_iff_gcount_zero (m : ℕ) :
    (∀ p ∈ Finset.range (m + 1), ¬ (Nat.Prime p ∧ Nat.Prime (m - p))) ↔ gcount m = 0 := by
  constructor
  · intro h
    exact gcount_eq_zero (fun ⟨p, hp, hpp⟩ => h p hp hpp)
  · intro h p hp hpp
    unfold gcount at h
    rw [Finset.card_eq_zero] at h
    have hmem : p ∈ (Finset.range (m + 1)).filter (fun q => Nat.Prime q ∧ Nat.Prime (m - q)) :=
      Finset.mem_filter.mpr ⟨hp, hpp⟩
    rw [h] at hmem
    simp at hmem

lemma pow_five_add (a b : ℕ) : (a + b) ^ 5 ≤ 32 * (a ^ 5 + b ^ 5) := by
  rcases le_total a b with h | h
  · have hab : a + b ≤ 2 * b := by omega
    calc (a + b) ^ 5 ≤ (2 * b) ^ 5 := Nat.pow_le_pow_left hab 5
      _ = 32 * b ^ 5 := by ring
      _ ≤ 32 * (a ^ 5 + b ^ 5) :=
          Nat.mul_le_mul_left 32 (Nat.le_add_left (b ^ 5) (a ^ 5))
  · have hab : a + b ≤ 2 * a := by omega
    calc (a + b) ^ 5 ≤ (2 * a) ^ 5 := Nat.pow_le_pow_left hab 5
      _ = 32 * a ^ 5 := by ring
      _ ≤ 32 * (a ^ 5 + b ^ 5) :=
          Nat.mul_le_mul_left 32 (Nat.le_add_right (a ^ 5) (b ^ 5))

lemma ambient_five (X₀ : ℕ)
    (hX₀ : ∀ X ≥ X₀, let L := Nat.log 2 X / 2;
      let E := (Finset.Ico X (2 * X)).filter (fun n => Even n ∧
        0 < ((Finset.Icc 1 L).filter (fun e => gcount (n - 2 ^ e) = 0)).card);
      E.card ^ 5 ≤ X ^ 4)
    (n : ℕ) (hX : X₀ ≤ 2 ^ n) (hX4 : 4 ≤ 2 ^ n) :
    ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun m => Even m ∧ gcount m = 0)).card ^ 5
      ≤ 64 * 16 ^ n := by
  have h2X : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ']
  set L := Nat.log 2 (2 ^ n) / 2
  set E := (Finset.Ico (2 ^ n) (2 * 2 ^ n)).filter (fun n => Even n ∧
      0 < ((Finset.Icc 1 L).filter (fun e => gcount (n - 2 ^ e) = 0)).card)
  have h5 : E.card ^ 5 ≤ (2 ^ n) ^ 4 := hX₀ (2 ^ n) hX
  set T := (Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun m => Even m ∧ gcount m = 0)
  have hlog : 2 ≤ Nat.log 2 (2 ^ n) := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
    omega
  have hL : 1 ≤ L := by omega
  have hT1 : (T.filter (fun m => m + 2 < 2 ^ (n + 1))).card ≤ E.card := by
    refine Finset.card_le_card_of_injOn (fun m => m + 2) ?_ ?_
    · intro m hm
      obtain ⟨hmT, hlt⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmIco, hev, hg⟩ := Finset.mem_filter.mp hmT
      obtain ⟨hml, hmu⟩ := Finset.mem_Ico.mp hmIco
      obtain ⟨r, hr⟩ := hev
      have hmem1 : m + 2 ∈ Finset.Ico (2 ^ n) (2 * 2 ^ n) :=
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hev2 : Even (m + 2) := ⟨r + 1, by omega⟩
      refine Finset.mem_filter.mpr ⟨hmem1, hev2, ?_⟩
      refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hL⟩, ?_⟩⟩
      show gcount (m + 2 - 2 ^ 1) = 0
      have hsub : m + 2 - 2 ^ 1 = m := by omega
      rw [hsub]
      exact hg
    · intro a _ b _ hab
      dsimp only at hab
      omega
  have hT2 : (T.filter (fun m => ¬ m + 2 < 2 ^ (n + 1))).card ≤ 2 := by
    have hsub : T.filter (fun m => ¬ m + 2 < 2 ^ (n + 1)) ⊆
        Finset.Icc (2 ^ (n + 1) - 2) (2 ^ (n + 1) - 1) := by
      intro m hm
      obtain ⟨hmT, hlt⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmIco, _, _⟩ := Finset.mem_filter.mp hmT
      obtain ⟨hml, hmu⟩ := Finset.mem_Ico.mp hmIco
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc (T.filter (fun m => ¬ m + 2 < 2 ^ (n + 1))).card
        ≤ (Finset.Icc (2 ^ (n + 1) - 2) (2 ^ (n + 1) - 1)).card := Finset.card_le_card hsub
      _ = 2 := by rw [Nat.card_Icc]; omega
  have hcard : T.card ≤ E.card + 2 := by
    have hsplit : (T.filter (fun m => m + 2 < 2 ^ (n + 1))).card +
        (T.filter (fun m => ¬ m + 2 < 2 ^ (n + 1))).card = T.card :=
      Finset.card_filter_add_card_filter_not (s := T) (fun m => m + 2 < 2 ^ (n + 1))
    omega
  have hn2 : 2 ≤ n := by
    by_contra h
    have h' : n = 0 ∨ n = 1 := by omega
    rcases h' with rfl | rfl <;> norm_num at hX4
  have hX4eq : (2 ^ n) ^ 4 = 16 ^ n := by
    have h1 : (2 ^ n) ^ 4 = 2 ^ (n * 4) := (pow_mul 2 n 4).symm
    have h2 : (16 : ℕ) ^ n = 2 ^ (4 * n) := by rw [show (16 : ℕ) = 2 ^ 4 from rfl, pow_mul]
    rw [h1, h2, Nat.mul_comm]
  have h243 : (3 : ℕ) ^ 5 ≤ 16 ^ n := by
    have : (3 : ℕ) ^ 5 = 243 := by norm_num
    rw [this]
    have h16 : (16 : ℕ) ^ 2 ≤ 16 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
    norm_num at h16
    omega
  show T.card ^ 5 ≤ 64 * 16 ^ n
  calc T.card ^ 5 ≤ (E.card + 2) ^ 5 := Nat.pow_le_pow_left hcard 5
    _ ≤ (E.card + 3) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ ≤ 32 * (E.card ^ 5 + 3 ^ 5) := pow_five_add E.card 3
    _ ≤ 32 * ((2 ^ n) ^ 4 + 16 ^ n) := Nat.mul_le_mul_left 32 (Nat.add_le_add h5 h243)
    _ = 64 * 16 ^ n := by rw [hX4eq]; ring


abbrev excPred (m : ℕ) : Prop := 4 ≤ m ∧ Even m ∧ gcount m = 0

def blk (n : ℕ) : Finset ℕ := (Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter excPred

def cum (n : ℕ) : Finset ℕ := (Finset.Ico 0 (2 ^ n)).filter excPred

lemma blk_five {X₀ : ℕ}
    (hX₀ : ∀ X ≥ X₀, let L := Nat.log 2 X / 2;
      let E := (Finset.Ico X (2 * X)).filter (fun n => Even n ∧
        0 < ((Finset.Icc 1 L).filter (fun e => gcount (n - 2 ^ e) = 0)).card);
      E.card ^ 5 ≤ X ^ 4)
    {n : ℕ} (hX : X₀ ≤ 2 ^ n) (hX4 : 4 ≤ 2 ^ n) :
    (blk n).card ^ 5 ≤ 64 * 16 ^ n := by
  have h := ambient_five X₀ hX₀ n hX hX4
  have hsub : blk n ⊆
      (Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun m => Even m ∧ gcount m = 0) := by
    intro m hm
    rw [blk, Finset.mem_filter] at hm
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2.1, hm.2.2.2⟩
  exact (Nat.pow_le_pow_left (Finset.card_le_card hsub) 5).trans h

lemma cum_succ_le (n : ℕ) : (cum (n + 1)).card ≤ (cum n).card + (blk n).card := by
  have hsub : cum (n + 1) ⊆ cum n ∪ blk n := by
    intro m hm
    rw [cum, Finset.mem_filter, Finset.mem_Ico] at hm
    rw [Finset.mem_union, cum, blk, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_Ico]
    rcases lt_or_ge m (2 ^ n) with h | h
    · exact Or.inl ⟨⟨Nat.zero_le m, h⟩, hm.2⟩
    · exact Or.inr ⟨⟨h, hm.1.2⟩, hm.2⟩
  calc (cum (n + 1)).card ≤ (cum n ∪ blk n).card := Finset.card_le_card hsub
    _ ≤ (cum n).card + (blk n).card := Finset.card_union_le _ _

lemma five_asym (a b : ℕ) : 16 * (a + b) ^ 5 ≤ 81 * a ^ 5 + 1296 * b ^ 5 := by
  have h : (81 : ℝ) * (a : ℝ) ^ 5 + 1296 * (b : ℝ) ^ 5 - 16 * ((a : ℝ) + (b : ℝ)) ^ 5 =
      ((a : ℝ) - 2 * (b : ℝ)) ^ 2 * (65 * (a : ℝ) ^ 3 + 180 * (a : ℝ) ^ 2 * (b : ℝ) +
        300 * (a : ℝ) * (b : ℝ) ^ 2 + 320 * (b : ℝ) ^ 3) := by ring
  have hnn : 0 ≤ (81 : ℝ) * (a : ℝ) ^ 5 + 1296 * (b : ℝ) ^ 5 -
      16 * ((a : ℝ) + (b : ℝ)) ^ 5 := by
    rw [h]; positivity
  have h2 : (16 : ℝ) * ((a : ℝ) + (b : ℝ)) ^ 5 ≤ 81 * (a : ℝ) ^ 5 + 1296 * (b : ℝ) ^ 5 := by
    linarith
  exact_mod_cast h2

lemma cum_five {X₀ : ℕ}
    (hX₀ : ∀ X ≥ X₀, let L := Nat.log 2 X / 2;
      let E := (Finset.Ico X (2 * X)).filter (fun n => Even n ∧
        0 < ((Finset.Icc 1 L).filter (fun e => gcount (n - 2 ^ e) = 0)).card);
      E.card ^ 5 ≤ X ^ 4)
    {n₀ K : ℕ} (hX₀n : X₀ ≤ 2 ^ n₀) (h4n : 4 ≤ 2 ^ n₀)
    (hK1 : 2 ^ n₀ ≤ K) (hK2 : 512 ≤ K) :
    ∀ d : ℕ, (cum (n₀ + d)).card ^ 5 ≤ K * 16 ^ (n₀ + d) := by
  intro d
  induction d with
  | zero =>
    have hcard : (cum n₀).card ≤ 2 ^ n₀ := by
      calc (cum n₀).card ≤ (Finset.Ico 0 (2 ^ n₀)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ n₀ := by simp
    have hA : (2 ^ n₀ : ℕ) ^ 5 = 2 ^ n₀ * 16 ^ n₀ := by
      have h4 : 2 ^ (n₀ * 4) = 16 ^ n₀ := by
        calc 2 ^ (n₀ * 4) = 2 ^ (4 * n₀) := by rw [mul_comm]
          _ = (2 ^ 4) ^ n₀ := pow_mul 2 4 n₀
          _ = 16 ^ n₀ := by norm_num
      calc (2 ^ n₀ : ℕ) ^ 5 = 2 ^ (n₀ * 5) := by rw [pow_mul]
        _ = 2 ^ (n₀ + n₀ * 4) := by rw [show n₀ * 5 = n₀ + n₀ * 4 by omega]
        _ = 2 ^ n₀ * 2 ^ (n₀ * 4) := by rw [pow_add]
        _ = 2 ^ n₀ * 16 ^ n₀ := by rw [h4]
    calc (cum n₀).card ^ 5 ≤ (2 ^ n₀) ^ 5 := Nat.pow_le_pow_left hcard 5
      _ = 2 ^ n₀ * 16 ^ n₀ := hA
      _ ≤ K * 16 ^ n₀ := Nat.mul_le_mul_right _ hK1
  | succ d ih =>
    rw [Nat.add_succ]
    have hX : X₀ ≤ 2 ^ (n₀ + d) :=
      le_trans hX₀n (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right n₀ d))
    have h4 : 4 ≤ 2 ^ (n₀ + d) :=
      le_trans h4n (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right n₀ d))
    have hb : (blk (n₀ + d)).card ^ 5 ≤ 64 * 16 ^ (n₀ + d) := blk_five hX₀ hX h4
    have hle : (cum (n₀ + d + 1)).card ≤ (cum (n₀ + d)).card + (blk (n₀ + d)).card :=
      cum_succ_le (n₀ + d)
    have h1 : 16 * (cum (n₀ + d + 1)).card ^ 5 ≤
        16 * ((cum (n₀ + d)).card + (blk (n₀ + d)).card) ^ 5 :=
      Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hle 5)
    have h2 : 16 * ((cum (n₀ + d)).card + (blk (n₀ + d)).card) ^ 5 ≤
        81 * (cum (n₀ + d)).card ^ 5 + 1296 * (blk (n₀ + d)).card ^ 5 := five_asym _ _
    have h3 : 81 * (cum (n₀ + d)).card ^ 5 + 1296 * (blk (n₀ + d)).card ^ 5 ≤
        81 * (K * 16 ^ (n₀ + d)) + 1296 * (64 * 16 ^ (n₀ + d)) :=
      Nat.add_le_add (Nat.mul_le_mul_left 81 ih) (Nat.mul_le_mul_left 1296 hb)
    have hK : 81 * K + 82944 ≤ 256 * K := by omega
    have h4' : 81 * (K * 16 ^ (n₀ + d)) + 1296 * (64 * 16 ^ (n₀ + d)) ≤
        16 * (K * 16 ^ (n₀ + d + 1)) := by
      calc 81 * (K * 16 ^ (n₀ + d)) + 1296 * (64 * 16 ^ (n₀ + d))
          = (81 * K + 82944) * 16 ^ (n₀ + d) := by ring
        _ ≤ 256 * K * 16 ^ (n₀ + d) := Nat.mul_le_mul_right _ hK
        _ = 16 * (K * 16 ^ (n₀ + d + 1)) := by rw [pow_succ]; ring
    have h5 : 16 * (cum (n₀ + d + 1)).card ^ 5 ≤ 16 * (K * 16 ^ (n₀ + d + 1)) :=
      le_trans (le_trans h1 h2) (le_trans h3 h4')
    exact Nat.le_of_mul_le_mul_left h5 (by norm_num)

lemma exc_card_bound {X₀ : ℕ}
    (hX₀ : ∀ X ≥ X₀, let L := Nat.log 2 X / 2;
      let E := (Finset.Ico X (2 * X)).filter (fun n => Even n ∧
        0 < ((Finset.Icc 1 L).filter (fun e => gcount (n - 2 ^ e) = 0)).card);
      E.card ^ 5 ≤ X ^ 4) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X →
      (((Finset.Icc 0 X).filter excPred).card : ℝ) ≤ C * (X : ℝ) ^ (4 / 5 : ℝ) := by
  let n₀ := max 2 (Nat.log 2 X₀ + 1)
  have hn₀ : 2 ≤ n₀ := le_max_left _ _
  have hX₀n : X₀ ≤ 2 ^ n₀ := by
    have h1 : X₀ < 2 ^ (Nat.log 2 X₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) X₀
    have h2 : 2 ^ (Nat.log 2 X₀ + 1) ≤ 2 ^ n₀ :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right 2 (Nat.log 2 X₀ + 1))
    omega
  have h4n : 4 ≤ 2 ^ n₀ := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n₀ := Nat.pow_le_pow_right (by norm_num) hn₀
  let K := 2 ^ n₀ + 512
  have hK1 : 2 ^ n₀ ≤ K := Nat.le_add_right _ _
  have hK2 : 512 ≤ K := Nat.le_add_left _ _
  refine ⟨2 * (K : ℝ), by positivity, 2 ^ n₀, ?_⟩
  intro X hX
  have hXpos : 0 < X := by
    have : 4 ≤ X := le_trans h4n hX
    omega
  set N := Nat.log 2 X
  have hNX : 2 ^ N ≤ X :=
    (Nat.le_log_iff_pow_le (by norm_num) (Nat.ne_of_gt hXpos)).mp le_rfl
  have hXN : X < 2 ^ (N + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have hN : n₀ ≤ N := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (Nat.ne_of_gt hXpos)]
    exact hX
  have hsub : (Finset.Icc 0 X).filter excPred ⊆ cum (N + 1) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rw [cum, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hm.1.1, by omega⟩, hm.2⟩
  have hcard : ((Finset.Icc 0 X).filter excPred).card ≤ (cum (N + 1)).card :=
    Finset.card_le_card hsub
  have hfive : (cum (N + 1)).card ^ 5 ≤ K * 16 ^ (N + 1) := by
    have h := cum_five hX₀ hX₀n h4n hK1 hK2 (N + 1 - n₀)
    have hn : n₀ + (N + 1 - n₀) = N + 1 := by omega
    rwa [hn] at h
  have hfiveR : ((cum (N + 1)).card : ℝ) ^ 5 ≤ (K : ℝ) * (16 : ℝ) ^ (N + 1) := by
    exact_mod_cast hfive
  have hroot : ((cum (N + 1)).card : ℝ) ≤ ((K : ℝ) * (16 : ℝ) ^ (N + 1)) ^ (1 / 5 : ℝ) := by
    have h1 : (((cum (N + 1)).card : ℝ) ^ 5) ^ (1 / 5 : ℝ) ≤
        ((K : ℝ) * (16 : ℝ) ^ (N + 1)) ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hfiveR (by norm_num)
    have h2 : (((cum (N + 1)).card : ℝ) ^ 5) ^ (1 / 5 : ℝ) = ((cum (N + 1)).card : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      have he : ((5 : ℕ) : ℝ) * (1 / 5) = 1 := by norm_num
      rw [he, Real.rpow_one]
    linarith
  have hrhs : ((K : ℝ) * (16 : ℝ) ^ (N + 1)) ^ (1 / 5 : ℝ) =
      (K : ℝ) ^ (1 / 5 : ℝ) * ((16 : ℝ) ^ (N + 1)) ^ (1 / 5 : ℝ) :=
    Real.mul_rpow (by positivity) (by positivity)
  have hKa : (K : ℝ) ^ (1 / 5 : ℝ) ≤ (K : ℝ) := by
    have hK1r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    have h := Real.rpow_le_rpow_of_exponent_le hK1r (by norm_num : (1 / 5 : ℝ) ≤ 1)
    simpa using h
  have h16 : ((16 : ℝ) ^ (N + 1)) ^ (1 / 5 : ℝ) = ((2 : ℝ) ^ (N + 1)) ^ (4 / 5 : ℝ) := by
    have hL : ((16 : ℝ) ^ (N + 1)) ^ (1 / 5 : ℝ) = (2 : ℝ) ^ ((((4 * (N + 1) : ℕ) : ℝ)) * (1 / 5)) := by
      have h1 : (16 : ℝ) ^ (N + 1) = (2 : ℝ) ^ (4 * (N + 1)) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← pow_mul]
      rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hR : ((2 : ℝ) ^ (N + 1)) ^ (4 / 5 : ℝ) = (2 : ℝ) ^ ((((N + 1 : ℕ) : ℝ)) * (4 / 5)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [hL, hR]
    congr 1
    push_cast
    ring
  have hp : (2 : ℝ) ^ (N + 1) ≤ 2 * (X : ℝ) := by
    have h1 : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by rw [pow_succ]; ring
    have h2 : (2 : ℝ) ^ N ≤ (X : ℝ) := by exact_mod_cast hNX
    linarith
  have hmono : ((2 : ℝ) ^ (N + 1)) ^ (4 / 5 : ℝ) ≤ (2 * (X : ℝ)) ^ (4 / 5 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hp (by norm_num)
  have hsplit : (2 * (X : ℝ)) ^ (4 / 5 : ℝ) = (2 : ℝ) ^ (4 / 5 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) :=
    Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)
  have h2le : (2 : ℝ) ^ (4 / 5 : ℝ) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (4 / 5 : ℝ) ≤ 1)
    simpa using h
  calc (((Finset.Icc 0 X).filter excPred).card : ℝ)
      ≤ ((cum (N + 1)).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ((K : ℝ) * (16 : ℝ) ^ (N + 1)) ^ (1 / 5 : ℝ) := hroot
    _ = (K : ℝ) ^ (1 / 5 : ℝ) * ((16 : ℝ) ^ (N + 1)) ^ (1 / 5 : ℝ) := hrhs
    _ = (K : ℝ) ^ (1 / 5 : ℝ) * ((2 : ℝ) ^ (N + 1)) ^ (4 / 5 : ℝ) := by rw [h16]
    _ ≤ (K : ℝ) * ((2 : ℝ) ^ (N + 1)) ^ (4 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right hKa (by positivity)
    _ ≤ (K : ℝ) * (2 * (X : ℝ)) ^ (4 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (K : ℝ) * ((2 : ℝ) ^ (4 / 5 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ)) := by rw [hsplit]
    _ ≤ (K : ℝ) * (2 * (X : ℝ) ^ (4 / 5 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right h2le (by positivity)
    _ = 2 * (K : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) := by ring

end Conjectures.Cuts.Task285759be9e2b5cf718930dc7_aux

open Conjectures.Cuts.Task285759be9e2b5cf718930dc7_aux

theorem Conjectures.Cuts.Task285759be9e2b5cf718930dc7 :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℝ), (1 : ℝ) ≤ x3 → x3 < (5 / 4 : ℝ) →
      ∀ (x6 x7 : ℕ), x2 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ≤ (↑x7 : ℝ) ^ x3 →
      (↑{x11 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x11 ∧ Even x11 ∧
        ∀ x12 ∈ Finset.range (x11 + (1 : ℕ)), ¬(Nat.Prime x12 ∧ Nat.Prime (x11 - x12))}.card : ℝ) ≤
        x1 * (↑x7 : ℝ) ^ (x3 * (4 / 5 : ℝ)) := by
  obtain ⟨X₀, hX₀⟩ := Conjectures.Goldbach.BinaryShiftExceptionUnion
  obtain ⟨C, hC, X₁, hX₁⟩ := exc_card_bound hX₀
  refine ⟨C, hC, X₁, ?_⟩
  intro x3 _hx3 _hx3' x6 x7 hx6 hx76 hle
  have hset : {x11 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x11 ∧ Even x11 ∧
        ∀ x12 ∈ Finset.range (x11 + (1 : ℕ)), ¬(Nat.Prime x12 ∧ Nat.Prime (x11 - x12))} =
      (Finset.Icc (x6 - x7) x6).filter excPred := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, excPred]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      exact ⟨⟨h1, h2⟩, h3, h4, (noRep_iff_gcount_zero m).mp h5⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      exact ⟨⟨h1, h2⟩, h3, h4, (noRep_iff_gcount_zero m).mpr h5⟩
  have hsub : (Finset.Icc (x6 - x7) x6).filter excPred ⊆ (Finset.Icc 0 x6).filter excPred := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.zero_le m, hm.1.2⟩, hm.2⟩
  have hcard : (↑{x11 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x11 ∧ Even x11 ∧
        ∀ x12 ∈ Finset.range (x11 + (1 : ℕ)), ¬(Nat.Prime x12 ∧ Nat.Prime (x11 - x12))}.card : ℝ) ≤
      (((Finset.Icc 0 x6).filter excPred).card : ℝ) := by
    rw [hset]
    exact_mod_cast Finset.card_le_card hsub
  have hX : (((Finset.Icc 0 x6).filter excPred).card : ℝ) ≤ C * (x6 : ℝ) ^ (4 / 5 : ℝ) :=
    hX₁ x6 hx6
  have hpow : (x6 : ℝ) ^ (4 / 5 : ℝ) ≤ ((x7 : ℝ) ^ x3) ^ (4 / 5 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg x6) hle (by norm_num)
  have hpow2 : ((x7 : ℝ) ^ x3) ^ (4 / 5 : ℝ) = (x7 : ℝ) ^ (x3 * (4 / 5 : ℝ)) := by
    rw [Real.rpow_mul (Nat.cast_nonneg x7)]
  calc (↑{x11 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x11 ∧ Even x11 ∧
        ∀ x12 ∈ Finset.range (x11 + (1 : ℕ)), ¬(Nat.Prime x12 ∧ Nat.Prime (x11 - x12))}.card : ℝ)
      ≤ C * (x6 : ℝ) ^ (4 / 5 : ℝ) := le_trans hcard hX
    _ ≤ C * ((x7 : ℝ) ^ x3) ^ (4 / 5 : ℝ) := mul_le_mul_of_nonneg_left hpow (le_of_lt hC)
    _ = C * (x7 : ℝ) ^ (x3 * (4 / 5 : ℝ)) := by rw [hpow2]
