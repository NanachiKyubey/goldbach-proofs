import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset ArithmeticFunction Filter
open scoped Topology

-- The smooth collar comes from pillow0705, PR 4777:
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4777
-- The complete-block argument for Type I is described after Lemma 18:
-- https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/

open Finset

namespace TypeIICorrectionPrefix

private def hit (q a n : ℕ) : ℝ := if Nat.ModEq q n a then 1 else 0

private def diff (q a b n : ℕ) : ℝ := hit q a n - hit q b n

private theorem range_gap {q a b : ℕ} (hq : 0 < q) (N : ℕ) :
    |∑ n ∈ range N, diff q a b n| ≤ 1 := by
  have cnt (c : ℕ) : (∑ n ∈ range N, hit q c n) =
      (N / q : ℕ) + (if Nat.mod c q < Nat.mod N q then 1 else 0 : ℝ) := by
    rw [show (∑ n ∈ range N, hit q c n) =
        (((range N).filter (fun n => Nat.ModEq q n c)).card : ℝ) by
      simp [hit]]
    rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hq c, Nat.cast_add]
    congr 1
    change ((if Nat.mod c q < Nat.mod N q then 1 else 0 : ℕ) : ℝ) = _
    split_ifs <;> norm_num
  simp only [diff, sum_sub_distrib, cnt]
  split_ifs <;> ring_nf <;> norm_num

private theorem at_zero (q a b : ℕ) : |diff q a b 0| ≤ 1 := by
  unfold diff hit
  split_ifs <;> norm_num

private theorem sum_ioc_shift (Y : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 Y, f n) = ∑ n ∈ range Y, f (n + 1) := by
  rw [show Ioc 0 Y = Ico 1 (Y + 1) by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega]
  simpa [Nat.add_comm] using (Finset.sum_Ico_eq_sum_range (f := f) (m := 1) (n := Y + 1))

private theorem shifted_gap {q a b : ℕ} (hq : 0 < q) (N : ℕ) :
    |∑ n ∈ range N, diff q a b (n + 1)| ≤ 2 := by
  have h := range_gap (a := a) (b := b) hq (N + 1)
  have he : (∑ n ∈ range N, diff q a b (n + 1)) =
      (∑ n ∈ range (N + 1), diff q a b n) - diff q a b 0 := by
    rw [sum_range_succ']
    ring
  rw [he]
  have hb := norm_sub_le (∑ n ∈ range (N + 1), diff q a b n) (diff q a b 0)
  simp only [Real.norm_eq_abs] at hb
  exact hb.trans (by linarith [at_zero q a b])

private theorem card_gap {q a b : ℕ} (hq : 0 < q) (Y : ℕ) :
    |(((Ioc 0 Y).filter (fun n => Nat.ModEq q n a)).card : ℝ) -
      (((Ioc 0 Y).filter (fun n => Nat.ModEq q n b)).card : ℝ)| ≤ 2 := by
  have he (c : ℕ) : (((Ioc 0 Y).filter (fun n => Nat.ModEq q n c)).card : ℝ) =
      ∑ k ∈ range Y, hit q c (k + 1) := by
    rw [← sum_ioc_shift Y (hit q c)]
    simp [hit]
  rw [he a, he b, ← sum_sub_distrib]
  exact shifted_gap hq Y

private theorem weighted_gap {q a b : ℕ} (hq : 0 < q) (Y : ℕ)
    (w : ℕ → ℝ) (hw : Monotone w) (hw0 : 0 ≤ w 0) :
    |(∑ n ∈ (Ioc 0 Y).filter (fun n => Nat.ModEq q n a), w n) -
      (∑ n ∈ (Ioc 0 Y).filter (fun n => Nat.ModEq q n b), w n)| ≤ 4 * w Y := by
  let W (n : ℕ) := w (n + 1)
  let D (n : ℕ) := diff q a b (n + 1)
  let G (n : ℕ) := ∑ j ∈ range n, D j
  have hG (n : ℕ) : |G n| ≤ 2 := shifted_gap hq n
  have Wpos (n : ℕ) : 0 ≤ W n := hw0.trans (hw (Nat.zero_le _))
  have Wmon : Monotone W := fun _ _ h => hw (Nat.add_le_add_right h 1)
  have hdiff (n : ℕ) : 0 ≤ W (n + 1) - W n :=
    sub_nonneg.mpr (Wmon (Nat.le_succ _))
  have he : ((∑ n ∈ (Ioc 0 Y).filter (fun n => Nat.ModEq q n a), w n) -
      (∑ n ∈ (Ioc 0 Y).filter (fun n => Nat.ModEq q n b), w n)) =
        ∑ n ∈ range Y, W n * D n := by
    simp only [sum_filter, ← sum_sub_distrib, sum_ioc_shift, W, D, diff, hit, mul_sub]
    apply sum_congr rfl
    intro n hn
    split_ifs <;> ring
  rw [he]
  have abel := Finset.sum_range_by_parts W D Y
  simp only [smul_eq_mul] at abel
  change (∑ i ∈ range Y, W i * D i) = W (Y - 1) * G Y -
    ∑ i ∈ range (Y - 1), (W (i + 1) - W i) * G (i + 1) at abel
  rw [abel]
  have hlast : |W (Y - 1) * G Y| ≤ W (Y - 1) * 2 := by
    rw [abs_mul, abs_of_nonneg (Wpos _)]
    exact mul_le_mul_of_nonneg_left (hG _) (Wpos _)
  have htail : |∑ i ∈ range (Y - 1), (W (i + 1) - W i) * G (i + 1)| ≤
      (W (Y - 1) - W 0) * 2 := by
    calc
      _ ≤ ∑ i ∈ range (Y - 1), |(W (i + 1) - W i) * G (i + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range (Y - 1), (W (i + 1) - W i) * 2 := by
        apply sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (hdiff i)]
        exact mul_le_mul_of_nonneg_left (hG _) (hdiff i)
      _ = _ := by rw [← sum_mul, Finset.sum_range_sub]
  by_cases hY : Y = 0
  · subst Y
    simpa [G] using (show 0 ≤ 4 * w 0 by positivity)
  have wLast : W (Y - 1) = w Y := congrArg w (by omega)
  have ht := norm_sub_le (W (Y - 1) * G Y)
    (∑ i ∈ range (Y - 1), (W (i + 1) - W i) * G (i + 1))
  simp only [Real.norm_eq_abs] at ht
  linarith [Wpos 0]

end TypeIICorrectionPrefix

private theorem typeI_reduced_class {q d a : ℕ} (hq : 0 < q)
    (hd : d.Coprime q) (ha : a.Coprime q) :
    ∃ r < q, r.Coprime q ∧ ∀ k : ℕ, Nat.ModEq q (d * k) a ↔ Nat.ModEq q k r := by
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let r := ((d : ZMod q)⁻¹ * (a : ZMod q)).val
  have h : Nat.ModEq q (d * r) a := by
    apply (ZMod.natCast_eq_natCast_iff (d * r) a q).mp
    rw [Nat.cast_mul]
    dsimp [r]
    rw [ZMod.natCast_zmod_val, ← mul_assoc, ZMod.coe_mul_inv_eq_one d hd, one_mul]
  have hCoprime : (d * r).Coprime q := h.gcd_eq.trans ha
  refine ⟨r, ZMod.val_lt _, (Nat.coprime_mul_iff_left.mp hCoprime).2, ?_⟩
  intro k
  exact ⟨fun hk => Nat.ModEq.cancel_left_of_coprime hd.symm (hk.trans h.symm),
    fun hk => (hk.mul_left d).trans h⟩

private theorem typeI_no_class_of_noncoprime {q d a k : ℕ}
    (hd : ¬ d.Coprime q) (ha : a.Coprime q) : ¬ Nat.ModEq q (d * k) a := by
  intro h
  have hCoprime : (d * k).Coprime q := h.gcd_eq.trans ha
  exact hd (Nat.coprime_mul_iff_left.mp hCoprime).1

open Finset

private theorem typeI_convolution_progression (Y q r : ℕ) (f g : ArithmeticFunction ℝ) :
    (∑ n ∈ (Ioc 0 Y).filter (fun n => Nat.ModEq q n r), (f * g) n) =
      ∑ d ∈ Ioc 0 Y, f d *
        ∑ k ∈ (Ioc 0 (Y / d)).filter (fun k => Nat.ModEq q (d * k) r), g k := by
  simp_rw [ArithmeticFunction.mul_apply, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => (⟨x.2.1, x.2.2⟩ : (_ : ℕ) × ℕ))
  · rintro ⟨n, d, k⟩ hx
    obtain ⟨hn, hdk⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hn, hc⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn0, hnY⟩ := Finset.mem_Ioc.mp hn
    obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hdk
    dsimp only at hn0 hnY hprod hc
    subst n
    have hd : 0 < d := Nat.pos_of_ne_zero (fun hd => by simp [hd] at hn0)
    have hk : 0 < k := Nat.pos_of_ne_zero (fun hk => by simp [hk] at hn0)
    have hdY := (Nat.le_mul_of_pos_right d hk).trans hnY
    have hkY : k ≤ Y / d := (Nat.le_div_iff_mul_le hd).mpr (by
      simpa only [Nat.mul_comm d k] using hnY)
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hd, hdY⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hk, hkY⟩, hc⟩⟩
  · rintro ⟨n, d, k⟩ hx ⟨n', d', k'⟩ hy hp
    have hp' : (d, k) = (d', k') :=
      congrArg (fun x : (_ : ℕ) × ℕ => (x.1, x.2)) hp
    have hd : d = d' := congrArg Prod.fst hp'
    have hk : k = k' := congrArg Prod.snd hp'
    have hn : d * k = n := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
    have hn' : d' * k' = n' := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hy).2).1
    subst d'; subst k'
    exact congrArg (fun m => (⟨m, (d, k)⟩ : (_ : ℕ) × ℕ × ℕ)) (hn.symm.trans hn')
  · rintro ⟨d, k⟩ hy
    obtain ⟨hd, hk⟩ := Finset.mem_sigma.mp hy
    obtain ⟨hd0, _⟩ := Finset.mem_Ioc.mp hd
    obtain ⟨hk, hc⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk0, hkY⟩ := Finset.mem_Ioc.mp hk
    have hprod : d * k ≤ Y := by
      simpa only [Nat.mul_comm d k] using (Nat.le_div_iff_mul_le hd0).mp hkY
    refine ⟨⟨d * k, (d, k)⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hd0 hk0, hprod⟩, hc⟩
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt (Nat.mul_pos hd0 hk0)⟩
  · intro x _
    rfl

open Filter
open scoped Topology

namespace TypeIICorrection

private noncomputable def progression (Y q r : ℕ) (w : ArithmeticFunction ℝ) : ℝ :=
  ∑ n ∈ (Ioc 0 Y).filter (fun n => Nat.ModEq q n r), w n

private theorem centered_bound (Y q : ℕ) (hq : 0 < q) (w : ArithmeticFunction ℝ) (R : ℝ)
    (hPair : ∀ a < q, a.Coprime q → ∀ b < q, b.Coprime q →
      |progression Y q a w - progression Y q b w| ≤ R)
    {a : ℕ} (ha : a < q) (hc : a.Coprime q) :
    |progression Y q a w -
      (∑ n ∈ (Ioc 0 Y).filter (fun n => n.Coprime q), w n) /
        (q.totient : ℝ)| ≤ R := by
  let classes := (range q).filter (fun r => r.Coprime q)
  let units := (Ioc 0 Y).filter (fun n => n.Coprime q)
  have card_classes : classes.card = q.totient := by
    simp only [classes, Nat.totient_eq_card_coprime, Nat.coprime_comm]
  have class_of_mod (n : ℕ) : Nat.ModEq q n (Nat.mod n q) :=
    (Nat.mod_mod n q).symm
  have hmap : ∀ n ∈ units, Nat.mod n q ∈ classes := by
    intro n hn
    have hcn := (mem_filter.mp hn).2
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
    exact (class_of_mod n).gcd_eq.symm.trans hcn
  have partition : (∑ r ∈ classes, progression Y q r w) = ∑ n ∈ units, w n := by
    calc
      _ = ∑ r ∈ classes, ∑ n ∈ units.filter (fun n => Nat.mod n q = r), w n := by
        refine sum_congr rfl fun r hr => ?_
        have hrlt : r < q := mem_range.mp (mem_filter.mp hr).1
        have hrc : r.Coprime q := (mem_filter.mp hr).2
        have fibers : (Ioc 0 Y).filter (fun n => Nat.ModEq q n r) =
            units.filter (fun n => Nat.mod n q = r) := by
          ext n
          simp only [units, mem_filter]
          constructor
          · rintro ⟨hn, hmod⟩
            exact ⟨⟨hn, hmod.gcd_eq.trans hrc⟩,
              (show Nat.mod n q = Nat.mod r q from hmod).trans (Nat.mod_eq_of_lt hrlt)⟩
          · rintro ⟨⟨hn, _⟩, hmod⟩
            exact ⟨hn, hmod.trans (Nat.mod_eq_of_lt hrlt).symm⟩
        rw [progression, fibers]
      _ = _ := sum_fiberwise_of_maps_to hmap w
  have hphi : 0 < (q.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hq)
  have hsum : |∑ r ∈ classes, (progression Y q a w - progression Y q r w)|
      ≤ (q.totient : ℝ) * R := by
    calc
      _ ≤ ∑ r ∈ classes, |progression Y q a w - progression Y q r w| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ classes, R := sum_le_sum fun r hr =>
        hPair a ha hc r (mem_range.mp (mem_filter.mp hr).1) (mem_filter.mp hr).2
      _ = _ := by simp only [sum_const, nsmul_eq_mul, card_classes]
  have scaled : (progression Y q a w - (∑ n ∈ units, w n) / (q.totient : ℝ)) *
        (q.totient : ℝ) = ∑ r ∈ classes, (progression Y q a w - progression Y q r w) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_classes, partition]
    field_simp
  change |progression Y q a w - (∑ n ∈ units, w n) / (q.totient : ℝ)| ≤ R
  rw [← scaled, abs_mul, abs_of_pos hphi, mul_comm (q.totient : ℝ) R] at hsum
  exact (mul_le_mul_iff_of_pos_right hphi).mp hsum

private noncomputable def cutoff (T : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ T then f n else 0, (ite_eq_left (Nat.zero_le T)).trans f.map_zero⟩

private theorem cutoff_mass (Y T : ℕ) (f : ArithmeticFunction ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ n ∈ Ioc 0 Y, |f n| ≤ C) :
    (∑ n ∈ Ioc 0 Y, |cutoff T f n|) ≤ (T : ℝ) * C := by
  let s := (Ioc 0 Y).filter (fun n => n ≤ T)
  have summands : (∑ n ∈ Ioc 0 Y, |cutoff T f n|) = ∑ n ∈ s, |f n| := by
    rw [show s = (Ioc 0 Y).filter (fun n => n ≤ T) from rfl, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    change |if n ≤ T then f n else 0| = _
    split_ifs <;> simp
  have hcard : s.card ≤ T := by
    have sub : s ⊆ Ioc 0 T := by
      intro n hn
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
    simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card sub
  rw [summands]
  calc
    _ ≤ ∑ _n ∈ s, C := sum_le_sum fun n hn => hf n (mem_filter.mp hn).1
    _ = (s.card : ℝ) * C := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC

private theorem log_mono : Monotone (fun n : ℕ => Real.log (n : ℝ)) := by
  intro m n hmn
  by_cases hm : m = 0
  · subst m
    by_cases hn : n = 0
    · simp [hn]
    · simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  · apply Real.log_le_log
    · exact_mod_cast Nat.pos_of_ne_zero hm
    · exact_mod_cast hmn

private theorem progression_abs_le (Y q r : ℕ) (w : ArithmeticFunction ℝ) :
    |progression Y q r w| ≤ ∑ n ∈ Ioc 0 Y, |w n| := by
  rw [progression]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => abs_nonneg (w n))

private theorem convolution_gap (Y q : ℕ) (hq : 0 < q) (f g : ArithmeticFunction ℝ)
    (G : ℝ) (hG : 0 ≤ G) (hg : ∀ Z ≤ Y, ∀ a < q, a.Coprime q → ∀ b < q, b.Coprime q →
      |progression Z q a g - progression Z q b g| ≤ G)
    {r s : ℕ} (hr : r < q) (hrs : r.Coprime q) (hs : s < q) (hss : s.Coprime q) :
    |progression Y q r (f * g) - progression Y q s (f * g)| ≤
      (∑ d ∈ Ioc 0 Y, |f d|) * G := by
  let twisted (d a : ℕ) :=
    ∑ k ∈ (Ioc 0 (Y / d)).filter (fun k => Nat.ModEq q (d * k) a), g k
  have expansion (a : ℕ) : progression Y q a (f * g) =
      ∑ d ∈ Ioc 0 Y, f d * twisted d a := typeI_convolution_progression Y q a f g
  rw [expansion r, expansion s, ← sum_sub_distrib]
  simp only [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun d _ => ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  by_cases hd : d.Coprime q
  · obtain ⟨a, ha, hac, hea⟩ := typeI_reduced_class hq hd hrs
    obtain ⟨b, hb, hbc, heb⟩ := typeI_reduced_class hq hd hss
    have ra : twisted d r = progression (Y / d) q a g := by
      unfold twisted progression
      refine sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [mem_filter, hea k]
    have rb : twisted d s = progression (Y / d) q b g := by
      unfold twisted progression
      refine sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [mem_filter, heb k]
    rw [ra, rb]
    exact hg _ (Nat.div_le_self _ _) a ha hac b hb hbc
  · have no_terms (a : ℕ) (hac : a.Coprime q) :
        (Ioc 0 (Y / d)).filter (fun k => Nat.ModEq q (d * k) a) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      exact typeI_no_class_of_noncoprime hd hac ((mem_filter.mp hk).2)
    simpa only [twisted, no_terms r hrs, no_terms s hss, sum_empty, sub_self, abs_zero] using hG

private theorem typeI_pair (X U V q : ℕ) (hq : 0 < q) (hX : 0 ≤ Real.log (X : ℝ))
    (r s : ℕ) (hr : r < q) (hrs : r.Coprime q) (hs : s < q) (hss : s.Coprime q) :
    let a := cutoff U (moebius : ArithmeticFunction ℝ)
    let b := cutoff V vonMangoldt
    let F := b + a * ArithmeticFunction.log - a * b * (zeta : ArithmeticFunction ℝ)
    |progression X q r F - progression X q s F| ≤
      2 * (V : ℝ) * Real.log (X : ℝ) + 4 * (U : ℝ) * Real.log (X : ℝ) +
        2 * (U : ℝ) * (V : ℝ) * Real.log (X : ℝ) := by
  intro a b F
  let L := Real.log (X : ℝ)
  have hL : 0 ≤ L := hX
  have massA : (∑ n ∈ Ioc 0 X, |a n|) ≤ (U : ℝ) := by
    convert cutoff_mass X U (moebius : ArithmeticFunction ℝ) 1 (by norm_num) ?_ using 1
    · rw [mul_one]
    · intro n _
      rw [intCoe_apply]
      exact_mod_cast (abs_moebius_le_one (n := n))
  have massB (Y : ℕ) (hY : Y ≤ X) : (∑ n ∈ Ioc 0 Y, |b n|) ≤ (V : ℝ) * L := by
    refine cutoff_mass Y V vonMangoldt L hL fun n hn => ?_
    rw [abs_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt_le_log.trans (log_mono ((mem_Ioc.mp hn).2.trans hY))
  have bGap :
      |progression X q r b - progression X q s b| ≤ 2 * (V : ℝ) * L := by
    have abs_r := (progression_abs_le X q r b).trans (massB X le_rfl)
    have abs_s := (progression_abs_le X q s b).trans (massB X le_rfl)
    calc
      _ ≤ |progression X q r b| + |progression X q s b| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (progression X q r b) (-progression X q s b)
      _ ≤ (V : ℝ) * L + (V : ℝ) * L := add_le_add abs_r abs_s
      _ = _ := by ring
  have logGap : |progression X q r (a * ArithmeticFunction.log) -
      progression X q s (a * ArithmeticFunction.log)| ≤ 4 * (U : ℝ) * L := by
    have hfour : 0 ≤ 4 * L := by positivity
    have hprefix : ∀ Y ≤ X, ∀ c < q, c.Coprime q → ∀ d < q, d.Coprime q →
        |progression Y q c ArithmeticFunction.log -
          progression Y q d ArithmeticFunction.log| ≤ 4 * L := by
      intro Y hY c _ _ d _ _
      have hb := TypeIICorrectionPrefix.weighted_gap (a := c) (b := d) hq Y
        (fun n : ℕ => Real.log (n : ℝ)) log_mono (by simp)
      have hcmp := mul_le_mul_of_nonneg_left (log_mono hY) (show (0 : ℝ) ≤ 4 by norm_num)
      exact hb.trans hcmp
    calc
      _ ≤ (∑ n ∈ Ioc 0 X, |a n|) * (4 * L) :=
        convolution_gap X q hq a ArithmeticFunction.log (4 * L) hfour hprefix hr hrs hs hss
      _ ≤ (U : ℝ) * (4 * L) := mul_le_mul_of_nonneg_right massA hfour
      _ = _ := by ring
  let z : ArithmeticFunction ℝ := zeta
  have zCount (Y c : ℕ) : progression Y q c z =
      (((Ioc 0 Y).filter (fun n => Nat.ModEq q n c)).card : ℝ) := by
    rw [progression]
    calc
      _ = ∑ _n ∈ (Ioc 0 Y).filter (fun n => Nat.ModEq q n c), (1 : ℝ) := by
        refine sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := (mem_Ioc.mp (mem_filter.mp hn).1).1.ne'
        simp only [z, natCoe_apply, zeta_apply_ne hn0, Nat.cast_one]
      _ = _ := by simp
  have bzGap : ∀ Y ≤ X, ∀ c < q, c.Coprime q → ∀ d < q, d.Coprime q →
      |progression Y q c (b * z) - progression Y q d (b * z)| ≤ 2 * (V : ℝ) * L := by
    intro Y hY c hc hcc d hd hdc
    have second : ∀ Z ≤ Y, ∀ i < q, i.Coprime q → ∀ j < q, j.Coprime q →
        |progression Z q i z - progression Z q j z| ≤ 2 := by
      intro Z _ i _ _ j _ _
      rw [zCount, zCount]
      exact TypeIICorrectionPrefix.card_gap (a := i) (b := j) hq Z
    calc
      _ ≤ (∑ n ∈ Ioc 0 Y, |b n|) * 2 :=
        convolution_gap Y q hq b z 2 (by norm_num) second hc hcc hd hdc
      _ ≤ ((V : ℝ) * L) * 2 := mul_le_mul_of_nonneg_right (massB Y hY) (by norm_num)
      _ = _ := by ring
  have abzGap : |progression X q r (a * (b * z)) - progression X q s (a * (b * z))|
      ≤ 2 * (U : ℝ) * (V : ℝ) * L := by
    have K : 0 ≤ 2 * (V : ℝ) * L := by positivity
    calc
      _ ≤ (∑ n ∈ Ioc 0 X, |a n|) * (2 * (V : ℝ) * L) :=
        convolution_gap X q hq a (b * z) (2 * (V : ℝ) * L) K bzGap hr hrs hs hss
      _ ≤ (U : ℝ) * (2 * (V : ℝ) * L) := mul_le_mul_of_nonneg_right massA K
      _ = _ := by ring
  have linear (c : ℕ) : progression X q c F =
      progression X q c b + progression X q c (a * ArithmeticFunction.log) -
        progression X q c (a * (b * z)) := by
    change progression X q c (b + a * ArithmeticFunction.log - a * b * z) = _
    rw [mul_assoc a b z]
    simp only [progression, add_apply, sub_apply, sum_add_distrib, sum_sub_distrib]
  let w₁ := progression X q r b - progression X q s b
  let w₂ := progression X q r (a * ArithmeticFunction.log) - progression X q s (a * ArithmeticFunction.log)
  let w₃ := progression X q r (a * (b * z)) - progression X q s (a * (b * z))
  have hdiff : progression X q r F - progression X q s F = w₁ + w₂ - w₃ := by
    rw [linear r, linear s]
    simp only [w₁, w₂, w₃]
    ring
  rw [hdiff]
  calc
    |w₁ + w₂ - w₃| ≤ |w₁ + w₂| + |w₃| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (w₁ + w₂) (-w₃)
    _ ≤ |w₁| + |w₂| + |w₃| := add_le_add (abs_add_le w₁ w₂) (le_refl _)
    _ ≤ 2 * (V : ℝ) * L + 4 * (U : ℝ) * L + 2 * (U : ℝ) * (V : ℝ) * L := by
      exact add_le_add (add_le_add bGap logGap) abzGap

end TypeIICorrection

namespace TypeIICorrection

set_option maxHeartbeats 1000000 in
private theorem typeII_cutoff_pointwise (X U V T W q r : ℕ) (hq : 0 < q)
    (hr : r < q) (hcr : r.Coprime q) (hlog : 0 ≤ Real.log (X : ℝ)) :
    let mu : ArithmeticFunction ℝ := ArithmeticFunction.moebius
    let vs (J K : ℕ) := (mu - cutoff J mu) *
      ((vonMangoldt - cutoff K vonMangoldt) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))
    let f := vs U V - vs T W
    |progression X q r f -
      (∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime q), f n) / (q.totient : ℝ)| ≤
      (2 * ((V : ℝ) + W) + 4 * ((U : ℝ) + T) +
        2 * ((U : ℝ) * V + (T : ℝ) * W)) * Real.log (X : ℝ) := by
  intro mu vs f
  let z : ArithmeticFunction ℝ := ArithmeticFunction.zeta
  let typeI (J K : ℕ) : ArithmeticFunction ℝ :=
    cutoff K vonMangoldt + cutoff J mu * ArithmeticFunction.log -
      cutoff J mu * cutoff K vonMangoldt * z
  let centered (g : ArithmeticFunction ℝ) : ℝ :=
    progression X q r g -
      (∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime q), g n) / (q.totient : ℝ)
  let L := Real.log (X : ℝ)
  have hI (J K : ℕ) :
      |centered (typeI J K)| ≤ 2 * (K : ℝ) * L + 4 * (J : ℝ) * L +
        2 * (J : ℝ) * (K : ℝ) * L := by
    refine centered_bound X q hq (typeI J K) _ ?_ hr hcr
    intro i hi hci j hj hcj
    exact typeI_pair X J K q hq hlog i j hi hci hj hcj
  have hlogZ : vonMangoldt * z = ArithmeticFunction.log := vonMangoldt_mul_zeta
  have hinv : mu * z = 1 := coe_moebius_mul_coe_zeta
  have hVaughan (J K : ℕ) : typeI J K + vs J K = vonMangoldt := by
    dsimp only [typeI, vs]
    rw [← hlogZ]
    calc
      _ = (mu * z) * (vonMangoldt - cutoff K vonMangoldt) + cutoff K vonMangoldt := by ring
      _ = _ := by rw [hinv, one_mul, sub_add_cancel]
  have hshort : f = typeI T W - typeI U V := by
    calc
      f = (typeI U V + vs U V) - (typeI T W + vs T W) +
          (typeI T W - typeI U V) := by dsimp only [f]; ring
      _ = _ := by rw [hVaughan U V, hVaughan T W, sub_self, zero_add]
  have hsub (g h : ArithmeticFunction ℝ) : centered (g - h) = centered g - centered h := by
    simp only [centered, progression, sub_apply, sum_sub_distrib, sub_div]
    ring
  change |centered f| ≤ _
  rw [hshort, hsub]
  calc
    _ ≤ |centered (typeI T W)| + |centered (typeI U V)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (centered (typeI T W)) (-centered (typeI U V))
    _ ≤ (2 * (W : ℝ) * L + 4 * (T : ℝ) * L + 2 * (T : ℝ) * (W : ℝ) * L) +
      (2 * (V : ℝ) * L + 4 * (U : ℝ) * L + 2 * (U : ℝ) * (V : ℝ) * L) := by
      exact add_le_add (hI T W) (hI U V)
    _ = _ := by change _ = _ * L; ring

set_option maxHeartbeats 1000000 in
private theorem typeII_cutoff_asymptotic (A : ℝ) : ∃ N : ℕ, ∀ X ≥ N,
    let U := (X ^ (5 : ℕ)).sqrt.sqrt.sqrt.sqrt
    let V := X.sqrt.sqrt.sqrt
    let T := ⌊(X : ℝ) ^ (7 / 16 : ℝ)⌋₊
    let W := ⌊(X : ℝ) ^ (1 / 32 : ℝ)⌋₊
    let L := Real.log (X : ℝ)
    0 ≤ L ∧
      (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ) *
          ((2 * ((V : ℝ) + W) + 4 * ((U : ℝ) + T) +
            2 * ((U : ℝ) * V + (T : ℝ) * W)) * L) ≤
        16 * (X : ℝ) / L ^ A := by
  have small : ∀ᶠ x : ℝ in atTop, Real.log x ^ (A + 1) ≤ x ^ (1 / 32 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop (A + 1)
      (by norm_num : (0 : ℝ) < 1 / 32)).bound (by norm_num : (0 : ℝ) < 1),
      eventually_ge_atTop (1 : ℝ)] with x h hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using h
  obtain ⟨Y, hY⟩ := eventually_atTop.mp small
  refine ⟨max 1 ⌈max Y (Real.exp 1)⌉₊, ?_⟩
  intro X hX U V T W L
  let Q := ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊
  change 0 ≤ L ∧ (Q : ℝ) * ((2 * ((V : ℝ) + W) + 4 * ((U : ℝ) + T) +
    2 * ((U : ℝ) * V + (T : ℝ) * W)) * L) ≤ 16 * (X : ℝ) / L ^ A
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast (le_max_left _ _).trans hX
  have hx0 : 0 ≤ (X : ℝ) := by positivity
  have hxpos : 0 < (X : ℝ) := by linarith
  have hxy : max Y (Real.exp 1) ≤ (X : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right _ _).trans hX)
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hxy)
  have hLpos : 0 < L := by linarith
  have hLL : L ^ (A + 1) ≤ (X : ℝ) ^ (1 / 32 : ℝ) := hY _ ((le_max_left _ _).trans hxy)
  have halve (n : ℕ) (w : ℝ) (hn : (n : ℝ) ≤ (X : ℝ) ^ w) :
      (n.sqrt : ℝ) ≤ (X : ℝ) ^ (w / 2) := by
    calc
      (n.sqrt : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
      _ ≤ ((X : ℝ) ^ w) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hn (by norm_num)
      _ = (X : ℝ) ^ (w / 2) := by rw [← Real.rpow_mul hx0]; congr 1; ring
  have hu0 : ((X ^ (5 : ℕ) : ℕ) : ℝ) ≤ (X : ℝ) ^ (5 : ℝ) := by
    rw [Nat.cast_pow, Real.rpow_ofNat]
  have hv0 : (X : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
  have hu : (U : ℝ) ≤ (X : ℝ) ^ (5 / 16 : ℝ) := by
    have h := halve _ _ (halve _ _ (halve _ _ (halve _ _ hu0)))
    norm_num at h ⊢
    exact h
  have hv : (V : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by
    have h := halve _ _ (halve _ _ (halve _ _ hv0))
    norm_num at h ⊢
    exact h
  have ht : (T : ℝ) ≤ (X : ℝ) ^ (7 / 16 : ℝ) := Nat.floor_le (by positivity)
  have hQ : (Q : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
  have hw : (W : ℝ) ≤ (X : ℝ) ^ (1 / 32 : ℝ) := Nat.floor_le (by positivity)
  have mono {b e : ℝ} (h : b ≤ (X : ℝ) ^ e) (he : e ≤ 15 / 32) :
      b ≤ (X : ℝ) ^ (15 / 32 : ℝ) :=
    h.trans (Real.rpow_le_rpow_of_exponent_le hx1 he)
  have huv : (U : ℝ) * (V : ℝ) ≤ (X : ℝ) ^ (15 / 32 : ℝ) := by
    apply mono _ (by norm_num : (7 / 16 : ℝ) ≤ 15 / 32)
    calc
      _ ≤ (X : ℝ) ^ (5 / 16 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) :=
        mul_le_mul hu hv (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hxpos]; norm_num
  have htw : (T : ℝ) * (W : ℝ) ≤ (X : ℝ) ^ (15 / 32 : ℝ) := by
    calc
      _ ≤ (X : ℝ) ^ (7 / 16 : ℝ) * (X : ℝ) ^ (1 / 32 : ℝ) :=
        mul_le_mul ht hw (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hxpos]; norm_num
  have hterms : 2 * ((V : ℝ) + W) + 4 * ((U : ℝ) + T) +
      2 * ((U : ℝ) * V + (T : ℝ) * W) ≤ 16 * (X : ℝ) ^ (15 / 32 : ℝ) := by
    nlinarith only [mono hu (by norm_num), mono hv (by norm_num), mono ht (by norm_num),
      mono hw (by norm_num), huv, htw]
  have hpowered : (X : ℝ) ^ (31 / 32 : ℝ) * L ≤ (X : ℝ) / L ^ A := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hLpos A)).2
    calc
      (X : ℝ) ^ (31 / 32 : ℝ) * L * L ^ A = (X : ℝ) ^ (31 / 32 : ℝ) * L ^ (A + 1) := by
        rw [Real.rpow_add_one (ne_of_gt hLpos)]
        ring
      _ ≤ (X : ℝ) ^ (31 / 32 : ℝ) * (X : ℝ) ^ (1 / 32 : ℝ) :=
        mul_le_mul_of_nonneg_left hLL (by positivity)
      _ = (X : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
  refine ⟨hLpos.le, ?_⟩
  calc
    _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (16 * (X : ℝ) ^ (15 / 32 : ℝ) * L) :=
      mul_le_mul hQ (mul_le_mul_of_nonneg_right hterms hLpos.le) (by positivity) (by positivity)
    _ = 16 * ((X : ℝ) ^ (31 / 32 : ℝ) * L) := by
      calc
        _ = 16 * (((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (15 / 32 : ℝ)) * L) := by ring
        _ = _ := by rw [← Real.rpow_add hxpos]; norm_num
    _ ≤ 16 * ((X : ℝ) / L ^ A) := mul_le_mul_of_nonneg_left hpowered (by norm_num)
    _ = _ := by ring

private theorem cutoff_one_mangoldt : cutoff 1 vonMangoldt = 0 := by
  ext n
  change (if n ≤ 1 then vonMangoldt n else 0) = 0
  split_ifs with hn
  · have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl
    · exact vonMangoldt.map_zero
    · exact vonMangoldt_apply_one
  · rfl

set_option maxHeartbeats 600000 in
private theorem typeII_log_correction (A B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
      let hi := ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊
      let lo := ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ B⌋₊
      let T := ⌊(X : ℝ) ^ (7 / 16 : ℝ)⌋₊
      let W := ⌊(X : ℝ) ^ (1 / 32 : ℝ)⌋₊
      let Q₀ := (Ioc lo hi).filter (fun q => ∀ p ∈ q.primeFactors, p ^ 4 ≤ X)
      let Q := Q₀.filter (fun q => ¬ ∃ d ∈ Ioc W hi, d ^ (2 : ℕ) ∣ q)
      let cut (H : ℕ) (w : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
        ⟨fun n => if n ≤ H then w n else 0, (ite_eq_left (Nat.zero_le H)).trans w.map_zero⟩
      let m : ArithmeticFunction ℝ := moebius
      let D := ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ (A + 1)⌋₊
      let f := (m - cut T m) * ((vonMangoldt - cut W vonMangoldt) * (zeta : ArithmeticFunction ℝ)) -
        (m - cut D m) * ArithmeticFunction.log
      ∃ E : ℕ → ℝ,
        (∀ q ∈ Q, 0 ≤ E q ∧ ∀ r < q, r.Coprime q →
          |(∑ n ∈ (Ioc 0 X).filter (fun n => Nat.ModEq q n r), f n) -
            (∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime q), f n) /
              (q.totient : ℝ)| ≤ E q) ∧
        (∑ q ∈ Q, E q) ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  obtain ⟨N, hN⟩ := typeII_cutoff_asymptotic A
  refine ⟨22, by norm_num, max 2 N, ?_⟩
  intro X hX hi lo T W Q₀ Q cut m D f
  let L := Real.log (X : ℝ)
  have hx1 : 1 < X := (show 1 < (2 : ℕ) by decide).trans_le ((le_max_left 2 N).trans hX)
  have hx : 1 < (X : ℝ) := by exact_mod_cast hx1
  have hpos : 0 < L := Real.log_pos hx
  let bound := (2 * ((W : ℝ) + 1) + 4 * ((T : ℝ) + D) +
    2 * ((T : ℝ) * W + D)) * L
  have hbound : 0 ≤ bound := by
    dsimp only [bound]
    positivity
  have inBand (q : ℕ) (hq : q ∈ Q) : q ∈ Ioc lo hi :=
    (mem_filter.mp (mem_filter.mp hq).1).1
  refine ⟨fun _ => bound, ?_, ?_⟩
  · intro q hq
    have hq_pos : 0 < q := (Nat.zero_le lo).trans_lt (mem_Ioc.mp (inBand q hq)).1
    refine ⟨hbound, ?_⟩
    intro r hr hrc
    change |progression X q r f -
      (∑ n ∈ (Ioc 0 X).filter (fun n => n.Coprime q), f n) / (q.totient : ℝ)| ≤ bound
    have h := typeII_cutoff_pointwise X T W D 1 q r hq_pos hr hrc hpos.le
    dsimp only at h
    rw [cutoff_one_mangoldt, sub_zero, vonMangoldt_mul_zeta] at h
    have hcut : cut = cutoff := rfl
    simp only [f, hcut, m, bound, L]
    simpa only [Nat.cast_one, mul_one] using h
  · have hcard : Q.card ≤ hi := by
      have sub : Q ⊆ Ioc 0 hi := by
        intro q hq
        have hmem := mem_Ioc.mp (inBand q hq)
        exact mem_Ioc.mpr ⟨(Nat.zero_le lo).trans_lt hmem.1, hmem.2⟩
      simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card sub
    let R := (X : ℝ) ^ (1 / 2 : ℝ)
    have hR : 0 ≤ R := Real.rpow_nonneg (by positivity) _
    have hhi : (hi : ℝ) ≤ R := Nat.floor_le hR
    have hD : (D : ℝ) ≤ R / L ^ (A + 1) :=
      Nat.floor_le (div_nonneg hR (Real.rpow_nonneg hpos.le _))
    have hR2 : R * R = (X : ℝ) := by
      dsimp only [R]
      rw [← Real.rpow_add (by linarith : 0 < (X : ℝ))]
      norm_num
    let U₀ := (X ^ (5 : ℕ)).sqrt.sqrt.sqrt.sqrt
    let V₀ := X.sqrt.sqrt.sqrt
    let base := (2 * ((V₀ : ℝ) + W) + 4 * ((U₀ : ℝ) + T) +
      2 * ((U₀ : ℝ) * V₀ + (T : ℝ) * W)) * L
    have hbase : (hi : ℝ) * base ≤ 16 * (X : ℝ) / L ^ A :=
      (hN X ((le_max_right 2 N).trans hX)).2
    have hV₀Nat : (1 : ℕ) ≤ V₀ :=
      (show 1 = (1 : ℕ).sqrt.sqrt.sqrt by decide).le.trans
        (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hx1.le)))
    have hV₀ : (1 : ℝ) ≤ (V₀ : ℝ) := by exact_mod_cast hV₀Nat
    have bound_le : bound ≤ base + 6 * (D : ℝ) * L := by
      dsimp only [bound, base]
      calc
        _ = (2 * ((W : ℝ) + 1) + 4 * (T : ℝ) + 2 * ((T : ℝ) * W)) * L +
            6 * (D : ℝ) * L := by ring
        _ ≤ _ := by
          refine add_le_add ?_ le_rfl
          apply mul_le_mul_of_nonneg_right _ hpos.le
          nlinarith only [hV₀, Nat.cast_nonneg (α := ℝ) U₀,
            mul_nonneg (Nat.cast_nonneg (α := ℝ) U₀) (Nat.cast_nonneg (α := ℝ) V₀)]
    have extra_le : (hi : ℝ) * (6 * (D : ℝ) * L) ≤ 6 * (X : ℝ) / L ^ A := by
      calc
        _ ≤ R * (6 * (R / L ^ (A + 1)) * L) := by
          exact mul_le_mul hhi
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num)) hpos.le)
            (by positivity) hR
        _ = 6 * (R * R) / L ^ A := by
          rw [Real.rpow_add_one hpos.ne']
          field_simp
        _ = _ := by rw [hR2]
    calc
      (∑ _q ∈ Q, bound) = (Q.card : ℝ) * bound := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (hi : ℝ) * bound := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hbound
      _ ≤ (hi : ℝ) * (base + 6 * (D : ℝ) * L) :=
        mul_le_mul_of_nonneg_left bound_le (by positivity)
      _ = (hi : ℝ) * base + (hi : ℝ) * (6 * (D : ℝ) * L) := by rw [mul_add]
      _ ≤ 16 * (X : ℝ) / L ^ A + 6 * (X : ℝ) / L ^ A := by exact add_le_add hbase extra_le
      _ = 22 * (X : ℝ) / L ^ A := by ring

end TypeIICorrection

-- The earlier Type I proof uses complete residue blocks and Abel summation.
-- https://www.movan.tech/goldbach/api/task?lemma=L-goldbach-cut-fc2ee0ea26307ce05b875b33
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5333
-- The cutoff correction combines the old polynomial cutoffs with the new
-- logarithmic cutoff. The proof gives the uniform constant 22.

theorem Conjectures.Cuts.Task3c4ce5fbd1f7d0d18bca671e : (∀ (x1 x2 : ℝ),   (0 : ℝ) < x1 →     (0 : ℝ) < x2 →       ∃ (x5 : ℝ),         (0 : ℝ) < x5 ∧           ∃ (x6 : ℕ),             ∀ x7 ≥ x6,               have x9 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ)⌋₊;               have x10 : Finset ℕ := {x10 ∈ Finset.Ioc ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ) / Real.log (↑x7 : ℝ) ^ x2⌋₊ x9 | ∀ x11 ∈ x10.primeFactors, x11 ^ (4 : ℕ) ≤ x7};               have x11 : Finset ℕ := {x11 ∈ x10 | ¬∃ x12 ∈ Finset.Ioc ⌊(↑x7 : ℝ) ^ (1 / 32 : ℝ)⌋₊ x9, x12 ^ (2 : ℕ) ∣ x11};               have x12 : ℕ → ArithmeticFunction ℝ → ArithmeticFunction ℝ := fun (x12 : ℕ) (x13 : ArithmeticFunction ℝ) => { toFun := fun (x14 : ℕ) => if x14 ≤ x12 then (x13 : ℕ → ℝ) x14 else (0 : ℝ), map_zero' := Eq.trans (ite_eq_left (Nat.zero_le x12)) ArithmeticFunction.map_zero : ZeroHom ℕ ℝ };               have x13 : ArithmeticFunction ℝ := (↑ArithmeticFunction.moebius : ArithmeticFunction ℝ);               have x14 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ) / Real.log (↑x7 : ℝ) ^ (x1 + (1 : ℝ))⌋₊;               have x15 : ArithmeticFunction ℝ := (x13 - x12 ⌊(↑x7 : ℝ) ^ (7 / 16 : ℝ)⌋₊ x13) * ((ArithmeticFunction.vonMangoldt - x12 ⌊(↑x7 : ℝ) ^ (1 / 32 : ℝ)⌋₊ ArithmeticFunction.vonMangoldt) * (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ)) - (x13 - x12 x14 x13) * ArithmeticFunction.log;               ∃ (x16 : ℕ → ℝ), (∀ x17 ∈ x11, (0 : ℝ) ≤ x16 x17 ∧ ∀ x19 < x17, x19.Coprime x17 → |∑ x22 ∈ Finset.Ioc (0 : ℕ) x7 with x22 ≡ x19 [MOD x17], (x15 : ℕ → ℝ) x22 - (∑ x22 ∈ Finset.Ioc (0 : ℕ) x7 with x22.Coprime x17, (x15 : ℕ → ℝ) x22) / (↑x17.totient : ℝ)| ≤ x16 x17) ∧ ∑ x17 ∈ x11, x16 x17 ≤ x5 * (↑x7 : ℝ) / Real.log (↑x7 : ℝ) ^ x1) := by
  intro A B _ _
  exact TypeIICorrection.typeII_log_correction A B
