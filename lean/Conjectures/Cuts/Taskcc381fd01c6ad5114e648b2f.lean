import Mathlib
import Conjectures.Goldbach.SelbergSharpLargeSieve
import Conjectures.Goldbach.FareySpacingLower

/-!
# Cut `L-goldbach-cut-cc381fd01c6ad5114e648b2f`

Premise 2/2 of the cut `L-goldbach-cut-1d51ebd1d22728a5823d93de`.

For every `ε > 0` and all large even `n`, the signed integral of the squared prime-log
exponential sum over the arc set `(x10 n ∩ x11 n) \ x12 n` is at least `-ε n / 2`.

Method.  Any point of `x10 n ∩ x11 n` outside `x12 n` has a witness `a/q` with
`⌊n^{1/4}⌋₊ < q ≤ ⌊n^{1/3}⌋₊` (a witness with `q ≤ ⌊n^{1/4}⌋₊` would also witness `x12 n`,
the radii being identical), so the set is contained in the band of arcs with
`Q₄(n) < q ≤ Q₁(n)`.  Over that band the squared sum is bounded in absolute value by a
large sieve (the Farey fractions with `q ≤ Q₁(n)` are `Q₁(n)^{-2}`-separated), which gives
`∫ |S|² ≤ 2 R(n) (n + 1 + Q₁(n)²) ∑ |w_k|²  =  O(n^{11/12} (log n)^4) = o(n)`.

Adapted from `Conjectures.Goldbach.WideSignedRemainderBridge` (arc covering and
measurability pattern) and `Conjectures.Goldbach.FrontierMedcoreBvBand`.
-/

namespace Conjectures.Cuts.Taskcc381fd01c6ad5114e648b2f_aux

open scoped BigOperators
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann
open Finset
open MeasureTheory

noncomputable def W (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k:ℝ) else 0
noncomputable def PH (t : ℝ) : ℂ := Complex.exp (((2*Real.pi*t : ℝ) : ℂ) * Complex.I)
noncomputable def SS (n : ℕ) (t : ℝ) : ℂ := ∑ k ∈ Finset.range (n+1), (W k : ℂ) * PH ((k:ℝ)*t)
noncomputable def FF (n : ℕ) (t : ℝ) : ℂ := (SS n t)^2 * PH (-(n:ℝ)*t)
def QQ (n : ℕ) : ℕ := (Nat.log 2 (n+2))^2
noncomputable def QQ1 (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
noncomputable def QQ4 (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/4:ℝ)⌋₊
noncomputable def rad (n q : ℕ) : ℝ := (QQ n : ℝ) * (n:ℝ)^(1/6:ℝ) / ((q:ℝ)*(n:ℝ))
noncomputable def Rr (n : ℕ) : ℝ := (QQ n : ℝ) * (n:ℝ)^(1/6:ℝ) / (((QQ4 n : ℝ)+1)*(n:ℝ))
def num (q : ℕ) : Finset ℕ := (Finset.range (q+1)).filter (fun a => Nat.Coprime a q)
noncomputable def Band (n : ℕ) : Set ℝ := {t | ∃ q a : ℕ, QQ4 n < q ∧ q ≤ QQ1 n ∧ a ≤ q ∧ Nat.Coprime a q ∧
  |t - (a:ℝ)/(q:ℝ)| ≤ rad n q}
noncomputable def Inner (n : ℕ) : Set ℝ := {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ QQ1 n ∧ a ≤ q ∧ Nat.Coprime a q ∧
  |t - (a:ℝ)/(q:ℝ)| ≤ rad n q}
noncomputable def Quarter (n : ℕ) : Set ℝ := {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ QQ4 n ∧ a ≤ q ∧ Nat.Coprime a q ∧
  |t - (a:ℝ)/(q:ℝ)| ≤ rad n q}
noncomputable def pairSet (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc (QQ4 n) (QQ1 n)).biUnion (fun q => (num q).image (fun a => (q, a)))

lemma PH_add (u v : ℝ) : PH (u + v) = PH u * PH v := by
  unfold PH
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma PH_norm (t : ℝ) : ‖PH t‖ = 1 := by
  unfold PH
  exact Complex.norm_exp_ofReal_mul_I _

lemma FF_norm (n : ℕ) (t : ℝ) : ‖FF n t‖ = ‖SS n t‖^2 := by
  unfold FF
  rw [norm_mul, norm_pow, PH_norm, mul_one]

lemma inner_sub_quarter_subset (n : ℕ) : (Inner n \ Quarter n) ⊆ Band n := by
  intro t ht
  obtain ⟨q, a, hq1, hqQ1, ha, hcop, hnear⟩ := ht.1
  have hq4 : QQ4 n < q := by
    by_contra hle
    push Not at hle
    exact ht.2 ⟨q, a, hq1, hle, ha, hcop, hnear⟩
  exact ⟨q, a, hq4, hqQ1, ha, hcop, hnear⟩

lemma mem_pairSet {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairSet n) :
    QQ4 n < p.1 ∧ p.1 ≤ QQ1 n ∧ p.2 ≤ p.1 ∧ Nat.Coprime p.2 p.1 := by
  unfold pairSet at hp
  rw [Finset.mem_biUnion] at hp
  obtain ⟨q, hq, hp⟩ := hp
  rw [Finset.mem_image] at hp
  obtain ⟨a, ha, rfl⟩ := hp
  unfold num at ha
  rw [Finset.mem_filter, Finset.mem_range] at ha
  exact ⟨(Finset.mem_Ioc.mp hq).1, (Finset.mem_Ioc.mp hq).2, by omega, ha.2⟩

lemma sum_pairSet (n : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ q ∈ Finset.Ioc (QQ4 n) (QQ1 n), ∑ a ∈ num q, F q a) = ∑ p ∈ pairSet n, F p.1 p.2 := by
  unfold pairSet
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_image]
    intro a _ a' _ h
    exact (Prod.mk.inj h).2
  · intro q _ q' _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [Finset.mem_image] at hp hp'
    obtain ⟨a, _, rfl⟩ := hp
    obtain ⟨a', _, h'⟩ := hp'
    exact hne (Prod.mk.inj h').1.symm

lemma sep (n : ℕ) (hn : 1 ≤ n) :
    CircleSeparated (fun p : {p : ℕ × ℕ // p ∈ pairSet n} => (p.val.2:ℝ)/(p.val.1:ℝ))
      (1/((QQ1 n : ℝ)^2)) := by
  intro p p' hne m
  have hp := mem_pairSet p.property
  have hp' := mem_pairSet p'.property
  have hq4 : 1 ≤ QQ4 n :=
    Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  have hq : 2 ≤ p.val.1 := by omega
  have hq' : 2 ≤ p'.val.1 := by omega
  have ha : p.val.2 < p.val.1 := by
    have hle := hp.2.2.1
    have hcop := hp.2.2.2
    by_contra h
    have heq : p.val.2 = p.val.1 := by omega
    rw [heq] at hcop
    have := (Nat.coprime_self p.val.1).mp hcop
    omega
  have ha' : p'.val.2 < p'.val.1 := by
    have hle := hp'.2.2.1
    have hcop := hp'.2.2.2
    by_contra h
    have heq : p'.val.2 = p'.val.1 := by omega
    rw [heq] at hcop
    have := (Nat.coprime_self p'.val.1).mp hcop
    omega
  have hne' : p.val.1 ≠ p'.val.1 ∨ p.val.2 % p.val.1 ≠ p'.val.2 % p'.val.1 := by
    by_cases h : p.val.1 = p'.val.1
    · right
      have h1 : p.val.2 % p.val.1 = p.val.2 := Nat.mod_eq_of_lt ha
      have h2 : p'.val.2 % p'.val.1 = p'.val.2 := Nat.mod_eq_of_lt ha'
      rw [h1, h2]
      intro hab
      apply hne
      apply Subtype.ext
      apply Prod.ext
      · exact h
      · exact hab
    · exact Or.inl h
  exact Conjectures.Goldbach.FareySpacingLower (QQ1 n) p.val.2 p'.val.2 p.val.1 p'.val.1
    (by omega) hp.2.1 (by omega) hp'.2.1 hp.2.2.2 hp'.2.2.2 hne' m

lemma my_sieve {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hx : CircleSeparated x δ) (N : ℕ) (a : ℕ → ℂ) :
    (∑ s : ι, ‖∑ k ∈ Finset.range (N + 1), a k * Complex.exp (((2 * Real.pi * ((k : ℝ) * x s) : ℝ) : ℂ) * Complex.I)‖ ^ 2)
      ≤ (((N + 1 : ℕ) : ℝ) + 1 / δ) * ∑ k ∈ Finset.range (N + 1), ‖a k‖ ^ 2 := by
  have h := separated_additive_sieve x δ hδ hx (N + 1) 0 (fun j : Fin (N + 1) => a j.val)
  have hstep : ∀ s : ι,
      (∑ j : Fin (N + 1), a j.val * sieveHalfPhase (2 * ((0 : ℝ) + (j.val : ℝ)) * x s))
        = ∑ k ∈ Finset.range (N + 1),
            a k * Complex.exp (((2 * Real.pi * ((k : ℝ) * x s) : ℝ) : ℂ) * Complex.I) := by
    intro s
    rw [← sum_fin_eq_sum_range (N + 1)
      (fun k => a k * Complex.exp (((2 * Real.pi * ((k : ℝ) * x s) : ℝ) : ℂ) * Complex.I))]
    apply Finset.sum_congr rfl
    intro j _
    rw [phase_exp_two_zero]
  calc (∑ s : ι, ‖∑ k ∈ Finset.range (N + 1),
        a k * Complex.exp (((2 * Real.pi * ((k : ℝ) * x s) : ℝ) : ℂ) * Complex.I)‖ ^ 2)
      = ∑ s : ι, ‖∑ j : Fin (N + 1), a j.val * sieveHalfPhase (2 * ((0 : ℝ) + (j.val : ℝ)) * x s)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro s _
        rw [hstep s]
    _ ≤ (((N + 1 : ℕ) : ℝ) + 1 / δ) * ∑ j : Fin (N + 1), ‖a j.val‖ ^ 2 := h
    _ = (((N + 1 : ℕ) : ℝ) + 1 / δ) * ∑ k ∈ Finset.range (N + 1), ‖a k‖ ^ 2 := by
        congr 1
        exact sum_fin_eq_sum_range (N + 1) (fun k => ‖a k‖ ^ 2)

lemma SS_eq (n : ℕ) (β t : ℝ) :
    SS n (β + t) = ∑ k ∈ Finset.range (n+1),
      ((W k : ℂ) * PH ((k:ℝ)*β)) * Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
  unfold SS
  apply Finset.sum_congr rfl
  intro k _
  have hk : (k:ℝ) * (β + t) = (k:ℝ)*β + (k:ℝ)*t := by ring
  rw [hk, PH_add]
  unfold PH
  ring

lemma LS (n : ℕ) (hn : 1 ≤ n) (β : ℝ) :
    (∑ q ∈ Finset.Ioc (QQ4 n) (QQ1 n), ∑ a ∈ num q, ‖SS n (β + (a:ℝ)/(q:ℝ))‖^2)
      ≤ (((n+1 : ℕ) : ℝ) + (QQ1 n : ℝ)^2) * ∑ k ∈ Finset.range (n+1), ‖(W k : ℂ)‖^2 := by
  have hQ1 : 1 ≤ QQ1 n :=
    Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  rw [sum_pairSet]
  have h := my_sieve (fun p : {p : ℕ × ℕ // p ∈ pairSet n} => (p.val.2:ℝ)/(p.val.1:ℝ))
    (1/((QQ1 n : ℝ)^2)) (by positivity) (sep n hn) n (fun k => (W k : ℂ) * PH ((k:ℝ)*β))
  have h1 : (∑ p ∈ pairSet n, ‖SS n (β + (p.2:ℝ)/(p.1:ℝ))‖^2)
      = ∑ p : {p : ℕ × ℕ // p ∈ pairSet n}, ‖SS n (β + (p.val.2:ℝ)/(p.val.1:ℝ))‖^2 :=
    (Finset.sum_coe_sort _ _).symm
  rw [h1]
  have h2 : (∑ p : {p : ℕ × ℕ // p ∈ pairSet n}, ‖SS n (β + (p.val.2:ℝ)/(p.val.1:ℝ))‖^2)
      = ∑ p : {p : ℕ × ℕ // p ∈ pairSet n},
          ‖∑ k ∈ Finset.range (n+1), ((W k : ℂ) * PH ((k:ℝ)*β)) *
            Complex.exp (((2 * Real.pi * ((k : ℝ) * ((p.val.2:ℝ)/(p.val.1:ℝ))) : ℝ) : ℂ) * Complex.I)‖^2 := by
    apply Finset.sum_congr rfl
    intro p _
    rw [SS_eq]
  rw [h2]
  refine h.trans (le_of_eq ?_)
  congr 1
  · rw [one_div, one_div, inv_inv]
  · apply Finset.sum_congr rfl
    intro k _
    rw [norm_mul, PH_norm, mul_one]

lemma E_bound (n : ℕ) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.range (n+1), ‖(W k : ℂ)‖^2) ≤ 2 * (n:ℝ) * (Real.log n)^2 := by
  have hpt : ∀ k ∈ Finset.range (n+1), ‖(W k : ℂ)‖^2 ≤ (Real.log n)^2 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk' : k ≤ n := by omega
    unfold W
    split_ifs with h
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast h.one_lt.le))]
      have hle : Real.log (k:ℝ) ≤ Real.log (n:ℝ) :=
        Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast hk')
      have hnn : 0 ≤ Real.log (k:ℝ) := Real.log_nonneg (by exact_mod_cast h.one_lt.le)
      nlinarith
    · simp only [Complex.norm_real, Real.norm_eq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sq_nonneg]
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  calc (∑ k ∈ Finset.range (n+1), ‖(W k : ℂ)‖^2)
      ≤ ∑ _k ∈ Finset.range (n+1), (Real.log n)^2 := Finset.sum_le_sum hpt
    _ = ((n+1 : ℕ) : ℝ) * (Real.log n)^2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 2 * (n:ℝ) * (Real.log n)^2 := by
        have hle : ((n+1 : ℕ) : ℝ) ≤ 2 * (n:ℝ) := by exact_mod_cast (show n+1 ≤ 2*n by omega)
        nlinarith [sq_nonneg (Real.log n)]

lemma integral_bound (n : ℕ) (hn : 2 ≤ n) (A : Set ℝ) (hAm : MeasurableSet A) (hA : A ⊆ Band n) :
    ‖∫ t in (0:ℝ)..1, A.indicator (FF n) t‖ ≤
      2 * Rr n * (((n+1 : ℕ) : ℝ) + (QQ1 n : ℝ)^2) * (2 * (n:ℝ) * (Real.log n)^2) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hRnn : 0 ≤ Rr n := by
    unfold Rr
    have hden : (0:ℝ) < ((QQ4 n : ℝ) + 1) * (n:ℝ) := by positivity
    exact div_nonneg (by positivity) hden.le
  have hcont : Continuous (fun t : ℝ => ‖SS n t‖^2) := by
    simp only [SS, PH, W]
    fun_prop
  let c : ℕ → ℕ → ℝ := fun q a => (a:ℝ)/(q:ℝ)
  let g : ℝ → ℝ := fun t => ‖SS n t‖^2
  let Fc : ℕ → ℕ → ℝ → ℝ := fun q a t =>
    (Set.Icc (c q a - Rr n) (c q a + Rr n)).indicator g t
  let G : ℝ → ℝ := fun t => ∑ q ∈ Finset.Ioc (QQ4 n) (QQ1 n), ∑ a ∈ num q, Fc q a t
  have hFint (q a : ℕ) : Integrable (Fc q a) volume :=
    (hcont.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hGint : Integrable G volume :=
    integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun a _ => hFint q a
  have hFnn (q a : ℕ) (t : ℝ) : 0 ≤ Fc q a t := by
    by_cases h : t ∈ Set.Icc (c q a - Rr n) (c q a + Rr n)
    · simpa only [Fc, Set.indicator_of_mem h] using sq_nonneg ‖SS n t‖
    · simp [Fc, h]
  have hGnn (t : ℝ) : 0 ≤ G t :=
    Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun a _ => hFnn q a t
  have hdom (t : ℝ) : ‖A.indicator (FF n) t‖ ≤ G t := by
    by_cases ht : t ∈ A
    · rw [Set.indicator_of_mem ht, FF_norm]
      obtain ⟨q, a, hq4, hq1, ha, hcop, hnear⟩ := hA ht
      have hqmem : q ∈ Finset.Ioc (QQ4 n) (QQ1 n) := Finset.mem_Ioc.mpr ⟨hq4, hq1⟩
      have hamem : a ∈ num q := by
        unfold num
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcop⟩
      have hrad : rad n q ≤ Rr n := by
        unfold rad Rr
        refine div_le_div_of_nonneg_left ?_ ?_ ?_
        · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        · positivity
        · have hqle : (QQ4 n : ℝ) + 1 ≤ (q:ℝ) := by exact_mod_cast (by omega : QQ4 n + 1 ≤ q)
          nlinarith
      have htF : t ∈ Set.Icc (c q a - Rr n) (c q a + Rr n) := by
        have h := abs_le.mp (hnear.trans hrad)
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      calc g t = Fc q a t := (Set.indicator_of_mem htF g).symm
        _ ≤ ∑ b ∈ num q, Fc q b t := Finset.single_le_sum (fun b _ => hFnn q b t) hamem
        _ ≤ ∑ r ∈ Finset.Ioc (QQ4 n) (QQ1 n), ∑ b ∈ num r, Fc r b t :=
            Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun b _ => hFnn r b t) hqmem
    · simp only [Set.indicator_of_notMem ht, norm_zero]
      exact hGnn t
  have hInt : IntervalIntegrable (fun t => ‖A.indicator (FF n) t‖) volume 0 1 := by
    have h1 : (fun t => ‖A.indicator (FF n) t‖) = A.indicator g := by
      funext t
      by_cases ht : t ∈ A
      · simp [Set.indicator_of_mem ht, FF_norm, g]
      · simp [Set.indicator_of_notMem ht, g]
    rw [h1, intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have h2 := (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h2
    exact h2.indicator hAm
  have hGint' : IntervalIntegrable G volume 0 1 := hGint.intervalIntegrable
  have htr (q a : ℕ) : (∫ t, Fc q a t) = ∫ β in (-Rr n)..(Rr n), g (β + c q a) := by
    rw [intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_of_le (by linarith)]
    unfold Fc
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc]
    congr 1 <;> congr 1 <;> ring
  have hG1 : (∫ t, G t) = ∑ q ∈ Finset.Ioc (QQ4 n) (QQ1 n), ∑ a ∈ num q, ∫ t, Fc q a t := by
    dsimp only [G]
    rw [integral_finsetSum _ (fun q _ => integrable_finsetSum _ fun a _ => hFint q a)]
    apply Finset.sum_congr rfl
    intro q _
    exact integral_finsetSum _ (fun a _ => hFint q a)
  have hG2 : (∑ q ∈ Finset.Ioc (QQ4 n) (QQ1 n), ∑ a ∈ num q, ∫ t, Fc q a t) =
      ∑ q ∈ Finset.Ioc (QQ4 n) (QQ1 n), ∑ a ∈ num q, ∫ β in (-Rr n)..(Rr n), g (β + c q a) := by
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro a _
    exact htr q a
  have hG3a (q : ℕ) : (∑ a ∈ num q, ∫ β in (-Rr n)..(Rr n), g (β + c q a)) =
      ∫ β in (-Rr n)..(Rr n), ∑ a ∈ num q, g (β + c q a) :=
    (intervalIntegral.integral_finsetSum (fun a _ =>
      (hcont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)).symm
  have hG3 : (∑ q ∈ Finset.Ioc (QQ4 n) (QQ1 n), ∑ a ∈ num q,
        ∫ β in (-Rr n)..(Rr n), g (β + c q a)) =
      ∫ β in (-Rr n)..(Rr n), ∑ q ∈ Finset.Ioc (QQ4 n) (QQ1 n), ∑ a ∈ num q, g (β + c q a) := by
    rw [Finset.sum_congr rfl (fun q _ => hG3a q)]
    exact (intervalIntegral.integral_finsetSum (fun q _ =>
      (continuous_finsetSum _ fun a _ =>
        hcont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)).symm
  have hGeq : (∫ t, G t) =
      ∫ β in (-Rr n)..(Rr n), ∑ q ∈ Finset.Ioc (QQ4 n) (QQ1 n), ∑ a ∈ num q,
        ‖SS n (β + c q a)‖^2 := by
    rw [hG1, hG2, hG3]
  have hLS : ∀ β : ℝ,
      (∑ q ∈ Finset.Ioc (QQ4 n) (QQ1 n), ∑ a ∈ num q, ‖SS n (β + c q a)‖^2)
        ≤ (((n+1 : ℕ) : ℝ) + (QQ1 n : ℝ)^2) * (2 * (n:ℝ) * (Real.log n)^2) := by
    intro β
    have := LS n (by omega) β
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left (E_bound n hn) (by positivity)
  calc ‖∫ t in (0:ℝ)..1, A.indicator (FF n) t‖
      ≤ ∫ t in (0:ℝ)..1, ‖A.indicator (FF n) t‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0:ℝ)..1, G t :=
        intervalIntegral.integral_mono_on zero_le_one hInt hGint' (fun t _ => hdom t)
    _ ≤ ∫ t, G t := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_le_integral hGint (Filter.Eventually.of_forall hGnn)
    _ = ∫ β in (-Rr n)..(Rr n), ∑ q ∈ Finset.Ioc (QQ4 n) (QQ1 n), ∑ a ∈ num q,
          ‖SS n (β + c q a)‖^2 := hGeq
    _ ≤ ∫ _β in (-Rr n)..(Rr n),
          (((n+1 : ℕ) : ℝ) + (QQ1 n : ℝ)^2) * (2 * (n:ℝ) * (Real.log n)^2) := by
        refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ (fun β _ => hLS β)
        · apply Continuous.intervalIntegrable
          exact continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun a _ =>
            hcont.comp (continuous_id.add continuous_const)
        · exact continuous_const.intervalIntegrable _ _
    _ = 2 * Rr n * (((n+1 : ℕ) : ℝ) + (QQ1 n : ℝ)^2) * (2 * (n:ℝ) * (Real.log n)^2) := by
        rw [intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring

lemma measurable_arcs4 (P₁ P₂ P₃ P₄ : ℕ → ℕ → Prop) (ρ n : ℝ) :
    MeasurableSet {t : ℝ | ∃ q a : ℕ, P₁ q a ∧ P₂ q a ∧ P₃ q a ∧ P₄ q a ∧
      |t - (a:ℝ)/(q:ℝ)| ≤ ρ / ((q:ℝ) * n)} := by
  have h : {t : ℝ | ∃ q a : ℕ, P₁ q a ∧ P₂ q a ∧ P₃ q a ∧ P₄ q a ∧
        |t - (a:ℝ)/(q:ℝ)| ≤ ρ / ((q:ℝ) * n)}
      = ⋃ q : ℕ, ⋃ a : ℕ, ({t : ℝ | P₁ q a} ∩ ({t : ℝ | P₂ q a} ∩ ({t : ℝ | P₃ q a} ∩
          ({t : ℝ | P₄ q a} ∩ {t : ℝ | |t - (a:ℝ)/(q:ℝ)| ≤ ρ / ((q:ℝ) * n)})))) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  rw [h]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)))
  exact measurableSet_le (by fun_prop) (by fun_prop)

lemma measurable_inner (n : ℕ) : MeasurableSet (Inner n) :=
  measurable_arcs4 (fun q _ => 1 ≤ q) (fun q _ => q ≤ QQ1 n) (fun q a => a ≤ q)
    (fun q a => Nat.Coprime a q) ((QQ n : ℝ) * (n:ℝ)^(1/6:ℝ)) (n:ℝ)

lemma measurable_quarter (n : ℕ) : MeasurableSet (Quarter n) :=
  measurable_arcs4 (fun q _ => 1 ≤ q) (fun q _ => q ≤ QQ4 n) (fun q a => a ≤ q)
    (fun q a => Nat.Coprime a q) ((QQ n : ℝ) * (n:ℝ)^(1/6:ℝ)) (n:ℝ)

lemma numeric (n : ℕ) (hn : 3 ≤ n) :
    2 * Rr n * (((n+1 : ℕ) : ℝ) + (QQ1 n : ℝ)^2) * (2 * (n:ℝ) * (Real.log n)^2)
      ≤ 192 * (n:ℝ)^(11/12:ℝ) * (Real.log n)^4 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hlog3 : 1 ≤ Real.log (3:ℝ) := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.log (Real.exp 1) ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) h1
    rw [Real.log_exp] at h2
    exact h2
  have hlog1 : 1 ≤ Real.log n :=
    le_trans hlog3 (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hk : (Nat.log 2 (n+2) : ℝ) ≤ 4 * Real.log n := by
    have hp : 2 ^ Nat.log 2 (n+2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
    have hp' : (2:ℝ) ^ Nat.log 2 (n+2) ≤ (n:ℝ) + 2 := by exact_mod_cast hp
    have hl : Real.log ((2:ℝ) ^ Nat.log 2 (n+2)) ≤ Real.log ((n:ℝ)+2) :=
      Real.log_le_log (by positivity) hp'
    rw [Real.log_pow] at hl
    have hn2 : (n:ℝ) + 2 ≤ 2*(n:ℝ) := by linarith
    have hl2 : Real.log ((n:ℝ)+2) ≤ Real.log (2*(n:ℝ)) := Real.log_le_log (by positivity) hn2
    rw [Real.log_mul (by norm_num) hn0.ne'] at hl2
    have hlt : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have hgt : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hk0 : (0:ℝ) ≤ (Nat.log 2 (n+2) : ℝ) := Nat.cast_nonneg _
    have hk1 : (Nat.log 2 (n+2) : ℝ) * (1/2) ≤ (Nat.log 2 (n+2) : ℝ) * Real.log 2 := by
      nlinarith
    linarith
  have hQ : (QQ n : ℝ) ≤ 16 * (Real.log n)^2 := by
    unfold QQ
    push_cast
    nlinarith
  have hR : Rr n ≤ 16 * (Real.log n)^2 * (n:ℝ)^(-(13/12):ℝ) := by
    unfold Rr
    have hfloor : (n:ℝ)^(1/4:ℝ) ≤ (QQ4 n : ℝ) + 1 := by
      have h := Nat.lt_floor_add_one ((n:ℝ)^(1/4:ℝ))
      exact le_of_lt (by exact_mod_cast h)
    have hden : (n:ℝ)^(1/4:ℝ) * (n:ℝ) ≤ ((QQ4 n : ℝ) + 1) * (n:ℝ) := by nlinarith
    have hpos : (0:ℝ) < (n:ℝ)^(1/4:ℝ) * (n:ℝ) := by positivity
    have hnum : 0 ≤ (QQ n : ℝ) * (n:ℝ)^(1/6:ℝ) := by positivity
    have hstep : (QQ n : ℝ) * (n:ℝ)^(1/6:ℝ) / (((QQ4 n : ℝ) + 1) * (n:ℝ))
        ≤ (QQ n : ℝ) * (n:ℝ)^(1/6:ℝ) / ((n:ℝ)^(1/4:ℝ) * (n:ℝ)) :=
      div_le_div_of_nonneg_left hnum hpos hden
    refine hstep.trans ?_
    have hrw : (n:ℝ)^(1/6:ℝ) / ((n:ℝ)^(1/4:ℝ) * (n:ℝ)) = (n:ℝ)^(-(13/12):ℝ) := by
      have h1 : (n:ℝ)^(1/4:ℝ) * (n:ℝ) = (n:ℝ)^(5/4:ℝ) := by
        calc (n:ℝ)^(1/4:ℝ) * (n:ℝ) = (n:ℝ)^(1/4:ℝ) * (n:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
          _ = (n:ℝ)^((1/4:ℝ) + 1) := (Real.rpow_add hn0 _ _).symm
          _ = (n:ℝ)^(5/4:ℝ) := by norm_num
      rw [h1, ← Real.rpow_sub hn0]
      norm_num
    calc (QQ n : ℝ) * (n:ℝ)^(1/6:ℝ) / ((n:ℝ)^(1/4:ℝ) * (n:ℝ))
        = (QQ n : ℝ) * ((n:ℝ)^(1/6:ℝ) / ((n:ℝ)^(1/4:ℝ) * (n:ℝ))) := by ring
      _ = (QQ n : ℝ) * (n:ℝ)^(-(13/12):ℝ) := by rw [hrw]
      _ ≤ 16 * (Real.log n)^2 * (n:ℝ)^(-(13/12):ℝ) := by
          have hpos2 : 0 ≤ (n:ℝ)^(-(13/12):ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
          nlinarith
  have hC : ((n+1 : ℕ) : ℝ) + (QQ1 n : ℝ)^2 ≤ 3 * (n:ℝ) := by
    have h1 : ((n+1:ℕ):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast (show n+1 ≤ 2*n by omega)
    have h2 : (QQ1 n : ℝ) ≤ (n:ℝ)^(1/3:ℝ) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have h3 : (QQ1 n : ℝ)^2 ≤ ((n:ℝ)^(1/3:ℝ))^2 := by
      have : 0 ≤ (QQ1 n : ℝ) := Nat.cast_nonneg _
      have hp : 0 ≤ (n:ℝ)^(1/3:ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      nlinarith
    have h4a : ((n:ℝ)^(1/3:ℝ))^2 = ((n:ℝ)^(1/3:ℝ))^(2:ℝ) := (Real.rpow_two _).symm
    have h4b : ((n:ℝ)^(1/3:ℝ))^(2:ℝ) = (n:ℝ)^((1/3:ℝ)*(2:ℝ)) :=
      (Real.rpow_mul (x := (n:ℝ)) (Nat.cast_nonneg n) (1/3:ℝ) (2:ℝ)).symm
    have h4 : ((n:ℝ)^(1/3:ℝ))^2 = (n:ℝ)^(2/3:ℝ) := by
      calc ((n:ℝ)^(1/3:ℝ))^2 = ((n:ℝ)^(1/3:ℝ))^(2:ℝ) := h4a
        _ = (n:ℝ)^((1/3:ℝ)*(2:ℝ)) := h4b
        _ = (n:ℝ)^(2/3:ℝ) := by congr 1; norm_num
    have h5 : (n:ℝ)^(2/3:ℝ) ≤ (n:ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (2/3:ℝ) ≤ 1)
      simpa [Real.rpow_one] using this
    have h6 : (QQ1 n : ℝ)^2 ≤ (n:ℝ) := le_trans (le_trans h3 (le_of_eq h4)) h5
    calc ((n+1 : ℕ) : ℝ) + (QQ1 n : ℝ)^2 ≤ 2*(n:ℝ) + (n:ℝ) := add_le_add h1 h6
      _ = 3 * (n:ℝ) := by ring
  calc 2 * Rr n * (((n+1 : ℕ) : ℝ) + (QQ1 n : ℝ)^2) * (2 * (n:ℝ) * (Real.log n)^2)
      ≤ 2 * (16 * (Real.log n)^2 * (n:ℝ)^(-(13/12):ℝ)) * (3 * (n:ℝ)) *
          (2 * (n:ℝ) * (Real.log n)^2) := by
        have : 0 ≤ (2 * (n:ℝ) * (Real.log n)^2) := by positivity
        gcongr
    _ = 192 * ((n:ℝ)^(-(13/12):ℝ) * (n:ℝ) * (n:ℝ)) * (Real.log n)^4 := by ring
    _ = 192 * (n:ℝ)^(11/12:ℝ) * (Real.log n)^4 := by
        have hrw : (n:ℝ)^(-(13/12):ℝ) * (n:ℝ) * (n:ℝ) = (n:ℝ)^(11/12:ℝ) := by
          have e1 : (n:ℝ)^(-(13/12):ℝ) * (n:ℝ) = (n:ℝ)^((-(13/12):ℝ) + 1) := by
            have h := Real.rpow_add hn0 ((-(13/12):ℝ)) 1
            simpa [Real.rpow_one] using h.symm
          have e2 : (n:ℝ)^((-(13/12):ℝ) + 1) * (n:ℝ) = (n:ℝ)^((-(13/12):ℝ) + 1 + 1) := by
            have h := Real.rpow_add hn0 ((-(13/12):ℝ) + 1) 1
            simpa [Real.rpow_one] using h.symm
          calc (n:ℝ)^(-(13/12):ℝ) * (n:ℝ) * (n:ℝ)
              = (n:ℝ)^((-(13/12):ℝ) + 1) * (n:ℝ) := by rw [e1]
            _ = (n:ℝ)^((-(13/12):ℝ) + 1 + 1) := e2
            _ = (n:ℝ)^(11/12:ℝ) := by congr 1; norm_num
        rw [hrw]

lemma eventual_log (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℝ, ∀ x : ℝ, N ≤ x → (Real.log x)^4 ≤ (ε/384) * x^(1/12:ℝ) := by
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/12))
  have h2 : Filter.Tendsto (fun x : ℝ => (Real.log x)^4 / (12^4 * x^(1/12:ℝ))) Filter.atTop (nhds 0) := by
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with x hx
    have hlog : Real.log (x^(1/12:ℝ)) = (1/12) * Real.log x :=
      Real.log_rpow (by linarith : (0:ℝ) < x) (1/12)
    dsimp only [Function.comp_apply]
    rw [hlog]
    ring
  have h3 : Filter.Tendsto (fun x : ℝ => (Real.log x)^4 / x^(1/12:ℝ)) Filter.atTop (nhds 0) := by
    have heq : (fun x : ℝ => (Real.log x)^4 / x^(1/12:ℝ)) =
        fun x => (12^4 : ℝ) * ((Real.log x)^4 / (12^4 * x^(1/12:ℝ))) := by
      funext x
      have h12 : (12:ℝ)^4 ≠ 0 := by positivity
      field_simp
    rw [heq]
    simpa using h2.const_mul (12^4 : ℝ)
  have hev := h3.eventually (Iio_mem_nhds (show (0:ℝ) < ε/384 by positivity))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N 1, fun x hx => ?_⟩
  have hxN : N ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxp : 0 < x^(1/12:ℝ) := Real.rpow_pos_of_pos (by linarith) _
  exact le_of_lt ((div_lt_iff₀ hxp).mp (hN x hxN))

lemma neg_norm_le_re (z : ℂ) : -‖z‖ ≤ z.re := by
  have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have h2 : -|z.re| ≤ z.re := neg_abs_le z.re
  linarith


end Conjectures.Cuts.Taskcc381fd01c6ad5114e648b2f_aux

theorem Conjectures.Cuts.Taskcc381fd01c6ad5114e648b2f :
have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => x3 x5 x1 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => (256 : ℕ) * x6 x7 * x4 x7; have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | ∃ (x10 : ℕ) (x11 : ℕ), (1 : ℕ) ≤ x10 ∧ x10 ≤ x6 x8 ∧ x11 ≤ x10 ∧ x11.Coprime x10 ∧ |x9 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑(x7 x8) : ℝ) / ((↑x10 : ℝ) * (↑x8 : ℝ))}; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x4 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x7 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => x8 x10 \ x9 x10; have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => {x12 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), (1 : ℕ) ≤ x13 ∧ x13 ≤ x6 x11 ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x12 - (↑x14 : ℝ) / (↑x13 : ℝ)| ≤ (↑(x4 x11) : ℝ) * (↑x11 : ℝ) ^ (1 / 6 : ℝ) / ((↑x13 : ℝ) * (↑x11 : ℝ))}; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => {x13 : ℝ | ∃ (x14 : ℕ) (x15 : ℕ), (1 : ℕ) ≤ x14 ∧ x14 ≤ ⌊(↑x12 : ℝ) ^ (1 / 4 : ℝ)⌋₊ ∧ x15 ≤ x14 ∧ x15.Coprime x14 ∧ |x13 - (↑x15 : ℝ) / (↑x14 : ℝ)| ≤ (↑(x4 x12) : ℝ) * (↑x12 : ℝ) ^ (1 / 6 : ℝ) / ((↑x14 : ℝ) * (↑x12 : ℝ))}; have x13 : ℕ → Set ℝ → ℝ := fun (x13 : ℕ) (x14 : Set ℝ) => (∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), x14.indicator (x5 x13) x15).re; ∀ (x14 : ℝ), (0 : ℝ) < x14 → ∃ (x16 : ℕ), ∀ (x17 : ℕ), x16 ≤ x17 → Even x17 → -(x14 / (2 : ℝ) * (↑x17 : ℝ)) ≤ x13 x17 ((x10 x17 ∩ x11 x17) \ x12 x17) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 ε hε
  obtain ⟨N, hN⟩ := Conjectures.Cuts.Taskcc381fd01c6ad5114e648b2f_aux.eventual_log ε hε
  refine ⟨max (Nat.ceil N) 3, fun n hn _ => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hlog := hN (n:ℝ)
    (le_trans (Nat.le_ceil N) (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)))
  have hm8 : MeasurableSet (x8 n) :=
    Conjectures.Cuts.Taskcc381fd01c6ad5114e648b2f_aux.measurable_arcs4
      (fun q _ => 1 ≤ q) (fun q _ => q ≤ x6 n) (fun q a => a ≤ q)
      (fun q a => Nat.Coprime a q) (x7 n : ℝ) (n : ℝ)
  have hm9 : MeasurableSet (x9 n) :=
    Conjectures.Cuts.Taskcc381fd01c6ad5114e648b2f_aux.measurable_arcs4
      (fun q _ => 1 ≤ q) (fun q _ => q ≤ x4 n) (fun q a => a ≤ q)
      (fun q a => Nat.Coprime a q) (x7 n : ℝ) (n : ℝ)
  have hm11 : MeasurableSet (x11 n) :=
    Conjectures.Cuts.Taskcc381fd01c6ad5114e648b2f_aux.measurable_arcs4
      (fun q _ => 1 ≤ q) (fun q _ => q ≤ x6 n) (fun q a => a ≤ q)
      (fun q a => Nat.Coprime a q) (((x4 n : ℕ) : ℝ) * (n:ℝ)^(1/6:ℝ)) (n : ℝ)
  have hm12 : MeasurableSet (x12 n) :=
    Conjectures.Cuts.Taskcc381fd01c6ad5114e648b2f_aux.measurable_arcs4
      (fun q _ => 1 ≤ q) (fun q _ => q ≤ ⌊(n:ℝ)^(1/4:ℝ)⌋₊) (fun q a => a ≤ q)
      (fun q a => Nat.Coprime a q) (((x4 n : ℕ) : ℝ) * (n:ℝ)^(1/6:ℝ)) (n : ℝ)
  have hmA : MeasurableSet ((x10 n ∩ x11 n) \ x12 n) :=
    ((hm8.diff hm9).inter hm11).diff hm12
  have hA : ((x10 n ∩ x11 n) \ x12 n) ⊆
      Conjectures.Cuts.Taskcc381fd01c6ad5114e648b2f_aux.Band n := by
    intro t ht
    exact Conjectures.Cuts.Taskcc381fd01c6ad5114e648b2f_aux.inner_sub_quarter_subset n
      ⟨ht.1.2, ht.2⟩
  have hnb := Conjectures.Cuts.Taskcc381fd01c6ad5114e648b2f_aux.integral_bound n (by omega) _
    hmA hA
  have hnum := Conjectures.Cuts.Taskcc381fd01c6ad5114e648b2f_aux.numeric n hn3
  have hbound : ‖∫ t in (0:ℝ)..1, ((x10 n ∩ x11 n) \ x12 n).indicator
      (Conjectures.Cuts.Taskcc381fd01c6ad5114e648b2f_aux.FF n) t‖ ≤
      192 * (n:ℝ)^(11/12:ℝ) * (Real.log n)^4 := hnb.trans hnum
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hxp : 0 < (n:ℝ)^(11/12:ℝ) := Real.rpow_pos_of_pos hnpos _
  have hfin : 192 * (n:ℝ)^(11/12:ℝ) * (Real.log n)^4 ≤ (ε/2) * (n:ℝ) := by
    have h1 : (Real.log (n:ℝ))^4 * (n:ℝ)^(11/12:ℝ) ≤
        (ε/384) * ((n:ℝ)^(1/12:ℝ) * (n:ℝ)^(11/12:ℝ)) := by
      have := mul_le_mul_of_nonneg_right hlog hxp.le
      linarith
    have h2 : (n:ℝ)^(1/12:ℝ) * (n:ℝ)^(11/12:ℝ) = (n:ℝ) := by
      rw [← Real.rpow_add hnpos]
      norm_num [Real.rpow_one]
    rw [h2] at h1
    have h3 : 192 * (n:ℝ)^(11/12:ℝ) * (Real.log n)^4 ≤ 192 * ((ε/384) * (n:ℝ)) := by
      nlinarith
    linarith
  have hre := Conjectures.Cuts.Taskcc381fd01c6ad5114e648b2f_aux.neg_norm_le_re
    (∫ t in (0:ℝ)..1, ((x10 n ∩ x11 n) \ x12 n).indicator
      (Conjectures.Cuts.Taskcc381fd01c6ad5114e648b2f_aux.FF n) t)
  have hgoal : x13 n ((x10 n ∩ x11 n) \ x12 n) =
      (∫ t in (0:ℝ)..1, ((x10 n ∩ x11 n) \ x12 n).indicator
        (Conjectures.Cuts.Taskcc381fd01c6ad5114e648b2f_aux.FF n) t).re := rfl
  rw [hgoal]
  linarith
