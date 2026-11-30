import Mathlib
import Conjectures.Goldbach.MinorSupFourthMoment
import Conjectures.Goldbach.UnconditionalMinorFiveSixths

/-!
# Minor-arc exceptional set at N = 2X, P = floor(N^(2773/10000))

For every c > 0 the number of even m in [X/2, 2X) with |minor(m)| >= c X / log^2 X is at most
C X^(37/50).  The proof combines
* a pointwise minor-arc bound for the unweighted prime sum over (N / 10^6, N], obtained from the
  Vaughan estimate `OAI.Problem337.Vaughan.vonMangoldt_sum_log_bound` (module
  Conjectures.Goldbach.UnconditionalMinorFiveSixths) by summation by parts, the Dirichlet
  approximation step being adapted from Conjectures.Goldbach.DirichletMinorApproximation;
* the masked Parseval / Bessel inequality of Conjectures.Goldbach.MinorSupFourthMoment;
* the exponent slack 37/50 - (2 (1 - 2773/20000) - 1) = 173/10000 > 0, which absorbs log^12 N.
-/

open MeasureTheory Finset Filter
open scoped BigOperators

namespace Conjectures.Cuts.Task1ee222afe0e4dd58c9031929_aux

noncomputable def tph (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

noncomputable def tpsum (N : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ Finset.Ioc ⌊(N : ℝ) / 1000000⌋₊ N with Nat.Prime p, tph ((p : ℝ) * t)

noncomputable def tpw (N k : ℕ) : ℝ := if Nat.Prime k ∧ ⌊(N : ℝ) / 1000000⌋₊ < k ∧ k ≤ N then 1 else 0

def tarcs (N : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ ⌊(N : ℝ) ^ (2773 / 10000 : ℝ)⌋₊ ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / q| ≤ (⌊(N : ℝ) ^ (2773 / 10000 : ℝ)⌋₊ : ℝ) / ((q : ℝ) * (N : ℝ))}

theorem psum_eq_sum_pw (N : ℕ) (t : ℝ) :
    tpsum N t = ∑ k ∈ Finset.range (N + 1), ((tpw N k : ℝ) : ℂ) * tph ((k : ℝ) * t) := by
  have hset : (Finset.range (N + 1)).filter (fun k => Nat.Prime k ∧ ⌊(N : ℝ) / 1000000⌋₊ < k ∧ k ≤ N) =
      (Finset.Ioc ⌊(N : ℝ) / 1000000⌋₊ N).filter Nat.Prime := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hr, hprime, hlo, hkN⟩
      exact ⟨⟨hlo, hkN⟩, hprime⟩
    · rintro ⟨⟨hlo, hkN⟩, hprime⟩
      exact ⟨by omega, hprime, hlo, hkN⟩
  rw [tpsum, ← hset, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : Nat.Prime k ∧ ⌊(N : ℝ) / 1000000⌋₊ < k ∧ k ≤ N
  · simp [tpw, h]
  · simp [tpw, h]

theorem measurableSet_tarcs (N : ℕ) : MeasurableSet (tarcs N) := by
  set P : ℕ := ⌊(N : ℝ) ^ (2773 / 10000 : ℝ)⌋₊
  have key : tarcs N = ⋃ q ∈ Finset.range (P + 1), ⋃ a ∈ Finset.range (q + 1),
      {t : ℝ | 1 ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * (N : ℝ))} := by
    ext t
    simp only [tarcs, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, P]
    constructor
    · rintro ⟨q, a, h1, h2, h3, h4, h5⟩
      exact ⟨q, by omega, a, by omega, h1, h4, h5⟩
    · rintro ⟨q, hq, a, ha, h1, h4, h5⟩
      exact ⟨q, a, h1, by omega, by omega, h4, h5⟩
  rw [key]
  refine Finset.measurableSet_biUnion _ fun q _ => Finset.measurableSet_biUnion _ fun a _ => ?_
  by_cases h : 1 ≤ q ∧ Nat.Coprime a q
  · have : {t : ℝ | 1 ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * (N : ℝ))} =
        Set.Icc ((a : ℝ) / q - (P : ℝ) / ((q : ℝ) * (N : ℝ))) ((a : ℝ) / q + (P : ℝ) / ((q : ℝ) * (N : ℝ))) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨_, _, h5⟩
        rw [abs_le] at h5
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        refine ⟨h.1, h.2, ?_⟩
        rw [abs_le]
        constructor <;> linarith
    rw [this]
    exact measurableSet_Icc
  · have : {t : ℝ | 1 ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * (N : ℝ))} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩
      exact h ⟨h1, h2⟩
    rw [this]
    exact MeasurableSet.empty

open scoped ArithmeticFunction

namespace Core

private noncomputable def e (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private noncomputable def w (k : ℕ) : ℝ := if k.Prime then Real.log (k : ℝ) else 0

private noncomputable def S (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (u k : ℂ) * e ((k : ℝ) * t)

/-- adapted from Conjectures.Goldbach.DirichletMinorApproximation -/
private theorem keyA_core (Q n : ℕ) (t : ℝ) (hQ1 : 1 ≤ Q) (hQn : Q ≤ n) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1)
    (hmem : ¬ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * n)) :
    ∃ q a : ℕ, Q < q ∧ q ≤ n / Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * (((n / Q : ℕ) : ℝ) + 1)) := by
  have hQ0 : 0 < Q := by omega
  have hn0 : 0 < n := by omega
  have hH0 : 0 < n / Q := Nat.div_pos hQn hQ0
  have hH1 : (1 : ℝ) ≤ ((n / Q : ℕ) : ℝ) := by exact_mod_cast hH0
  have hhalf : (1 : ℝ) / (((n / Q : ℕ) : ℝ) + 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hQH : n ≤ Q * (n / Q + 1) := (Nat.lt_mul_div_succ n hQ0).le
  obtain ⟨j, k, hk0, hkH, habs⟩ := Real.exists_int_int_abs_mul_sub_le t hH0
  have hkr : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hkt0 : (0 : ℝ) ≤ (k : ℝ) * t := mul_nonneg hkr.le ht0
  have hkt1 : (k : ℝ) * t ≤ (k : ℝ) := by
    have hx := mul_le_mul_of_nonneg_left ht1 hkr.le
    linarith
  have hab1 := (abs_le.mp habs).1
  have hab2 := (abs_le.mp habs).2
  have hj0 : (0 : ℤ) ≤ j := by
    by_contra hc
    have h1 : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith
  have hjk : j ≤ k := by
    by_contra hc
    have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show k + 1 ≤ j by omega)
    linarith
  obtain ⟨kN, hkN⟩ : ∃ kN : ℕ, (kN : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk0.le⟩
  obtain ⟨jN, hjN⟩ : ∃ jN : ℕ, (jN : ℤ) = j := ⟨j.toNat, Int.toNat_of_nonneg hj0⟩
  subst hkN
  subst hjN
  have hkN0 : 0 < kN := by exact_mod_cast hk0
  have hjkN : jN ≤ kN := by exact_mod_cast hjk
  have hkNH : kN ≤ n / Q := by exact_mod_cast hkH
  have hkey : |((kN : ℕ) : ℝ) * t - ((jN : ℕ) : ℝ)| ≤ 1 / (((n / Q : ℕ) : ℝ) + 1) := by
    push_cast at habs
    exact habs
  have hd0 : 0 < Nat.gcd jN kN := Nat.gcd_pos_of_pos_right jN hkN0
  have hdle : Nat.gcd jN kN ≤ kN := Nat.gcd_le_right jN hkN0
  have hcop : Nat.Coprime (jN / Nat.gcd jN kN) (kN / Nat.gcd jN kN) :=
    Nat.coprime_div_gcd_div_gcd hd0
  have haq : jN / Nat.gcd jN kN ≤ kN / Nat.gcd jN kN :=
    Nat.div_le_div_right (c := Nat.gcd jN kN) hjkN
  have hqpos : 0 < kN / Nat.gcd jN kN := Nat.div_pos hdle hd0
  have hqle : kN / Nat.gcd jN kN ≤ kN := Nat.div_le_self _ _
  have hqd : kN / Nat.gcd jN kN * Nat.gcd jN kN = kN :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right jN kN)
  have had : jN / Nat.gcd jN kN * Nat.gcd jN kN = jN :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left jN kN)
  have hqp : (0 : ℝ) < ((kN / Nat.gcd jN kN : ℕ) : ℝ) := by exact_mod_cast hqpos
  have hnp : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast hn0
  have hqne : ((kN / Nat.gcd jN kN : ℕ) : ℝ) ≠ 0 := ne_of_gt hqp
  have hmul : ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ) * ((kN : ℕ) : ℝ)
      = ((jN : ℕ) : ℝ) := by
    have e1 : ((jN / Nat.gcd jN kN : ℕ) : ℝ) * ((Nat.gcd jN kN : ℕ) : ℝ) = ((jN : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, had]
    have e2 : ((kN / Nat.gcd jN kN : ℕ) : ℝ) * ((Nat.gcd jN kN : ℕ) : ℝ) = ((kN : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, hqd]
    calc ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ) * ((kN : ℕ) : ℝ)
        = ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ) *
            (((kN / Nat.gcd jN kN : ℕ) : ℝ) * ((Nat.gcd jN kN : ℕ) : ℝ)) := by rw [← e2]
      _ = ((jN / Nat.gcd jN kN : ℕ) : ℝ) * ((Nat.gcd jN kN : ℕ) : ℝ) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hqne]
      _ = ((jN : ℕ) : ℝ) := e1
  have hkNr : (0 : ℝ) < ((kN : ℕ) : ℝ) := by exact_mod_cast hkN0
  have hbound : |t - ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ)| ≤
      1 / (((kN / Nat.gcd jN kN : ℕ) : ℝ) * (((n / Q : ℕ) : ℝ) + 1)) := by
    have h1 : |t - ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ)| *
        ((kN : ℕ) : ℝ) = |((kN : ℕ) : ℝ) * t - ((jN : ℕ) : ℝ)| := by
      calc |t - ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ)| *
              ((kN : ℕ) : ℝ)
          = |(t - ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ)) *
              ((kN : ℕ) : ℝ)| := by rw [abs_mul, abs_of_pos hkNr]
        _ = |((kN : ℕ) : ℝ) * t - ((jN : ℕ) : ℝ)| := by
            have hz : (t - ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ)) *
                ((kN : ℕ) : ℝ) = ((kN : ℕ) : ℝ) * t - ((jN : ℕ) : ℝ) := by
              have hw : (t - ((jN / Nat.gcd jN kN : ℕ) : ℝ) /
                  ((kN / Nat.gcd jN kN : ℕ) : ℝ)) * ((kN : ℕ) : ℝ) =
                  t * ((kN : ℕ) : ℝ) - (((jN / Nat.gcd jN kN : ℕ) : ℝ) /
                    ((kN / Nat.gcd jN kN : ℕ) : ℝ)) * ((kN : ℕ) : ℝ) := by ring
              rw [hw, hmul]
              ring
            rw [hz]
    have h2 : |t - ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ)| *
        ((kN : ℕ) : ℝ) ≤ 1 / (((n / Q : ℕ) : ℝ) + 1) := by rw [h1]; exact hkey
    calc |t - ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ)|
        = (|t - ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ)| *
            ((kN : ℕ) : ℝ)) / ((kN : ℕ) : ℝ) := by
          rw [mul_div_cancel_right₀ _ (ne_of_gt hkNr)]
      _ ≤ (1 / (((n / Q : ℕ) : ℝ) + 1)) / ((kN : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h2 hkNr.le
      _ = 1 / ((((n / Q : ℕ) : ℝ) + 1) * ((kN : ℕ) : ℝ)) := by rw [div_div]
      _ = 1 / (((kN : ℕ) : ℝ) * (((n / Q : ℕ) : ℝ) + 1)) := by
          congr 1
          ring
      _ ≤ 1 / (((kN / Nat.gcd jN kN : ℕ) : ℝ) * (((n / Q : ℕ) : ℝ) + 1)) :=
          one_div_le_one_div_of_le (mul_pos hqp (by positivity))
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hqle) (by positivity))
  have harcd : Q < kN / Nat.gcd jN kN := by
    by_contra hc
    have hc' : kN / Nat.gcd jN kN ≤ Q := by omega
    apply hmem
    refine ⟨kN / Nat.gcd jN kN, jN / Nat.gcd jN kN, by omega, hc', haq, hcop, ?_⟩
    have hQHr : ((n : ℕ) : ℝ) ≤ ((Q : ℕ) : ℝ) * (((n / Q : ℕ) : ℝ) + 1) := by
      have h1 : ((n : ℕ) : ℝ) ≤ ((Q * (n / Q + 1) : ℕ) : ℝ) := by exact_mod_cast hQH
      have h2 : ((Q * (n / Q + 1) : ℕ) : ℝ) = ((Q : ℕ) : ℝ) * (((n / Q : ℕ) : ℝ) + 1) := by
        push_cast
        ring
      linarith
    have hstep : (1 : ℝ) / (((kN / Nat.gcd jN kN : ℕ) : ℝ) * (((n / Q : ℕ) : ℝ) + 1))
        ≤ ((Q : ℕ) : ℝ) / (((kN / Nat.gcd jN kN : ℕ) : ℝ) * ((n : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ (mul_pos hqp (by positivity)) (mul_pos hqp hnp)]
      calc (1 : ℝ) * (((kN / Nat.gcd jN kN : ℕ) : ℝ) * ((n : ℕ) : ℝ))
          = ((kN / Nat.gcd jN kN : ℕ) : ℝ) * ((n : ℕ) : ℝ) := by ring
        _ ≤ ((kN / Nat.gcd jN kN : ℕ) : ℝ) * (((Q : ℕ) : ℝ) * (((n / Q : ℕ) : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hQHr hqp.le
        _ = ((Q : ℕ) : ℝ) * (((kN / Nat.gcd jN kN : ℕ) : ℝ) * (((n / Q : ℕ) : ℝ) + 1)) := by
            ring
    exact hbound.trans hstep
  exact ⟨kN / Nat.gcd jN kN, jN / Nat.gcd jN kN, harcd, le_trans hqle hkNH, haq, hcop, hbound⟩

/-- adapted from Conjectures.Goldbach.UnconditionalMinorFiveSixths -/
private theorem mangoldt_pointwise_bridge (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    let w := fun k : ℕ => if k.Prime then Real.log (k : ℝ) else 0
    let e := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ):ℂ)*Complex.I)
    ‖∑ k ∈ Finset.range (n+1), ((ArithmeticFunction.vonMangoldt k - w k : ℝ):ℂ) * e ((k:ℝ)*t)‖ ≤
      2 * Real.sqrt n * Real.log n := by
  intro w e
  have hnon (k : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt k - w k := by
    by_cases hk : k.Prime <;> simp [w,hk,ArithmeticFunction.vonMangoldt_apply_prime]
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), ‖((ArithmeticFunction.vonMangoldt k - w k : ℝ):ℂ) * e ((k:ℝ)*t)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (n+1), (ArithmeticFunction.vonMangoldt k - w k) := by
      simp only [norm_mul,e,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hnon _)]
    _ = Chebyshev.psi n - Chebyshev.theta n := by
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
      simp [Chebyshev.psi,Chebyshev.theta,w,Finset.sum_filter,Finset.sum_sub_distrib]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)

private lemma sum_Ioc_sub_eq (f : ℕ → ℝ) (a b : ℕ) (h : a < b) :
    (∑ i ∈ Finset.Ioc a b, (f i - f (i + 1))) = f (a + 1) - f (b + 1) := by
  induction b generalizing a with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | rfl
    · rw [Finset.sum_Ioc_succ_top (Nat.le_of_lt h'), ih a h']
      ring
    · rw [Finset.sum_Ioc_succ_top le_rfl, Finset.Ioc_self, Finset.sum_empty, zero_add]

private lemma sum_Ioc_sub_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (a b : ℕ) :
    (∑ i ∈ Finset.Ioc a b, (f i - f (i + 1))) ≤ f (a + 1) := by
  by_cases h : a < b
  · rw [sum_Ioc_sub_eq f a b h]
    linarith [hf (b + 1)]
  · rw [Finset.Ioc_eq_empty_of_le (by omega), Finset.sum_empty]
    exact hf (a + 1)

private theorem weighted_sum_eq (n : ℕ) (t : ℝ) :
    S n ArithmeticFunction.vonMangoldt t =
      OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 n)
        (fun k => OAI.Problem337.VaughanBilinear.phase (t * k))
        ArithmeticFunction.vonMangoldt := by
  dsimp [S, e, OAI.Problem337.Vaughan.weightedSum, OAI.Problem337.VaughanBilinear.phase]
  rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
  simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, zero_add,
    Real.fourierChar_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm t (k : ℝ)]

/-- The prime logarithmic sum up to `m` is bounded by the Vaughan estimate. -/
private theorem primelog_bound (t : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ)) (happrox : |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (m : ℕ) (hqm : q ≤ m) (hpow : 2 ≤ (m : ℝ) ^ (2 / 5 : ℝ))
    (hlog : 1 ≤ Real.log (m : ℝ)) :
    ‖S m w t‖ ≤ 16202 * (Real.log (m : ℝ)) ^ 4 *
      OAI.Problem337.Vaughan.approximationEnvelope (m : ℝ) (q : ℝ) := by
  have hΛ := OAI.Problem337.Vaughan.vonMangoldt_sum_log_bound t a q hq hcop happrox m hqm
    hpow hlog
  rw [← weighted_sum_eq] at hΛ
  have herr : ‖S m ArithmeticFunction.vonMangoldt t - S m w t‖ ≤
      2 * Real.sqrt m * Real.log m := by
    simpa only [S, e, w, ← Finset.sum_sub_distrib, ← sub_mul, ← Complex.ofReal_sub] using
      mangoldt_pointwise_bridge m (by omega) t
  have htri := norm_sub_le (S m ArithmeticFunction.vonMangoldt t)
    (S m ArithmeticFunction.vonMangoldt t - S m w t)
  rw [sub_sub_cancel] at htri
  have henv : (m : ℝ) ^ (4 / 5 : ℝ) ≤
      OAI.Problem337.Vaughan.approximationEnvelope (m : ℝ) (q : ℝ) := by
    unfold OAI.Problem337.Vaughan.approximationEnvelope
    have h1 : 0 ≤ (m : ℝ) / Real.sqrt (q : ℝ) := by positivity
    linarith [Real.sqrt_nonneg ((m : ℝ) * (q : ℝ))]
  have hsqrt : Real.sqrt (m : ℝ) ≤ (m : ℝ) ^ (4 / 5 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hq.trans_le hqm)) (by norm_num)
  have hlog4 : Real.log (m : ℝ) ≤ (Real.log (m : ℝ)) ^ 4 := by
    calc Real.log (m : ℝ) = (Real.log (m : ℝ)) ^ 1 := (pow_one _).symm
      _ ≤ (Real.log (m : ℝ)) ^ 4 := pow_le_pow_right₀ hlog (n := 4) (by norm_num)
  have h2 : 2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) ≤
      2 * (Real.log (m : ℝ)) ^ 4 *
        OAI.Problem337.Vaughan.approximationEnvelope (m : ℝ) (q : ℝ) := by
    have h1 : Real.sqrt (m : ℝ) * Real.log (m : ℝ) ≤
        (m : ℝ) ^ (4 / 5 : ℝ) * (Real.log (m : ℝ)) ^ 4 :=
      mul_le_mul hsqrt hlog4 (Real.log_natCast_nonneg m) (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    calc 2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ)
        = 2 * (Real.sqrt (m : ℝ) * Real.log (m : ℝ)) := by ring
      _ ≤ 2 * ((m : ℝ) ^ (4 / 5 : ℝ) * (Real.log (m : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 2 * ((Real.log (m : ℝ)) ^ 4 *
            OAI.Problem337.Vaughan.approximationEnvelope (m : ℝ) (q : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          calc (m : ℝ) ^ (4 / 5 : ℝ) * (Real.log (m : ℝ)) ^ 4
              = (Real.log (m : ℝ)) ^ 4 * (m : ℝ) ^ (4 / 5 : ℝ) := by ring
            _ ≤ (Real.log (m : ℝ)) ^ 4 *
                OAI.Problem337.Vaughan.approximationEnvelope (m : ℝ) (q : ℝ) :=
                mul_le_mul_of_nonneg_left henv (by positivity)
      _ = 2 * (Real.log (m : ℝ)) ^ 4 *
            OAI.Problem337.Vaughan.approximationEnvelope (m : ℝ) (q : ℝ) := by ring
  calc ‖S m w t‖
      ≤ ‖S m ArithmeticFunction.vonMangoldt t‖ +
          ‖S m ArithmeticFunction.vonMangoldt t - S m w t‖ := htri
    _ ≤ 16200 * (Real.log (m : ℝ)) ^ 4 *
          OAI.Problem337.Vaughan.approximationEnvelope (m : ℝ) (q : ℝ) +
          2 * Real.sqrt m * Real.log m := add_le_add hΛ herr
    _ ≤ 16200 * (Real.log (m : ℝ)) ^ 4 *
          OAI.Problem337.Vaughan.approximationEnvelope (m : ℝ) (q : ℝ) +
          2 * (Real.log (m : ℝ)) ^ 4 *
            OAI.Problem337.Vaughan.approximationEnvelope (m : ℝ) (q : ℝ) :=
        by
          have := add_le_add_right h2 (16200 * (Real.log (m : ℝ)) ^ 4 *
            OAI.Problem337.Vaughan.approximationEnvelope (m : ℝ) (q : ℝ))
          exact this
    _ = 16202 * (Real.log (m : ℝ)) ^ 4 *
          OAI.Problem337.Vaughan.approximationEnvelope (m : ℝ) (q : ℝ) := by ring

/-- Summation by parts turns the unweighted prime sum on `(M, N]` into the prime
logarithmic sums `S m w t` at the intermediate scales `m ∈ [M, N]`. -/
private theorem unweighted_le (M N : ℕ) (t : ℝ) (hMN : M < N) (hM2 : 2 ≤ M)
    (hlogM : 1 ≤ Real.log (M : ℝ)) (B : ℝ)
    (hB : ∀ m : ℕ, M ≤ m → m ≤ N → ‖S m w t‖ ≤ B) :
    ‖∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, e ((p : ℝ) * t)‖ ≤ 3 * B := by
  have hN2 : 2 ≤ N := by omega
  have hlogN : 1 ≤ Real.log (N : ℝ) :=
    le_trans hlogM (Real.log_le_log (by positivity) (by exact_mod_cast hMN.le))
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB M le_rfl hMN.le)
  set f : ℕ → ℝ := fun k => 1 / Real.log (k : ℝ)
  set g : ℕ → ℂ := fun k => (w k : ℂ) * e ((k : ℝ) * t)
  have hfnn : ∀ k : ℕ, 0 ≤ f k := fun k => one_div_nonneg.mpr (Real.log_natCast_nonneg k)
  have hfanti : ∀ k : ℕ, 2 ≤ k → f (k + 1) ≤ f k := by
    intro k hk
    have hl1 : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
    have hle : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast Nat.le_succ k)
    simp only [f]
    exact one_div_le_one_div_of_le hl1 hle
  have hstep : ∀ i ∈ Finset.Ioc M (N - 1), 2 ≤ i := by
    intro i hi
    have := (Finset.mem_Ioc.mp hi).1
    omega
  have hsum : (∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, e ((p : ℝ) * t)) =
      ∑ i ∈ Finset.Ioc M N, f i • g i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    have hi2 : 2 ≤ i := by
      have := (Finset.mem_Ioc.mp hi).1
      omega
    by_cases hp : i.Prime
    · have hilog : Real.log (i : ℝ) ≠ 0 := by
        have hpos : 0 < Real.log (i : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < i by omega))
        exact hpos.ne'
      simp only [hp, ↓reduceIte, w, g, f]
      rw [← smul_mul_assoc, Complex.real_smul, ← Complex.ofReal_mul,
        one_div_mul_cancel hilog, Complex.ofReal_one, one_mul]
    · simp [hp, w, g]
  have hparts : (∑ i ∈ Finset.Ioc M N, f i • g i) =
      f N • S N w t - f (M + 1) • S M w t -
        ∑ i ∈ Finset.Ioc M (N - 1), (f (i + 1) - f i) • S i w t := by
    have h := Finset.sum_Ioc_by_parts f g hMN
    simpa only [g, S] using h
  have hsum3 : ‖∑ i ∈ Finset.Ioc M (N - 1), (f (i + 1) - f i) • S i w t‖ ≤
      ∑ i ∈ Finset.Ioc M (N - 1), (f i - f (i + 1)) * ‖S i w t‖ := by
    calc ‖∑ i ∈ Finset.Ioc M (N - 1), (f (i + 1) - f i) • S i w t‖
        ≤ ∑ i ∈ Finset.Ioc M (N - 1), ‖(f (i + 1) - f i) • S i w t‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.Ioc M (N - 1), (f i - f (i + 1)) * ‖S i w t‖ := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi2 := hstep i hi
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hfanti i hi2)),
            neg_sub]
  have hmain : ‖∑ i ∈ Finset.Ioc M N, f i • g i‖ ≤
      f N * ‖S N w t‖ + f (M + 1) * ‖S M w t‖ +
        ∑ i ∈ Finset.Ioc M (N - 1), (f i - f (i + 1)) * ‖S i w t‖ := by
    rw [hparts]
    have h1 := norm_sub_le (f N • S N w t - f (M + 1) • S M w t)
      (∑ i ∈ Finset.Ioc M (N - 1), (f (i + 1) - f i) • S i w t)
    have h2 := norm_sub_le (f N • S N w t) (f (M + 1) • S M w t)
    have h3 : ‖f N • S N w t‖ = f N * ‖S N w t‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hfnn N)]
    have h4 : ‖f (M + 1) • S M w t‖ = f (M + 1) * ‖S M w t‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hfnn (M + 1))]
    linarith [hsum3]
  rw [hsum]
  refine hmain.trans ?_
  have hlogM1 : 1 ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
    le_trans hlogM (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ M))
  have hB1 : f N * ‖S N w t‖ ≤ B := by
    have hle : f N ≤ 1 := by
      simp only [f]
      rw [div_le_one (by linarith)]
      linarith
    calc f N * ‖S N w t‖ ≤ 1 * B :=
        mul_le_mul hle (hB N hMN.le le_rfl) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have hB2 : f (M + 1) * ‖S M w t‖ ≤ B := by
    have hle : f (M + 1) ≤ 1 := by
      simp only [f]
      rw [div_le_one (by linarith)]
      linarith
    calc f (M + 1) * ‖S M w t‖ ≤ 1 * B :=
        mul_le_mul hle (hB M le_rfl hMN.le) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have hB3 : (∑ i ∈ Finset.Ioc M (N - 1), (f i - f (i + 1)) * ‖S i w t‖) ≤ B := by
    have hle : ∀ i ∈ Finset.Ioc M (N - 1),
        (f i - f (i + 1)) * ‖S i w t‖ ≤ (f i - f (i + 1)) * B := by
      intro i hi
      have hi2 := hstep i hi
      have hilo := (Finset.mem_Ioc.mp hi).1
      have hihi := (Finset.mem_Ioc.mp hi).2
      exact mul_le_mul_of_nonneg_left (hB i (by omega) (by omega))
        (sub_nonneg.mpr (hfanti i hi2))
    have hM1 : f (M + 1) ≤ 1 := by
      simp only [f]
      rw [div_le_one (by linarith)]
      linarith
    calc (∑ i ∈ Finset.Ioc M (N - 1), (f i - f (i + 1)) * ‖S i w t‖)
        ≤ ∑ i ∈ Finset.Ioc M (N - 1), (f i - f (i + 1)) * B := Finset.sum_le_sum hle
      _ = (∑ i ∈ Finset.Ioc M (N - 1), (f i - f (i + 1))) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ f (M + 1) * B :=
          mul_le_mul_of_nonneg_right (sum_Ioc_sub_le f hfnn M (N - 1)) hB0
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right hM1 hB0
      _ = B := one_mul B
  linarith

end Core

theorem core_bound :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ tarcs N →
      ‖tpsum N t‖ ≤ K * (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (1 - 2773 / 20000 : ℝ) := by
  dsimp only [tarcs, tpsum, tph, Set.mem_ofPred_eq]

  refine ⟨250000, by norm_num, ?_⟩
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hx2 : ∀ᶠ N : ℕ in atTop, (4 * 10 ^ 6 : ℝ) ≤ (N : ℝ) :=
    hcast.eventually (eventually_ge_atTop _)
  have hlog2 : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log ((N : ℝ) / (2 * 10 ^ 6)) :=
    (Real.tendsto_log_atTop.comp (hcast.atTop_div_const (by norm_num))).eventually
      (eventually_ge_atTop 1)
  have hpow2 : ∀ᶠ N : ℕ in atTop, 2 ≤ ((N : ℝ) / (2 * 10 ^ 6)) ^ (2 / 5 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
      (hcast.atTop_div_const (by norm_num))).eventually (eventually_ge_atTop 2)
  have hbig : ∀ᶠ N : ℕ in atTop, (4 * 10 ^ 6 : ℝ) ≤ (N : ℝ) ^ (2773 / 10000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2773 / 10000)).comp hcast).eventually
      (eventually_ge_atTop _)
  apply eventually_atTop.mp
  filter_upwards [hx2, hlog2, hpow2, hbig] with N hx2 hlog2 hpow2 hbig
  intro t ht hm
  set x : ℝ := (N : ℝ)
  set P : ℕ := ⌊x ^ (2773 / 10000 : ℝ)⌋₊
  set M : ℕ := ⌊x / 1000000⌋₊
  have hx2' : (4 * 10 ^ 6 : ℝ) ≤ x := hx2
  have hlog2' : 1 ≤ Real.log (x / (2 * 10 ^ 6)) := hlog2
  have hpow2' : 2 ≤ (x / (2 * 10 ^ 6)) ^ (2 / 5 : ℝ) := hpow2
  have hbig' : (4 * 10 ^ 6 : ℝ) ≤ x ^ (2773 / 10000 : ℝ) := hbig
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hP1 : 1 ≤ P := by
    apply (Nat.le_floor_iff (Real.rpow_nonneg hxpos.le _)).mpr
    push_cast
    linarith
  have hPN : P ≤ N :=
    Nat.floor_le_of_le
      ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x))
  have hmem : ¬ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ P ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * (N : ℝ)) := hm
  obtain ⟨q, a, hPq, hqB, ha, hcopq, happrox⟩ := Core.keyA_core P N t hP1 hPN ht.1 ht.2 hmem
  have hq1 : 1 ≤ q := by omega
  have hqN : q ≤ N := hqB.trans (Nat.div_le_self N P)
  have hqr : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqsec : |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    refine happrox.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show q ≤ N / P + 1 by omega)) hqr.le
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hPlow : x ^ (2773 / 10000 : ℝ) / 2 ≤ (P : ℝ) := by
    have h1 : x ^ (2773 / 10000 : ℝ) < (P : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hqlow : x ^ (2773 / 10000 : ℝ) / 2 ≤ (q : ℝ) := by
    have h1 : (P : ℝ) < q := by exact_mod_cast hPq
    linarith
  have hqhigh : (q : ℝ) ≤ 2 * x ^ (1 - 2773 / 10000 : ℝ) := by
    have h1 : (q : ℝ) ≤ x / (P : ℝ) := le_trans (by exact_mod_cast hqB) Nat.cast_div_le
    have h2 : x / (P : ℝ) ≤ x / (x ^ (2773 / 10000 : ℝ) / 2) :=
      div_le_div_of_nonneg_left hxpos.le (by positivity) hPlow
    have h3 : x / (x ^ (2773 / 10000 : ℝ) / 2) = 2 * x ^ (1 - 2773 / 10000 : ℝ) := by
      have hsub : x ^ (1 - 2773 / 10000 : ℝ) = x / x ^ (2773 / 10000 : ℝ) := by
        rw [Real.rpow_sub hxpos, Real.rpow_one]
      calc x / (x ^ (2773 / 10000 : ℝ) / 2) = 2 * (x / x ^ (2773 / 10000 : ℝ)) := by ring
        _ = 2 * x ^ (1 - 2773 / 10000 : ℝ) := by rw [← hsub]
    linarith
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have henv : OAI.Problem337.Vaughan.approximationEnvelope x (q : ℝ) ≤
      5 * x ^ (1 - 2773 / 20000 : ℝ) := by
    unfold OAI.Problem337.Vaughan.approximationEnvelope
    have hsq : x ^ (2773 / 20000 : ℝ) / Real.sqrt 2 ≤ Real.sqrt (q : ℝ) := by
      have h1 : Real.sqrt (x ^ (2773 / 10000 : ℝ) / 2) ≤ Real.sqrt (q : ℝ) :=
        Real.sqrt_le_sqrt hqlow
      have h2 : Real.sqrt (x ^ (2773 / 10000 : ℝ) / 2) =
          x ^ (2773 / 20000 : ℝ) / Real.sqrt 2 := by
        rw [Real.sqrt_div (Real.rpow_nonneg hxpos.le _) 2, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hxpos.le]
        have h3 : (2773 / 10000 : ℝ) * (1 / 2) = 2773 / 20000 := by norm_num
        rw [h3]
      linarith
    have ht1 : x / Real.sqrt (q : ℝ) ≤ 2 * x ^ (1 - 2773 / 20000 : ℝ) := by
      have hdiv : x / Real.sqrt (q : ℝ) ≤ x / (x ^ (2773 / 20000 : ℝ) / Real.sqrt 2) :=
        div_le_div_of_nonneg_left hxpos.le (by positivity) hsq
      have hid : x / (x ^ (2773 / 20000 : ℝ) / Real.sqrt 2) =
          Real.sqrt 2 * x ^ (1 - 2773 / 20000 : ℝ) := by
        have hsub : x ^ (1 - 2773 / 20000 : ℝ) = x / x ^ (2773 / 20000 : ℝ) := by
          rw [Real.rpow_sub hxpos, Real.rpow_one]
        calc x / (x ^ (2773 / 20000 : ℝ) / Real.sqrt 2)
            = x * (Real.sqrt 2 / x ^ (2773 / 20000 : ℝ)) := by
              have hne1 : x ^ (2773 / 20000 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hxpos _).ne'
              have hne2 : Real.sqrt 2 ≠ 0 := by positivity
              field_simp
          _ = Real.sqrt 2 * (x / x ^ (2773 / 20000 : ℝ)) := by ring
          _ = Real.sqrt 2 * x ^ (1 - 2773 / 20000 : ℝ) := by rw [← hsub]
      rw [hid] at hdiv
      have hnn : 0 ≤ x ^ (1 - 2773 / 20000 : ℝ) := Real.rpow_nonneg hxpos.le _
      linarith [mul_le_mul_of_nonneg_right hsqrt2 hnn]
    have ht2 : x ^ (4 / 5 : ℝ) ≤ x ^ (1 - 2773 / 20000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have ht3 : Real.sqrt (x * (q : ℝ)) ≤ 2 * x ^ (1 - 2773 / 20000 : ℝ) := by
      have h1 : Real.sqrt (x * (q : ℝ)) ≤
          Real.sqrt (x * (2 * x ^ (1 - 2773 / 10000 : ℝ))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hqhigh hxpos.le)
      have h2 : Real.sqrt (x * (2 * x ^ (1 - 2773 / 10000 : ℝ))) =
          Real.sqrt 2 * x ^ (1 - 2773 / 20000 : ℝ) := by
        have hmul : x * (2 * x ^ (1 - 2773 / 10000 : ℝ)) =
            2 * x ^ (2 - 2773 / 10000 : ℝ) := by
          calc x * (2 * x ^ (1 - 2773 / 10000 : ℝ))
              = 2 * (x ^ (1 : ℝ) * x ^ (1 - 2773 / 10000 : ℝ)) := by
                  rw [Real.rpow_one]; ring
            _ = 2 * x ^ (1 + (1 - 2773 / 10000 : ℝ)) := by rw [Real.rpow_add hxpos]
            _ = 2 * x ^ (2 - 2773 / 10000 : ℝ) := by
                have h3 : (1 : ℝ) + (1 - 2773 / 10000) = 2 - 2773 / 10000 := by norm_num
                rw [h3]
        rw [hmul, Real.sqrt_mul (by norm_num) _]
        simp only [Real.sqrt_eq_rpow]
        rw [← Real.rpow_mul hxpos.le]
        have h3 : (2 - 2773 / 10000 : ℝ) * (1 / 2) = 1 - 2773 / 20000 := by norm_num
        rw [h3]
      calc Real.sqrt (x * (q : ℝ))
          ≤ Real.sqrt (x * (2 * x ^ (1 - 2773 / 10000 : ℝ))) := h1
        _ = Real.sqrt 2 * x ^ (1 - 2773 / 20000 : ℝ) := h2
        _ ≤ 2 * x ^ (1 - 2773 / 20000 : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt2 (Real.rpow_nonneg hxpos.le _)
    linarith
  have hMlow : x / (2 * 10 ^ 6) ≤ (M : ℝ) := by
    have h1 : x / 1000000 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hM2 : 2 ≤ M := by
    have h1 : (2 : ℝ) ≤ (M : ℝ) := le_trans (by linarith) hMlow
    exact_mod_cast h1
  have hMN : M < N := by
    have h1 : (M : ℝ) ≤ x / 1000000 := Nat.floor_le (div_nonneg hxpos.le (by norm_num))
    have h2 : (M : ℝ) < x := by linarith
    have h3 : (M : ℝ) < (N : ℝ) := h2
    exact_mod_cast h3
  have hlogM : 1 ≤ Real.log (M : ℝ) :=
    le_trans hlog2' (Real.log_le_log (by positivity) hMlow)
  have hqsmall : (q : ℝ) ≤ x / (2 * 10 ^ 6) := by
    have h1 : 4 * 10 ^ 6 * x ^ (1 - 2773 / 10000 : ℝ) ≤ x := by
      calc 4 * 10 ^ 6 * x ^ (1 - 2773 / 10000 : ℝ)
          ≤ x ^ (2773 / 10000 : ℝ) * x ^ (1 - 2773 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_right hbig' (Real.rpow_nonneg hxpos.le _)
        _ = x := by
            rw [← Real.rpow_add hxpos]
            have h3 : (2773 / 10000 : ℝ) + (1 - 2773 / 10000) = 1 := by norm_num
            rw [h3, Real.rpow_one]
    have h2 : 2 * x ^ (1 - 2773 / 10000 : ℝ) ≤ x / (2 * 10 ^ 6) := by
      rw [le_div_iff₀ (by norm_num)]
      linarith
    linarith
  have hqM : q ≤ M := by
    have h1 : (q : ℝ) ≤ (M : ℝ) := le_trans hqsmall hMlow
    exact_mod_cast h1
  have hB : ∀ m : ℕ, M ≤ m → m ≤ N → ‖Core.S m Core.w t‖ ≤
      16202 * (Real.log x) ^ 4 * OAI.Problem337.Vaughan.approximationEnvelope x (q : ℝ) := by
    intro m hmM hmN
    have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmN' : (m : ℝ) ≤ x := by
      have h : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
      exact h
    have hxm : x / (2 * 10 ^ 6) ≤ (m : ℝ) := le_trans hMlow (by exact_mod_cast hmM)
    have hlogm : 1 ≤ Real.log (m : ℝ) :=
      le_trans hlog2' (Real.log_le_log (by positivity) hxm)
    have hpowm : 2 ≤ (m : ℝ) ^ (2 / 5 : ℝ) :=
      le_trans hpow2' (Real.rpow_le_rpow (by positivity) hxm (by norm_num))
    have hqm : q ≤ m := hqM.trans hmM
    have hm := Core.primelog_bound t (a : ℤ) q (by omega) hcopq.isCoprime (by simpa using hqsec)
      m hqm hpowm hlogm
    have hlm : Real.log (m : ℝ) ≤ Real.log x := Real.log_le_log hmpos hmN'
    have hp4 : (Real.log (m : ℝ)) ^ 4 ≤ (Real.log x) ^ 4 :=
      pow_le_pow_left₀ (Real.log_natCast_nonneg m) hlm 4
    have henvm : OAI.Problem337.Vaughan.approximationEnvelope (m : ℝ) (q : ℝ) ≤
        OAI.Problem337.Vaughan.approximationEnvelope x (q : ℝ) := by
      unfold OAI.Problem337.Vaughan.approximationEnvelope
      have h1 : (m : ℝ) / Real.sqrt (q : ℝ) ≤ x / Real.sqrt (q : ℝ) :=
        div_le_div_of_nonneg_right hmN' (Real.sqrt_nonneg _)
      have h2 : (m : ℝ) ^ (4 / 5 : ℝ) ≤ x ^ (4 / 5 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg m) hmN' (by norm_num)
      have h3 : Real.sqrt ((m : ℝ) * (q : ℝ)) ≤ Real.sqrt (x * (q : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmN' hqr.le)
      linarith
    calc ‖Core.S m Core.w t‖
        ≤ 16202 * (Real.log (m : ℝ)) ^ 4 *
            OAI.Problem337.Vaughan.approximationEnvelope (m : ℝ) (q : ℝ) := hm
      _ ≤ 16202 * (Real.log x) ^ 4 *
            OAI.Problem337.Vaughan.approximationEnvelope x (q : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp4 (by norm_num)) henvm
            (OAI.Problem337.Vaughan.approximationEnvelope_nonneg (m : ℝ) (q : ℝ)
              (Nat.cast_nonneg m))
            (by positivity)
  have hnn : 0 ≤ (Real.log x) ^ 4 * x ^ (1 - 2773 / 20000 : ℝ) := by positivity
  refine (Core.unweighted_le M N t hMN hM2 hlogM _ hB).trans ?_
  calc 3 * (16202 * (Real.log x) ^ 4 * OAI.Problem337.Vaughan.approximationEnvelope x (q : ℝ))
      ≤ 3 * (16202 * (Real.log x) ^ 4 * (5 * x ^ (1 - 2773 / 20000 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_left henv (by positivity)
    _ = 243030 * ((Real.log x) ^ 4 * x ^ (1 - 2773 / 20000 : ℝ)) := by ring
    _ ≤ 250000 * ((Real.log x) ^ 4 * x ^ (1 - 2773 / 20000 : ℝ)) := by nlinarith
    _ = 250000 * (Real.log x) ^ 4 * x ^ (1 - 2773 / 20000 : ℝ) := by ring

theorem count_bound :
    ∀ (X M : ℕ) (u : ℕ → ℝ) (A : Set ℝ) (U T : ℝ),
      MeasurableSet A → 0 ≤ U → 0 < T →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ A →
        ‖∑ k ∈ Finset.range (X+1), (u k : ℂ) * Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ≤ U) →
      (((Finset.range M).filter (fun m : ℕ =>
          T ≤ |(∫ x in (0 : ℝ)..(1 : ℝ), Aᶜ.indicator (fun t =>
            (∑ k ∈ Finset.range (X+1), (u k : ℂ) * Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)) ^ 2 *
            Complex.exp (((2 * Real.pi * (-(m : ℝ) * t) : ℝ) : ℂ) * Complex.I)) x).re|)).card : ℝ) * T ^ 2
        ≤ U ^ 2 * ∑ k ∈ Finset.range (X+1), (u k) ^ 2 := by
  intro X M u A U T hA hU hT hsup
  let c : ℕ → ℂ := fun m => ∫ x in (0 : ℝ)..(1 : ℝ), Aᶜ.indicator (fun t =>
      (∑ k ∈ Finset.range (X+1), (u k : ℂ) * Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)) ^ 2 *
      Complex.exp (((2 * Real.pi * (-(m : ℝ) * t) : ℝ) : ℂ) * Complex.I)) x
  have hmain : (∑ m ∈ Finset.range M, ‖c m‖ ^ 2) ≤ U ^ 2 * ∑ k ∈ Finset.range (X+1), (u k) ^ 2 :=
    Conjectures.Goldbach.MinorSupFourthMoment X M u A U hA hU hsup
  have hpoint : ∀ m ∈ (Finset.range M).filter (fun m : ℕ => T ≤ |(c m).re|), T ^ 2 ≤ ‖c m‖ ^ 2 := by
    intro m hm
    have h1 : T ≤ |(c m).re| := (Finset.mem_filter.mp hm).2
    have h2 : |(c m).re| ≤ ‖c m‖ := Complex.abs_re_le_norm (c m)
    exact pow_le_pow_left₀ hT.le (h1.trans h2) 2
  have hfilter : ((Finset.range M).filter (fun m : ℕ => T ≤ |(c m).re|)).card * T ^ 2 ≤
      ∑ m ∈ Finset.range M, ‖c m‖ ^ 2 := by
    calc ((Finset.range M).filter (fun m : ℕ => T ≤ |(c m).re|)).card * T ^ 2
        = ∑ m ∈ (Finset.range M).filter (fun m : ℕ => T ≤ |(c m).re|), T ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ (Finset.range M).filter (fun m : ℕ => T ≤ |(c m).re|), ‖c m‖ ^ 2 :=
          Finset.sum_le_sum hpoint
      _ ≤ ∑ m ∈ Finset.range M, ‖c m‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun m _ _ => sq_nonneg ‖c m‖)
  exact hfilter.trans hmain

end Conjectures.Cuts.Task1ee222afe0e4dd58c9031929_aux

open Conjectures.Cuts.Task1ee222afe0e4dd58c9031929_aux

theorem Conjectures.Cuts.Task1ee222afe0e4dd58c9031929 :
    ∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℝ) (x4 : ℕ),       (0 : ℝ) < x3 ∧         ∀ x5 ≥ x4,           Even x5 →             have x8 : ℕ := (2 : ℕ) * x5;             have x9 : ℕ := ⌊(↑x8 : ℝ) ^ (2773 / 10000 : ℝ)⌋₊;             have x10 : ℝ → ℂ := fun (x10 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x10) : ℂ) * Complex.I);             have x11 : ℝ → ℂ := fun (x11 : ℝ) => ∑ x12 ∈ Finset.Ioc ⌊(↑x8 : ℝ) / (1000000 : ℝ)⌋₊ x8 with Nat.Prime x12, x10 ((↑x12 : ℝ) * x11);             have x12 : Set ℝ := {x12 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), (1 : ℕ) ≤ x13 ∧ x13 ≤ x9 ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x12 - (↑x14 : ℝ) / (↑x13 : ℝ)| ≤ (↑x9 : ℝ) / ((↑x13 : ℝ) * (↑x8 : ℝ))};             (↑(Nat.card { x13 : ℕ // x5 / (2 : ℕ) ≤ x13 ∧ x13 < (2 : ℕ) * x5 ∧ Even x13 ∧ x1 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ) ≤ |(∫ (x14 : ℝ) in (0 : ℝ)..(1 : ℝ), x12ᶜ.indicator (fun (x15 : ℝ) => x11 x15 ^ (2 : ℕ) * x10 (-(↑x13 : ℝ) * x15)) x14).re| }) : ℝ) ≤ x3 * (↑x5 : ℝ) ^ (37 / 50 : ℝ) := by
  intro x1 hx1
  obtain ⟨K, hK, N₀, hcore⟩ := core_bound
  have hlog := ((isLittleO_log_rpow_rpow_atTop ((12 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 173 / 10000)).comp_tendsto
    (tendsto_id.const_mul_atTop' (by norm_num : (0 : ℝ) < 2) : Tendsto (fun X : ℝ => 2 * X) atTop atTop)).bound
    (by norm_num : (0 : ℝ) < 1)
  have hev : ∀ᶠ X : ℝ in atTop, (Real.log (2 * X)) ^ (12 : ℕ) ≤ 2 * X ^ (173 / 10000 : ℝ) := by
    filter_upwards [hlog, eventually_ge_atTop (0 : ℝ)] with X hX hX0
    simp only [Function.comp_apply, Real.norm_eq_abs, one_mul] at hX
    rw [Real.rpow_natCast] at hX
    have hX' : Real.log (2 * X) ^ (12 : ℕ) ≤ (2 * X) ^ (173 / 10000 : ℝ) := by
      calc Real.log (2 * X) ^ (12 : ℕ) = |Real.log (2 * X) ^ (12 : ℕ)| := (abs_of_nonneg (by positivity)).symm
        _ ≤ |(2 * X) ^ (173 / 10000 : ℝ)| := hX
        _ = (2 * X) ^ (173 / 10000 : ℝ) := abs_of_nonneg (Real.rpow_nonneg (by positivity) _)
    calc (Real.log (2 * X)) ^ 12 ≤ (2 * X) ^ (173 / 10000 : ℝ) := hX'
      _ = (2 : ℝ) ^ (173 / 10000 : ℝ) * X ^ (173 / 10000 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hX0]
      _ ≤ 2 * X ^ (173 / 10000 : ℝ) := by
          gcongr
          calc (2 : ℝ) ^ (173 / 10000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨32 * K ^ 2 / x1 ^ 2, max (max N₀ 10) ⌈X₀⌉₊, by positivity, ?_⟩
  intro x5 hx5 hEven
  have hx5N₀ : N₀ ≤ x5 := le_trans (le_trans (le_max_left N₀ 10) (le_max_left (max N₀ 10) ⌈X₀⌉₊)) hx5
  have hx5_10 : 10 ≤ x5 := le_trans (le_trans (le_max_right N₀ 10) (le_max_left (max N₀ 10) ⌈X₀⌉₊)) hx5
  have hx5X₀ : X₀ ≤ (x5 : ℝ) := by
    have h1 : X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil X₀
    have h2 : (⌈X₀⌉₊ : ℝ) ≤ (max (max N₀ 10) ⌈X₀⌉₊ : ℝ) := by
      exact_mod_cast le_max_right (max N₀ 10) ⌈X₀⌉₊
    have h3 : (max (max N₀ 10) ⌈X₀⌉₊ : ℝ) ≤ (x5 : ℝ) := by exact_mod_cast hx5
    linarith
  dsimp only
  have hgoal : (↑(Nat.card { m : ℕ // x5 / (2 : ℕ) ≤ m ∧ m < (2 : ℕ) * x5 ∧ Even m ∧
      x1 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ (2 : ℕ) ≤
        |(∫ x14 in (0 : ℝ)..(1 : ℝ), (tarcs ((2 : ℕ) * x5))ᶜ.indicator
            (fun x15 => tpsum ((2 : ℕ) * x5) x15 ^ (2 : ℕ) * tph (-(↑m : ℝ) * x15)) x14).re| }) : ℝ)
      ≤ 32 * K ^ 2 / x1 ^ 2 * (↑x5 : ℝ) ^ (37 / 50 : ℝ) := by
    set N : ℕ := (2 : ℕ) * x5
    set X : ℝ := (x5 : ℝ)
    set T : ℝ := x1 * X / Real.log X ^ 2
    set U : ℝ := K * Real.log (N : ℝ) ^ 4 * (N : ℝ) ^ (1 - 2773 / 20000 : ℝ)
    set β : ℝ := 1 - 2773 / 20000
    let I : ℕ → ℂ := fun m => ∫ x14 in (0 : ℝ)..(1 : ℝ), (tarcs N)ᶜ.indicator
        (fun x15 => tpsum N x15 ^ 2 * tph (-(↑m : ℝ) * x15)) x14
    have hX : 0 < X := by positivity
    have hX10 : (10 : ℝ) ≤ X := by
      have h : (10 : ℝ) ≤ (x5 : ℝ) := by exact_mod_cast hx5_10
      exact h
    have hX1 : 1 ≤ X := by linarith
    have hN : (N : ℝ) = 2 * X := by simp only [N, X]; push_cast; ring
    have hN0 : (0 : ℝ) < (N : ℝ) := by rw [hN]; linarith
    have hlogX : 0 < Real.log X := by
      have := Real.log_le_log (by norm_num) hX10
      linarith [Real.log_pos (by norm_num : (1:ℝ) < 10)]
    have hlogN : 0 < Real.log (N : ℝ) := by
      rw [hN]
      have := Real.log_le_log (by norm_num) (by linarith : (10 : ℝ) ≤ 2 * X)
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 10)]
    have hlogXle : Real.log X ≤ Real.log (N : ℝ) := by
      rw [hN]; exact Real.log_le_log hX (by linarith)
    have hT0 : 0 < T := by
      have : 0 < Real.log X ^ 2 := by positivity
      exact div_pos (mul_pos hx1 hX) this
    have hU0 : 0 ≤ U := by positivity
    -- cardinality bound
    have hcard : Nat.card { m : ℕ // x5 / (2 : ℕ) ≤ m ∧ m < (2 : ℕ) * x5 ∧ Even m ∧ T ≤ |(I m).re| } ≤
        ((Finset.range N).filter (fun m => T ≤ |(I m).re|)).card := by
      let βt : Type := { m : ℕ // m ∈ (Finset.range N).filter (fun m => T ≤ |(I m).re|) }
      let _ : Fintype βt := Finset.Subtype.fintype _
      let f : { m : ℕ // x5 / (2 : ℕ) ≤ m ∧ m < (2 : ℕ) * x5 ∧ Even m ∧ T ≤ |(I m).re| } → βt :=
        fun m => ⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := m.2.2.1; omega), m.2.2.2.2⟩⟩
      have hf : Function.Injective f := by
        intro a b h
        have h1 : (f a).1 = (f b).1 := congrArg Subtype.val h
        exact Subtype.ext h1
      let _ : Finite { m : ℕ // x5 / (2 : ℕ) ≤ m ∧ m < (2 : ℕ) * x5 ∧ Even m ∧ T ≤ |(I m).re| } :=
        Finite.of_injective f hf
      calc Nat.card { m : ℕ // x5 / (2 : ℕ) ≤ m ∧ m < (2 : ℕ) * x5 ∧ Even m ∧ T ≤ |(I m).re| }
          ≤ Nat.card βt := Nat.card_le_card_of_injective f hf
        _ = Fintype.card βt := Nat.card_eq_fintype_card
        _ = ((Finset.range N).filter (fun m => T ≤ |(I m).re|)).card := Fintype.card_coe _
    -- rewrite the integrals into the module form
    have hI : ∀ m : ℕ, I m = ∫ x14 in (0 : ℝ)..(1 : ℝ), (tarcs N)ᶜ.indicator
        (fun t => (∑ k ∈ Finset.range (N + 1), ((tpw N k : ℝ) : ℂ) * tph ((k : ℝ) * t)) ^ 2 *
          tph (-(↑m : ℝ) * t)) x14 := by
      intro m
      apply intervalIntegral.integral_congr
      intro t _
      by_cases ht : t ∈ (tarcs N)ᶜ
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, psum_eq_sum_pw]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
    have hfilt : (Finset.range N).filter (fun m : ℕ => T ≤ |(I m).re|) =
        (Finset.range N).filter (fun m : ℕ => T ≤
          |(∫ x in (0 : ℝ)..(1 : ℝ), (tarcs N)ᶜ.indicator (fun t =>
            (∑ k ∈ Finset.range (N + 1), ((tpw N k : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)) ^ 2 *
            Complex.exp (((2 * Real.pi * (-(m : ℝ) * t) : ℝ) : ℂ) * Complex.I)) x).re|) := by
      apply Finset.filter_congr
      intro m hm
      constructor <;> intro h
      · rw [hI m] at h; exact h
      · rw [hI m]; exact h
    have hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ tarcs N →
        ‖∑ k ∈ Finset.range (N + 1), ((tpw N k : ℝ) : ℂ) * tph ((k : ℝ) * t)‖ ≤ U := by
      intro t ht hmem
      have h1 := hcore N (by omega) t ht hmem
      rw [psum_eq_sum_pw] at h1
      exact h1
    have hcount := count_bound N N (tpw N) (tarcs N) U T (measurableSet_tarcs N) hU0 hT0 hsup
    rw [← hfilt] at hcount
    have hsum : ∑ k ∈ Finset.range (N + 1), (tpw N k) ^ 2 ≤ (N : ℝ) + 1 := by
      calc ∑ k ∈ Finset.range (N + 1), (tpw N k) ^ 2 ≤ ∑ _k ∈ Finset.range (N + 1), (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro k _
            by_cases h : Nat.Prime k ∧ ⌊(N : ℝ) / 1000000⌋₊ < k ∧ k ≤ N
            · simp [tpw, h]
            · simp [tpw, h]
        _ = (N : ℝ) + 1 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
    have h1 : (Nat.card { m : ℕ // x5 / (2 : ℕ) ≤ m ∧ m < (2 : ℕ) * x5 ∧ Even m ∧ T ≤ |(I m).re| } : ℝ) * T ^ 2
        ≤ U ^ 2 * ((N : ℝ) + 1) := by
      have hc : (Nat.card { m : ℕ // x5 / (2 : ℕ) ≤ m ∧ m < (2 : ℕ) * x5 ∧ Even m ∧ T ≤ |(I m).re| } : ℝ) ≤
          (((Finset.range N).filter (fun m => T ≤ |(I m).re|)).card : ℝ) := by exact_mod_cast hcard
      calc (Nat.card { m : ℕ // x5 / (2 : ℕ) ≤ m ∧ m < (2 : ℕ) * x5 ∧ Even m ∧ T ≤ |(I m).re| } : ℝ) * T ^ 2
          ≤ (((Finset.range N).filter (fun m => T ≤ |(I m).re|)).card : ℝ) * T ^ 2 := by gcongr
        _ ≤ U ^ 2 * ∑ k ∈ Finset.range (N + 1), (tpw N k) ^ 2 := hcount
        _ ≤ U ^ 2 * ((N : ℝ) + 1) := by gcongr
    -- arithmetic
    have hU2 : U ^ 2 = K ^ 2 * (Real.log (N : ℝ)) ^ 8 * (N : ℝ) ^ (2 * β) := by
      have hr : ((N : ℝ) ^ (1 - 2773 / 20000 : ℝ)) ^ 2 = (N : ℝ) ^ (2 * β) := by
        rw [sq, ← Real.rpow_add hN0]
        congr 1
        dsimp only [β]
        ring
      dsimp only [U]
      rw [mul_pow, mul_pow, hr]
      ring
    have hA : (Real.log (N : ℝ)) ^ 8 * Real.log X ^ 4 ≤ (Real.log (N : ℝ)) ^ 12 := by
      calc (Real.log (N : ℝ)) ^ 8 * Real.log X ^ 4
          ≤ (Real.log (N : ℝ)) ^ 8 * (Real.log (N : ℝ)) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogX.le hlogXle 4) (by positivity)
        _ = (Real.log (N : ℝ)) ^ 12 := by ring
    have hB : (N : ℝ) ^ (2 * β) * ((N : ℝ) + 1) ≤ 16 * X ^ (2 * β + 1) := by
      have hb1 : (N : ℝ) ^ (2 * β) ≤ 4 * X ^ (2 * β) := by
        rw [hN, Real.mul_rpow (by norm_num) hX.le]
        have h2 : (2 : ℝ) ^ (2 * β) ≤ 4 := by
          calc (2 : ℝ) ^ (2 * β) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [β]; norm_num)
            _ = 4 := by rw [Real.rpow_two]; norm_num
        gcongr
      have hb2 : (N : ℝ) + 1 ≤ 4 * X := by rw [hN]; linarith
      calc (N : ℝ) ^ (2 * β) * ((N : ℝ) + 1) ≤ (4 * X ^ (2 * β)) * (4 * X) := by gcongr
        _ = 16 * (X ^ (2 * β) * X) := by ring
        _ = 16 * X ^ (2 * β + 1) := by
            have hXX : X ^ (2 * β) * X = X ^ (2 * β + 1) := by
              calc X ^ (2 * β) * X = X ^ (2 * β) * X ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = X ^ (2 * β + 1) := (Real.rpow_add hX (2 * β) 1).symm
            rw [hXX]
    have hD : (Real.log (N : ℝ)) ^ 12 ≤ 2 * X ^ (173 / 10000 : ℝ) := by
      calc (Real.log (N : ℝ)) ^ 12 = (Real.log (2 * X)) ^ 12 := by rw [hN]
        _ ≤ 2 * X ^ (173 / 10000 : ℝ) := hX₀ X hx5X₀
    have hE : K ^ 2 * (Real.log (N : ℝ)) ^ 8 * (N : ℝ) ^ (2 * β) * ((N : ℝ) + 1) * Real.log X ^ 4 ≤
        32 * K ^ 2 * X ^ (2 + 37 / 50 : ℝ) := by
      calc K ^ 2 * (Real.log (N : ℝ)) ^ 8 * (N : ℝ) ^ (2 * β) * ((N : ℝ) + 1) * Real.log X ^ 4
          = K ^ 2 * ((Real.log (N : ℝ)) ^ 8 * Real.log X ^ 4 * ((N : ℝ) ^ (2 * β) * ((N : ℝ) + 1))) := by ring
        _ ≤ K ^ 2 * ((Real.log (N : ℝ)) ^ 12 * (16 * X ^ (2 * β + 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hA hB (by positivity) (by positivity)
        _ ≤ K ^ 2 * ((2 * X ^ (173 / 10000 : ℝ)) * (16 * X ^ (2 * β + 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hD le_rfl (by positivity) (by positivity)
        _ = 32 * K ^ 2 * (X ^ (173 / 10000 : ℝ) * X ^ (2 * β + 1)) := by ring
        _ = 32 * K ^ 2 * X ^ (2 + 37 / 50 : ℝ) := by
            rw [← Real.rpow_add hX]
            congr 2
            dsimp only [β]
            norm_num
    have hfin : U ^ 2 * ((N : ℝ) + 1) ≤ 32 * K ^ 2 / x1 ^ 2 * X ^ (37 / 50 : ℝ) * T ^ 2 := by
      have hx1 : x1 ≠ 0 := ne_of_gt hx1
      have hlogX4 : Real.log X ^ 4 ≠ 0 := by positivity
      have hE2 : K ^ 2 * (Real.log (N : ℝ)) ^ 8 * (N : ℝ) ^ (2 * β) * ((N : ℝ) + 1) ≤
          32 * K ^ 2 * X ^ (2 + 37 / 50 : ℝ) / Real.log X ^ 4 := by
        rw [le_div_iff₀ (by positivity)]
        linarith [hE]
      rw [hU2]
      dsimp only [T]
      have hT2 : (x1 * X / Real.log X ^ 2) ^ 2 = x1 ^ 2 * X ^ 2 / Real.log X ^ 4 := by ring
      rw [hT2]
      have hXpow : X ^ (2 + 37 / 50 : ℝ) = X ^ (37 / 50 : ℝ) * X ^ 2 := by
        rw [Real.rpow_add hX, Real.rpow_two]; ring
      calc K ^ 2 * (Real.log (N : ℝ)) ^ 8 * (N : ℝ) ^ (2 * β) * ((N : ℝ) + 1)
          ≤ 32 * K ^ 2 * X ^ (2 + 37 / 50 : ℝ) / Real.log X ^ 4 := hE2
        _ = 32 * K ^ 2 / x1 ^ 2 * X ^ (37 / 50 : ℝ) * (x1 ^ 2 * X ^ 2 / Real.log X ^ 4) := by
            rw [hXpow]
            field_simp
    have h2 : (Nat.card { m : ℕ // x5 / (2 : ℕ) ≤ m ∧ m < (2 : ℕ) * x5 ∧ Even m ∧ T ≤ |(I m).re| } : ℝ)
        ≤ 32 * K ^ 2 / x1 ^ 2 * X ^ (37 / 50 : ℝ) := by
      exact le_of_mul_le_mul_right (h1.trans hfin) (by positivity : (0 : ℝ) < T ^ 2)
    exact h2
  exact hgoal
