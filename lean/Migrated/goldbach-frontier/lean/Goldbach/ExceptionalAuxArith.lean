import Goldbach.Defs3
import Goldbach.ExceptionalAuxReal

/-!
# Goldbach.ExceptionalAuxArith

The parameter-free part of the assembly `Goldbach.Exceptional`.  Mathlib only (plus the
definition files `Goldbach.Defs`, `Goldbach.Defs2`, `Goldbach.Defs3`).  Nothing here depends on a
choice of `Q`, `Q0`, `Wm` or on the shape of the major-arc bounds:

* `exists_approx`, `expSum_add_int`: Dirichlet approximation with a natural numerator, and
  the period-1 reduction of `expSum`.
* `sup_bound_of_pieces`: `sup_α ‖S(α) − S*(α)‖ ≤ B₁ + B₂ + B₃` from bounds for the three pieces
  (`Λ` on a major arc, the model on a major arc, the unmatched main term for `q > Q0`).
* `sum_vM_sq_le`: `∑_{m ≤ N} Λ(m)² ≤ (log 4 + 4) N log N` (Chebyshev).
* `addCount_vM_re_le`, `subCount_vM_re_le`: the prime-pair counts of an exceptional `n`
  (resp. `h`) are `≤ 4 √N log² N`.
* `add_card_mul_le`, `sub_card_mul_le`: the Parseval-plus-counting step for any model `g`,
  any target set and any gap; `sum_card_mul_le`, `diff_card_mul_le`: the same for the
  truncated Ramanujan model, any `Q0`, `Wm` and any sup bound `B`.
* `diffFailures_subset_biUnion`: the dyadic cover of `diffFailures X Y` by the windows
  `diffFailuresAt (2^j)`.
* `selbergG_le_of_totient`: `G(Q0) ≤ 8 Q0^(1/4)` from the crude totient bound.

Everything lives in the namespace `Goldbach.Exc`.
-/

namespace Goldbach.Exc

open Finset
open scoped Classical

/-! ### The exponential and the period-1 reduction -/

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  have h : (2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold e
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  unfold e
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; ring⟩

theorem expSum_add_int (f : ℕ → ℂ) (N : ℕ) (α : ℝ) (k : ℤ) :
    expSum f N (α + k) = expSum f N α := by
  unfold expSum
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have h : (m : ℝ) * (α + k) = (m : ℝ) * α + ((m * k : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, e_add_int]

/-- Dirichlet approximation: every real `α` is `a/q + β + k` with `1 ≤ q ≤ Q`, `a` a natural
number coprime to `q`, `k` an integer and `|β| ≤ 1/((Q+1) q)`. -/
theorem exists_approx (α : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ (q a : ℕ) (β : ℝ) (k : ℤ), 0 < q ∧ q ≤ Q ∧ a.Coprime q ∧
      |β| ≤ 1 / (((Q : ℝ) + 1) * q) ∧ α = (a : ℝ) / q + β + k := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQ
  have hq : 0 < r.den := r.den_pos
  have hqz : ((r.den : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have ha0 : 0 ≤ r.num % (r.den : ℤ) := Int.emod_nonneg _ hqz
  have hsplit : r.num = r.num % (r.den : ℤ) + (r.den : ℤ) * (r.num / (r.den : ℤ)) :=
    (Int.emod_add_mul_ediv r.num r.den).symm
  have hcop : IsCoprime (r.num % (r.den : ℤ)) (r.den : ℤ) := by
    have h1 : IsCoprime r.num (r.den : ℤ) := Rat.isCoprime_num_den r
    have h2 := h1.add_mul_left_left (-(r.num / (r.den : ℤ)))
    have h3 : r.num + (r.den : ℤ) * -(r.num / (r.den : ℤ)) = r.num % (r.den : ℤ) := by
      rw [mul_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add]
      exact hsplit
    rwa [h3] at h2
  have htn : ((Int.toNat (r.num % (r.den : ℤ)) : ℕ) : ℤ) = r.num % (r.den : ℤ) :=
    Int.toNat_of_nonneg ha0
  refine ⟨r.den, Int.toNat (r.num % (r.den : ℤ)), α - r, r.num / (r.den : ℤ), hq, hden, ?_,
    hr, ?_⟩
  · rw [← Nat.isCoprime_iff_coprime, htn]
    exact hcop
  · have hden0 : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hr' : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
    have h4 : ((Int.toNat (r.num % (r.den : ℤ)) : ℕ) : ℝ) =
        ((r.num % (r.den : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast htn
    have h5 : (r.num : ℝ) =
        ((r.num % (r.den : ℤ) : ℤ) : ℝ) + (r.den : ℝ) * ((r.num / (r.den : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hsplit
    rw [h4, hr', h5, add_div, mul_div_cancel_left₀ _ hden0]
    ring

/-! ### Norms of the main term -/

theorem norm_muOverPhi_le (q : ℕ) : ‖muOverPhi q‖ ≤ 1 / (Nat.totient q : ℝ) := by
  unfold muOverPhi
  rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
  have h : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

theorem norm_expSum_one_le (N : ℕ) (β : ℝ) : ‖expSum (fun _ => 1) N β‖ ≤ N := by
  unfold expSum
  calc ‖∑ m ∈ Icc 1 N, (1 : ℂ) * e (m * β)‖ ≤ ∑ m ∈ Icc 1 N, ‖(1 : ℂ) * e (m * β)‖ :=
        norm_sum_le _ _
    _ = ∑ m ∈ Icc 1 N, (1 : ℝ) :=
        Finset.sum_congr rfl (fun m _ => by rw [one_mul, norm_e])
    _ = N := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]

theorem norm_sub_le_two (S Sm M : ℂ) : ‖S - Sm‖ ≤ ‖S - M‖ + ‖Sm - M‖ := by
  have e : S - Sm = (S - M) - (Sm - M) := by ring
  rw [e]
  exact norm_sub_le _ _

theorem norm_sub_le_three (S Sm M : ℂ) : ‖S - Sm‖ ≤ ‖S - M‖ + ‖Sm‖ + ‖M‖ := by
  have e : S - Sm = (S - M) - Sm + M := by ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

/-! ### The sup bound from its three pieces -/

/-- `sup_α ‖S(α) − S*(α)‖ ≤ B₁ + B₂ + B₃`, where `B₁` bounds `Λ` on the major arcs of level
`Q`, `B₂` bounds the model there, and `B₃` bounds the unmatched main term for `q > Q0`.
Dirichlet approximation of order `Q`; no Farey dissection. -/
theorem sup_bound_of_pieces {N Q0 Q : ℕ} {B₁ B₂ B₃ : ℝ} (hQ : 0 < Q)
    (h1 : ∀ (q a : ℕ) (β : ℝ), 0 < q → q ≤ Q → a.Coprime q →
      |β| ≤ 1 / (((Q : ℝ) + 1) * q) →
      ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤ B₁)
    (h2 : ∀ (q a : ℕ) (β : ℝ), 0 < q → q ≤ Q → a.Coprime q →
      |β| ≤ 1 / (((Q : ℝ) + 1) * q) →
      ‖expSum (model Q0) N ((a : ℝ) / q + β) -
          (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤ B₂)
    (h3 : ∀ (q : ℕ) (β : ℝ), Q0 < q → q ≤ Q →
      ‖muOverPhi q * expSum (fun _ => 1) N β‖ ≤ B₃)
    (hB₃ : 0 ≤ B₃) (α : ℝ) :
    ‖expSum vM N α - expSum (model Q0) N α‖ ≤ B₁ + B₂ + B₃ := by
  obtain ⟨q, a, β, k, hq, hqQ, hcop, hβ, hα⟩ := exists_approx α hQ
  rw [hα, expSum_add_int, expSum_add_int]
  have e1 := h1 q a β hq hqQ hcop hβ
  have e2 := h2 q a β hq hqQ hcop hβ
  by_cases hqQ0 : q ≤ Q0
  · rw [if_pos hqQ0] at e2
    have htri := norm_sub_le_two (expSum vM N ((a : ℝ) / q + β))
      (expSum (model Q0) N ((a : ℝ) / q + β)) (muOverPhi q * expSum (fun _ => 1) N β)
    linarith
  · rw [if_neg hqQ0, zero_mul, sub_zero] at e2
    have e3 := h3 q β (by omega) hqQ
    have htri := norm_sub_le_three (expSum vM N ((a : ℝ) / q + β))
      (expSum (model Q0) N ((a : ℝ) / q + β)) (muOverPhi q * expSum (fun _ => 1) N β)
    linarith

/-! ### The mean square of `Λ` -/

theorem norm_vM (m : ℕ) : ‖vM m‖ = ArithmeticFunction.vonMangoldt m := by
  unfold vM
  exact Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg

/-- `∑_{m ≤ N} Λ(m)² ≤ (log 4 + 4) N log N`. -/
theorem sum_vM_sq_le (N : ℕ) :
    ∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2 ≤ (Real.log 4 + 4) * N * Real.log N := by
  have hIcc : Icc 1 N = Ioc 0 N := by
    ext m
    simp only [mem_Icc, mem_Ioc]
    omega
  have hpsi : ∑ m ∈ Icc 1 N, ArithmeticFunction.vonMangoldt m = Chebyshev.psi N := by
    rw [Chebyshev.psi, Nat.floor_natCast, hIcc]
  have hpsile : Chebyshev.psi N ≤ (Real.log 4 + 4) * N :=
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  calc ∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2
      ≤ ∑ m ∈ Icc 1 N, ArithmeticFunction.vonMangoldt m * Real.log N := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        rw [mem_Icc] at hm
        rw [norm_vM, sq]
        have h1 : ArithmeticFunction.vonMangoldt m ≤ Real.log N :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hm.2))
        exact mul_le_mul_of_nonneg_left h1 ArithmeticFunction.vonMangoldt_nonneg
    _ = Chebyshev.psi N * Real.log N := by rw [← Finset.sum_mul, hpsi]
    _ ≤ (Real.log 4 + 4) * N * Real.log N := mul_le_mul_of_nonneg_right hpsile hlogN

/-! ### Prime-pair counts of an exceptional number -/

/-- `Λ` restricted to the non-primes. -/
noncomputable def npL (m : ℕ) : ℝ :=
  if ¬ m.Prime then ArithmeticFunction.vonMangoldt m else 0

theorem npL_nonneg (m : ℕ) : 0 ≤ npL m := by
  unfold npL
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem npL_of_not_prime {m : ℕ} (h : ¬ m.Prime) : npL m = ArithmeticFunction.vonMangoldt m := by
  unfold npL
  rw [if_pos h]

/-- `∑_{m ≤ N, m not prime} Λ(m) ≤ 2 √N log N` (from Mathlib's `ψ − θ` bound). -/
theorem sum_npL_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Ioc 0 N, npL m ≤ 2 * Real.sqrt N * Real.log N := by
  have h1 := Chebyshev.psi_sub_theta_le (x := (N : ℝ)) (by exact_mod_cast hN)
  have h2 := Chebyshev.psi_sub_theta_eq_sum_not_prime (N : ℝ)
  rw [Finset.sum_filter, Nat.floor_natCast] at h2
  have h3 : ∑ m ∈ Ioc 0 N, npL m = Chebyshev.psi N - Chebyshev.theta N := by
    rw [h2]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    unfold npL
    split_ifs <;> rfl
  rw [h3]
  exact h1

/-- A sum `∑_{m ∈ s} Λ(m) Λ(φ m)` in which `m` and `φ m` are never both prime, with `m` and
`φ m` in `[1, N]` and `φ` injective on `s`, is at most `4 √N log² N`. -/
theorem pair_sum_le {N : ℕ} (hN : 1 ≤ N) (s : Finset ℕ) (φ : ℕ → ℕ)
    (hs : ∀ m ∈ s, 0 < m ∧ m ≤ N) (hφ : ∀ m ∈ s, 0 < φ m ∧ φ m ≤ N)
    (hinj : Set.InjOn φ (s : Set ℕ)) (hnp : ∀ m ∈ s, ¬ (m.Prime ∧ (φ m).Prime)) :
    ∑ m ∈ s, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (φ m) ≤
      4 * Real.sqrt N * (Real.log N) ^ 2 := by
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hΛle : ∀ m : ℕ, 0 < m → m ≤ N → ArithmeticFunction.vonMangoldt m ≤ Real.log N :=
    fun m h0 hm => ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (Nat.cast_pos.mpr h0) (Nat.cast_le.mpr hm))
  have hT := sum_npL_le hN
  have hA : ∑ m ∈ s, npL m ≤ ∑ m ∈ Ioc 0 N, npL m :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => Finset.mem_Ioc.mpr (hs m hm))
      (fun m _ _ => npL_nonneg m)
  have hB : ∑ m ∈ s, npL (φ m) ≤ ∑ m ∈ Ioc 0 N, npL m := by
    rw [← Finset.sum_image (f := npL) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun m _ _ => npL_nonneg m)
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Ioc.mpr (hφ m hm)
  have hterm : ∀ m ∈ s,
      ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (φ m) ≤
        (npL m + npL (φ m)) * Real.log N := by
    intro m hm
    have h1 := hΛle m (hs m hm).1 (hs m hm).2
    have h2 := hΛle (φ m) (hφ m hm).1 (hφ m hm).2
    have n1 : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
    have n2 : 0 ≤ ArithmeticFunction.vonMangoldt (φ m) :=
      ArithmeticFunction.vonMangoldt_nonneg
    by_cases hp : m.Prime
    · have hq : ¬ (φ m).Prime := fun hq => hnp m hm ⟨hp, hq⟩
      rw [npL_of_not_prime hq]
      have a1 := mul_le_mul_of_nonneg_right h1 n2
      have a2 := mul_nonneg (npL_nonneg m) hlogN
      nlinarith
    · rw [npL_of_not_prime hp]
      have a1 := mul_le_mul_of_nonneg_left h2 n1
      have a2 := mul_nonneg (npL_nonneg (φ m)) hlogN
      nlinarith
  calc ∑ m ∈ s, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (φ m)
      ≤ ∑ m ∈ s, (npL m + npL (φ m)) * Real.log N := Finset.sum_le_sum hterm
    _ = (∑ m ∈ s, npL m + ∑ m ∈ s, npL (φ m)) * Real.log N := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
    _ ≤ (2 * Real.sqrt N * Real.log N + 2 * Real.sqrt N * Real.log N) * Real.log N :=
        mul_le_mul_of_nonneg_right (add_le_add (hA.trans hT) (hB.trans hT)) hlogN
    _ = 4 * Real.sqrt N * (Real.log N) ^ 2 := by ring

theorem re_sum_vM_mul (s : Finset ℕ) (φ : ℕ → ℕ) :
    (∑ m ∈ s, vM m * vM (φ m)).re =
      ∑ m ∈ s, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (φ m) := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp [vM]

theorem re_sum_vM_conj (s : Finset ℕ) (φ : ℕ → ℕ) :
    (∑ m ∈ s, vM m * (starRingEnd ℂ) (vM (φ m))).re =
      ∑ m ∈ s, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (φ m) := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp [vM]

/-- If `n ≤ N` is not a sum of two primes, its `Λ`-weighted Goldbach count is
`≤ 4 √N log² N`. -/
theorem addCount_vM_re_le {N n : ℕ} (hN : 1 ≤ N)
    (hnp : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) :
    (addCount vM vM N n).re ≤ 4 * Real.sqrt N * (Real.log N) ^ 2 := by
  unfold addCount
  refine (re_sum_vM_mul _ (fun m => n - m)).trans_le ?_
  refine pair_sum_le hN _ (fun m => n - m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    omega
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    show 0 < n - m ∧ n - m ≤ N
    omega
  · intro m₁ h₁ m₂ h₂ h
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
    have h' : n - m₁ = n - m₂ := h
    omega
  · intro m hm hpq
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    exact hnp ⟨m, n - m, hpq.1, hpq.2, by omega⟩

/-- If `h ≥ 1` is not a difference `q − p` of primes with `q ≤ N`, its `Λ`-weighted pair
count is `≤ 4 √N log² N`. -/
theorem subCount_vM_re_le {N h : ℕ} (hN : 1 ≤ N)
    (hnp : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ N ∧ p + h = q) :
    (subCount vM vM N h).re ≤ 4 * Real.sqrt N * (Real.log N) ^ 2 := by
  unfold subCount
  refine (re_sum_vM_conj _ (fun m => m + h)).trans_le ?_
  refine pair_sum_le hN _ (fun m => m + h) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Icc] at hm
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    show 0 < m + h ∧ m + h ≤ N
    omega
  · intro m₁ _ m₂ _ hh
    have h' : m₁ + h = m₂ + h := hh
    omega
  · intro m hm hpq
    rw [Finset.mem_Icc] at hm
    exact hnp ⟨m, m + h, hpq.1, hpq.2, by omega, rfl⟩

/-- Lower bound for `‖R(n) − R*(n)‖` at an even `n ≤ N` that is not a sum of two primes. -/
theorem sum_dev_lower (hS : ModelSumLower) {Q0 N n : ℕ} {Wm : ℝ} (hQ0 : 2 ≤ Q0)
    (hW : ∀ d, |modelWeight Q0 d| ≤ Wm) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hev : Even n)
    (hnp : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) :
    (n : ℝ) - 2 * ((Q0 : ℝ) * Wm) ^ 2 - 4 * Real.sqrt N * (Real.log N) ^ 2 ≤
      ‖addCount vM vM N n - addCount (model Q0) (model Q0) N n‖ := by
  have h1 := hS Q0 N n Wm hQ0 hW hn1 hnN hev
  have h2 := addCount_vM_re_le (N := N) (n := n) (by omega : 1 ≤ N) hnp
  have h3 := Complex.abs_re_le_norm
    (addCount vM vM N n - addCount (model Q0) (model Q0) N n)
  rw [Complex.sub_re] at h3
  have h4 := neg_abs_le ((addCount vM vM N n).re - (addCount (model Q0) (model Q0) N n).re)
  linarith

/-- Lower bound for the deviation of the pair count at an even shift `h ≤ N` that is not a
difference of two primes `≤ N`. -/
theorem diff_dev_lower (hD : ModelDiffLower) {Q0 N h : ℕ} {Wm : ℝ} (hQ0 : 2 ≤ Q0)
    (hW : ∀ d, |modelWeight Q0 d| ≤ Wm) (hh1 : 1 ≤ h) (hhN : h ≤ N) (hev : Even h)
    (hnp : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ N ∧ p + h = q) :
    ((N : ℝ) - h) - 2 * ((Q0 : ℝ) * Wm) ^ 2 - 4 * Real.sqrt N * (Real.log N) ^ 2 ≤
      ‖subCount vM vM N h - subCount (model Q0) (model Q0) N h‖ := by
  have h1 := hD Q0 N h Wm hQ0 hW hh1 hhN hev
  have h2 := subCount_vM_re_le (N := N) (h := h) (by omega : 1 ≤ N) hnp
  have h3 := Complex.abs_re_le_norm
    (subCount vM vM N h - subCount (model Q0) (model Q0) N h)
  rw [Complex.sub_re] at h3
  have h4 := neg_abs_le ((subCount vM vM N h).re - (subCount (model Q0) (model Q0) N h).re)
  linarith

/-! ### The exceptional sets -/

theorem mem_sumFailures {X n : ℕ} : n ∈ sumFailures X ↔
    (X ≤ n ∧ n ≤ 2 * X) ∧ Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  unfold sumFailures
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem mem_diffFailures {X Y h : ℕ} : h ∈ diffFailures X Y ↔
    (1 ≤ h ∧ h ≤ X) ∧ Even h ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ Y ∧ p + h = q := by
  unfold diffFailures
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem mem_signedFailures {X Y n : ℕ} : n ∈ signedFailures X Y ↔
    (X ≤ n ∧ n ≤ 2 * X) ∧ Even n ∧
      (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ Y ∧ p + n = q := by
  unfold signedFailures
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem mem_diffFailuresAt {X n : ℕ} : n ∈ diffFailuresAt X ↔
    (X ≤ n ∧ n ≤ 2 * X) ∧ Even n ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + n = q := by
  unfold diffFailuresAt
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem card_diffFailuresAt_le (X : ℕ) : ((diffFailuresAt X).card : ℝ) ≤ (X : ℝ) + 1 := by
  have hsub : diffFailuresAt X ⊆ Icc X (2 * X) := fun n hn => by
    rw [mem_diffFailuresAt] at hn
    exact Finset.mem_Icc.mpr hn.1
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  have h' : (diffFailuresAt X).card ≤ X + 1 := by omega
  exact_mod_cast h'

theorem card_sumFailures_le (X : ℕ) : ((sumFailures X).card : ℝ) ≤ (X : ℝ) + 1 := by
  have hsub : sumFailures X ⊆ Icc X (2 * X) := fun n hn => by
    rw [mem_sumFailures] at hn
    exact Finset.mem_Icc.mpr hn.1
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  have h' : (sumFailures X).card ≤ X + 1 := by omega
  exact_mod_cast h'

theorem card_diffFailures_le (X Y : ℕ) : ((diffFailures X Y).card : ℝ) ≤ (X : ℝ) := by
  have hsub : diffFailures X Y ⊆ Icc 1 X := fun n hn => by
    rw [mem_diffFailures] at hn
    exact Finset.mem_Icc.mpr hn.1
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  have h' : (diffFailures X Y).card ≤ X := by omega
  exact_mod_cast h'

theorem signedFailures_subset_sumFailures (X Y : ℕ) : signedFailures X Y ⊆ sumFailures X := by
  intro n hn
  rw [mem_signedFailures] at hn
  rw [mem_sumFailures]
  exact ⟨hn.1, hn.2.1, hn.2.2.1⟩

theorem signedFailures_subset_diffFailures {X : ℕ} (hX : 1 ≤ X) (Y : ℕ) :
    signedFailures X Y ⊆ diffFailures (2 * X) Y := by
  intro n hn
  rw [mem_signedFailures] at hn
  rw [mem_diffFailures]
  exact ⟨⟨by omega, hn.1.2⟩, hn.2.1, hn.2.2.2⟩

/-- Dyadic cover: an even `h ≤ X` that is not a difference of two primes `≤ Y`, `Y ≥ 4X`, lies
in `diffFailuresAt (2^j)` with `j = ⌊log₂ h⌋ ∈ [1, ⌊log₂ X⌋]`. -/
theorem diffFailures_subset_biUnion {X Y : ℕ} (hXY : 4 * X ≤ Y) :
    diffFailures X Y ⊆
      (Finset.Icc 1 (Nat.log 2 X)).biUnion (fun j => diffFailuresAt (2 ^ j)) := by
  intro h hh
  rw [mem_diffFailures] at hh
  obtain ⟨⟨hh1, hhX⟩, hev, hnp⟩ := hh
  have hh2 : 2 ≤ h := by
    obtain ⟨k, hk⟩ := hev
    omega
  rw [Finset.mem_biUnion]
  refine ⟨Nat.log 2 h, ?_, ?_⟩
  · rw [Finset.mem_Icc]
    exact ⟨Nat.log_pos (by norm_num) hh2, Nat.log_mono_right hhX⟩
  · rw [mem_diffFailuresAt]
    have h1 : 2 ^ Nat.log 2 h ≤ h := Nat.pow_log_le_self 2 (by omega)
    have h2 : h < 2 ^ (Nat.log 2 h + 1) := Nat.lt_pow_succ_log_self (by norm_num) h
    rw [pow_succ] at h2
    refine ⟨⟨h1, by omega⟩, hev, ?_⟩
    rintro ⟨p, q, hp, hq, hqle, hpq⟩
    exact hnp ⟨p, q, hp, hq, by omega, hpq⟩

/-! ### Parseval plus counting -/

/-- Parseval plus counting for sums: any model `g`, any target set `s ⊆ [1, 2N]`, any gap `c`
on `s`. -/
theorem add_card_mul_le (hF : FourierSumBound) {N : ℕ} {g : ℕ → ℂ} {B c : ℝ} (s : Finset ℕ)
    (hc : 0 ≤ c) (hs : s ⊆ Icc 1 (2 * N))
    (hsup : ∀ α : ℝ, ‖expSum vM N α - expSum g N α‖ ≤ B)
    (hgap : ∀ n ∈ s, c ≤ ‖addCount vM vM N n - addCount g g N n‖) :
    (s.card : ℝ) * c ^ 2 ≤
      2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2) := by
  refine le_trans ?_ (hF vM g N B hsup)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => sq_nonneg _))
  have hlow : ∀ n ∈ s, c ^ 2 ≤ ‖addCount vM vM N n - addCount g g N n‖ ^ 2 :=
    fun n hn => pow_le_pow_left₀ hc (hgap n hn) 2
  have hcard := Finset.card_nsmul_le_sum s _ _ hlow
  rwa [nsmul_eq_mul] at hcard

/-- Parseval plus counting for differences: any model `g`, any target set `s ⊆ [1, N]`, any
gap `c` on `s`. -/
theorem sub_card_mul_le (hF : FourierDiffBound) {N : ℕ} {g : ℕ → ℂ} {B c : ℝ} (s : Finset ℕ)
    (hc : 0 ≤ c) (hs : s ⊆ Icc 1 N)
    (hsup : ∀ α : ℝ, ‖expSum vM N α - expSum g N α‖ ≤ B)
    (hgap : ∀ h ∈ s, c ≤ ‖subCount vM vM N h - subCount g g N h‖) :
    (s.card : ℝ) * c ^ 2 ≤
      2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2) := by
  refine le_trans ?_ (hF vM g N B hsup)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => sq_nonneg _))
  have hlow : ∀ h ∈ s, c ^ 2 ≤ ‖subCount vM vM N h - subCount g g N h‖ ^ 2 :=
    fun h hh => pow_le_pow_left₀ hc (hgap h hh) 2
  have hcard := Finset.card_nsmul_le_sum s _ _ hlow
  rwa [nsmul_eq_mul] at hcard

/-- The counting step for sums with the truncated Ramanujan model: if
`sup_α ‖S − S*‖ ≤ B` at `N = 2X` and the model parameters leave a margin
`2 (Q0 Wm)² + 4 √N log² N ≤ N/4`, then `#sumFailures X · (N/4)² ≤ 2 B² (∑ Λ² + ∑ Λ*²)`. -/
theorem sum_card_mul_le (hF : FourierSumBound) (hS : ModelSumLower) {X Q0 : ℕ} {Wm B : ℝ}
    (hX : 1 ≤ X) (hQ0 : 2 ≤ Q0) (hW : ∀ d, |modelWeight Q0 d| ≤ Wm)
    (hsup : ∀ α : ℝ, ‖expSum vM (2 * X) α - expSum (model Q0) (2 * X) α‖ ≤ B)
    (hmargin : 2 * ((Q0 : ℝ) * Wm) ^ 2 +
        4 * Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log ((2 * X : ℕ) : ℝ)) ^ 2 ≤
      ((2 * X : ℕ) : ℝ) / 4) :
    ((sumFailures X).card : ℝ) * (((2 * X : ℕ) : ℝ) / 4) ^ 2 ≤
      2 * B ^ 2 * (∑ m ∈ Icc 1 (2 * X), ‖vM m‖ ^ 2 +
        ∑ m ∈ Icc 1 (2 * X), ‖model Q0 m‖ ^ 2) := by
  refine add_card_mul_le hF (sumFailures X) (by positivity) ?_ hsup ?_
  · intro n hn
    rw [mem_sumFailures] at hn
    rw [mem_Icc]
    omega
  · intro n hn
    rw [mem_sumFailures] at hn
    obtain ⟨⟨hXn, hn2X⟩, hev, hnp⟩ := hn
    have hdev := sum_dev_lower hS hQ0 hW (by omega : 1 ≤ n) hn2X hev hnp
    have h2n : ((2 * X : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (by omega : 2 * X ≤ 2 * n)
    linarith

/-- The counting step for differences with the truncated Ramanujan model, `N = Y ≥ 4X`. -/
theorem diff_card_mul_le (hF : FourierDiffBound) (hD : ModelDiffLower) {X Y Q0 : ℕ}
    {Wm B : ℝ} (hXY : 4 * X ≤ Y) (hQ0 : 2 ≤ Q0) (hW : ∀ d, |modelWeight Q0 d| ≤ Wm)
    (hsup : ∀ α : ℝ, ‖expSum vM Y α - expSum (model Q0) Y α‖ ≤ B)
    (hmargin : 2 * ((Q0 : ℝ) * Wm) ^ 2 + 4 * Real.sqrt (Y : ℝ) * (Real.log (Y : ℝ)) ^ 2 ≤
      (Y : ℝ) / 4) :
    ((diffFailures X Y).card : ℝ) * ((Y : ℝ) / 4) ^ 2 ≤
      2 * B ^ 2 * (∑ m ∈ Icc 1 Y, ‖vM m‖ ^ 2 + ∑ m ∈ Icc 1 Y, ‖model Q0 m‖ ^ 2) := by
  refine sub_card_mul_le hF (diffFailures X Y) (by positivity) ?_ hsup ?_
  · intro n hn
    rw [mem_diffFailures] at hn
    rw [mem_Icc]
    omega
  · intro h hh
    rw [mem_diffFailures] at hh
    obtain ⟨⟨hh1, hhX⟩, hev, hnp⟩ := hh
    have hdev := diff_dev_lower hD hQ0 hW hh1 (by omega : h ≤ Y) hev hnp
    have h4h : 4 * (h : ℝ) ≤ (Y : ℝ) := by
      exact_mod_cast (by omega : 4 * h ≤ Y)
    have hY0 : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg _
    linarith

/-! ### `G(Q0)` from the crude totient bound -/

/-- `G(Q0) ≤ 8 Q0^(1/4)`, from `q^(3/4) ≤ 2 φ(q)`. -/
theorem selbergG_le_of_totient (hφ : TotientLowerBound) (Q0 : ℕ) :
    selbergG Q0 ≤ 8 * (Q0 : ℝ) ^ (1 / 4 : ℝ) := by
  unfold selbergG
  have hterm : ∀ q ∈ Icc 1 Q0,
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) ≤
        2 / (q : ℝ) ^ (3 / 4 : ℝ) := by
    intro q hq
    rw [mem_Icc] at hq
    have h1 := hφ q hq.1
    have hqpos : (0 : ℝ) < (q : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    have hφpos : (0 : ℝ) < (Nat.totient q : ℝ) := by linarith
    have hμ : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
    calc ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ)
        ≤ 1 / (Nat.totient q : ℝ) := div_le_div_of_nonneg_right hμ hφpos.le
      _ ≤ 2 / (q : ℝ) ^ (3 / 4 : ℝ) := by
          rw [div_le_div_iff₀ hφpos hqpos]
          linarith
  exact (Finset.sum_le_sum hterm).trans (sum_rpow_le Q0)

end Goldbach.Exc
