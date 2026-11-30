import BuchstabSwitchingK2.FiniteSlabs.CoarseSieveSoundness
import BuchstabSwitchingK2.FiniteSlabs.CoarseDpTypes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of `elem10`, Checkpointed Bin-Rosser DP & Dyadic-Octave Head (`CoarseDpSoundness.lean`)

Connects the pure-`Init` kernel-verified DP trajectories (`runGapBins`, `runCntBins`,
`CoarseDpGridTrajValid`) and dyadic-octave head (`computeOctaveHead`) to exact finite divisor
sieves (`FinDivSieve`) over odd primes coprime to `N`, under `CitedPremises.UpstreamGRHPremise`:

1. `elem10_sound`: outward upper bound on elementary symmetric sums `e_r(1/(p-1), P)` for any
   subset `P ⊆ binPrimes loInt hiInt` (including prime-deleted `P_N`).
2. `addGapBinList_sound`, `addCountBinSciList_sound`, `runGapBins_sound`, `runCntBins_sound`:
   exact soundness of the bin-level Rosser DP trajectories (rewriting through
   `addGapBinListFast_eq` / `addCountBinSciListFast_eq`).
3. `FinDivSieve`, `computeOctaveHead_sound`, `headCombine_up_sound`, `headCombine_lo_sound`:
   constructs explicit upper and lower divisor sieves for all odd primes `≤ exp(m * dpStep)`
   coprime to `N`, matching `headCombineUpGap`, `headCombineLoGap`, `headCombineUpCnt`, and
   `headCombineLoCnt` bit-for-bit.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

/-! ## 1. Multiplicative Totient-Inverse Density & List Helpers -/

/-- Exact multiplicative sieve density `g(d) = 1 / φ(d)` (`g(1) = 1`, `g(p) = 1 / (p - 1)`). -/
noncomputable def totientInv (d : ℕ) : ℝ :=
  (1 : ℝ) / (Nat.totient d : ℝ)

theorem totientInv_one : totientInv 1 = 1 := by
  simp [totientInv]

theorem totientInv_mul {a b : ℕ} (h : Nat.Coprime a b) :
    totientInv (a * b) = totientInv a * totientInv b := by
  unfold totientInv
  rw [Nat.totient_mul h, Nat.cast_mul, one_div_mul_one_div]

theorem totientInv_prime {p : ℕ} (hp : p.Prime) :
    totientInv p = (1 : ℝ) / ((p : ℝ) - 1) := by
  unfold totientInv
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]

theorem totientInv_prime_bounds {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    0 ≤ totientInv p ∧ totientInv p < 1 := by
  rw [totientInv_prime hp]
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  constructor
  · exact div_nonneg zero_le_one (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

theorem totientInv_nonneg (d : ℕ) : 0 ≤ totientInv d := by
  unfold totientInv; positivity

theorem prod_one_sub_mono {g : ℕ → ℝ} {P Q : Finset ℕ}
    (hPQ : P ⊆ Q) (hg : ∀ p ∈ Q, 0 ≤ g p ∧ g p ≤ 1) :
    ∏ p ∈ Q, (1 - g p) ≤ ∏ p ∈ P, (1 - g p) := by
  have hQ : Q = P ∪ (Q \ P) := (Finset.union_sdiff_of_subset hPQ).symm
  rw [hQ, Finset.prod_union Finset.disjoint_sdiff]
  have hP_nn : 0 ≤ ∏ p ∈ P, (1 - g p) :=
    Finset.prod_nonneg fun p hp => sub_nonneg.mpr (hg p (hPQ hp)).2
  have hS_le1 : ∏ p ∈ Q \ P, (1 - g p) ≤ 1 := by
    have haux : ∀ S : Finset ℕ, (∀ p ∈ S, 0 ≤ 1 - g p ∧ 1 - g p ≤ 1) → ∏ p ∈ S, (1 - g p) ≤ 1 := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hb
        rw [Finset.prod_insert ha]
        have h1 := ih fun q hq => hb q (Finset.mem_insert_of_mem hq)
        have hnn := Finset.prod_nonneg fun q hq => (hb q (Finset.mem_insert_of_mem hq)).1
        nlinarith [(hb a (Finset.mem_insert_self a s)).1, (hb a (Finset.mem_insert_self a s)).2]
    exact haux (Q \ P) fun p hp => by
      have hpQ := (Finset.mem_sdiff.mp hp).1
      exact ⟨sub_nonneg.mpr (hg p hpQ).2, by linarith [(hg p hpQ).1]⟩
  exact mul_le_of_le_one_right hP_nn hS_le1

private lemma ceilDiv_nonneg_dp {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ ceilDiv a b := by
  have h1 := le_ceilDiv_real a hb
  have h2 : (0 : ℝ) ≤ (ceilDiv a b : ℝ) :=
    (div_nonneg (by exact_mod_cast ha) (by exact_mod_cast hb.le)).trans h1
  exact_mod_cast h2

theorem getListIntD_zero (xs : List ℤ) :
    getListIntD xs 0 = match xs with | x :: _ => x | [] => 0 := by
  cases xs <;> rfl

theorem getListIntD_cons_succ (x : ℤ) (xs : List ℤ) (k : ℕ) :
    getListIntD (x :: xs) (k + 1) = getListIntD xs k := by
  simp [getListIntD]

theorem getListIntD_nil (k : ℕ) : getListIntD [] k = 0 := by
  simp [getListIntD]

theorem getListIntD_eq_zero_of_ge {xs : List ℤ} {k : ℕ} (hk : xs.length ≤ k) :
    getListIntD xs k = 0 := by
  unfold getListIntD
  rw [List.drop_eq_nil_of_le hk]

theorem getListIntD_append {xs ys : List ℤ} {k : ℕ} :
    getListIntD (xs ++ ys) k = if k < xs.length then getListIntD xs k else getListIntD ys (k - xs.length) := by
  induction xs generalizing k with
  | nil => simp [getListIntD]
  | cons a tl ih =>
    cases k with
    | zero => simp [getListIntD]
    | succ k' =>
      simp only [List.cons_append, List.length_cons, getListIntD_cons_succ, ih]
      split_ifs with h1 h2 <;> first | omega | (congr 1; omega)

theorem getListIntD_take {xs : List ℤ} {n k : ℕ} :
    getListIntD (xs.take n) k = if k < n then getListIntD xs k else 0 := by
  induction xs generalizing n k with
  | nil => simp [getListIntD]
  | cons a tl ih =>
    cases n with
    | zero => simp [getListIntD]
    | succ n' =>
      cases k with
      | zero => simp [getListIntD]
      | succ k' =>
        simp only [List.take_succ_cons, getListIntD_cons_succ, ih, Nat.succ_lt_succ_iff]

theorem getListIntD_drop {xs : List ℤ} {n k : ℕ} :
    getListIntD (xs.drop n) k = getListIntD xs (n + k) := by
  unfold getListIntD
  rw [List.drop_drop, Nat.add_comm]

theorem getListIntD_map_of_lt {f : ℤ → ℤ} {xs : List ℤ} {k : ℕ} (hk : k < xs.length) :
    getListIntD (xs.map f) k = f (getListIntD xs k) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a tl ih =>
    cases k with
    | zero => simp [getListIntD]
    | succ k' =>
      simp only [List.map_cons, getListIntD_cons_succ]
      exact ih (by simpa using hk)

theorem getListIntD_map_range {n : ℕ} {f : ℕ → ℤ} {k : ℕ} (hk : k < n) :
    getListIntD ((List.range n).map f) k = f k := by
  have h1 : ((List.range n).map f).drop k = ((List.range n).drop k).map f := by
    rw [List.map_drop]
  unfold getListIntD
  rw [h1]
  have hdrop : (List.range n).drop k = k :: (List.range n).drop (k + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [hk])]
    simp
  rw [hdrop, List.map_cons]

theorem getListIntD_replicate {n : ℕ} {v : ℤ} {k : ℕ} (hk : k < n) :
    getListIntD (List.replicate n v) k = v := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => simp [List.replicate_succ, getListIntD]
    | succ k' =>
      simp only [List.replicate_succ, getListIntD_cons_succ]
      exact ih (by omega)

theorem getListSciD_cons_succ (x : SciHi) (xs : List SciHi) (k : ℕ) :
    getListSciD (x :: xs) (k + 1) = getListSciD xs k := by
  simp [getListSciD]

theorem getListSciD_append {xs ys : List SciHi} {k : ℕ} :
    getListSciD (xs ++ ys) k = if k < xs.length then getListSciD xs k else getListSciD ys (k - xs.length) := by
  induction xs generalizing k with
  | nil => simp [getListSciD]
  | cons a tl ih =>
    cases k with
    | zero => simp [getListSciD]
    | succ k' =>
      simp only [List.cons_append, List.length_cons, getListSciD_cons_succ, ih]
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · congr 1; omega

theorem getListSciD_take {xs : List SciHi} {n k : ℕ} :
    getListSciD (xs.take n) k = if k < n then getListSciD xs k else SciHi.zero := by
  induction xs generalizing n k with
  | nil => simp [getListSciD]
  | cons a tl ih =>
    cases n with
    | zero => simp [getListSciD]
    | succ n' =>
      cases k with
      | zero => simp [getListSciD]
      | succ k' =>
        simp only [List.take_succ_cons, getListSciD_cons_succ, ih, Nat.succ_lt_succ_iff]

theorem getListSciD_drop {xs : List SciHi} {n k : ℕ} :
    getListSciD (xs.drop n) k = getListSciD xs (n + k) := by
  unfold getListSciD
  rw [List.drop_drop, Nat.add_comm]

theorem getListSciD_replicate {n : ℕ} {v : SciHi} {k : ℕ} (hk : k < n) :
    getListSciD (List.replicate n v) k = v := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => simp [List.replicate_succ, getListSciD]
    | succ k' =>
      simp only [List.replicate_succ, getListSciD_cons_succ]
      exact ih (by omega)

/-! ## 2. Soundness of `elem10` (`elem10_sound`) -/

private lemma elemSmallStep_go_length (gp : ℤ) :
    ∀ (k : ℕ) (prev : ℤ) (tl : List ℤ),
      (elemSmallStep.go gp k prev tl).length = min k (tl.length + 1)
  | 0, _, _ => by simp [elemSmallStep.go]
  | _ + 1, _, [] => by simp [elemSmallStep.go]
  | k + 1, prev, cur :: rest => by
    simp only [elemSmallStep.go, List.length_cons]
    rw [elemSmallStep_go_length gp k cur rest]
    omega

private lemma elemSmallStep_go_get (gp : ℤ) (hgp : 0 ≤ gp) :
    ∀ (k : ℕ) (prev : ℤ) (tl : List ℤ),
      0 ≤ prev → (∀ i, 0 ≤ getListIntD tl i) →
      (∀ i, 0 ≤ getListIntD (elemSmallStep.go gp k prev tl) i) ∧
      (∀ i < k, getListIntD (elemSmallStep.go gp k prev tl) i =
        getListIntD tl i + ceilDiv (getListIntD (prev :: tl) i * gp) SCALE)
  | 0, _, _, _, _ => ⟨fun _ => by simp [elemSmallStep.go, getListIntD], fun _ h => by omega⟩
  | k + 1, prev, [], hp0, _ => by
    constructor
    · intro i
      cases i with
      | zero =>
        simp only [elemSmallStep.go, getListIntD_zero]
        exact ceilDiv_nonneg_dp (mul_nonneg hp0 hgp) SCALE_pos
      | succ i' => simp [elemSmallStep.go, getListIntD]
    · intro i hi
      cases i with
      | zero => simp [elemSmallStep.go, getListIntD]
      | succ i' =>
        simp only [elemSmallStep.go, getListIntD_cons_succ, getListIntD_nil, zero_mul,
          show ceilDiv 0 SCALE = 0 by decide, add_zero]
  | k + 1, prev, cur :: rest, hp0, htl0 => by
    have hcur0 : 0 ≤ cur := by simpa [getListIntD] using htl0 0
    have hrest0 : ∀ i, 0 ≤ getListIntD rest i := fun i => by simpa [getListIntD] using htl0 (i + 1)
    obtain ⟨ih0, ih_eq⟩ := elemSmallStep_go_get gp hgp k cur rest hcur0 hrest0
    constructor
    · intro i
      cases i with
      | zero =>
        simp only [elemSmallStep.go, getListIntD_zero]
        exact add_nonneg hcur0 (ceilDiv_nonneg_dp (mul_nonneg hp0 hgp) SCALE_pos)
      | succ i' =>
        simp only [elemSmallStep.go, getListIntD_cons_succ]
        exact ih0 i'
    · intro i hi
      cases i with
      | zero => simp [elemSmallStep.go, getListIntD]
      | succ i' =>
        simp only [elemSmallStep.go, getListIntD_cons_succ]
        exact ih_eq i' (by omega)

private lemma elemSmallStep_sound {lim : ℕ} {sm : List ℤ} {gp : ℤ} {S : Finset ℕ} {p : ℕ}
    (hp_prime : p.Prime) (hp3 : 3 ≤ p) (hpS : p ∉ S)
    (hgp : 0 ≤ gp) (hgp_ge : totientInv p ≤ (gp : ℝ) / (SCALE : ℝ))
    (hsm_ne : sm ≠ [])
    (hsm0 : ∀ r, 0 ≤ getListIntD sm r)
    (hsm_le : ∀ r ≤ lim, coarseElemSymm r totientInv S ≤ (getListIntD sm r : ℝ) / (SCALE : ℝ)) :
    let sm' := elemSmallStep lim sm gp
    sm' ≠ [] ∧
    sm'.length = min (lim + 1) (sm.length + 1) ∧
    (∀ r, 0 ≤ getListIntD sm' r) ∧
    (∀ r ≤ lim, coarseElemSymm r totientInv (insert p S) ≤ (getListIntD sm' r : ℝ) / (SCALE : ℝ)) := by
  cases sm with
  | nil => exact False.elim (hsm_ne rfl)
  | cons h tl =>
    intro sm'
    have hh0 : 0 ≤ h := by simpa [getListIntD] using hsm0 0
    have htl0 : ∀ i, 0 ≤ getListIntD tl i := fun i => by simpa [getListIntD] using hsm0 (i + 1)
    obtain ⟨hgo0, hgo_eq⟩ := elemSmallStep_go_get gp hgp lim h tl hh0 htl0
    have hS := SCALE_real_pos
    refine ⟨by simp [sm', elemSmallStep], ?_, ?_, ?_⟩
    · simp only [sm', elemSmallStep, List.length_cons, elemSmallStep_go_length]; omega
    · intro r
      cases r with
      | zero => simpa [sm', elemSmallStep, getListIntD] using hh0
      | succ r' => simpa [sm', elemSmallStep, getListIntD] using hgo0 r'
    · intro r hr
      cases r with
      | zero =>
        simpa [sm', elemSmallStep, getListIntD, coarseElemSymm_zero] using hsm_le 0 (Nat.zero_le _)
      | succ r' =>
        rw [elemSymm_insert hpS]
        have heq : getListIntD sm' (r' + 1) =
            getListIntD (h :: tl) (r' + 1) + ceilDiv (getListIntD (h :: tl) r' * gp) SCALE := by
          simpa [sm', elemSmallStep, getListIntD_cons_succ] using hgo_eq r' (by omega)
        rw [heq]
        have h1 := hsm_le (r' + 1) hr
        have h2 := hsm_le r' (by omega)
        have hgp0 : 0 ≤ totientInv p := (totientInv_prime_bounds hp_prime hp3).1
        have hmul : totientInv p * coarseElemSymm r' totientInv S ≤
            ((getListIntD (h :: tl) r' : ℝ) / (SCALE : ℝ)) * ((gp : ℝ) / (SCALE : ℝ)) := by
          have ha := mul_le_mul hgp_ge h2
            (coarseElemSymm_nonneg fun q _ => totientInv_nonneg q) (hgp0.trans hgp_ge)
          linarith
        have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (getListIntD (h :: tl) r' * gp) SCALE_pos) hS.le
        have hrew : ((getListIntD (h :: tl) r' : ℝ) / (SCALE : ℝ)) * ((gp : ℝ) / (SCALE : ℝ)) =
            ((getListIntD (h :: tl) r' * gp : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) := by push_cast; ring
        push_cast; rw [add_div]
        linarith [hmul.trans (hrew.le.trans hcd)]

private lemma elemMomentsLoop_get (restHi : ℤ) (hrest0 : 0 ≤ restHi) :
    ∀ (rem r : ℕ) (cur : ℤ), 0 < r → 0 ≤ cur →
      (∀ i, 0 ≤ getListIntD (elemMomentsLoop rem r restHi cur) i) ∧
      (∀ (x : ℝ), 0 ≤ x → x ≤ (restHi : ℝ) / (SCALE : ℝ) →
        ∀ (y : ℝ), 0 ≤ y → y ≤ (cur : ℝ) / (SCALE : ℝ) →
        ∀ i < rem,
          y * x ^ (i + 1) / (∏ j ∈ Finset.range (i + 1), ((r + j : ℕ) : ℝ)) ≤
            (getListIntD (elemMomentsLoop rem r restHi cur) i : ℝ) / (SCALE : ℝ))
  | 0, _, _, _, _ => ⟨fun _ => by simp [elemMomentsLoop, getListIntD], fun _ _ _ _ _ _ _ h => by omega⟩
  | rem + 1, r, cur, hr_pos, hcur0 => by
    have hS := SCALE_real_pos
    have hrS_pos : (0 : ℤ) < (r : ℤ) * SCALE := mul_pos (by exact_mod_cast hr_pos) SCALE_pos
    set nxt := ceilDiv (cur * restHi) ((r : ℤ) * SCALE)
    have hnxt0 : 0 ≤ nxt := ceilDiv_nonneg_dp (mul_nonneg hcur0 hrest0) hrS_pos
    obtain ⟨ih0, ih_le⟩ := elemMomentsLoop_get restHi hrest0 rem (r + 1) nxt (by omega) hnxt0
    constructor
    · intro i
      cases i with
      | zero => simpa [elemMomentsLoop, getListIntD] using hnxt0
      | succ i' => simpa [elemMomentsLoop, getListIntD] using ih0 i'
    · intro x hx0 hx y hy0 hy i hi
      have hnxt_ge : y * x / (r : ℝ) ≤ (nxt : ℝ) / (SCALE : ℝ) := by
        have hm := mul_le_mul hy hx hx0 (hy0.trans hy)
        have hdiv := div_le_div_of_nonneg_right hm (by exact_mod_cast hr_pos.le : (0 : ℝ) ≤ (r : ℝ))
        have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (cur * restHi) hrS_pos) hS.le
        have hrew : ((cur : ℝ) / (SCALE : ℝ)) * ((restHi : ℝ) / (SCALE : ℝ)) / (r : ℝ) =
            ((cur * restHi : ℤ) : ℝ) / (((r : ℤ) * SCALE : ℤ) : ℝ) / (SCALE : ℝ) := by
          push_cast; ring
        exact hdiv.trans (hrew.le.trans hcd)
      cases i with
      | zero =>
        simp only [elemMomentsLoop, getListIntD_zero, zero_add, pow_one, Finset.range_one,
          Finset.prod_singleton, Nat.add_zero]
        exact hnxt_ge
      | succ i' =>
        simp only [elemMomentsLoop, getListIntD_cons_succ]
        have hstep := ih_le x hx0 hx (y * x / (r : ℝ)) (by positivity) hnxt_ge i' (by omega)
        convert hstep using 1
        rw [Finset.prod_range_succ', Nat.add_zero]
        have hprod_eq : (∏ j ∈ Finset.range (i' + 1), ((r + (j + 1) : ℕ) : ℝ)) =
            ∏ j ∈ Finset.range (i' + 1), ((r + 1 + j : ℕ) : ℝ) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          congr 1; omega
        rw [hprod_eq, pow_succ']
        have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr_pos.ne'
        field_simp [hr_ne]
        ring

private lemma prod_one_add_range_eq_factorial (n : ℕ) :
    (∏ j ∈ Finset.range n, ((1 + j : ℕ) : ℝ)) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul]
    have h1 : ((1 + k : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by congr 1; omega
    rw [h1, mul_comm]

private lemma foldl_add_range_nonneg (f : ℕ → ℤ) (hf : ∀ k, 0 ≤ f k) :
    ∀ (n : ℕ) (init : ℤ), 0 ≤ init → 0 ≤ (List.range n).foldl (fun s k => s + f k) init
  | 0, init, h0 => by simpa using h0
  | n + 1, init, h0 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact add_nonneg (foldl_add_range_nonneg f hf n init h0) (hf n)

private lemma foldl_add_range_eq_sum (f : ℕ → ℤ) :
    ∀ (n : ℕ) (init : ℤ),
      (List.range n).foldl (fun s k => s + f k) init = init + ∑ k ∈ Finset.range n, f k
  | 0, init => by simp
  | n + 1, init => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_add_range_eq_sum f n init, Finset.sum_range_succ, add_assoc]

/-- Outward soundness of `elem10 primes bx limit` for ANY subset `P ⊆ binPrimes loInt hiInt`! -/
theorem elem10_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {loInt hiInt : ℕ} (hlo_lt : loInt < hiInt) (hhi_le : hiInt ≤ 60000)
    {expHiSci exp34Sci : SciHi}
    (hExpHi : 8 < hiInt → SciHi.MemUpper (Real.exp (hiInt : ℝ)) expHiSci)
    (hExp34 : 47 ≤ hiInt → SciHi.MemUpper (Real.exp ((3 * hiInt : ℕ) / (4 : ℝ))) exp34Sci)
    (limit : ℕ) {P : Finset ℕ} (hP_sub : P ⊆ binPrimes loInt hiInt) :
    let bx := computeCoarseBinWithExp primes loInt hiInt expHiSci exp34Sci
    let el := elem10 primes bx limit
    (∀ r, 0 ≤ getListIntD el r) ∧
    (∀ r ≤ limit, coarseElemSymm r totientInv P ≤ (getListIntD el r : ℝ) / (SCALE : ℝ)) := by
  intro bx el
  have hS := SCALE_real_pos
  have hbin := computeCoarseBinWithExp_sound hGRH hprimes hlo_lt hhi_le hExpHi hExp34
  have hlo_eq : bx.loInt = loInt := by
    dsimp [bx]; unfold computeCoarseBinWithExp; simp [show hiInt ≠ 0 by omega]
  have hhi_eq : bx.hiInt = hiInt := by
    dsimp [bx]; unfold computeCoarseBinWithExp; simp [show hiInt ≠ 0 by omega]
  have hknown_eq : bx.knownCount = (smallPrimesInBin primes loInt hiInt).length := by
    dsimp [bx]; unfold computeCoarseBinWithExp; simp [show hiInt ≠ 0 by omega]
  obtain ⟨hsm_nd, hsm_mem⟩ := smallPrimesInBin_spec hprimes loInt hiInt
  set small := smallPrimesInBin primes loInt hiInt
  set Pfull := binPrimes loInt hiInt
  set Psmall : Finset ℕ := small.toFinset
  set Pbig : Finset ℕ := Pfull.filter (fun p => 2980 < p)
  have hPfull_prime : ∀ p ∈ Pfull, p.Prime ∧ 3 ≤ p := fun p hp => by
    simp only [Pfull, binPrimes, Finset.mem_filter] at hp; exact hp.2
  have hPsmall_eq : Psmall = Pfull.filter (fun p => p ≤ 2980) := by
    ext p
    simp only [Psmall, small, List.mem_toFinset, hsm_mem, Pfull, binPrimes, Finset.mem_filter, Finset.mem_Ioc]
    have hfl8 : Nat.floor (Real.exp ((8 : ℕ) : ℝ)) = 2980 := floorExpLe8_eq 8 le_rfl
    constructor
    · rintro ⟨⟨h1, h2⟩, hp, hp3⟩
      have hle_hi : Nat.floor (Real.exp ((min hiInt 8 : ℕ) : ℝ)) ≤ Nat.floor (Real.exp (hiInt : ℝ)) :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast min_le_left hiInt 8))
      have hle_8 : Nat.floor (Real.exp ((min hiInt 8 : ℕ) : ℝ)) ≤ 2980 := by
        rw [← hfl8]; exact Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast min_le_right hiInt 8))
      exact ⟨⟨⟨h1, h2.trans hle_hi⟩, hp, hp3⟩, h2.trans hle_8⟩
    · rintro ⟨⟨⟨h1, h2⟩, hp, hp3⟩, hp2980⟩
      refine ⟨⟨h1, ?_⟩, hp, hp3⟩
      by_cases h8 : hiInt ≤ 8
      · rwa [Nat.min_eq_left h8]
      · rw [Nat.min_eq_right (by omega), hfl8]; exact hp2980
  have hP_union : Pfull = Psmall ∪ Pbig := by
    ext p; simp only [Finset.mem_union, hPsmall_eq, Pbig, Finset.mem_filter]
    constructor
    · intro hp; by_cases h : p ≤ 2980 <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, by omega⟩]
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hP_disj : Disjoint Psmall Pbig := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [hPsmall_eq, Finset.mem_filter] at h1; rw [Finset.mem_filter] at h2; omega
  have hmono_P : ∀ r, coarseElemSymm r totientInv P ≤ coarseElemSymm r totientInv Pfull := fun r =>
    elemSymm_mono_subset hP_sub fun p hp => (totientInv_prime_bounds (hPfull_prime p hp).1 (hPfull_prime p hp).2).1
  set lim := if Nat.ble hiInt 8 && Nat.ble bx.knownCount limit then bx.knownCount else limit
  -- Fold over `small` with `elemSmallStep`
  have hfold : ∀ (l : List ℕ) (S0 : Finset ℕ) (acc : List ℤ),
      l.Nodup → (∀ p ∈ l, p.Prime ∧ 3 ≤ p ∧ p ∉ S0) →
      acc ≠ [] → acc.length ≤ lim + 1 → (∀ r, 0 ≤ getListIntD acc r) →
      (∀ r ≤ lim, coarseElemSymm r totientInv S0 ≤ (getListIntD acc r : ℝ) / (SCALE : ℝ)) →
      let res := l.foldl (fun a p => elemSmallStep lim a (ceilDiv SCALE ((p - 1 : ℕ) : ℤ))) acc
      res ≠ [] ∧
      res.length = min (lim + 1) (acc.length + l.length) ∧
      (∀ r, 0 ≤ getListIntD res r) ∧
      (∀ r ≤ lim, coarseElemSymm r totientInv (S0 ∪ l.toFinset) ≤ (getListIntD res r : ℝ) / (SCALE : ℝ)) := by
    intro l
    induction l with
    | nil =>
      intro S0 acc _ _ hne hlen h0 hle
      simp only [List.foldl_nil, List.length_nil, add_zero, List.toFinset_nil, Finset.union_empty]
      exact ⟨hne, (Nat.min_eq_right hlen).symm, h0, hle⟩
    | cons p tl ih =>
      intro S0 acc hnd hall hne hlen h0 hle
      rw [List.nodup_cons] at hnd
      have hp_info := hall p (List.mem_cons_self ..)
      have hp1_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by omega
      have hgp0 : 0 ≤ ceilDiv SCALE ((p - 1 : ℕ) : ℤ) := ceilDiv_nonneg_dp SCALE_nonneg hp1_pos
      have hgp_ge : totientInv p ≤ (ceilDiv SCALE ((p - 1 : ℕ) : ℤ) : ℝ) / (SCALE : ℝ) := by
        rw [totientInv_prime hp_info.1]
        have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real SCALE hp1_pos) hS.le
        have hrew : (SCALE : ℝ) / (((p - 1 : ℕ) : ℤ) : ℝ) / (SCALE : ℝ) = (1 : ℝ) / ((p : ℝ) - 1) := by
          rw [Int.cast_natCast, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          field_simp [hS.ne']
        exact hrew.symm.le.trans hcd
      have hstep := elemSmallStep_sound hp_info.1 hp_info.2.1 hp_info.2.2 hgp0 hgp_ge hne h0 hle
      set acc' := elemSmallStep lim acc (ceilDiv SCALE ((p - 1 : ℕ) : ℤ))
      have hstep_len : acc'.length ≤ lim + 1 := by rw [hstep.2.1]; exact Nat.min_le_left _ _
      have htl_all : ∀ q ∈ tl, q.Prime ∧ 3 ≤ q ∧ q ∉ insert p S0 := fun q hq => by
        have hq' := hall q (List.mem_cons_of_mem p hq)
        refine ⟨hq'.1, hq'.2.1, fun hmem => ?_⟩
        rcases Finset.mem_insert.mp hmem with rfl | hS0
        · exact hnd.1 hq
        · exact hq'.2.2 hS0
      have hrec := ih (insert p S0) acc' hnd.2 htl_all hstep.1 hstep_len hstep.2.2.1 hstep.2.2.2
      simp only [List.foldl_cons, List.length_cons, List.toFinset_cons]
      have hu : insert p S0 ∪ tl.toFinset = S0 ∪ insert p tl.toFinset := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [← hu]
      refine ⟨hrec.1, ?_, hrec.2.2.1, hrec.2.2.2⟩
      rw [hrec.2.1, hstep.2.1]; omega
  set sm := small.foldl (fun a p => elemSmallStep lim a (ceilDiv SCALE ((p - 1 : ℕ) : ℤ))) [SCALE]
  have hsm_res : sm ≠ [] ∧ sm.length = min (lim + 1) (1 + small.length) ∧
      (∀ r, 0 ≤ getListIntD sm r) ∧
      (∀ r ≤ lim, coarseElemSymm r totientInv Psmall ≤ (getListIntD sm r : ℝ) / (SCALE : ℝ)) := by
    have h0 := hfold small ∅ [SCALE] hsm_nd
      (fun p hp => by
        have hmem := (hsm_mem p).mp hp
        simp only [binPrimes, Finset.mem_filter] at hmem
        exact ⟨hmem.2.1, hmem.2.2, Finset.notMem_empty p⟩)
      (by simp) (by simp)
      (fun r => by cases r <;> simp [getListIntD, SCALE_nonneg])
      (fun r _ => by
        cases r with
        | zero => simp [coarseElemSymm, getListIntD, hS.ne']
        | succ r' =>
          have hem : Finset.powersetCard (r' + 1) (∅ : Finset ℕ) = ∅ := by simp
          simp [coarseElemSymm, hem, getListIntD])
    simpa [Psmall] using h0
  have hPbig_sum : ∑ p ∈ Pbig, totientInv p ≤ (bx.restHi : ℝ) / (SCALE : ℝ) := by
    have heq : ∑ p ∈ Pbig, totientInv p = ∑ p ∈ Pbig, (1 : ℝ) / ((p : ℝ) - 1) :=
      Finset.sum_congr rfl fun p hp => totientInv_prime (hPfull_prime p (Finset.mem_filter.mp hp).1).1
    rw [heq]; exact hbin.2.1
  have hPbig_nn : 0 ≤ ∑ p ∈ Pbig, totientInv p := Finset.sum_nonneg fun p _ => totientInv_nonneg p
  -- Cleanly split on `bleInt bx.restHi 0`
  have hrest_ge0_of_Pbig : ∀ r ≤ limit, (∀ r' ≤ lim, coarseElemSymm r' totientInv Pfull ≤ (getListIntD el r' : ℝ) / (SCALE : ℝ)) →
      (∀ r', 0 ≤ getListIntD el r') →
      coarseElemSymm r totientInv P ≤ (getListIntD el r : ℝ) / (SCALE : ℝ) := by
    intro r hr hle_lim hnn_el
    by_cases hrl : r ≤ lim
    · exact (hmono_P r).trans (hle_lim r hrl)
    · have hcond : hiInt ≤ 8 ∧ bx.knownCount < r := by
        dsimp [lim] at hrl
        split_ifs at hrl with hc
        · simp only [Bool.and_eq_true, Nat.ble_eq] at hc
          exact ⟨hc.1, by omega⟩
        · omega
      have hPbig_emp : Pbig = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rw [Finset.mem_filter] at hp
        have hp_le : p ≤ Nat.floor (Real.exp (hiInt : ℝ)) := by
          simp only [Pfull, binPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
          exact hp.1.1.2
        have hfl_le : Nat.floor (Real.exp (hiInt : ℝ)) ≤ 2980 := by
          have hfl8 : Nat.floor (Real.exp ((8 : ℕ) : ℝ)) = 2980 := floorExpLe8_eq 8 le_rfl
          rw [← hfl8]
          exact Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast hcond.1))
        omega
      have hP_card : P.card ≤ bx.knownCount := by
        calc P.card ≤ Pfull.card := Finset.card_le_card hP_sub
          _ = Psmall.card := by rw [hP_union, hPbig_emp, Finset.union_empty]
          _ = small.length := List.toFinset_card_of_nodup hsm_nd
          _ = bx.knownCount := hknown_eq.symm
      have hem : P.powersetCard r = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
      have hz : coarseElemSymm r totientInv P = 0 := by simp [coarseElemSymm, hem]
      rw [hz]
      exact div_nonneg (by exact_mod_cast hnn_el r) hS.le
  -- Now prove `(∀ r, 0 ≤ getListIntD el r) ∧ (∀ r ≤ lim, coarseElemSymm r Pfull ≤ getListIntD el r / SCALE)`!
  suffices hmain : (∀ r, 0 ≤ getListIntD el r) ∧
      (∀ r ≤ lim, coarseElemSymm r totientInv Pfull ≤ (getListIntD el r : ℝ) / (SCALE : ℝ)) by
    exact ⟨hmain.1, fun r hr => hrest_ge0_of_Pbig r hr hmain.2 hmain.1⟩
  have hel_eq : el =
      if bleInt bx.restHi 0 then sm else
      let rst := SCALE :: elemMomentsLoop lim 1 bx.restHi SCALE
      if sm.length ≤ 1 then rst else
      (List.range (lim + 1)).map fun r =>
        let kTop := if Nat.ble r (sm.length - 1) then r else sm.length - 1
        (List.range (kTop + 1)).foldl (fun s k =>
          s + ceilDiv (getListIntD sm k * getListIntD rst (r - k)) SCALE) 0 := by
    dsimp only [el]; unfold elem10; rw [hlo_eq, hhi_eq]
  rw [hel_eq]
  by_cases hrest_le0 : bx.restHi ≤ 0
  · simp only [bleInt_eq, decide_eq_true_eq, hrest_le0, ↓reduceIte]
    have hPbig_emp : Pbig = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hsum0 : ∑ q ∈ Pbig, totientInv q = 0 :=
        le_antisymm (hPbig_sum.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hrest_le0) hS.le)) hPbig_nn
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => totientInv_nonneg q)).mp hsum0 p hp
      have hp_pos : 0 < totientInv p := by
        rw [totientInv_prime (hPfull_prime p (Finset.mem_filter.mp hp).1).1]
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPfull_prime p (Finset.mem_filter.mp hp).1).2
        have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      linarith
    have hPf : Pfull = Psmall := by rw [hP_union, hPbig_emp, Finset.union_empty]
    rw [hPf]
    exact ⟨hsm_res.2.2.1, hsm_res.2.2.2⟩
  · have hrest_pos : 0 < bx.restHi := by omega
    simp only [bleInt_eq, decide_eq_true_eq, hrest_le0, ↓reduceIte]
    set rst := SCALE :: elemMomentsLoop lim 1 bx.restHi SCALE
    obtain ⟨hrst_nn_tail, hrst_le_tail⟩ := elemMomentsLoop_get bx.restHi hrest_pos.le lim 1 SCALE (by decide) SCALE_nonneg
    have hrst_nn : ∀ r, 0 ≤ getListIntD rst r := fun r => by
      cases r with
      | zero => simpa [rst, getListIntD] using SCALE_nonneg
      | succ r' => simpa [rst, getListIntD] using hrst_nn_tail r'
    have hrst_le : ∀ r ≤ lim, coarseElemSymm r totientInv Pbig ≤ (getListIntD rst r : ℝ) / (SCALE : ℝ) := fun r hr => by
      cases r with
      | zero => simp [rst, coarseElemSymm, getListIntD, hS.ne']
      | succ r' =>
        have hmac := elemSymm_le_pow_div_fact (r' + 1) (g := totientInv) (P := Pbig) (fun _ _ => totientInv_nonneg _)
        have hmom := hrst_le_tail (∑ p ∈ Pbig, totientInv p) hPbig_nn hPbig_sum 1 zero_le_one (by rw [div_self hS.ne']) r' (by omega)
        rw [one_mul, prod_one_add_range_eq_factorial] at hmom
        exact hmac.trans (by simpa [rst, getListIntD] using hmom)
    by_cases hsm1 : sm.length ≤ 1
    · simp only [hsm1, ↓reduceIte]
      refine ⟨hrst_nn, fun r hr => ?_⟩
      have hcases : lim = 0 ∨ small = [] := by
        have hlen := hsm_res.2.1
        cases hsm_eq : small with
        | nil => exact Or.inr rfl
        | cons _ _ =>
          rw [hsm_eq, List.length_cons] at hlen
          exact Or.inl (by omega)
      rcases hcases with hlim0 | hsm_nil
      · have hr0 : r = 0 := by omega
        subst hr0; simp [rst, coarseElemSymm, getListIntD, hS.ne']
      · have hPs_emp : Psmall = ∅ := by simp [Psmall, hsm_nil]
        have hPf : Pfull = Pbig := by rw [hP_union, hPs_emp, Finset.empty_union]
        rw [hPf]; exact hrst_le r hr
    · simp only [hsm1, ↓reduceIte]
      set convList := (List.range (lim + 1)).map fun r =>
        let kTop := if Nat.ble r (sm.length - 1) then r else sm.length - 1
        (List.range (kTop + 1)).foldl (fun s k =>
          s + ceilDiv (getListIntD sm k * getListIntD rst (r - k)) SCALE) 0
      constructor
      · intro r
        by_cases hrl : r < lim + 1
        · rw [getListIntD_map_range hrl]
          exact foldl_add_range_nonneg _ (fun k => ceilDiv_nonneg_dp (mul_nonneg (hsm_res.2.2.1 k) (hrst_nn _)) SCALE_pos) _ 0 le_rfl
        · rw [getListIntD_eq_zero_of_ge (by simp [convList]; omega)]
      · intro r hr
        rw [getListIntD_map_range (by omega : r < lim + 1)]
        rw [foldl_add_range_eq_sum, zero_add]
        rw [hP_union, elemSymm_union r hP_disj]
        set kTop := if Nat.ble r (sm.length - 1) then r else sm.length - 1
        have hkTop_le : kTop ≤ r := by
          dsimp [kTop]; split_ifs with h
          · exact le_rfl
          · have : ¬ (r ≤ sm.length - 1) := fun hle => h (Nat.ble_eq.mpr hle); omega
        have htrunc : ∑ k ∈ Finset.range (r + 1), coarseElemSymm k totientInv Psmall * coarseElemSymm (r - k) totientInv Pbig =
            ∑ k ∈ Finset.range (kTop + 1), coarseElemSymm k totientInv Psmall * coarseElemSymm (r - k) totientInv Pbig := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot => ?_
          have hk_gt : kTop < k := by simp only [Finset.mem_range] at hk hnot; omega
          have hsm_lt : sm.length - 1 < k := by
            dsimp [kTop] at hk_gt; split_ifs at hk_gt with h
            · simp only [Finset.mem_range] at hk; omega
            · exact hk_gt
          have hcard_lt : Psmall.card < k := by
            have hcard : Psmall.card = small.length := List.toFinset_card_of_nodup hsm_nd
            have hlen := hsm_res.2.1
            have : k ≤ lim := by simp only [Finset.mem_range] at hk; omega
            omega
          have hem : Psmall.powersetCard k = ∅ := Finset.powersetCard_eq_empty.mpr hcard_lt
          simp [coarseElemSymm, hem]
        rw [htrunc, Int.cast_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_le : k ≤ r := by simp only [Finset.mem_range] at hk; omega
        have h1 := hsm_res.2.2.2 k (by omega)
        have h2 := hrst_le (r - k) (by omega)
        have hmul := mul_le_mul h1 h2
          (coarseElemSymm_nonneg fun _ _ => totientInv_nonneg _)
          ((coarseElemSymm_nonneg fun _ _ => totientInv_nonneg _).trans h1)
        have hcd := div_le_div_of_nonneg_right
          (le_ceilDiv_real (getListIntD sm k * getListIntD rst (r - k)) SCALE_pos) hS.le
        have hrew : ((getListIntD sm k : ℝ) / (SCALE : ℝ)) * ((getListIntD rst (r - k) : ℝ) / (SCALE : ℝ)) =
            ((getListIntD sm k * getListIntD rst (r - k) : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) := by
          push_cast; ring
        exact hmul.trans (hrew.le.trans hcd)

/-! ## 3. Soundness of `addGapBinList`, `addCountBinSciList`, `runGapBins`, `runCntBins` -/

private lemma zipAddGap_length (c : ℤ) : ∀ (rs os : List ℤ), (zipAddGap c rs os).length = rs.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: rs, _ :: os => by simp [zipAddGap, zipAddGap_length c rs os]

private lemma getListIntD_zipAddGap (c : ℤ) :
    ∀ (rs os : List ℤ) (k : ℕ), k < rs.length →
      getListIntD (zipAddGap c rs os) k =
        if k < os.length then getListIntD rs k + ceilDiv (c * getListIntD os k) SCALE
        else getListIntD rs k
  | [], _, _, hk => by simp at hk
  | r :: rs, [], k, _ => by simp [zipAddGap]
  | r :: rs, o :: os, 0, _ => by simp [zipAddGap, getListIntD]
  | r :: rs, o :: os, k + 1, hk => by
    simp only [zipAddGap, getListIntD_cons_succ, List.length_cons, Nat.succ_lt_succ_iff]
    exact getListIntD_zipAddGap c rs os k (by simpa using hk)

private lemma addConstPrefix_length (c : ℤ) : ∀ (n : ℕ) (xs : List ℤ), (addConstPrefix c n xs).length = xs.length
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xs => by simp [addConstPrefix, addConstPrefix_length c n xs]

private lemma getListIntD_addConstPrefix (c : ℤ) :
    ∀ (n : ℕ) (xs : List ℤ) (k : ℕ), k < xs.length →
      getListIntD (addConstPrefix c n xs) k = if k < n then getListIntD xs k + c else getListIntD xs k
  | 0, _, _, _ => by simp [addConstPrefix]
  | _ + 1, [], _, hk => by simp at hk
  | n + 1, x :: xs, 0, _ => by simp [addConstPrefix, getListIntD]
  | n + 1, x :: xs, k + 1, hk => by
    simp only [addConstPrefix, getListIntD_cons_succ, Nat.succ_lt_succ_iff]
    exact getListIntD_addConstPrefix c n xs k (by simpa using hk)

private lemma addConstRange_length (first len : ℕ) (c : ℤ) (xs : List ℤ) :
    (addConstRange first len c xs).length = xs.length := by
  unfold addConstRange
  split_ifs
  · rfl
  · rw [List.length_append, List.length_take, addConstPrefix_length, List.length_drop]; omega

private lemma getListIntD_addConstRange {first len : ℕ} {c : ℤ} {xs : List ℤ} {k : ℕ}
    (hk : k < xs.length) :
    getListIntD (addConstRange first len c xs) k =
      if first ≤ k ∧ k < first + len then getListIntD xs k + c else getListIntD xs k := by
  unfold addConstRange
  by_cases hlen0 : len = 0
  · subst hlen0; simp only [beq_self_eq_true, ↓reduceIte, add_zero]
    split_ifs with h <;> [omega; rfl]
  · simp only [beq_false_of_ne hlen0, Bool.false_eq_true, ↓reduceIte]
    rw [getListIntD_append, List.length_take]
    by_cases hkf : k < first
    · have hmin : k < min first xs.length := lt_min hkf hk
      simp only [hmin, ↓reduceIte, getListIntD_take, hkf, show ¬ (first ≤ k ∧ k < first + len) by omega]
    · have hmin : ¬ k < min first xs.length := by omega
      have hfk : first ≤ k := by omega
      have hmin_eq : min first xs.length = first := Nat.min_eq_left (by omega)
      simp only [hmin, ↓reduceIte]
      rw [hmin_eq, getListIntD_addConstPrefix c len (xs.drop first) (k - first)
        (by rw [List.length_drop]; omega), getListIntD_drop, show first + (k - first) = k by omega]
      split_ifs with h1 h2 <;> omega

private lemma updGapSide_spec (sz side r cost maxAcc : ℕ) (coeffHi : ℤ) (row old : List ℤ)
    (hrow : row.length = sz) (hold : old.length = sz)
    (hc0 : 0 ≤ coeffHi) (hrow0 : ∀ k, 0 ≤ getListIntD row k) (hold0 : ∀ k, 0 ≤ getListIntD old k)
    (hr1 : 1 ≤ r) (_hcost : 0 < cost) :
    let res := updGapSide sz side r cost maxAcc coeffHi row old
    res.length = sz ∧
    (∀ k, 0 ≤ getListIntD res k) ∧
    (∀ k < sz,
      getListIntD res k =
        getListIntD row k +
        (if r ≤ maxAcc ∧ minCapCoarse side r cost ≤ k then
          ceilDiv (coeffHi * getListIntD old (k - r * cost)) SCALE else 0) +
        (if side = (r - 1) % 2 ∧ r ≤ maxAcc + 1 ∧
            (if r = 1 then 0 else minCapCoarse side (r - 1) cost) ≤ k ∧
            k < (if r = maxAcc + 1 then sz else min sz ((r + 2) * cost + 1)) then
          coeffHi else 0)) := by
  intro res
  set kStart := minCapCoarse side r cost
  set shift := r * cost
  have hshift_le : shift ≤ kStart := by
    dsimp [shift, kStart]; unfold minCapCoarse
    split_ifs with hs hr
    · have : r ≤ 2 * ((r - 1) / 2) + 3 := by omega
      nlinarith
    · have hr_eq : r = 1 := beq_iff_eq.mp hr
      rw [hr_eq, one_mul]
    · have : r ≤ 2 * ((r - 2) / 2) + 4 := by omega
      nlinarith
  set row1 :=
    if !Nat.ble r maxAcc then row else
    if Nat.ble sz kStart then row else
    row.take kStart ++ zipAddGap coeffHi (row.drop kStart) (old.drop (kStart - shift))
  have hrow1_len : row1.length = sz := by
    dsimp [row1]; split_ifs
    · exact hrow
    · exact hrow
    · rw [List.length_append, List.length_take, zipAddGap_length, List.length_drop, hrow]; omega
  have hrow1_get : ∀ k < sz, getListIntD row1 k =
      getListIntD row k +
      (if r ≤ maxAcc ∧ kStart ≤ k then ceilDiv (coeffHi * getListIntD old (k - shift)) SCALE else 0) := by
    intro k hk
    dsimp [row1]
    by_cases hrma : r ≤ maxAcc
    · simp only [Nat.ble_eq.mpr hrma, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hsz : sz ≤ kStart
      · simp only [Nat.ble_eq.mpr hsz, ↓reduceIte, show ¬ (r ≤ maxAcc ∧ kStart ≤ k) by omega, add_zero]
      · simp only [show Nat.ble sz kStart = false from Bool.eq_false_iff.mpr fun h => hsz (Nat.ble_eq.mp h),
          Bool.false_eq_true, ↓reduceIte]
        rw [getListIntD_append, List.length_take, hrow, Nat.min_eq_left (by omega)]
        by_cases hkk : k < kStart
        · simp only [hkk, ↓reduceIte, getListIntD_take, show ¬ (r ≤ maxAcc ∧ kStart ≤ k) by omega, add_zero]
        · have hge : kStart ≤ k := by omega
          simp only [hkk, ↓reduceIte, hrma, hge, and_self]
          rw [getListIntD_zipAddGap coeffHi (row.drop kStart) (old.drop (kStart - shift)) (k - kStart)
            (by rw [List.length_drop, hrow]; omega)]
          have hos : k - kStart < (old.drop (kStart - shift)).length := by
            rw [List.length_drop, hold]; omega
          simp only [hos, ↓reduceIte, getListIntD_drop]
          rw [show kStart + (k - kStart) = k by omega, show kStart - shift + (k - kStart) = k - shift by omega]
    · simp only [show Nat.ble r maxAcc = false from Bool.eq_false_iff.mpr fun h => hrma (Nat.ble_eq.mp h),
        Bool.not_false, ↓reduceIte, hrma, false_and, add_zero]
  have hres_eq : res =
      if side == (r - 1) % 2 && Nat.ble r (maxAcc + 1) then
        let first := if r == 1 then 0 else minCapCoarse side (r - 1) cost
        let stop :=
          if r == maxAcc + 1 then sz
          else
            let stop0 := (r + 2) * cost + 1
            if Nat.ble sz stop0 then sz else stop0
        if Nat.ble stop first then row1 else addConstRange first (stop - first) coeffHi row1
      else row1 := rfl
  have hres_len : res.length = sz := by
    rw [hres_eq]
    by_cases hc : (side == (r - 1) % 2 && Nat.ble r (maxAcc + 1)) = true
    · simp only [hc, ↓reduceIte]
      split_ifs <;> simp [addConstRange_length, hrow1_len]
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, hrow1_len]
  have hres_get : ∀ k < sz,
      getListIntD res k =
        getListIntD row k +
        (if r ≤ maxAcc ∧ kStart ≤ k then ceilDiv (coeffHi * getListIntD old (k - shift)) SCALE else 0) +
        (if side = (r - 1) % 2 ∧ r ≤ maxAcc + 1 ∧
            (if r = 1 then 0 else minCapCoarse side (r - 1) cost) ≤ k ∧
            k < (if r = maxAcc + 1 then sz else min sz ((r + 2) * cost + 1)) then
          coeffHi else 0) := by
    intro k hk
    rw [← hrow1_get k hk, hres_eq]
    by_cases hcond : side = (r - 1) % 2 ∧ r ≤ maxAcc + 1
    · have hb : (side == (r - 1) % 2 && Nat.ble r (maxAcc + 1)) = true := by
        rw [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]; exact hcond
      simp only [hb, ↓reduceIte]
      set first := if r == 1 then 0 else minCapCoarse side (r - 1) cost
      set stop := if r == maxAcc + 1 then sz else
        if Nat.ble sz ((r + 2) * cost + 1) then sz else (r + 2) * cost + 1
      have hfirst_eq : first = if r = 1 then 0 else minCapCoarse side (r - 1) cost := by
        dsimp [first]; by_cases h : r = 1 <;> simp [h]
      have hstop_eq : stop = if r = maxAcc + 1 then sz else min sz ((r + 2) * cost + 1) := by
        dsimp [stop]; by_cases h : r = maxAcc + 1
        · simp [h]
        · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, h]
          by_cases hle : sz ≤ (r + 2) * cost + 1
          · simp only [Nat.ble_eq.mpr hle, ↓reduceIte, Nat.min_eq_left hle]
          · simp only [show Nat.ble sz ((r + 2) * cost + 1) = false from
              Bool.eq_false_iff.mpr fun hm => hle (Nat.ble_eq.mp hm), Bool.false_eq_true, ↓reduceIte,
              Nat.min_eq_right (by omega : (r + 2) * cost + 1 ≤ sz)]
      rw [← hfirst_eq, ← hstop_eq]
      by_cases hsf : stop ≤ first
      · simp only [Nat.ble_eq.mpr hsf, ↓reduceIte, show ¬ (side = (r - 1) % 2 ∧ r ≤ maxAcc + 1 ∧ first ≤ k ∧ k < stop) by omega, add_zero]
      · simp only [show Nat.ble stop first = false from Bool.eq_false_iff.mpr fun h => hsf (Nat.ble_eq.mp h),
          Bool.false_eq_true, ↓reduceIte]
        rw [getListIntD_addConstRange (hrow1_len ▸ hk), show first + (stop - first) = stop by omega]
        by_cases hfk : first ≤ k ∧ k < stop
        · simp only [hfk, hcond.1, hcond.2, and_self, ↓reduceIte]
        · simp only [hfk, and_false, ↓reduceIte, add_zero]
    · have hb : (side == (r - 1) % 2 && Nat.ble r (maxAcc + 1)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h; simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h; exact hcond h
      simp only [hb, Bool.false_eq_true, ↓reduceIte,
        show ¬ (side = (r - 1) % 2 ∧ r ≤ maxAcc + 1 ∧ (if r = 1 then 0 else minCapCoarse side (r - 1) cost) ≤ k ∧
          k < (if r = maxAcc + 1 then sz else min sz ((r + 2) * cost + 1))) from fun h => hcond ⟨h.1, h.2.1⟩,
        add_zero]
  refine ⟨hres_len, fun k => ?_, hres_get⟩
  by_cases hk : k < sz
  · rw [hres_get k hk]
    have h1 := hrow0 k
    have h2 : 0 ≤ (if r ≤ maxAcc ∧ kStart ≤ k then ceilDiv (coeffHi * getListIntD old (k - shift)) SCALE else 0) := by
      split_ifs
      · exact ceilDiv_nonneg_dp (mul_nonneg hc0 (hold0 _)) SCALE_pos
      · exact le_rfl
    have h3 : 0 ≤ (if side = (r - 1) % 2 ∧ r ≤ maxAcc + 1 ∧
        (if r = 1 then 0 else minCapCoarse side (r - 1) cost) ≤ k ∧
        k < (if r = maxAcc + 1 then sz else min sz ((r + 2) * cost + 1)) then coeffHi else 0) := by
      by_cases hc3 : side = (r - 1) % 2 ∧ r ≤ maxAcc + 1 ∧
          (if r = 1 then 0 else minCapCoarse side (r - 1) cost) ≤ k ∧
          k < (if r = maxAcc + 1 then sz else min sz ((r + 2) * cost + 1))
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hc3 hn)]; exact hc0
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hc3)]
    linarith
  · rw [getListIntD_eq_zero_of_ge (by omega)]

private lemma addGapBinListLoop_spec (sz cost ma0 : ℕ) (orig0 orig1 : List ℤ)
    (horig0_len : orig0.length = sz) (horig1_len : orig1.length = sz)
    (horig0_nn : ∀ k, 0 ≤ getListIntD orig0 k) (horig1_nn : ∀ k, 0 ≤ getListIntD orig1 k)
    (hcost : 0 < cost) :
    ∀ (r0 : ℕ) (cs : List ℤ) (cur0 cur1 : List ℤ),
      1 ≤ r0 → (∀ i, 0 ≤ getListIntD cs i) →
      cur0.length = sz → cur1.length = sz →
      (∀ k, 0 ≤ getListIntD cur0 k) → (∀ k, 0 ≤ getListIntD cur1 k) →
      let res := addGapBinListLoop sz cost ma0 orig0 orig1 r0 cs (cur0, cur1)
      res.1.length = sz ∧ res.2.length = sz ∧
      (∀ k, 0 ≤ getListIntD res.1 k) ∧ (∀ k, 0 ≤ getListIntD res.2 k) ∧
      (∀ k < sz,
        getListIntD cur0 k +
        (∑ i ∈ Finset.range cs.length,
          ((if r0 + i ≤ ma0 ∧ minCapCoarse 0 (r0 + i) cost ≤ k then
            ceilDiv (getListIntD cs i * getListIntD (if (r0 + i) % 2 == 1 then orig1 else orig0) (k - (r0 + i) * cost)) SCALE else 0) +
          (if 0 = (r0 + i - 1) % 2 ∧ r0 + i ≤ ma0 + 1 ∧
              (if r0 + i = 1 then 0 else minCapCoarse 0 (r0 + i - 1) cost) ≤ k ∧
              k < (if r0 + i = ma0 + 1 then sz else min sz ((r0 + i + 2) * cost + 1)) then
            getListIntD cs i else 0))) ≤ getListIntD res.1 k) ∧
      (∀ k < sz,
        getListIntD cur1 k +
        (∑ i ∈ Finset.range cs.length,
          ((if r0 + i ≤ ma0 + 1 ∧ minCapCoarse 1 (r0 + i) cost ≤ k then
            ceilDiv (getListIntD cs i * getListIntD (if (r0 + i) % 2 == 1 then orig0 else orig1) (k - (r0 + i) * cost)) SCALE else 0) +
          (if 1 = (r0 + i - 1) % 2 ∧ r0 + i ≤ ma0 + 2 ∧
              (if r0 + i = 1 then 0 else minCapCoarse 1 (r0 + i - 1) cost) ≤ k ∧
              k < (if r0 + i = ma0 + 2 then sz else min sz ((r0 + i + 2) * cost + 1)) then
            getListIntD cs i else 0))) ≤ getListIntD res.2 k) := by
  intro r0 cs
  induction cs generalizing r0 with
  | nil =>
    intro cur0 cur1 _ _ h0l h1l h0n h1n
    simp [addGapBinListLoop, h0l, h1l, h0n, h1n]
  | cons c rest ih =>
    intro cur0 cur1 hr0 hcs0 h0l h1l h0n h1n
    have hc0 : 0 ≤ c := by simpa [getListIntD] using hcs0 0
    have hrest0 : ∀ i, 0 ≤ getListIntD rest i := fun i => by simpa [getListIntD] using hcs0 (i + 1)
    by_cases hc_zero : c = 0
    · subst hc_zero
      have hrec := ih (r0 + 1) cur0 cur1 (by omega) hrest0 h0l h1l h0n h1n
      simp only [addGapBinListLoop, beq_self_eq_true, ↓reduceIte, List.length_cons]
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, fun k hk => ?_, fun k hk => ?_⟩
      · rw [Finset.sum_range_succ']
        have h0 : (if r0 + 0 ≤ ma0 ∧ minCapCoarse 0 (r0 + 0) cost ≤ k then
            ceilDiv (getListIntD (0 :: rest) 0 * getListIntD (if (r0 + 0) % 2 == 1 then orig1 else orig0) (k - (r0 + 0) * cost)) SCALE else 0) +
            (if 0 = (r0 + 0 - 1) % 2 ∧ r0 + 0 ≤ ma0 + 1 ∧
              (if r0 + 0 = 1 then 0 else minCapCoarse 0 (r0 + 0 - 1) cost) ≤ k ∧
              k < (if r0 + 0 = ma0 + 1 then sz else min sz ((r0 + 0 + 2) * cost + 1)) then
            getListIntD (0 :: rest) 0 else 0) = 0 := by
          simp only [getListIntD_zero, zero_mul, show ceilDiv 0 SCALE = 0 by decide, ite_self, add_zero]
        rw [h0, add_zero]
        have hsum_eq : ∑ i ∈ Finset.range rest.length,
            ((if r0 + (i + 1) ≤ ma0 ∧ minCapCoarse 0 (r0 + (i + 1)) cost ≤ k then
              ceilDiv (getListIntD (0 :: rest) (i + 1) * getListIntD (if (r0 + (i + 1)) % 2 == 1 then orig1 else orig0) (k - (r0 + (i + 1)) * cost)) SCALE else 0) +
            (if 0 = (r0 + (i + 1) - 1) % 2 ∧ r0 + (i + 1) ≤ ma0 + 1 ∧
              (if r0 + (i + 1) = 1 then 0 else minCapCoarse 0 (r0 + (i + 1) - 1) cost) ≤ k ∧
              k < (if r0 + (i + 1) = ma0 + 1 then sz else min sz ((r0 + (i + 1) + 2) * cost + 1)) then
              getListIntD (0 :: rest) (i + 1) else 0)) =
            ∑ i ∈ Finset.range rest.length,
            ((if r0 + 1 + i ≤ ma0 ∧ minCapCoarse 0 (r0 + 1 + i) cost ≤ k then
              ceilDiv (getListIntD rest i * getListIntD (if (r0 + 1 + i) % 2 == 1 then orig1 else orig0) (k - (r0 + 1 + i) * cost)) SCALE else 0) +
            (if 0 = (r0 + 1 + i - 1) % 2 ∧ r0 + 1 + i ≤ ma0 + 1 ∧
              (if r0 + 1 + i = 1 then 0 else minCapCoarse 0 (r0 + 1 + i - 1) cost) ≤ k ∧
              k < (if r0 + 1 + i = ma0 + 1 then sz else min sz ((r0 + 1 + i + 2) * cost + 1)) then
              getListIntD rest i else 0)) :=
          Finset.sum_congr rfl fun i _ => by simp only [getListIntD_cons_succ, show r0 + (i + 1) = r0 + 1 + i by omega]
        rw [hsum_eq]; exact hrec.2.2.2.2.1 k hk
      · rw [Finset.sum_range_succ']
        have h0 : (if r0 + 0 ≤ ma0 + 1 ∧ minCapCoarse 1 (r0 + 0) cost ≤ k then
            ceilDiv (getListIntD (0 :: rest) 0 * getListIntD (if (r0 + 0) % 2 == 1 then orig0 else orig1) (k - (r0 + 0) * cost)) SCALE else 0) +
            (if 1 = (r0 + 0 - 1) % 2 ∧ r0 + 0 ≤ ma0 + 2 ∧
              (if r0 + 0 = 1 then 0 else minCapCoarse 1 (r0 + 0 - 1) cost) ≤ k ∧
              k < (if r0 + 0 = ma0 + 2 then sz else min sz ((r0 + 0 + 2) * cost + 1)) then
            getListIntD (0 :: rest) 0 else 0) = 0 := by
          simp only [getListIntD_zero, zero_mul, show ceilDiv 0 SCALE = 0 by decide, ite_self, add_zero]
        rw [h0, add_zero]
        have hsum_eq : ∑ i ∈ Finset.range rest.length,
            ((if r0 + (i + 1) ≤ ma0 + 1 ∧ minCapCoarse 1 (r0 + (i + 1)) cost ≤ k then
              ceilDiv (getListIntD (0 :: rest) (i + 1) * getListIntD (if (r0 + (i + 1)) % 2 == 1 then orig0 else orig1) (k - (r0 + (i + 1)) * cost)) SCALE else 0) +
            (if 1 = (r0 + (i + 1) - 1) % 2 ∧ r0 + (i + 1) ≤ ma0 + 2 ∧
              (if r0 + (i + 1) = 1 then 0 else minCapCoarse 1 (r0 + (i + 1) - 1) cost) ≤ k ∧
              k < (if r0 + (i + 1) = ma0 + 2 then sz else min sz ((r0 + (i + 1) + 2) * cost + 1)) then
              getListIntD (0 :: rest) (i + 1) else 0)) =
            ∑ i ∈ Finset.range rest.length,
            ((if r0 + 1 + i ≤ ma0 + 1 ∧ minCapCoarse 1 (r0 + 1 + i) cost ≤ k then
              ceilDiv (getListIntD rest i * getListIntD (if (r0 + 1 + i) % 2 == 1 then orig0 else orig1) (k - (r0 + 1 + i) * cost)) SCALE else 0) +
            (if 1 = (r0 + 1 + i - 1) % 2 ∧ r0 + 1 + i ≤ ma0 + 2 ∧
              (if r0 + 1 + i = 1 then 0 else minCapCoarse 1 (r0 + 1 + i - 1) cost) ≤ k ∧
              k < (if r0 + 1 + i = ma0 + 2 then sz else min sz ((r0 + 1 + i + 2) * cost + 1)) then
              getListIntD rest i else 0)) :=
          Finset.sum_congr rfl fun i _ => by simp only [getListIntD_cons_succ, show r0 + (i + 1) = r0 + 1 + i by omega]
        rw [hsum_eq]; exact hrec.2.2.2.2.2 k hk
    · set old0 := if r0 % 2 == 1 then orig1 else orig0
      set old1 := if r0 % 2 == 1 then orig0 else orig1
      have hold0_len : old0.length = sz := by dsimp [old0]; split_ifs <;> assumption
      have hold1_len : old1.length = sz := by dsimp [old1]; split_ifs <;> assumption
      have hold0_nn : ∀ k, 0 ≤ getListIntD old0 k := fun k => by dsimp [old0]; split_ifs <;> [exact horig1_nn k; exact horig0_nn k]
      have hold1_nn : ∀ k, 0 ≤ getListIntD old1 k := fun k => by dsimp [old1]; split_ifs <;> [exact horig0_nn k; exact horig1_nn k]
      have hu0 := updGapSide_spec sz 0 r0 cost ma0 c cur0 old0 h0l hold0_len hc0 h0n hold0_nn hr0 hcost
      have hu1 := updGapSide_spec sz 1 r0 cost (ma0 + 1) c cur1 old1 h1l hold1_len hc0 h1n hold1_nn hr0 hcost
      have hrec := ih (r0 + 1) (updGapSide sz 0 r0 cost ma0 c cur0 old0)
        (updGapSide sz 1 r0 cost (ma0 + 1) c cur1 old1) (by omega) hrest0 hu0.1 hu1.1 hu0.2.1 hu1.2.1
      simp only [addGapBinListLoop, beq_false_of_ne hc_zero, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, fun k hk => ?_, fun k hk => ?_⟩
      · rw [Finset.sum_range_succ']
        have hstep := hrec.2.2.2.2.1 k hk
        rw [hu0.2.2 k hk] at hstep
        have hsum_eq : ∑ i ∈ Finset.range rest.length,
            ((if r0 + (i + 1) ≤ ma0 ∧ minCapCoarse 0 (r0 + (i + 1)) cost ≤ k then
              ceilDiv (getListIntD (c :: rest) (i + 1) * getListIntD (if (r0 + (i + 1)) % 2 == 1 then orig1 else orig0) (k - (r0 + (i + 1)) * cost)) SCALE else 0) +
            (if 0 = (r0 + (i + 1) - 1) % 2 ∧ r0 + (i + 1) ≤ ma0 + 1 ∧
              (if r0 + (i + 1) = 1 then 0 else minCapCoarse 0 (r0 + (i + 1) - 1) cost) ≤ k ∧
              k < (if r0 + (i + 1) = ma0 + 1 then sz else min sz ((r0 + (i + 1) + 2) * cost + 1)) then
              getListIntD (c :: rest) (i + 1) else 0)) =
            ∑ i ∈ Finset.range rest.length,
            ((if r0 + 1 + i ≤ ma0 ∧ minCapCoarse 0 (r0 + 1 + i) cost ≤ k then
              ceilDiv (getListIntD rest i * getListIntD (if (r0 + 1 + i) % 2 == 1 then orig1 else orig0) (k - (r0 + 1 + i) * cost)) SCALE else 0) +
            (if 0 = (r0 + 1 + i - 1) % 2 ∧ r0 + 1 + i ≤ ma0 + 1 ∧
              (if r0 + 1 + i = 1 then 0 else minCapCoarse 0 (r0 + 1 + i - 1) cost) ≤ k ∧
              k < (if r0 + 1 + i = ma0 + 1 then sz else min sz ((r0 + 1 + i + 2) * cost + 1)) then
              getListIntD rest i else 0)) :=
          Finset.sum_congr rfl fun i _ => by simp only [getListIntD_cons_succ, show r0 + (i + 1) = r0 + 1 + i by omega]
        rw [hsum_eq]; simp only [Nat.add_zero, getListIntD_zero]; linarith
      · rw [Finset.sum_range_succ']
        have hstep := hrec.2.2.2.2.2 k hk
        rw [hu1.2.2 k hk] at hstep
        have hsum_eq : ∑ i ∈ Finset.range rest.length,
            ((if r0 + (i + 1) ≤ ma0 + 1 ∧ minCapCoarse 1 (r0 + (i + 1)) cost ≤ k then
              ceilDiv (getListIntD (c :: rest) (i + 1) * getListIntD (if (r0 + (i + 1)) % 2 == 1 then orig0 else orig1) (k - (r0 + (i + 1)) * cost)) SCALE else 0) +
            (if 1 = (r0 + (i + 1) - 1) % 2 ∧ r0 + (i + 1) ≤ ma0 + 2 ∧
              (if r0 + (i + 1) = 1 then 0 else minCapCoarse 1 (r0 + (i + 1) - 1) cost) ≤ k ∧
              k < (if r0 + (i + 1) = ma0 + 2 then sz else min sz ((r0 + (i + 1) + 2) * cost + 1)) then
              getListIntD (c :: rest) (i + 1) else 0)) =
            ∑ i ∈ Finset.range rest.length,
            ((if r0 + 1 + i ≤ ma0 + 1 ∧ minCapCoarse 1 (r0 + 1 + i) cost ≤ k then
              ceilDiv (getListIntD rest i * getListIntD (if (r0 + 1 + i) % 2 == 1 then orig0 else orig1) (k - (r0 + 1 + i) * cost)) SCALE else 0) +
            (if 1 = (r0 + 1 + i - 1) % 2 ∧ r0 + 1 + i ≤ ma0 + 2 ∧
              (if r0 + 1 + i = 1 then 0 else minCapCoarse 1 (r0 + 1 + i - 1) cost) ≤ k ∧
              k < (if r0 + 1 + i = ma0 + 2 then sz else min sz ((r0 + 1 + i + 2) * cost + 1)) then
              getListIntD rest i else 0)) :=
          Finset.sum_congr rfl fun i _ => by simp only [getListIntD_cons_succ, show r0 + (i + 1) = r0 + 1 + i by omega]
        rw [hsum_eq]; simp only [Nat.add_zero, getListIntD_zero]; linarith

private lemma validBinSpecs_prime_dp : ∀ {bs : List CoarseBinSpec},
    ValidBinSpecs bs → ∀ b ∈ bs, ∀ p ∈ b.1, p.Prime
  | [], _, _, hb, _, _ => by simp at hb
  | (_, _, _) :: bs, hv, b, hb, p, hp => by
    rcases hv with ⟨hP, _, _, _, hbs⟩
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact hP p hp
    · exact validBinSpecs_prime_dp hbs b hmem p hp

private lemma ite_nonneg_dp (P : Prop) [Decidable P] (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ if P then x else 0 := by
  by_cases h : P <;> simp [h, hx]

theorem sciHi_one_mem : SciHi.MemUpper (1 : ℝ) ⟨SCALE, -10⟩ := by
  refine ⟨by simp [SCALE_nonneg], ?_⟩
  simp only [SciHi.val, SCALE]
  norm_num

/-- **Exact One-Bin Soundness of `addGapBinList`**:
    updating `(g0, g1)` by a new bin `(P, cost, ma0)` preserves length, nonnegativity, and
    upper-bounds both `binGapPlus totientInv` and `binGapMinus totientInv` at every `k < sz`! -/
theorem addGapBinList_sound {sz cost ma0 : ℕ} {P : Finset ℕ} {rest : List CoarseBinSpec}
    {states : List ℤ × List ℤ} {coeffsTail : List ℤ} {survLo : ℤ}
    (hvalid : ValidBinSpecs ((P, cost, ma0) :: rest))
    (hP3 : ∀ p ∈ P, 3 ≤ p)
    (hrest3 : ∀ b ∈ rest, ∀ p ∈ b.1, 3 ≤ p)
    (_hma0_ge2 : 2 ≤ ma0)
    (hsurv_pos : 0 < survLo)
    (hsurv_le : (survLo : ℝ) / (SCALE : ℝ) ≤ ∏ p ∈ P, (1 - totientInv p))
    (h1len : states.1.length = sz) (h2len : states.2.length = sz)
    (h1nn : ∀ k, 0 ≤ getListIntD states.1 k) (h2nn : ∀ k, 0 ≤ getListIntD states.2 k)
    (h1gap : ∀ k < sz, binGapPlus totientInv rest k ≤ (getListIntD states.1 k : ℝ) / (SCALE : ℝ))
    (h2gap : ∀ k < sz, (∀ b ∈ rest, b.2.1 ≤ k) → binGapMinus totientInv rest k ≤ (getListIntD states.2 k : ℝ) / (SCALE : ℝ))
    (hcs_nn : ∀ i, 0 ≤ getListIntD coeffsTail i)
    (hcs_le : ∀ r, 1 ≤ r → r ≤ min (ma0 + 2) ((sz - 1) / cost + 1) →
      coarseElemSymm r totientInv P ≤ (getListIntD coeffsTail (r - 1) : ℝ) / (SCALE : ℝ)) :
    let res := addGapBinList sz cost ma0 states coeffsTail survLo
    res.1.length = sz ∧ res.2.length = sz ∧
    (∀ k, 0 ≤ getListIntD res.1 k) ∧ (∀ k, 0 ≤ getListIntD res.2 k) ∧
    (∀ k < sz, binGapPlus totientInv ((P, cost, ma0) :: rest) k ≤ (getListIntD res.1 k : ℝ) / (SCALE : ℝ)) ∧
    (∀ k < sz, (∀ b ∈ (P, cost, ma0) :: rest, b.2.1 ≤ k) →
      binGapMinus totientInv ((P, cost, ma0) :: rest) k ≤ (getListIntD res.2 k : ℝ) / (SCALE : ℝ)) := by
  intro res
  have hS := SCALE_real_pos
  rcases hvalid with ⟨hP_prime, hcost_pos, hma0_even, hrest_lt, hrest_valid⟩
  have hgP : ∀ p ∈ P, 0 ≤ totientInv p ∧ totientInv p < 1 := fun p hp =>
    totientInv_prime_bounds (hP_prime p hp) (hP3 p hp)
  have hgR : ∀ b ∈ rest, ∀ p ∈ b.1, 0 ≤ totientInv p ∧ totientInv p < 1 := fun b hb p hp =>
    totientInv_prime_bounds (validBinSpecs_prime_dp hrest_valid b hb p hp) (hrest3 b hb p hp)
  have hVP_pos : 0 < ∏ p ∈ P, (1 - totientInv p) :=
    Finset.prod_pos fun p hp => sub_pos.mpr (hgP p hp).2
  have hVR_pos : 0 < binSieveVol totientInv rest := binSieveVol_pos fun b hb p hp => (hgR b hb p hp).2
  have hV_pos : 0 < binSieveVol totientInv ((P, cost, ma0) :: rest) := mul_pos hVP_pos hVR_pos
  have hsurvR_pos : (0 : ℝ) < (survLo : ℝ) / (SCALE : ℝ) := div_pos (by exact_mod_cast hsurv_pos) hS
  -- Helper: `binRosserDivisorSum` expansion at the head bin
  have hsum_eq : ∀ (side : Bool) (k : ℕ),
      binRosserDivisorSum totientInv side k ((P, cost, ma0) :: rest) =
      ∑ r ∈ Finset.range (maxAccAt side k cost ma0 + 1),
        (-1 : ℝ) ^ r * coarseElemSymm r totientInv P *
          binRosserDivisorSum totientInv (if r % 2 == 1 then !side else side) (k - r * cost) rest := by
    intro side k
    conv_lhs => unfold binRosserDivisorSum
    refine Finset.sum_congr rfl fun r _ => ?_
    have hin : (∑ T ∈ P.powersetCard r,
        binRosserDivisorSum (fun d => totientInv ((∏ p ∈ T, p) * d))
          (if r % 2 == 1 then !side else side) (k - r * cost) rest) =
        coarseElemSymm r totientInv P *
          binRosserDivisorSum totientInv (if r % 2 == 1 then !side else side) (k - r * cost) rest := by
      unfold coarseElemSymm; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTP : T ⊆ P := (Finset.mem_powersetCard.mp hT).1
      have hcop_T : ∀ b' ∈ rest, ∀ q ∈ b'.1, Nat.Coprime (∏ p ∈ T, p) q := fun b' hb' q hq => by
        refine Nat.Coprime.prod_left fun p hp => ?_
        have hne : p ≠ q := fun heq => Finset.disjoint_left.mp (hrest_lt b' hb').2 (hTP hp) (heq ▸ hq)
        exact (Nat.coprime_primes (hP_prime p (hTP hp)) (validBinSpecs_prime_dp hrest_valid b' hb' q hq)).mpr hne
      have hg_prod : totientInv (∏ p ∈ T, p) = ∏ p ∈ T, totientInv p := by
        clear hT hcop_T
        induction T using Finset.induction_on with
        | empty => simpa using totientInv_one
        | @insert a s ha ihT =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have haP := hP_prime a (hTP (Finset.mem_insert_self a s))
          have hca : Nat.Coprime a (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes haP (hP_prime p (hTP (Finset.mem_insert_of_mem hp)))).mpr (fun heq => ha (heq ▸ hp))
          rw [totientInv_mul hca, ihT (fun p hp => hTP (Finset.mem_insert_of_mem hp))]
      rw [binRosserDivisorSum_mult_mul totientInv_one (fun _ _ h => totientInv_mul h) rest hrest_valid _ _ hcop_T, hg_prod]
    rw [hin]; ring
  set loopRes := addGapBinListLoop sz cost ma0 states.1 states.2 1 coeffsTail states
  have hloop := addGapBinListLoop_spec sz cost ma0 states.1 states.2 h1len h2len h1nn h2nn hcost_pos
    1 coeffsTail states.1 states.2 le_rfl hcs_nn h1len h2len h1nn h2nn
  have hres1_eq : res.1 = loopRes.1.map (fun v => ceilDiv (v * SCALE) survLo) := rfl
  have hres2_eq : res.2 = loopRes.2.map (fun v => ceilDiv (v * SCALE) survLo) := rfl
  refine ⟨by rw [hres1_eq, List.length_map, hloop.1], by rw [hres2_eq, List.length_map, hloop.2.1], ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k < sz
    · rw [hres1_eq, getListIntD_map_of_lt (hloop.1 ▸ hk)]
      exact ceilDiv_nonneg_dp (mul_nonneg (hloop.2.2.1 k) SCALE_nonneg) hsurv_pos
    · rw [getListIntD_eq_zero_of_ge (by rw [hres1_eq, List.length_map, hloop.1]; omega)]
  · intro k
    by_cases hk : k < sz
    · rw [hres2_eq, getListIntD_map_of_lt (hloop.2.1 ▸ hk)]
      exact ceilDiv_nonneg_dp (mul_nonneg (hloop.2.2.2.1 k) SCALE_nonneg) hsurv_pos
    · rw [getListIntD_eq_zero_of_ge (by rw [hres2_eq, List.length_map, hloop.2.1]; omega)]
  · -- Upper side (`binGapPlus`)
    intro k hk
    set M := maxAccAt false k cost ma0
    have hM_even : Even M := maxAccAt_even_false k cost ma0
    have hM_le : M ≤ ma0 := maxAccAt_le_false k cost ma0
    have hM1_lim : M + 1 ≤ min (ma0 + 2) ((sz - 1) / cost + 1) := by
      refine le_min (by omega) ?_
      by_cases hM0 : M = 0
      · rw [hM0]; exact Nat.le_add_left 1 _
      · have hmc := ((le_maxAccAt_false_iff hma0_even (by omega : 1 ≤ M)).mp le_rfl).2
        have hmc_ge : (M + 1) * cost ≤ minCapCoarse 0 M cost := by
          unfold minCapCoarse; simp only [beq_self_eq_true, ↓reduceIte]
          rcases hM_even with ⟨t, ht⟩; have : M + 1 ≤ 2 * ((M - 1) / 2) + 3 := by omega
          nlinarith
        have hle_sz : (M + 1) * cost ≤ sz - 1 := hmc_ge.trans (hmc.trans (by omega))
        have hdiv : M + 1 ≤ (sz - 1) / cost := (Nat.le_div_iff_mul_le hcost_pos).mpr hle_sz
        omega
    -- Exact algebraic identity for `binGapPlus`:
    have hid : binGapPlus totientInv ((P, cost, ma0) :: rest) k =
        (((∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * coarseElemSymm r totientInv P) - ∏ p ∈ P, (1 - totientInv p)) +
         ∑ r ∈ Finset.range (M + 1),
           coarseElemSymm r totientInv P *
             (if r % 2 == 1 then binGapMinus totientInv rest (k - r * cost)
              else binGapPlus totientInv rest (k - r * cost))) / (∏ p ∈ P, (1 - totientInv p)) := by
      conv_lhs => unfold binGapPlus
      rw [hsum_eq false k]
      simp only [Bool.not_false]
      change (∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * coarseElemSymm r totientInv P *
          binRosserDivisorSum totientInv (if r % 2 == 1 then true else false) (k - r * cost) rest -
          (∏ p ∈ P, (1 - totientInv p)) * binSieveVol totientInv rest) /
          ((∏ p ∈ P, (1 - totientInv p)) * binSieveVol totientInv rest) = _
      have hterm_id : ∀ r ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ r * coarseElemSymm r totientInv P *
            binRosserDivisorSum totientInv (if r % 2 == 1 then true else false) (k - r * cost) rest =
          ((-1 : ℝ) ^ r * coarseElemSymm r totientInv P +
            coarseElemSymm r totientInv P *
              (if r % 2 == 1 then binGapMinus totientInv rest (k - r * cost)
               else binGapPlus totientInv rest (k - r * cost))) * binSieveVol totientInv rest := by
        intro r _
        by_cases hodd : r % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte, Odd.neg_one_pow (Nat.odd_iff.mpr hodd), binGapMinus]
          field_simp [hVR_pos.ne']; ring
        · have hev : r % 2 = 0 := by omega
          simp only [show (r % 2 == 1) = false by simp [hev], Bool.false_eq_true, ↓reduceIte,
            Even.neg_one_pow (Nat.even_iff.mpr hev), binGapPlus]
          field_simp [hVR_pos.ne']; ring
      rw [Finset.sum_congr rfl hterm_id, ← Finset.sum_mul, Finset.sum_add_distrib, ← sub_mul,
        mul_div_mul_right _ _ hVR_pos.ne']
      congr 1; abel
    rw [hid]
    -- Bound numerator by `(getListIntD loopRes.1 k : ℝ) / SCALE`!
    have hnum_le :
        ((∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * coarseElemSymm r totientInv P) - ∏ p ∈ P, (1 - totientInv p)) +
        ∑ r ∈ Finset.range (M + 1),
          coarseElemSymm r totientInv P *
            (if r % 2 == 1 then binGapMinus totientInv rest (k - r * cost)
             else binGapPlus totientInv rest (k - r * cost)) ≤
        (getListIntD loopRes.1 k : ℝ) / (SCALE : ℝ) := by
      have hbonf := (bonferroni_elemSymm_bounds M (g := totientInv) (P := P)
        (fun p hp => ⟨(hgP p hp).1, (hgP p hp).2.le⟩)).2
      rw [Even.neg_one_pow hM_even, one_mul] at hbonf
      have hM1_bound : coarseElemSymm (M + 1) totientInv P ≤ (getListIntD coeffsTail M : ℝ) / (SCALE : ℝ) :=
        hcs_le (M + 1) (by omega) hM1_lim
      conv_lhs =>
        rhs
        rw [Finset.sum_range_succ']
        simp only [Nat.zero_mod, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
          coarseElemSymm_zero, one_mul, zero_mul, Nat.sub_zero]
      have h0_bound := h1gap k hk
      -- Each `i < M` (representing `r = i + 1 ∈ [1, M]`):
      have hsum_step :
          (∑ i ∈ Finset.range M,
            coarseElemSymm (i + 1) totientInv P *
              (if (i + 1) % 2 == 1 then binGapMinus totientInv rest (k - (i + 1) * cost)
               else binGapPlus totientInv rest (k - (i + 1) * cost))) +
          coarseElemSymm (M + 1) totientInv P ≤
          ((∑ i ∈ Finset.range coeffsTail.length,
            ((if 1 + i ≤ ma0 ∧ minCapCoarse 0 (1 + i) cost ≤ k then
              ceilDiv (getListIntD coeffsTail i * getListIntD (if (1 + i) % 2 == 1 then states.2 else states.1) (k - (1 + i) * cost)) SCALE else 0) +
             (if 0 = (1 + i - 1) % 2 ∧ 1 + i ≤ ma0 + 1 ∧
                (if 1 + i = 1 then 0 else minCapCoarse 0 (1 + i - 1) cost) ≤ k ∧
                k < (if 1 + i = ma0 + 1 then sz else min sz ((1 + i + 2) * cost + 1)) then
              getListIntD coeffsTail i else 0)) : ℤ) : ℝ) / (SCALE : ℝ) := by
        -- Split the RHS sum into `A + B` and pick out `i < M` from `A` and `i = M` from `B`!
        rw [Finset.sum_add_distrib, Int.cast_add, add_div]
        refine add_le_add ?_ ?_
        · -- `i ∈ range M` terms bounded by the `zipAddGap` sum
          have hsub_le : (∑ i ∈ Finset.range M,
              coarseElemSymm (i + 1) totientInv P *
                (if (i + 1) % 2 == 1 then binGapMinus totientInv rest (k - (i + 1) * cost)
                 else binGapPlus totientInv rest (k - (i + 1) * cost))) ≤
              ∑ i ∈ Finset.range M,
                ((if 1 + i ≤ ma0 ∧ minCapCoarse 0 (1 + i) cost ≤ k then
                  ceilDiv (getListIntD coeffsTail i * getListIntD (if (1 + i) % 2 == 1 then states.2 else states.1) (k - (1 + i) * cost)) SCALE else 0 : ℤ) : ℝ) / (SCALE : ℝ) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hiM : i < M := Finset.mem_range.mp hi
            have hr_le : i + 1 ≤ M := by omega
            have hcond := (le_maxAccAt_false_iff hma0_even (by omega : 1 ≤ i + 1)).mp hr_le
            have h1i : 1 + i = i + 1 := by omega
            rw [h1i, ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
            have he_le : coarseElemSymm (i + 1) totientInv P ≤ (getListIntD coeffsTail i : ℝ) / (SCALE : ℝ) :=
              hcs_le (i + 1) (by omega) (by omega)
            have he_nn : 0 ≤ coarseElemSymm (i + 1) totientInv P := coarseElemSymm_nonneg fun _ _ => totientInv_nonneg _
            have hgap_le : (if (i + 1) % 2 == 1 then binGapMinus totientInv rest (k - (i + 1) * cost)
                else binGapPlus totientInv rest (k - (i + 1) * cost)) ≤
                (getListIntD (if (i + 1) % 2 == 1 then states.2 else states.1) (k - (i + 1) * cost) : ℝ) / (SCALE : ℝ) := by
              by_cases hodd : (i + 1) % 2 = 1
              · simp only [hodd, beq_self_eq_true, ↓reduceIte]
                refine h2gap (k - (i + 1) * cost) (by omega) fun b hb => ?_
                have hlt := (hrest_lt b hb).1
                have hmc_ge : (i + 2) * cost ≤ minCapCoarse 0 (i + 1) cost := by
                  unfold minCapCoarse; simp only [beq_self_eq_true, ↓reduceIte]
                  exact (Nat.mul_le_mul_right cost (by omega : i + 2 ≤ 2 * (i / 2) + 3)).trans (Nat.le_succ _)
                have hmul_eq : (i + 2) * cost = (i + 1) * cost + cost := by ring
                omega
              · simp only [show ((i + 1) % 2 == 1) = false by simp [hodd], Bool.false_eq_true, ↓reduceIte]
                exact h1gap (k - (i + 1) * cost) (by omega)
            have hgap_nn : 0 ≤ (if (i + 1) % 2 == 1 then binGapMinus totientInv rest (k - (i + 1) * cost)
                else binGapPlus totientInv rest (k - (i + 1) * cost)) := by
              have hstep := binRosser_gap_step totientInv_one (fun _ _ h => totientInv_mul h) rest hrest_valid hgR
              by_cases hodd : (i + 1) % 2 = 1
              · simp only [hodd, beq_self_eq_true, ↓reduceIte]
                refine hstep.2 (k - (i + 1) * cost) fun b hb => ?_
                have hlt := (hrest_lt b hb).1
                have hmc_ge : (i + 2) * cost ≤ minCapCoarse 0 (i + 1) cost := by
                  unfold minCapCoarse; simp only [beq_self_eq_true, ↓reduceIte]
                  exact (Nat.mul_le_mul_right cost (by omega : i + 2 ≤ 2 * (i / 2) + 3)).trans (Nat.le_succ _)
                have hmul_eq : (i + 2) * cost = (i + 1) * cost + cost := by ring
                omega
              · simp only [show ((i + 1) % 2 == 1) = false by simp [hodd], Bool.false_eq_true, ↓reduceIte]
                exact hstep.1 _
            have hmul := mul_le_mul he_le hgap_le hgap_nn (he_nn.trans he_le)
            have hcd := div_le_div_of_nonneg_right
              (le_ceilDiv_real (getListIntD coeffsTail i * getListIntD (if (i + 1) % 2 == 1 then states.2 else states.1) (k - (i + 1) * cost)) SCALE_pos) hS.le
            have hrew : ((getListIntD coeffsTail i : ℝ) / (SCALE : ℝ)) *
                ((getListIntD (if (i + 1) % 2 == 1 then states.2 else states.1) (k - (i + 1) * cost) : ℝ) / (SCALE : ℝ)) =
                ((getListIntD coeffsTail i * getListIntD (if (i + 1) % 2 == 1 then states.2 else states.1) (k - (i + 1) * cost) : ℤ) : ℝ) /
                  (SCALE : ℝ) / (SCALE : ℝ) := by push_cast; ring
            exact hmul.trans (hrew.le.trans hcd)
          -- Extend `range M` to `range coeffsTail.length`
          refine hsub_le.trans ?_
          rw [Int.cast_sum, Finset.sum_div]
          have hterm_nn : ∀ i, 0 ≤ ((if 1 + i ≤ ma0 ∧ minCapCoarse 0 (1 + i) cost ≤ k then
              ceilDiv (getListIntD coeffsTail i * getListIntD (if (1 + i) % 2 == 1 then states.2 else states.1) (k - (1 + i) * cost)) SCALE else 0 : ℤ) : ℝ) / (SCALE : ℝ) := by
            intro i; refine div_nonneg ?_ hS.le; norm_cast
            refine ite_nonneg_dp _ _ (ceilDiv_nonneg_dp (mul_nonneg (hcs_nn i) ?_) SCALE_pos)
            split_ifs <;> [exact h2nn _; exact h1nn _]
          by_cases hMlen : M ≤ coeffsTail.length
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMlen) fun i _ _ => hterm_nn i
          · have hzero_tail : ∀ i ∈ Finset.range M, i ∉ Finset.range coeffsTail.length →
                ((if 1 + i ≤ ma0 ∧ minCapCoarse 0 (1 + i) cost ≤ k then
                  ceilDiv (getListIntD coeffsTail i * getListIntD (if (1 + i) % 2 == 1 then states.2 else states.1) (k - (1 + i) * cost)) SCALE else 0 : ℤ) : ℝ) / (SCALE : ℝ) = 0 := by
              intro i _ hnot
              have hge : coeffsTail.length ≤ i := by simp only [Finset.mem_range] at hnot; omega
              rw [getListIntD_eq_zero_of_ge hge]
              simp only [zero_mul, show ceilDiv 0 SCALE = 0 by decide, ite_self, Int.cast_zero, zero_div]
            rw [← Finset.sum_subset (Finset.range_mono (by omega : coeffsTail.length ≤ M)) hzero_tail]
        · -- `i = M` term from the `addConstRange` sum (`r = M + 1`)
          by_cases hMlen : M < coeffsTail.length
          · have hmem : M ∈ Finset.range coeffsTail.length := Finset.mem_range.mpr hMlen
            have hcondM : 0 = (1 + M - 1) % 2 ∧ 1 + M ≤ ma0 + 1 ∧
                (if 1 + M = 1 then 0 else minCapCoarse 0 (1 + M - 1) cost) ≤ k ∧
                k < (if 1 + M = ma0 + 1 then sz else min sz ((1 + M + 2) * cost + 1)) := by
              refine ⟨by rcases hM_even with ⟨t, ht⟩; omega, by omega, ?_, ?_⟩
              · by_cases hM0 : M = 0
                · simp [hM0]
                · simp only [show 1 + M ≠ 1 by omega, ↓reduceIte, show 1 + M - 1 = M by omega]
                  exact ((le_maxAccAt_false_iff hma0_even (by omega : 1 ≤ M)).mp le_rfl).2
              · by_cases hMeq : M = ma0
                · have h1M : 1 + M = ma0 + 1 := by omega
                  simp only [h1M, ↓reduceIte]; exact hk
                · simp only [show 1 + M ≠ ma0 + 1 by omega, ↓reduceIte]
                  refine lt_min hk ?_
                  by_contra hge; push Not at hge
                  have hM2_le : M + 2 ≤ ma0 := by
                    rcases hM_even with ⟨t, ht⟩; rcases hma0_even with ⟨s, hs⟩; omega
                  have hmc2 : minCapCoarse 0 (M + 2) cost ≤ k := by
                    unfold minCapCoarse; simp only [beq_self_eq_true, ↓reduceIte]
                    rcases hM_even with ⟨t, ht⟩
                    have : 2 * ((M + 2 - 1) / 2) + 3 = 1 + M + 2 := by omega
                    rw [this]; exact hge
                  have hleM := (le_maxAccAt_false_iff hma0_even (by omega : 1 ≤ M + 2)).mpr ⟨hM2_le, hmc2⟩
                  omega
            have hsingle := Finset.single_le_sum (f := fun i =>
              (if 0 = (1 + i - 1) % 2 ∧ 1 + i ≤ ma0 + 1 ∧
                  (if 1 + i = 1 then 0 else minCapCoarse 0 (1 + i - 1) cost) ≤ k ∧
                  k < (if 1 + i = ma0 + 1 then sz else min sz ((1 + i + 2) * cost + 1)) then
                getListIntD coeffsTail i else 0))
              (fun i _ => ite_nonneg_dp _ _ (hcs_nn i)) hmem
            rw [ite_eq_left_iff.mpr (fun hn => absurd hcondM hn)] at hsingle
            exact hM1_bound.trans (div_le_div_of_nonneg_right (by exact_mod_cast hsingle) hS.le)
          · -- `coeffsTail.length ≤ M`: `getListIntD coeffsTail M = 0`, so `coarseElemSymm (M + 1) P ≤ 0`!
            have hge : coeffsTail.length ≤ M := by omega
            rw [getListIntD_eq_zero_of_ge hge, Int.cast_zero, zero_div] at hM1_bound
            refine hM1_bound.trans (div_nonneg ?_ hS.le)
            exact_mod_cast Finset.sum_nonneg fun i _ => ite_nonneg_dp _ _ (hcs_nn i)
      have hloop_k : (getListIntD states.1 k : ℝ) / (SCALE : ℝ) +
          ((∑ i ∈ Finset.range coeffsTail.length,
            ((if 1 + i ≤ ma0 ∧ minCapCoarse 0 (1 + i) cost ≤ k then
              ceilDiv (getListIntD coeffsTail i * getListIntD (if (1 + i) % 2 == 1 then states.2 else states.1) (k - (1 + i) * cost)) SCALE else 0) +
             (if 0 = (1 + i - 1) % 2 ∧ 1 + i ≤ ma0 + 1 ∧
                (if 1 + i = 1 then 0 else minCapCoarse 0 (1 + i - 1) cost) ≤ k ∧
                k < (if 1 + i = ma0 + 1 then sz else min sz ((1 + i + 2) * cost + 1)) then
              getListIntD coeffsTail i else 0)) : ℤ) : ℝ) / (SCALE : ℝ) ≤
          (getListIntD loopRes.1 k : ℝ) / (SCALE : ℝ) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hloop.2.2.2.2.1 k hk) hS.le
      linarith
    -- Divide by `V_P ≥ survLo / SCALE`!
    rw [hres1_eq, getListIntD_map_of_lt (hloop.1 ▸ hk)]
    have hloop_nn : 0 ≤ (getListIntD loopRes.1 k : ℝ) / (SCALE : ℝ) :=
      div_nonneg (by exact_mod_cast hloop.2.2.1 k) hS.le
    have hdiv1 : (((∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * coarseElemSymm r totientInv P) - ∏ p ∈ P, (1 - totientInv p)) +
        ∑ r ∈ Finset.range (M + 1),
          coarseElemSymm r totientInv P *
            (if r % 2 == 1 then binGapMinus totientInv rest (k - r * cost)
             else binGapPlus totientInv rest (k - r * cost))) / (∏ p ∈ P, (1 - totientInv p)) ≤
        ((getListIntD loopRes.1 k : ℝ) / (SCALE : ℝ)) / ((survLo : ℝ) / (SCALE : ℝ)) :=
      (div_le_div_of_nonneg_right hnum_le hVP_pos.le).trans (div_le_div_of_nonneg_left hloop_nn hsurvR_pos hsurv_le)
    have hdiv_eq : ((getListIntD loopRes.1 k : ℝ) / (SCALE : ℝ)) / ((survLo : ℝ) / (SCALE : ℝ)) =
        ((getListIntD loopRes.1 k * SCALE : ℤ) : ℝ) / (survLo : ℝ) / (SCALE : ℝ) := by
      push_cast; field_simp [hS.ne', (by exact_mod_cast hsurv_pos.ne' : (survLo : ℝ) ≠ 0)]
    exact hdiv1.trans (hdiv_eq.le.trans (div_le_div_of_nonneg_right (le_ceilDiv_real (getListIntD loopRes.1 k * SCALE) hsurv_pos) hS.le))
  · -- Lower side (`binGapMinus`)
    intro k hk hk_all
    have hcost_le : cost ≤ k := hk_all (P, cost, ma0) (by simp)
    set M := maxAccAt true k cost ma0
    have hM_odd : Odd M := maxAccAt_odd_true k cost ma0
    have hM_le : M ≤ ma0 + 1 := maxAccAt_le_true k cost ma0
    have hM1_lim : M + 1 ≤ min (ma0 + 2) ((sz - 1) / cost + 1) := by
      refine le_min (by omega) ?_
      by_cases hM1 : M = 1
      · have : 1 ≤ (sz - 1) / cost := (Nat.le_div_iff_mul_le hcost_pos).mpr (by omega)
        omega
      · have hM1_ge : 1 ≤ M := by rcases hM_odd with ⟨t, ht⟩; omega
        have hmc := ((le_maxAccAt_true_iff hma0_even hcost_le hM1_ge).mp le_rfl).2
        have hmc_ge : (M + 1) * cost ≤ minCapCoarse 1 M cost := by
          unfold minCapCoarse
          simp only [show (1 == 0) = false by decide, beq_false_of_ne hM1, Bool.false_eq_true, ↓reduceIte]
          rcases hM_odd with ⟨t, ht⟩; have : M + 1 ≤ 2 * ((M - 2) / 2) + 4 := by omega
          nlinarith
        have hle_sz : (M + 1) * cost ≤ sz - 1 := hmc_ge.trans (hmc.trans (by omega))
        have hdiv : M + 1 ≤ (sz - 1) / cost := (Nat.le_div_iff_mul_le hcost_pos).mpr hle_sz
        omega
    have hid : binGapMinus totientInv ((P, cost, ma0) :: rest) k =
        ((∏ p ∈ P, (1 - totientInv p) - ∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * coarseElemSymm r totientInv P) +
         ∑ r ∈ Finset.range (M + 1),
           coarseElemSymm r totientInv P *
             (if r % 2 == 1 then binGapPlus totientInv rest (k - r * cost)
              else binGapMinus totientInv rest (k - r * cost))) / (∏ p ∈ P, (1 - totientInv p)) := by
      unfold binGapMinus
      rw [hsum_eq true k]
      simp only [Bool.not_true]
      change ((∏ p ∈ P, (1 - totientInv p)) * binSieveVol totientInv rest -
          ∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * coarseElemSymm r totientInv P *
            binRosserDivisorSum totientInv (if r % 2 == 1 then false else true) (k - r * cost) rest) /
          ((∏ p ∈ P, (1 - totientInv p)) * binSieveVol totientInv rest) = _
      have hterm_id : ∀ r ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ r * coarseElemSymm r totientInv P *
            binRosserDivisorSum totientInv (if r % 2 == 1 then false else true) (k - r * cost) rest =
          ((-1 : ℝ) ^ r * coarseElemSymm r totientInv P -
            coarseElemSymm r totientInv P *
              (if r % 2 == 1 then binGapPlus totientInv rest (k - r * cost)
               else binGapMinus totientInv rest (k - r * cost))) * binSieveVol totientInv rest := by
        intro r _
        by_cases hodd : r % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte, Odd.neg_one_pow (Nat.odd_iff.mpr hodd), binGapPlus]
          field_simp [hVR_pos.ne']; ring
        · have hev : r % 2 = 0 := by omega
          simp only [show (r % 2 == 1) = false by simp [hev], Bool.false_eq_true, ↓reduceIte,
            Even.neg_one_pow (Nat.even_iff.mpr hev), binGapMinus]
          field_simp [hVR_pos.ne']; ring
      rw [Finset.sum_congr rfl hterm_id, ← Finset.sum_mul, Finset.sum_sub_distrib, ← sub_mul,
        mul_div_mul_right _ _ hVR_pos.ne']
      congr 1; abel
    rw [hid]
    have hnum_le :
        (∏ p ∈ P, (1 - totientInv p) - ∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * coarseElemSymm r totientInv P) +
        ∑ r ∈ Finset.range (M + 1),
          coarseElemSymm r totientInv P *
            (if r % 2 == 1 then binGapPlus totientInv rest (k - r * cost)
             else binGapMinus totientInv rest (k - r * cost)) ≤
        (getListIntD loopRes.2 k : ℝ) / (SCALE : ℝ) := by
      have hbonf := (bonferroni_elemSymm_bounds M (g := totientInv) (P := P)
        (fun p hp => ⟨(hgP p hp).1, (hgP p hp).2.le⟩)).2
      rw [Odd.neg_one_pow hM_odd] at hbonf
      have hM1_bound : coarseElemSymm (M + 1) totientInv P ≤ (getListIntD coeffsTail M : ℝ) / (SCALE : ℝ) :=
        hcs_le (M + 1) (by omega) hM1_lim
      conv_lhs =>
        rhs
        rw [Finset.sum_range_succ']
        simp only [Nat.zero_mod, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
          coarseElemSymm_zero, one_mul, zero_mul, Nat.sub_zero]
      have h0_bound := h2gap k hk (fun b hb => hk_all b (List.mem_cons_of_mem _ hb))
      have hsum_step :
          (∑ i ∈ Finset.range M,
            coarseElemSymm (i + 1) totientInv P *
              (if (i + 1) % 2 == 1 then binGapPlus totientInv rest (k - (i + 1) * cost)
               else binGapMinus totientInv rest (k - (i + 1) * cost))) +
          coarseElemSymm (M + 1) totientInv P ≤
          ((∑ i ∈ Finset.range coeffsTail.length,
            ((if 1 + i ≤ ma0 + 1 ∧ minCapCoarse 1 (1 + i) cost ≤ k then
              ceilDiv (getListIntD coeffsTail i * getListIntD (if (1 + i) % 2 == 1 then states.1 else states.2) (k - (1 + i) * cost)) SCALE else 0) +
             (if 1 = (1 + i - 1) % 2 ∧ 1 + i ≤ ma0 + 2 ∧
                (if 1 + i = 1 then 0 else minCapCoarse 1 (1 + i - 1) cost) ≤ k ∧
                k < (if 1 + i = ma0 + 2 then sz else min sz ((1 + i + 2) * cost + 1)) then
              getListIntD coeffsTail i else 0)) : ℤ) : ℝ) / (SCALE : ℝ) := by
        rw [Finset.sum_add_distrib, Int.cast_add, add_div]
        refine add_le_add ?_ ?_
        · have hsub_le : (∑ i ∈ Finset.range M,
              coarseElemSymm (i + 1) totientInv P *
                (if (i + 1) % 2 == 1 then binGapPlus totientInv rest (k - (i + 1) * cost)
                 else binGapMinus totientInv rest (k - (i + 1) * cost))) ≤
              ∑ i ∈ Finset.range M,
                ((if 1 + i ≤ ma0 + 1 ∧ minCapCoarse 1 (1 + i) cost ≤ k then
                  ceilDiv (getListIntD coeffsTail i * getListIntD (if (1 + i) % 2 == 1 then states.1 else states.2) (k - (1 + i) * cost)) SCALE else 0 : ℤ) : ℝ) / (SCALE : ℝ) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hiM : i < M := Finset.mem_range.mp hi
            have hr_le : i + 1 ≤ M := by omega
            have hcond := (le_maxAccAt_true_iff hma0_even hcost_le (by omega : 1 ≤ i + 1)).mp hr_le
            have h1i : 1 + i = i + 1 := by omega
            rw [h1i, ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
            have he_le : coarseElemSymm (i + 1) totientInv P ≤ (getListIntD coeffsTail i : ℝ) / (SCALE : ℝ) :=
              hcs_le (i + 1) (by omega) (by omega)
            have he_nn : 0 ≤ coarseElemSymm (i + 1) totientInv P := coarseElemSymm_nonneg fun _ _ => totientInv_nonneg _
            have hgap_le : (if (i + 1) % 2 == 1 then binGapPlus totientInv rest (k - (i + 1) * cost)
                else binGapMinus totientInv rest (k - (i + 1) * cost)) ≤
                (getListIntD (if (i + 1) % 2 == 1 then states.1 else states.2) (k - (i + 1) * cost) : ℝ) / (SCALE : ℝ) := by
              by_cases hodd : (i + 1) % 2 = 1
              · simp only [hodd, beq_self_eq_true, ↓reduceIte]
                exact h1gap (k - (i + 1) * cost) (by omega)
              · simp only [show ((i + 1) % 2 == 1) = false by simp [hodd], Bool.false_eq_true, ↓reduceIte]
                refine h2gap (k - (i + 1) * cost) (by omega) fun b hb => ?_
                have hlt := (hrest_lt b hb).1
                have hne1 : (i + 1 == 1) = false := beq_false_of_ne (by omega)
                have hmc_ge : (i + 2) * cost ≤ minCapCoarse 1 (i + 1) cost := by
                  unfold minCapCoarse
                  simp only [show (1 == 0) = false by decide, hne1, Bool.false_eq_true, ↓reduceIte]
                  have : i + 2 ≤ 2 * ((i + 1 - 2) / 2) + 4 := by omega
                  nlinarith
                have hmul_eq : (i + 2) * cost = (i + 1) * cost + cost := by ring
                omega
            have hgap_nn : 0 ≤ (if (i + 1) % 2 == 1 then binGapPlus totientInv rest (k - (i + 1) * cost)
                else binGapMinus totientInv rest (k - (i + 1) * cost)) := by
              have hstep := binRosser_gap_step totientInv_one (fun _ _ h => totientInv_mul h) rest hrest_valid hgR
              by_cases hodd : (i + 1) % 2 = 1
              · simp only [hodd, beq_self_eq_true, ↓reduceIte]
                exact hstep.1 _
              · simp only [show ((i + 1) % 2 == 1) = false by simp [hodd], Bool.false_eq_true, ↓reduceIte]
                refine hstep.2 (k - (i + 1) * cost) fun b hb => ?_
                have hlt := (hrest_lt b hb).1
                have hne1 : (i + 1 == 1) = false := beq_false_of_ne (by omega)
                have hmc_ge : (i + 2) * cost ≤ minCapCoarse 1 (i + 1) cost := by
                  unfold minCapCoarse
                  simp only [show (1 == 0) = false by decide, hne1, Bool.false_eq_true, ↓reduceIte]
                  have : i + 2 ≤ 2 * ((i + 1 - 2) / 2) + 4 := by omega
                  nlinarith
                have hmul_eq : (i + 2) * cost = (i + 1) * cost + cost := by ring
                omega
            have hmul := mul_le_mul he_le hgap_le hgap_nn (he_nn.trans he_le)
            have hcd := div_le_div_of_nonneg_right
              (le_ceilDiv_real (getListIntD coeffsTail i * getListIntD (if (i + 1) % 2 == 1 then states.1 else states.2) (k - (i + 1) * cost)) SCALE_pos) hS.le
            have hrew : ((getListIntD coeffsTail i : ℝ) / (SCALE : ℝ)) *
                ((getListIntD (if (i + 1) % 2 == 1 then states.1 else states.2) (k - (i + 1) * cost) : ℝ) / (SCALE : ℝ)) =
                ((getListIntD coeffsTail i * getListIntD (if (i + 1) % 2 == 1 then states.1 else states.2) (k - (i + 1) * cost) : ℤ) : ℝ) /
                  (SCALE : ℝ) / (SCALE : ℝ) := by push_cast; ring
            exact hmul.trans (hrew.le.trans hcd)
          refine hsub_le.trans ?_
          rw [Int.cast_sum, Finset.sum_div]
          have hterm_nn : ∀ i, 0 ≤ ((if 1 + i ≤ ma0 + 1 ∧ minCapCoarse 1 (1 + i) cost ≤ k then
              ceilDiv (getListIntD coeffsTail i * getListIntD (if (1 + i) % 2 == 1 then states.1 else states.2) (k - (1 + i) * cost)) SCALE else 0 : ℤ) : ℝ) / (SCALE : ℝ) := by
            intro i; refine div_nonneg ?_ hS.le; norm_cast
            refine ite_nonneg_dp _ _ (ceilDiv_nonneg_dp (mul_nonneg (hcs_nn i) ?_) SCALE_pos)
            split_ifs <;> [exact h1nn _; exact h2nn _]
          by_cases hMlen : M ≤ coeffsTail.length
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMlen) fun i _ _ => hterm_nn i
          · have hzero_tail : ∀ i ∈ Finset.range M, i ∉ Finset.range coeffsTail.length →
                ((if 1 + i ≤ ma0 + 1 ∧ minCapCoarse 1 (1 + i) cost ≤ k then
                  ceilDiv (getListIntD coeffsTail i * getListIntD (if (1 + i) % 2 == 1 then states.1 else states.2) (k - (1 + i) * cost)) SCALE else 0 : ℤ) : ℝ) / (SCALE : ℝ) = 0 := by
              intro i _ hnot
              have hge : coeffsTail.length ≤ i := by simp only [Finset.mem_range] at hnot; omega
              rw [getListIntD_eq_zero_of_ge hge]
              simp only [zero_mul, show ceilDiv 0 SCALE = 0 by decide, ite_self, Int.cast_zero, zero_div]
            rw [← Finset.sum_subset (Finset.range_mono (by omega : coeffsTail.length ≤ M)) hzero_tail]
        · by_cases hMlen : M < coeffsTail.length
          · have hmem : M ∈ Finset.range coeffsTail.length := Finset.mem_range.mpr hMlen
            have hcondM : 1 = (1 + M - 1) % 2 ∧ 1 + M ≤ ma0 + 2 ∧
                (if 1 + M = 1 then 0 else minCapCoarse 1 (1 + M - 1) cost) ≤ k ∧
                k < (if 1 + M = ma0 + 2 then sz else min sz ((1 + M + 2) * cost + 1)) := by
              refine ⟨by rcases hM_odd with ⟨t, ht⟩; omega, by omega, ?_, ?_⟩
              · rcases hM_odd with ⟨t, ht⟩
                simp only [show 1 + M ≠ 1 by omega, ↓reduceIte, show 1 + M - 1 = M by omega]
                exact ((le_maxAccAt_true_iff hma0_even hcost_le (by omega : 1 ≤ M)).mp le_rfl).2
              · by_cases hMeq : M = ma0 + 1
                · have h1M : 1 + M = ma0 + 2 := by omega
                  simp only [h1M, ↓reduceIte]; exact hk
                · simp only [show 1 + M ≠ ma0 + 2 by omega, ↓reduceIte]
                  refine lt_min hk ?_
                  by_contra hge; push Not at hge
                  have hM2_le : M + 2 ≤ ma0 + 1 := by
                    rcases hM_odd with ⟨t, ht⟩; rcases hma0_even with ⟨s, hs⟩; omega
                  have hmc2 : minCapCoarse 1 (M + 2) cost ≤ k := by
                    unfold minCapCoarse
                    rcases hM_odd with ⟨t, ht⟩
                    simp only [show (1 == 0) = false by decide, beq_false_of_ne (by omega : M + 2 ≠ 1),
                      Bool.false_eq_true, ↓reduceIte]
                    have : 2 * ((M + 2 - 2) / 2) + 4 = 1 + M + 2 := by omega
                    rw [this]; exact hge
                  have hleM := (le_maxAccAt_true_iff hma0_even hcost_le (by omega : 1 ≤ M + 2)).mpr ⟨hM2_le, hmc2⟩
                  omega
            have hsingle := Finset.single_le_sum (f := fun i =>
              (if 1 = (1 + i - 1) % 2 ∧ 1 + i ≤ ma0 + 2 ∧
                  (if 1 + i = 1 then 0 else minCapCoarse 1 (1 + i - 1) cost) ≤ k ∧
                  k < (if 1 + i = ma0 + 2 then sz else min sz ((1 + i + 2) * cost + 1)) then
                getListIntD coeffsTail i else 0))
              (fun i _ => ite_nonneg_dp _ _ (hcs_nn i)) hmem
            rw [ite_eq_left_iff.mpr (fun hn => absurd hcondM hn)] at hsingle
            exact hM1_bound.trans (div_le_div_of_nonneg_right (by exact_mod_cast hsingle) hS.le)
          · have hge : coeffsTail.length ≤ M := by omega
            rw [getListIntD_eq_zero_of_ge hge, Int.cast_zero, zero_div] at hM1_bound
            refine hM1_bound.trans (div_nonneg ?_ hS.le)
            exact_mod_cast Finset.sum_nonneg fun i _ => ite_nonneg_dp _ _ (hcs_nn i)
      have hloop_k : (getListIntD states.2 k : ℝ) / (SCALE : ℝ) +
          ((∑ i ∈ Finset.range coeffsTail.length,
            ((if 1 + i ≤ ma0 + 1 ∧ minCapCoarse 1 (1 + i) cost ≤ k then
              ceilDiv (getListIntD coeffsTail i * getListIntD (if (1 + i) % 2 == 1 then states.1 else states.2) (k - (1 + i) * cost)) SCALE else 0) +
             (if 1 = (1 + i - 1) % 2 ∧ 1 + i ≤ ma0 + 2 ∧
                (if 1 + i = 1 then 0 else minCapCoarse 1 (1 + i - 1) cost) ≤ k ∧
                k < (if 1 + i = ma0 + 2 then sz else min sz ((1 + i + 2) * cost + 1)) then
              getListIntD coeffsTail i else 0)) : ℤ) : ℝ) / (SCALE : ℝ) ≤
          (getListIntD loopRes.2 k : ℝ) / (SCALE : ℝ) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hloop.2.2.2.2.2 k hk) hS.le
      linarith
    rw [hres2_eq, getListIntD_map_of_lt (hloop.2.1 ▸ hk)]
    have hloop_nn : 0 ≤ (getListIntD loopRes.2 k : ℝ) / (SCALE : ℝ) :=
      div_nonneg (by exact_mod_cast hloop.2.2.2.1 k) hS.le
    have hdiv1 : ((∏ p ∈ P, (1 - totientInv p) - ∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * coarseElemSymm r totientInv P) +
        ∑ r ∈ Finset.range (M + 1),
          coarseElemSymm r totientInv P *
            (if r % 2 == 1 then binGapPlus totientInv rest (k - r * cost)
             else binGapMinus totientInv rest (k - r * cost))) / (∏ p ∈ P, (1 - totientInv p)) ≤
        ((getListIntD loopRes.2 k : ℝ) / (SCALE : ℝ)) / ((survLo : ℝ) / (SCALE : ℝ)) :=
      (div_le_div_of_nonneg_right hnum_le hVP_pos.le).trans (div_le_div_of_nonneg_left hloop_nn hsurvR_pos hsurv_le)
    have hdiv_eq : ((getListIntD loopRes.2 k : ℝ) / (SCALE : ℝ)) / ((survLo : ℝ) / (SCALE : ℝ)) =
        ((getListIntD loopRes.2 k * SCALE : ℤ) : ℝ) / (survLo : ℝ) / (SCALE : ℝ) := by
      push_cast; field_simp [hS.ne', (by exact_mod_cast hsurv_pos.ne' : (survLo : ℝ) ≠ 0)]
    exact hdiv1.trans (hdiv_eq.le.trans (div_le_div_of_nonneg_right (le_ceilDiv_real (getListIntD loopRes.2 k * SCALE) hsurv_pos) hS.le))

/-! ### Support-Count DP Soundness (`addCountBinSciList_sound`) -/

private lemma natChooseExact_eq : ∀ n k : ℕ, natChooseExact n k = Nat.choose n k
  | _, 0 => by simp [natChooseExact]
  | 0, k + 1 => by simp [natChooseExact]
  | n + 1, k + 1 => by
    unfold natChooseExact
    rw [natChooseExact_eq n k]
    have hmul : Nat.choose n k * (n + 1) = Nat.choose (n + 1) (k + 1) * (k + 1) := by
      have h := Nat.add_one_mul_choose_eq n k
      linarith
    rw [hmul, Nat.mul_div_cancel _ (Nat.succ_pos k)]

theorem choose_le_pow_div_fact (n r : ℕ) :
    (Nat.choose n r : ℝ) ≤ (n : ℝ) ^ r / (r.factorial : ℝ) := by
  have h := elemSymm_le_pow_div_fact r (g := fun _ => (1 : ℝ)) (P := Finset.range n) (fun _ _ => zero_le_one)
  simp only [coarseElemSymm, Finset.prod_const_one, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_range, nsmul_eq_mul, mul_one] at h
  exact h

private lemma zipAddCountSci_length (ch : SciHi) :
    ∀ (rs os : List SciHi), (zipAddCountSci ch rs os).length = rs.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: rs, _ :: os => by simp [zipAddCountSci, zipAddCountSci_length ch rs os]

private lemma getListSciD_zipAddCountSci (ch : SciHi) :
    ∀ (rs os : List SciHi) (k : ℕ), k < rs.length →
      getListSciD (zipAddCountSci ch rs os) k =
        if k < os.length then (getListSciD rs k).add (ch.mul (getListSciD os k))
        else getListSciD rs k
  | [], _, _, hk => by simp at hk
  | r :: rs, [], k, _ => by simp [zipAddCountSci]
  | r :: rs, o :: os, 0, _ => by simp [zipAddCountSci, getListSciD]
  | r :: rs, o :: os, k + 1, hk => by
    simp only [zipAddCountSci, getListSciD_cons_succ, List.length_cons, Nat.succ_lt_succ_iff]
    exact getListSciD_zipAddCountSci ch rs os k (by simpa using hk)

private lemma updCountSide_spec (sz side r cost : ℕ) (ch : SciHi) (row old : List SciHi)
    (hrow : row.length = sz) (hold : old.length = sz) (hr1 : 1 ≤ r) :
    let res := updCountSide sz side r cost ch row old
    res.length = sz ∧
    ∀ k < sz,
      getListSciD res k =
        if minCapCoarse side r cost ≤ k then
          (getListSciD row k).add (ch.mul (getListSciD old (k - r * cost)))
        else getListSciD row k := by
  intro res
  set kStart := minCapCoarse side r cost
  set shift := r * cost
  have hshift_le : shift ≤ kStart := by
    dsimp [shift, kStart]; unfold minCapCoarse
    split_ifs with hs hr
    · have : r ≤ 2 * ((r - 1) / 2) + 3 := by omega
      exact (Nat.mul_le_mul_right cost this).trans (Nat.le_succ _)
    · have hr_eq : r = 1 := beq_iff_eq.mp hr
      rw [hr_eq, one_mul]
    · have : r ≤ 2 * ((r - 2) / 2) + 4 := by omega
      exact (Nat.mul_le_mul_right cost this).trans (Nat.le_succ _)
  have hres_eq : res =
      if Nat.ble sz kStart then row else
      row.take kStart ++ zipAddCountSci ch (row.drop kStart) (old.drop (kStart - shift)) := rfl
  rw [hres_eq]
  by_cases hsz : sz ≤ kStart
  · simp only [Nat.ble_eq.mpr hsz, ↓reduceIte]
    exact ⟨hrow, fun k hk => by simp only [show ¬ (kStart ≤ k) by omega, ↓reduceIte]⟩
  · simp only [show Nat.ble sz kStart = false from Bool.eq_false_iff.mpr fun h => hsz (Nat.ble_eq.mp h),
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨by rw [List.length_append, List.length_take, zipAddCountSci_length, List.length_drop, hrow]; omega, ?_⟩
    intro k hk
    rw [getListSciD_append, List.length_take, hrow, Nat.min_eq_left (by omega)]
    by_cases hkk : k < kStart
    · simp only [hkk, ↓reduceIte, getListSciD_take, show ¬ (kStart ≤ k) by omega]
    · simp only [hkk, ↓reduceIte, show kStart ≤ k by omega]
      rw [getListSciD_zipAddCountSci ch (row.drop kStart) (old.drop (kStart - shift)) (k - kStart)
        (by rw [List.length_drop, hrow]; omega)]
      have hos : k - kStart < (old.drop (kStart - shift)).length := by
        rw [List.length_drop, hold]; omega
      simp only [hos, ↓reduceIte, getListSciD_drop,
        show kStart + (k - kStart) = k by omega, show kStart - shift + (k - kStart) = k - shift by omega]

private lemma buildCountRList_go_spec (bx : CoarsePrimeBin) {n : ℕ}
    (hn : SciHi.MemUpper (n : ℝ) bx.countSci) :
    ∀ (rem r : ℕ) (ch : SciHi), 1 ≤ r →
      SciHi.MemUpper ((n : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ)) ch →
      let l := buildCountRList.go bx rem r ch
      l.map Prod.fst = (List.range rem).map (fun i => r + i) ∧
      ∀ p ∈ l, 1 ≤ p.1 ∧ SciHi.MemUpper (Nat.choose n p.1 : ℝ) p.2
  | 0, _, _, _, _ => ⟨by simp [buildCountRList.go], fun _ hp => by simp [buildCountRList.go] at hp⟩
  | rem + 1, r, ch, hr1, hch => by
    have hS := SCALE_real_pos
    have hrS : (0 : ℤ) < (r : ℤ) * SCALE := mul_pos (by exact_mod_cast hr1) SCALE_pos
    set chNext := (ch.mul bx.countSci).divPosLo ((r : ℤ) * SCALE)
    have hmul := SciHi.mul_mem (by positivity) (Nat.cast_nonneg n) hch hn
    have hdiv := SciHi.divPosLo_mem (by positivity) (bLo12 := (r : ℤ) * SCALE) hrS
      (by push_cast; rw [mul_div_cancel_right₀ _ hS.ne']) hmul
    have hpow_eq : ((n : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ) * (n : ℝ)) / (r : ℝ) =
        (n : ℝ) ^ r / (r.factorial : ℝ) := by
      have hr_eq : r = (r - 1) + 1 := by omega
      conv_rhs => rw [hr_eq, pow_succ, Nat.factorial_succ, Nat.cast_mul, ← hr_eq]
      have hne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      have hfne : (((r - 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne, hfne]
    rw [hpow_eq] at hdiv
    have hrec := buildCountRList_go_spec bx hn rem (r + 1) chNext (by omega) (by simpa using hdiv)
    refine ⟨?_, ?_⟩
    · simp only [buildCountRList.go, List.map_cons]
      rw [hrec.1]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        cases i with
        | zero => simp
        | succ i' => simp; omega
    · intro p hp
      simp only [buildCountRList.go, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact ⟨hr1, ⟨hdiv.1, (choose_le_pow_div_fact n r).trans hdiv.2⟩⟩
      · exact hrec.2 p hmem

theorem addCountBinSciList_sound {sz cost ma0 : ℕ} {P : Finset ℕ} {rest : List CoarseBinSpec}
    {states : List SciHi × List SciHi} {bx : CoarsePrimeBin}
    (hvalid : ValidBinSpecs ((P, cost, ma0) :: rest))
    (hcard_le : bx.hiInt ≤ 8 → P.card ≤ bx.knownCount)
    (hcard_sci : SciHi.MemUpper (P.card : ℝ) bx.countSci)
    (h1len : states.1.length = sz) (h2len : states.2.length = sz)
    (h1cnt : ∀ k < sz, SciHi.MemUpper (binRosserSupportCount false k rest : ℝ) (getListSciD states.1 k))
    (h2cnt : ∀ k < sz, (∀ b ∈ rest, b.2.1 ≤ k) →
      SciHi.MemUpper (binRosserSupportCount true k rest : ℝ) (getListSciD states.2 k)) :
    let res := addCountBinSciList sz cost ma0 states bx
    res.1.length = sz ∧ res.2.length = sz ∧
    (∀ k < sz, SciHi.MemUpper (binRosserSupportCount false k ((P, cost, ma0) :: rest) : ℝ) (getListSciD res.1 k)) ∧
    (∀ k < sz, (∀ b ∈ (P, cost, ma0) :: rest, b.2.1 ≤ k) →
      SciHi.MemUpper (binRosserSupportCount true k ((P, cost, ma0) :: rest) : ℝ) (getListSciD res.2 k)) := by
  intro res
  rcases hvalid with ⟨_, hcost_pos, hma0_even, hrest_lt, _⟩
  set maxR := if Nat.ble (ma0 + 1) ((sz - 1) / cost) then ma0 + 1 else (sz - 1) / cost
  set rList := buildCountRList bx maxR
  have hrList_prop :
      (∀ p ∈ rList, 1 ≤ p.1 ∧ SciHi.MemUpper (Nat.choose P.card p.1 : ℝ) p.2) ∧
      (∀ r, 1 ≤ r → r ≤ maxR → (∃ ch, (r, ch) ∈ rList) ∨ Nat.choose P.card r = 0) ∧
      (rList.map Prod.fst).Nodup := by
    dsimp [rList]; unfold buildCountRList
    by_cases h8 : Nat.ble bx.hiInt 8 = true
    · simp only [h8, ↓reduceIte]
      have h8n : bx.hiInt ≤ 8 := Nat.ble_eq.mp h8
      set lim := if Nat.ble bx.knownCount maxR then bx.knownCount else maxR
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
        refine ⟨by omega, ?_⟩
        rw [natChooseExact_eq]
        have hch : (Nat.choose P.card (i + 1) : ℝ) ≤ (Nat.choose bx.knownCount (i + 1) : ℝ) := by
          exact_mod_cast Nat.choose_le_choose (i + 1) (hcard_le h8n)
        have hof := SciHi.ofNat_mem (Nat.choose bx.knownCount (i + 1))
        exact ⟨hof.1, hch.trans hof.2⟩
      · intro r hr1 hrm
        by_cases hrl : r ≤ lim
        · left; refine ⟨SciHi.ofNat (natChooseExact bx.knownCount r), ?_⟩
          rw [List.mem_map]; refine ⟨r - 1, List.mem_range.mpr (by omega), ?_⟩
          ext <;> simp [show r - 1 + 1 = r by omega]
        · right
          have hgt : bx.knownCount < r := by
            dsimp [lim] at hrl; split_ifs at hrl with hc <;> omega
          exact Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (hcard_le h8n) hgt)
      · rw [List.map_map]
        have : (Prod.fst ∘ fun i => (i + 1, SciHi.ofNat (natChooseExact bx.knownCount (i + 1)))) = (· + 1) := rfl
        rw [this]
        exact List.nodup_range.map fun a b h => by omega
    · simp only [h8, Bool.false_eq_true, ↓reduceIte]
      have h1S : SciHi.MemUpper ((P.card : ℝ) ^ (1 - 1) / ((1 - 1).factorial : ℝ)) ⟨SCALE, -10⟩ := by
        simpa using sciHi_one_mem
      have hgo := buildCountRList_go_spec bx hcard_sci maxR 1 ⟨SCALE, -10⟩ le_rfl h1S
      refine ⟨hgo.2, ?_, ?_⟩
      · intro r hr1 hrm
        left
        have hmem : r ∈ (buildCountRList.go bx maxR 1 ⟨SCALE, -10⟩).map Prod.fst := by
          rw [hgo.1, List.mem_map]; exact ⟨r - 1, List.mem_range.mpr (by omega), by omega⟩
        rcases List.mem_map.mp hmem with ⟨⟨r', ch⟩, hpin, rfl⟩
        exact ⟨ch, hpin⟩
      · rw [hgo.1]
        exact List.nodup_range.map fun a b h => by omega
  have hfold : ∀ (l : List (ℕ × SciHi)) (c0 c1 : List SciHi) (S0 S1 : ℕ → Finset ℕ),
      (∀ p ∈ l, 1 ≤ p.1 ∧ SciHi.MemUpper (Nat.choose P.card p.1 : ℝ) p.2) →
      (l.map Prod.fst).Nodup →
      (∀ p ∈ l, ∀ k < sz, p.1 ∉ S0 k ∧ p.1 ∉ S1 k) →
      c0.length = sz → c1.length = sz →
      (∀ k < sz, SciHi.MemUpper (∑ r ∈ S0 k, (Nat.choose P.card r *
          binRosserSupportCount (if r % 2 == 1 then true else false) (k - r * cost) rest : ℕ) : ℝ)
        (getListSciD c0 k)) →
      (∀ k < sz, (∀ b ∈ (P, cost, ma0) :: rest, b.2.1 ≤ k) →
        SciHi.MemUpper (∑ r ∈ S1 k, (Nat.choose P.card r *
          binRosserSupportCount (if r % 2 == 1 then false else true) (k - r * cost) rest : ℕ) : ℝ)
        (getListSciD c1 k)) →
      let out := l.foldl (fun (cur0, cur1) (r, chSci) =>
        let old0 := if r % 2 == 1 then states.2 else states.1
        let old1 := if r % 2 == 1 then states.1 else states.2
        let nxt0 := if Nat.ble r ma0 then updCountSide sz 0 r cost chSci cur0 old0 else cur0
        let nxt1 := updCountSide sz 1 r cost chSci cur1 old1
        (nxt0, nxt1)) (c0, c1)
      out.1.length = sz ∧ out.2.length = sz ∧
      (∀ k < sz, SciHi.MemUpper
        (∑ r ∈ S0 k ∪ ((l.map Prod.fst).toFinset.filter (fun r => r ≤ ma0 ∧ minCapCoarse 0 r cost ≤ k)),
          (Nat.choose P.card r * binRosserSupportCount (if r % 2 == 1 then true else false) (k - r * cost) rest : ℕ) : ℝ)
        (getListSciD out.1 k)) ∧
      (∀ k < sz, (∀ b ∈ (P, cost, ma0) :: rest, b.2.1 ≤ k) →
        SciHi.MemUpper
          (∑ r ∈ S1 k ∪ ((l.map Prod.fst).toFinset.filter (fun r => minCapCoarse 1 r cost ≤ k)),
            (Nat.choose P.card r * binRosserSupportCount (if r % 2 == 1 then false else true) (k - r * cost) rest : ℕ) : ℝ)
          (getListSciD out.2 k)) := by
    intro l
    induction l with
    | nil =>
      intro c0 c1 S0 S1 _ _ _ hc0l hc1l hc0 hc1
      simp only [List.foldl_nil, List.map_nil, List.toFinset_nil, Finset.filter_empty, Finset.union_empty]
      exact ⟨hc0l, hc1l, hc0, hc1⟩
    | cons p tl ih =>
      rcases p with ⟨r, chSci⟩
      intro c0 c1 S0 S1 hall hnd hnot hc0l hc1l hc0 hc1
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hp := hall (r, chSci) (List.mem_cons_self ..)
      set old0 := if r % 2 == 1 then states.2 else states.1
      set old1 := if r % 2 == 1 then states.1 else states.2
      have hold0_len : old0.length = sz := by dsimp [old0]; split_ifs <;> assumption
      have hold1_len : old1.length = sz := by dsimp [old1]; split_ifs <;> assumption
      set nxt0 := if Nat.ble r ma0 then updCountSide sz 0 r cost chSci c0 old0 else c0
      set nxt1 := updCountSide sz 1 r cost chSci c1 old1
      set S0' : ℕ → Finset ℕ := fun k => if r ≤ ma0 ∧ minCapCoarse 0 r cost ≤ k then insert r (S0 k) else S0 k
      set S1' : ℕ → Finset ℕ := fun k => if minCapCoarse 1 r cost ≤ k then insert r (S1 k) else S1 k
      have hu0 := updCountSide_spec sz 0 r cost chSci c0 old0 hc0l hold0_len hp.1
      have hu1 := updCountSide_spec sz 1 r cost chSci c1 old1 hc1l hold1_len hp.1
      have hnxt0_len : nxt0.length = sz := by dsimp [nxt0]; split_ifs <;> [exact hu0.1; exact hc0l]
      have hnxt0_mem : ∀ k < sz, SciHi.MemUpper
          (∑ j ∈ S0' k, (Nat.choose P.card j *
            binRosserSupportCount (if j % 2 == 1 then true else false) (k - j * cost) rest : ℕ) : ℝ)
          (getListSciD nxt0 k) := by
        intro k hk
        dsimp only [nxt0, S0']
        by_cases hrma : r ≤ ma0
        · simp only [Nat.ble_eq.mpr hrma, ↓reduceIte, hu0.2 k hk]
          by_cases hmc : minCapCoarse 0 r cost ≤ k
          · simp only [hmc, hrma, and_self, ↓reduceIte]
            rw [Finset.sum_insert (hnot (r, chSci) (List.mem_cons_self ..) k hk).1, add_comm]
            have hold_mem : SciHi.MemUpper (binRosserSupportCount (if r % 2 == 1 then true else false) (k - r * cost) rest : ℝ)
                (getListSciD old0 (k - r * cost)) := by
              dsimp [old0]
              by_cases hodd : r % 2 = 1
              · simp only [hodd, beq_self_eq_true, ↓reduceIte]
                refine h2cnt (k - r * cost) (by omega) fun b hb => ?_
                have hlt := (hrest_lt b hb).1
                have hmc_ge : (r + 1) * cost ≤ minCapCoarse 0 r cost := by
                  unfold minCapCoarse; simp only [beq_self_eq_true, ↓reduceIte]
                  exact (Nat.mul_le_mul_right cost (by omega : r + 1 ≤ 2 * ((r - 1) / 2) + 3)).trans (Nat.le_succ _)
                have hmul_eq : (r + 1) * cost = r * cost + cost := by ring
                omega
              · simp only [show (r % 2 == 1) = false by simp [hodd], Bool.false_eq_true, ↓reduceIte]
                exact h1cnt _ (by omega)
            have hmul := SciHi.mul_mem (Nat.cast_nonneg _) (Nat.cast_nonneg _) hp.2 hold_mem
            rw [← Nat.cast_mul] at hmul
            exact SciHi.add_mem (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _) (hc0 k hk) hmul
          · simp only [hmc, and_false, ↓reduceIte]; exact hc0 k hk
        · simp only [show Nat.ble r ma0 = false from Bool.eq_false_iff.mpr fun h => hrma (Nat.ble_eq.mp h),
            Bool.false_eq_true, ↓reduceIte, hrma, false_and]
          exact hc0 k hk
      have hnxt1_mem : ∀ k < sz, (∀ b ∈ (P, cost, ma0) :: rest, b.2.1 ≤ k) → SciHi.MemUpper
          (∑ j ∈ S1' k, (Nat.choose P.card j *
            binRosserSupportCount (if j % 2 == 1 then false else true) (k - j * cost) rest : ℕ) : ℝ)
          (getListSciD nxt1 k) := by
        intro k hk hk_all
        dsimp only [nxt1, S1']; rw [hu1.2 k hk]
        by_cases hmc : minCapCoarse 1 r cost ≤ k
        · simp only [hmc, ↓reduceIte]
          rw [Finset.sum_insert (hnot (r, chSci) (List.mem_cons_self ..) k hk).2, add_comm]
          have hold_mem : SciHi.MemUpper (binRosserSupportCount (if r % 2 == 1 then false else true) (k - r * cost) rest : ℝ)
              (getListSciD old1 (k - r * cost)) := by
            dsimp [old1]
            by_cases hodd : r % 2 = 1
            · simp only [hodd, beq_self_eq_true, ↓reduceIte]
              exact h1cnt _ (by omega)
            · simp only [show (r % 2 == 1) = false by simp [hodd], Bool.false_eq_true, ↓reduceIte]
              refine h2cnt (k - r * cost) (by omega) fun b hb => ?_
              have hlt := (hrest_lt b hb).1
              have hne1 : (r == 1) = false := beq_false_of_ne (by omega)
              have hmc_ge : (r + 1) * cost ≤ minCapCoarse 1 r cost := by
                unfold minCapCoarse
                simp only [show (1 == 0) = false by decide, hne1, Bool.false_eq_true, ↓reduceIte]
                exact (Nat.mul_le_mul_right cost (by omega : r + 1 ≤ 2 * ((r - 2) / 2) + 4)).trans (Nat.le_succ _)
              have hmul_eq : (r + 1) * cost = r * cost + cost := by ring
              omega
          have hmul := SciHi.mul_mem (Nat.cast_nonneg _) (Nat.cast_nonneg _) hp.2 hold_mem
          rw [← Nat.cast_mul] at hmul
          exact SciHi.add_mem (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _) (hc1 k hk hk_all) hmul
        · simp only [hmc, ↓reduceIte]; exact hc1 k hk hk_all
      have hnot' : ∀ q ∈ tl, ∀ k < sz, q.1 ∉ S0' k ∧ q.1 ∉ S1' k := fun q hq k hk => by
        have hne : q.1 ≠ r := fun heq => hnd.1 (List.mem_map.mpr ⟨q, hq, heq⟩)
        have hq0 := hnot q (List.mem_cons_of_mem _ hq) k hk
        dsimp [S0', S1']
        constructor
        · split_ifs
          · simp [hne, hq0.1]
          · exact hq0.1
        · split_ifs
          · simp [hne, hq0.2]
          · exact hq0.2
      have hrec := ih nxt0 nxt1 S0' S1' (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hnd.2 hnot'
        hnxt0_len hu1.1 hnxt0_mem hnxt1_mem
      simp only [List.foldl_cons, List.map_cons, List.toFinset_cons]
      refine ⟨hrec.1, hrec.2.1, fun k hk => ?_, fun k hk hk_all => ?_⟩
      · have hset : S0 k ∪ (insert r (tl.map Prod.fst).toFinset).filter (fun j => j ≤ ma0 ∧ minCapCoarse 0 j cost ≤ k) =
            S0' k ∪ (tl.map Prod.fst).toFinset.filter (fun j => j ≤ ma0 ∧ minCapCoarse 0 j cost ≤ k) := by
          ext j; dsimp only [S0']
          by_cases hj : j = r
          · subst hj; by_cases hc : j ≤ ma0 ∧ minCapCoarse 0 j cost ≤ k <;> simp [hc]
          · by_cases hc : r ≤ ma0 ∧ minCapCoarse 0 r cost ≤ k <;> simp [hc, hj]
        rw [hset]; exact hrec.2.2.1 k hk
      · have hset : S1 k ∪ (insert r (tl.map Prod.fst).toFinset).filter (fun j => minCapCoarse 1 j cost ≤ k) =
            S1' k ∪ (tl.map Prod.fst).toFinset.filter (fun j => minCapCoarse 1 j cost ≤ k) := by
          ext j; dsimp only [S1']
          by_cases hj : j = r
          · subst hj; by_cases hc : minCapCoarse 1 j cost ≤ k <;> simp [hc]
          · by_cases hc : minCapCoarse 1 r cost ≤ k <;> simp [hc, hj]
        rw [hset]; exact hrec.2.2.2 k hk hk_all
  have hres := hfold rList states.1 states.2 (fun _ => {0}) (fun _ => {0})
    hrList_prop.1 hrList_prop.2.2
    (fun p hp _ _ => by have := (hrList_prop.1 p hp).1; simp; omega)
    h1len h2len
    (fun k hk => by simpa using h1cnt k hk)
    (fun k hk hk_all => by simpa using h2cnt k hk (fun b hb => hk_all b (List.mem_cons_of_mem _ hb)))
  refine ⟨hres.1, hres.2.1, fun k hk => ?_, fun k hk hk_all => ?_⟩
  · have hm := hres.2.2.1 k hk
    refine ⟨hm.1, le_trans ?_ hm.2⟩
    conv_lhs => unfold binRosserSupportCount; simp only [Bool.not_false]
    set M := maxAccAt false k cost ma0
    set T0 := ({0} : Finset ℕ) ∪ (rList.map Prod.fst).toFinset.filter (fun r => r ≤ ma0 ∧ minCapCoarse 0 r cost ≤ k)
    norm_cast
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) (· ∈ T0)]
    have hzero : ∑ r ∈ (Finset.range (M + 1)).filter (· ∉ T0),
        Nat.choose P.card r * binRosserSupportCount (if r % 2 == 1 then true else false) (k - r * cost) rest = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      have hr1 : 1 ≤ r := by
        by_contra h0; have : r = 0 := by omega
        subst this; exact hr.2 (Finset.mem_union_left _ (Finset.mem_singleton_self 0))
      have hcond := (le_maxAccAt_false_iff hma0_even hr1).mp (by omega : r ≤ M)
      have hrm : r ≤ maxR := by
        have hrc : r * cost ≤ minCapCoarse 0 r cost := by
          unfold minCapCoarse; simp only [beq_self_eq_true, ↓reduceIte]
          have : r ≤ 2 * ((r - 1) / 2) + 3 := by omega
          exact (Nat.mul_le_mul_right cost this).trans (Nat.le_succ _)
        have hdiv : r ≤ (sz - 1) / cost := (Nat.le_div_iff_mul_le hcost_pos).mpr (hrc.trans (hcond.2.trans (by omega)))
        dsimp [maxR]; split_ifs <;> omega
      rcases hrList_prop.2.1 r hr1 hrm with ⟨ch, hch⟩ | hch0
      · exfalso; apply hr.2
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hcond⟩)
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(r, ch), hch, rfl⟩)
      · simp [hch0]
    rw [hzero, add_zero]
    exact Finset.sum_le_sum_of_subset fun r hr => (Finset.mem_filter.mp hr).2
  · have hcost_le : cost ≤ k := hk_all (P, cost, ma0) (by simp)
    have hm := hres.2.2.2 k hk hk_all
    refine ⟨hm.1, le_trans ?_ hm.2⟩
    conv_lhs => unfold binRosserSupportCount; simp only [Bool.not_true]
    set M := maxAccAt true k cost ma0
    set T1 := ({0} : Finset ℕ) ∪ (rList.map Prod.fst).toFinset.filter (fun r => minCapCoarse 1 r cost ≤ k)
    norm_cast
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) (· ∈ T1)]
    have hzero : ∑ r ∈ (Finset.range (M + 1)).filter (· ∉ T1),
        Nat.choose P.card r * binRosserSupportCount (if r % 2 == 1 then false else true) (k - r * cost) rest = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      have hr1 : 1 ≤ r := by
        by_contra h0; have : r = 0 := by omega
        subst this; exact hr.2 (Finset.mem_union_left _ (Finset.mem_singleton_self 0))
      have hcond := (le_maxAccAt_true_iff hma0_even hcost_le hr1).mp (by omega : r ≤ M)
      have hrm : r ≤ maxR := by
        have hrc : r * cost ≤ minCapCoarse 1 r cost := by
          unfold minCapCoarse
          simp only [show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
          by_cases hr1eq : r = 1
          · subst hr1eq; simp
          · simp only [beq_false_of_ne hr1eq, Bool.false_eq_true, ↓reduceIte]
            exact (Nat.mul_le_mul_right cost (by omega : r ≤ 2 * ((r - 2) / 2) + 4)).trans (Nat.le_succ _)
        have hdiv : r ≤ (sz - 1) / cost := (Nat.le_div_iff_mul_le hcost_pos).mpr (hrc.trans (hcond.2.trans (by omega)))
        dsimp [maxR]; split_ifs <;> omega
      rcases hrList_prop.2.1 r hr1 hrm with ⟨ch, hch⟩ | hch0
      · exfalso; apply hr.2
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hcond.2⟩)
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(r, ch), hch, rfl⟩)
      · simp [hch0]
    rw [hzero, add_zero]
    exact Finset.sum_le_sum_of_subset fun r hr => (Finset.mem_filter.mp hr).2

/-! ## 4. Grid Bin Specification & Soundness of `runGapBins` / `runCntBins` -/

/-- Lower log-cutoff `lb0` of bin `j = 1` on a grid of width `step`: `1` for `step = 2`, else `3 * step / 4`. -/
def gridHeadCutoff (step : ℕ) : ℕ :=
  if step == 2 then 1 else (3 * step) / 4

/-- Odd primes coprime to `N` in grid bin `j ≥ 1` on a grid of width `step`. -/
noncomputable def gridBinPrimes (step j N : ℕ) : Finset ℕ :=
  (binPrimes (if j == 1 then gridHeadCutoff step else (j - 1) * step) (j * step)).filter (fun p => ¬ p ∣ N)

/-- Descending bin list `[(P_m, m, ma0_m), ..., (P_1, 1, ma0_1)]` for bins `1 .. m` on a grid of width `step`. -/
noncomputable def gridBinsSpec (step : ℕ) : ℕ → ℕ → List CoarseBinSpec
  | 0, _ => []
  | m + 1, N => (gridBinPrimes step (m + 1) N, m + 1, maxAcc0ForBin (m + 1)) :: gridBinsSpec step m N

theorem maxAcc0ForBin_even_ge2 (j : ℕ) : Even (maxAcc0ForBin j) ∧ 2 ≤ maxAcc0ForBin j := by
  unfold maxAcc0ForBin
  split_ifs <;> refine ⟨by decide, by decide⟩

theorem gridBinsSpec_valid {step : ℕ} (hstep : 2 ≤ step) (m N : ℕ) :
    ValidBinSpecs (gridBinsSpec step m N) ∧
    (∀ b ∈ gridBinsSpec step m N, ∀ p ∈ b.1, 3 ≤ p ∧ ¬ p ∣ N ∧
      Nat.floor (Real.exp ((gridHeadCutoff step : ℕ) : ℝ)) < p ∧
      p ≤ Nat.floor (Real.exp ((b.2.1 * step : ℕ) : ℝ))) ∧
    (∀ b ∈ gridBinsSpec step m N, b.2.1 ≤ m) := by
  induction m with
  | zero => simp [gridBinsSpec, ValidBinSpecs]
  | succ k ih =>
    rcases ih with ⟨hv, hprop, hle⟩
    have hlo_ge : gridHeadCutoff step ≤ (if k + 1 == 1 then gridHeadCutoff step else k * step) := by
      unfold gridHeadCutoff
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [beq_false_of_ne (by omega : k + 1 ≠ 1), Bool.false_eq_true, ↓reduceIte]
        have hks : step ≤ k * step := Nat.le_mul_of_pos_left step (by omega)
        split_ifs <;> omega
    have hP_info : ∀ p ∈ gridBinPrimes step (k + 1) N,
        p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N ∧
        Nat.floor (Real.exp ((if k + 1 == 1 then gridHeadCutoff step else k * step : ℕ) : ℝ)) < p ∧
        p ≤ Nat.floor (Real.exp (((k + 1) * step : ℕ) : ℝ)) := by
      intro p hp
      simp only [gridBinPrimes, binPrimes, Finset.mem_filter, Finset.mem_Ioc, Nat.add_sub_cancel] at hp
      exact ⟨hp.1.2.1, hp.1.2.2, hp.2, hp.1.1.1, hp.1.1.2⟩
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨fun p hp => (hP_info p hp).1, Nat.succ_pos k, (maxAcc0ForBin_even_ge2 _).1, ?_, hv⟩
      intro b hb
      have hb_le : b.2.1 ≤ k := hle b hb
      refine ⟨by omega, ?_⟩
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (hP_info p hp1).2.2.2.1
      have h2 := (hprop b hb p hp2).2.2.2
      have hk_ne0 : k ≠ 0 := by
        cases k with
        | zero => simp [gridBinsSpec] at hb
        | succ _ => omega
      simp only [beq_false_of_ne (by omega : k + 1 ≠ 1), Bool.false_eq_true, ↓reduceIte] at h1
      have hmono : Nat.floor (Real.exp ((b.2.1 * step : ℕ) : ℝ)) ≤ Nat.floor (Real.exp ((k * step : ℕ) : ℝ)) :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right step hb_le))
      omega
    · intro b hb p hp
      rcases List.mem_cons.mp hb with rfl | hmem
      · have hi := hP_info p hp
        have hfl_mono : Nat.floor (Real.exp ((gridHeadCutoff step : ℕ) : ℝ)) ≤
            Nat.floor (Real.exp ((if k + 1 == 1 then gridHeadCutoff step else k * step : ℕ) : ℝ)) :=
          Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast hlo_ge))
        exact ⟨hi.2.1, hi.2.2.1, lt_of_le_of_lt hfl_mono hi.2.2.2.1, hi.2.2.2.2⟩
      · exact hprop b hmem p hp
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact le_rfl
      · exact (hle b hmem).trans (Nat.le_succ k)

private lemma expNegI_lo_nonneg_dp (num den : ℕ) : 0 ≤ (expNegI num den).lo := by
  have hsq : ∀ (k : ℕ) (iv : GridI), 0 ≤ iv.lo → 0 ≤ (sqGridINonneg k iv).lo := by
    intro k; induction k with
    | zero => intro iv h; exact h
    | succ k ih =>
      intro iv h
      exact ih _ (Int.ediv_nonneg (mul_nonneg h h) SCALE_nonneg)
  unfold expNegI
  split_ifs
  · exact SCALE_nonneg
  · exact le_rfl
  · dsimp only; split_ifs with hlt <;> [exact le_rfl; exact by simp only [bltInt_eq, decide_eq_true_eq] at hlt; omega]
  · dsimp only; refine hsq 5 _ ?_
    dsimp only; split_ifs with hlt <;> [exact le_rfl; exact by simp only [bltInt_eq, decide_eq_true_eq] at hlt; omega]

private lemma computeCoarseBinWithExp_survLo_nonneg
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    (loInt hiInt : ℕ) (expHiSci exp34Sci : SciHi) :
    0 ≤ (computeCoarseBinWithExp primes loInt hiInt expHiSci exp34Sci).survivalLo := by
  unfold computeCoarseBinWithExp
  by_cases h0 : hiInt = 0
  · subst h0; simp [SCALE_nonneg]
  · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
    have hsm_mem := (smallPrimesInBin_spec hprimes loInt hiInt).2
    have hfold_nn : ∀ (l : List ℕ) (acc : ℤ × ℤ), (∀ p ∈ l, 3 ≤ p) → 0 ≤ acc.1 →
        0 ≤ (l.foldl (fun (a : ℤ × ℤ) p =>
          let p1 : ℤ := ((p - 1 : ℕ) : ℤ)
          let p2 : ℤ := ((p - 2 : ℕ) : ℤ)
          ((a.1 * p2) / p1, ceilDiv (a.2 * p2) p1)) acc).1 := by
      intro l; induction l with
      | nil => intro acc _ h; simpa using h
      | cons p tl ih =>
        intro acc hall h0a
        have hp3 := hall p (List.mem_cons_self ..)
        exact ih _ (fun q hq => hall q (List.mem_cons_of_mem _ hq))
          (Int.ediv_nonneg (mul_nonneg h0a (by omega)) (by omega))
    have hs0_nn := hfold_nn (smallPrimesInBin primes loInt hiInt) (SCALE, SCALE)
      (fun p hp => by
        have hmem := (hsm_mem p).mp hp
        simp only [binPrimes, Finset.mem_filter] at hmem
        exact hmem.2.2) SCALE_nonneg
    have hite : ∀ (b : Bool) (s0 : ℤ) (n d : ℕ), 0 ≤ s0 →
        0 ≤ if b = true then (s0 * (expNegI n d).lo) / SCALE else s0 := fun b s0 n d hs => by
      cases b
      · exact hs
      · exact Int.ediv_nonneg (mul_nonneg hs (expNegI_lo_nonneg_dp n d)) SCALE_nonneg
    exact hite _ _ _ _ hs0_nn

/-- Exact grid-bin soundness helper extracted from `checkSingleCoarseGrid primes g = true`. -/
theorem checkSingleCoarseGrid_bin_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {g : CoarsePrimeGrid} (hg : checkSingleCoarseGrid primes g = true)
    {j : ℕ} {bx : CoarsePrimeBin} (hj1 : 1 ≤ j) (hj_le : j ≤ g.maxBin)
    (hhi60 : j * g.step ≤ 60000) (hget : g.bins.get j = some bx) :
    let loInt := if j == 1 then gridHeadCutoff g.step else (j - 1) * g.step
    let hiInt := j * g.step
    let P := binPrimes loInt hiInt
    let Pbig := P.filter (fun p => 2980 < p)
    bx.loInt = loInt ∧ bx.hiInt = hiInt ∧ 0 ≤ bx.survivalLo ∧
    (hiInt ≤ 8 → P.card ≤ bx.knownCount) ∧
    SciHi.MemUpper (P.card : ℝ) bx.countSci ∧
    (∑ p ∈ Pbig, (1 : ℝ) / ((p : ℝ) - 1) ≤ (bx.restHi : ℝ) / (SCALE : ℝ)) ∧
    ((8 < hiInt → ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ≤ (bx.massHi : ℝ) / (SCALE : ℝ)) ∧
     ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ (bx.massHi : ℝ) / (SCALE : ℝ)) ∧
    (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ (bx.squareMassHi : ℝ) / (SCALE : ℝ)) ∧
    ((bx.survivalLo : ℝ) / (SCALE : ℝ) ≤ ∏ p ∈ P, (1 - (1 : ℝ) / ((p : ℝ) - 1))) ∧
    (∏ p ∈ P, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ (bx.survivalHi : ℝ) / (SCALE : ℝ)) ∧
    (∀ (limit : ℕ) (Q : Finset ℕ), Q ⊆ P →
      (∀ r, 0 ≤ getListIntD (elem10 primes bx limit) r) ∧
      (∀ r ≤ limit, coarseElemSymm r totientInv Q ≤ (getListIntD (elem10 primes bx limit) r : ℝ) / (SCALE : ℝ))) := by
  intro loInt hiInt P Pbig
  unfold checkSingleCoarseGrid at hg
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  rcases hg with ⟨⟨⟨⟨hstep, _⟩, _⟩, hbins⟩, _⟩
  have hstep_ge2 : 2 ≤ g.step := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hstep; omega
  have hstep_le64 : g.step ≤ 64 := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hstep; omega
  have hget_exp := checkGridBinsRange_get (g.maxBin + 1) 0 ⟨SCALE, -10⟩ ⟨SCALE, -10⟩ hbins j (Nat.zero_le j) (by omega)
  simp only [Nat.sub_zero] at hget_exp
  rw [hget, Option.some.injEq] at hget_exp
  have hj0 : (j == 0) = false := beq_false_of_ne (by omega)
  simp only [hj0, Bool.false_eq_true, ↓reduceIte] at hget_exp
  have hlo_lt : loInt < hiInt := by
    dsimp [loInt, hiInt, gridHeadCutoff]
    by_cases hj_eq1 : j = 1
    · subst hj_eq1; simp only [beq_self_eq_true, ↓reduceIte]; split_ifs <;> omega
    · simp only [beq_false_of_ne hj_eq1, Bool.false_eq_true, ↓reduceIte]
      have : (j - 1) * g.step + g.step = j * g.step := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hj1]
      omega
  have hexpStep : SciHi.MemUpper (Real.exp (g.step : ℝ)) (expSciHiRat (g.step : ℤ) 1) := by
    have h := expSciHiRat_mem (num := (g.step : ℤ)) (den := 1) (by decide)
      (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega)
    simpa using h
  have hexp34Step : SciHi.MemUpper (Real.exp ((3 * g.step : ℕ) / (4 : ℝ))) (expSciHiRat ((3 * g.step : ℕ) : ℤ) 4) := by
    have h := expSciHiRat_mem (num := ((3 * g.step : ℕ) : ℤ)) (den := 4) (by decide)
      (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega)
    simpa using h
  have h1S : SciHi.MemUpper (1 : ℝ) ⟨SCALE, -10⟩ := sciHi_one_mem
  have hExpHi : SciHi.MemUpper (Real.exp (hiInt : ℝ)) (sciIterMul (expSciHiRat (g.step : ℤ) 1) j ⟨SCALE, -10⟩) := by
    have h := sciIterMul_mem (Real.exp_pos _).le hexpStep j zero_le_one h1S
    rw [one_mul, ← Real.exp_nat_mul] at h
    simpa [hiInt, Nat.cast_mul, mul_comm] using h
  have hExp34 : SciHi.MemUpper (Real.exp ((3 * hiInt : ℕ) / (4 : ℝ)))
      (sciIterMul (expSciHiRat ((3 * g.step : ℕ) : ℤ) 4) j ⟨SCALE, -10⟩) := by
    have h := sciIterMul_mem (Real.exp_pos _).le hexp34Step j zero_le_one h1S
    rw [one_mul, ← Real.exp_nat_mul] at h
    have harg : (j : ℝ) * (((3 * g.step : ℕ) : ℝ) / 4) = ((3 * hiInt : ℕ) : ℝ) / 4 := by
      dsimp [hiInt]; push_cast; ring
    rwa [harg] at h
  have hbx_eq : bx = computeCoarseBinWithExp primes loInt hiInt
      (sciIterMul (expSciHiRat (g.step : ℤ) 1) j ⟨SCALE, -10⟩)
      (sciIterMul (expSciHiRat ((3 * g.step : ℕ) : ℤ) 4) j ⟨SCALE, -10⟩) := by
    rw [hget_exp]
    dsimp [loInt, hiInt, gridHeadCutoff]
    by_cases hj_eq1 : j = 1
    · subst hj_eq1
      simp only [beq_self_eq_true, ↓reduceIte, one_mul]
      by_cases hs2 : g.step = 2
      · simp [hs2]
      · simp [beq_false_of_ne hs2]
    · simp only [beq_false_of_ne hj_eq1, Bool.false_eq_true, ↓reduceIte]
  set eHi := sciIterMul (expSciHiRat (g.step : ℤ) 1) j ⟨SCALE, -10⟩
  set e34 := sciIterMul (expSciHiRat ((3 * g.step : ℕ) : ℤ) 4) j ⟨SCALE, -10⟩
  rw [hbx_eq]
  have hbin := computeCoarseBinWithExp_sound hGRH hprimes hlo_lt hhi60 (fun _ => hExpHi) (fun _ => hExp34)
  have hlo_b : (computeCoarseBinWithExp primes loInt hiInt eHi e34).loInt = loInt := by
    unfold computeCoarseBinWithExp; simp [show hiInt ≠ 0 by omega]
  have hhi_b : (computeCoarseBinWithExp primes loInt hiInt eHi e34).hiInt = hiInt := by
    unfold computeCoarseBinWithExp; simp [show hiInt ≠ 0 by omega]
  have hsurv_nn := computeCoarseBinWithExp_survLo_nonneg hprimes loInt hiInt eHi e34
  have hknown_b : hiInt ≤ 8 → P.card ≤ (computeCoarseBinWithExp primes loInt hiInt eHi e34).knownCount := by
    intro h8
    have hne0 : (hiInt == 0) = false := beq_false_of_ne (by omega)
    unfold computeCoarseBinWithExp; simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hnd, hmem⟩ := smallPrimesInBin_spec hprimes loInt hiInt
    have hPe : P = (smallPrimesInBin primes loInt hiInt).toFinset := by
      ext p; simp only [P, binPrimes, List.mem_toFinset, hmem, Finset.mem_filter, Finset.mem_Ioc, Nat.min_eq_left h8]
    rw [hPe, List.toFinset_card_of_nodup hnd]
  refine ⟨hlo_b, hhi_b, hsurv_nn, hknown_b, hbin.1, hbin.2.1, hbin.2.2.1, hbin.2.2.2.1, hbin.2.2.2.2.1, hbin.2.2.2.2.2, ?_⟩
  intro limit Q hQP
  exact elem10_sound hGRH hprimes hlo_lt hhi60 (fun _ => hExpHi) (fun _ => hExp34) limit hQP

/-- **Trajectory Soundness of `runGapBins`**:
    for any `m` bins `1 .. m` on a verified grid `g`, `runGapBins primes g sz m 1 (initGapState g sz) = some (vol, g0, g1)`
    produces valid lower volume and upper/lower normalized gap arrays for `gridBinsSpec g.step m N`! -/
theorem runGapBins_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {g : CoarsePrimeGrid} (hg : checkSingleCoarseGrid primes g = true)
    {sz : ℕ} {Vhead : ℝ} (hVhead_pos : 0 < Vhead)
    (hhead_nn : 0 ≤ g.head.survLo)
    (hhead_surv : (g.head.survLo : ℝ) / (SCALE : ℝ) ≤ Vhead)
    (N : ℕ) :
    ∀ (m : ℕ) (vol : ℤ) (g0 g1 : List ℤ),
      m ≤ g.maxBin → m * g.step ≤ 60000 →
      runGapBins primes g sz m 1 (initGapState g sz) = some (vol, g0, g1) →
      0 ≤ vol ∧
      (0 < vol →
        (vol : ℝ) / (SCALE : ℝ) ≤ Vhead * binSieveVol totientInv (gridBinsSpec g.step m N)) ∧
      (0 < vol →
        g0.length = sz ∧ g1.length = sz ∧
        (∀ k, 0 ≤ getListIntD g0 k) ∧ (∀ k, 0 ≤ getListIntD g1 k) ∧
        (∀ k < sz, binGapPlus totientInv (gridBinsSpec g.step m N) k ≤ (getListIntD g0 k : ℝ) / (SCALE : ℝ)) ∧
        (∀ k < sz, (∀ b ∈ gridBinsSpec g.step m N, b.2.1 ≤ k) →
          binGapMinus totientInv (gridBinsSpec g.step m N) k ≤ (getListIntD g1 k : ℝ) / (SCALE : ℝ))) := by
  have hS := SCALE_real_pos
  have hstep_ge2 : 2 ≤ g.step := by
    unfold checkSingleCoarseGrid at hg; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg; omega
  intro m
  induction m with
  | zero =>
    intro vol g0 g1 _ _ hrun
    simp only [runGapBins, initGapState, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl⟩
    refine ⟨hhead_nn, fun _ => by simpa [gridBinsSpec, binSieveVol] using hhead_surv, fun _ => ?_⟩
    refine ⟨List.length_replicate, List.length_replicate,
      fun k => by by_cases h : k < sz <;> [rw [getListIntD_replicate h]; rw [getListIntD_eq_zero_of_ge (by simp; omega)]],
      fun k => by by_cases h : k < sz <;> [rw [getListIntD_replicate h]; rw [getListIntD_eq_zero_of_ge (by simp; omega)]],
      fun k hk => by simp [gridBinsSpec, binGapPlus, binRosserDivisorSum, binSieveVol, totientInv_one, getListIntD_replicate hk],
      fun k hk _ => by simp [gridBinsSpec, binGapMinus, binRosserDivisorSum, binSieveVol, totientInv_one, getListIntD_replicate hk]⟩
  | succ k ih =>
    intro vol g0 g1 hk_le hk60 hrun
    have hsplit : ∀ (a : ℕ) (j0 : ℕ) (st st2 : ℤ × List ℤ × List ℤ),
        runGapBins primes g sz (a + 1) j0 st = some st2 →
        ∃ st1, runGapBins primes g sz a j0 st = some st1 ∧ stepGapBin primes g sz (j0 + a) st1 = some st2 := by
      intro a; induction a with
      | zero =>
        intro j0 st st2 h
        simp only [runGapBins, Nat.add_zero] at h ⊢
        cases hs : stepGapBin primes g sz j0 st with
        | none => simp [hs] at h
        | some s1 => simp only [hs, Option.some.injEq] at h; subst h; exact ⟨st, rfl, hs⟩
      | succ a' iha =>
        intro j0 st st2 h
        simp only [runGapBins] at h ⊢
        cases hs : stepGapBin primes g sz j0 st with
        | none => simp [hs] at h
        | some s1 =>
          simp only [hs] at h ⊢
          rcases iha (j0 + 1) s1 st2 h with ⟨st1, hr1, hst⟩
          exact ⟨st1, hr1, by simpa [Nat.add_assoc, Nat.add_comm 1] using hst⟩
    rcases hsplit k 1 (initGapState g sz) (vol, g0, g1) hrun with ⟨⟨vol0, p0, p1⟩, hrun0, hstep⟩
    rw [show 1 + k = k + 1 by omega] at hstep
    unfold stepGapBin at hstep
    cases hget : g.bins.get (k + 1) with
    | none => simp [hget] at hstep
    | some bx =>
      simp only [hget, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨hvol_eq, hg_eq⟩
      rw [addGapBinListFast_eq] at hg_eq
      have hbin := checkSingleCoarseGrid_bin_sound hGRH hprimes hg (by omega) hk_le hk60 hget
      have hbx_nn : 0 ≤ bx.survivalLo := hbin.2.2.1
      have hsurv_le_P : (bx.survivalLo : ℝ) / (SCALE : ℝ) ≤ ∏ p ∈ gridBinPrimes g.step (k + 1) N, (1 - totientInv p) := by
        have hsub : gridBinPrimes g.step (k + 1) N ⊆ binPrimes (if k + 1 == 1 then gridHeadCutoff g.step else k * g.step) ((k + 1) * g.step) :=
          Finset.filter_subset _ _
        have hfull_eq : ∏ p ∈ binPrimes (if k + 1 == 1 then gridHeadCutoff g.step else k * g.step) ((k + 1) * g.step),
            (1 - (1 : ℝ) / ((p : ℝ) - 1)) =
            ∏ p ∈ binPrimes (if k + 1 == 1 then gridHeadCutoff g.step else k * g.step) ((k + 1) * g.step),
            (1 - totientInv p) :=
          Finset.prod_congr rfl fun p hp => by
            have hpr : p.Prime := by simp only [binPrimes, Finset.mem_filter] at hp; exact hp.2.1
            rw [totientInv_prime hpr]
        have hmono := prod_one_sub_mono hsub (fun p hp => by
          simp only [binPrimes, Finset.mem_filter] at hp
          have hb := totientInv_prime_bounds hp.2.1 hp.2.2
          exact ⟨hb.1, hb.2.le⟩)
        exact (hbin.2.2.2.2.2.2.2.2.1.trans hfull_eq.le).trans hmono
      have hih := ih vol0 p0 p1 (by omega) (by nlinarith) hrun0
      have hv0_nn : 0 ≤ vol0 := hih.1
      have hvol_nn : 0 ≤ vol := by
        rw [← hvol_eq]; exact Int.ediv_nonneg (mul_nonneg hv0_nn hbx_nn) SCALE_nonneg
      have hvol_signs : 0 < vol → 0 < vol0 ∧ 0 < bx.survivalLo := by
        intro hvp
        have hmul_pos : 0 < vol0 * bx.survivalLo := by
          have := ediv_real_le (vol0 * bx.survivalLo) SCALE_pos
          have hvR : (0 : ℝ) < (vol : ℝ) := by exact_mod_cast hvp
          rw [← hvol_eq] at hvR
          have hmR : (0 : ℝ) < ((vol0 * bx.survivalLo : ℤ) : ℝ) / (SCALE : ℝ) := lt_of_lt_of_le hvR this
          have : (0 : ℝ) < ((vol0 * bx.survivalLo : ℤ) : ℝ) := (div_pos_iff_of_pos_right hS).mp hmR
          exact_mod_cast this
        exact ⟨by nlinarith, by nlinarith⟩
      refine ⟨hvol_nn, fun hvp => ?_, fun hvp => ?_⟩
      · obtain ⟨hv0_pos, hbx_pos⟩ := hvol_signs hvp
        have hvol_prev := hih.2.1 hv0_pos
        have hed := div_le_div_of_nonneg_right (ediv_real_le (vol0 * bx.survivalLo) SCALE_pos) hS.le
        have hrew : ((vol0 * bx.survivalLo : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) =
            ((vol0 : ℝ) / (SCALE : ℝ)) * ((bx.survivalLo : ℝ) / (SCALE : ℝ)) := by push_cast; ring
        have hvol_step : (vol : ℝ) / (SCALE : ℝ) ≤
            (Vhead * binSieveVol totientInv (gridBinsSpec g.step k N)) *
            (∏ p ∈ gridBinPrimes g.step (k + 1) N, (1 - totientInv p)) := by
          rw [← hvol_eq]
          refine hed.trans (hrew.le.trans ?_)
          exact mul_le_mul hvol_prev hsurv_le_P
            (div_nonneg (by exact_mod_cast hbx_pos.le) hS.le)
            (mul_nonneg hVhead_pos.le (binSieveVol_pos (fun b hb p hp => by
              have hv := gridBinsSpec_valid hstep_ge2 k N
              exact (totientInv_prime_bounds (validBinSpecs_prime_dp hv.1 b hb p hp) (hv.2.1 b hb p hp).1).2)).le)
        change (vol : ℝ) / (SCALE : ℝ) ≤ Vhead * ((∏ p ∈ gridBinPrimes g.step (k + 1) N, (1 - totientInv p)) * binSieveVol totientInv (gridBinsSpec g.step k N))
        linarith
      · obtain ⟨hv0_pos, hbx_pos⟩ := hvol_signs hvp
        obtain ⟨hp0l, hp1l, hp0n, hp1n, hp0g, hp1g⟩ := hih.2.2 hv0_pos
        have hgs := gridBinsSpec_valid hstep_ge2 (k + 1) N
        have hel := hbin.2.2.2.2.2.2.2.2.2.2
          (if Nat.ble (maxAcc0ForBin (k + 1) + 2) ((sz - 1) / (k + 1) + 1) then maxAcc0ForBin (k + 1) + 2 else (sz - 1) / (k + 1) + 1)
          (gridBinPrimes g.step (k + 1) N) (Finset.filter_subset _ _)
        have hP3_head : ∀ p ∈ gridBinPrimes g.step (k + 1) N, 3 ≤ p := fun p hp =>
          (hgs.2.1 (gridBinPrimes g.step (k + 1) N, k + 1, maxAcc0ForBin (k + 1)) (by simp [gridBinsSpec]) p hp).1
        have hrest3_tail : ∀ b ∈ gridBinsSpec g.step k N, ∀ p ∈ b.1, 3 ≤ p := fun b hb p hp =>
          (hgs.2.1 b (List.mem_cons_of_mem _ hb) p hp).1
        have hstep_gap := addGapBinList_sound (sz := sz) (cost := k + 1) (ma0 := maxAcc0ForBin (k + 1))
          (P := gridBinPrimes g.step (k + 1) N) (rest := gridBinsSpec g.step k N)
          (states := (p0, p1)) (survLo := bx.survivalLo)
          hgs.1 hP3_head hrest3_tail
          (maxAcc0ForBin_even_ge2 _).2 hbx_pos hsurv_le_P hp0l hp1l hp0n hp1n hp0g hp1g
          (fun i => by rw [getListIntD_drop]; exact hel.1 (1 + i))
          (fun r hr1 hrm => by
            rw [getListIntD_drop, show 1 + (r - 1) = r by omega]
            refine hel.2 r ?_
            split_ifs with hc
            · exact hrm.trans (min_le_left _ _)
            · exact hrm.trans (min_le_right _ _))
        dsimp only at hstep_gap
        rw [hg_eq] at hstep_gap
        exact hstep_gap

/-- **Trajectory Soundness of `runCntBins`**:
    for any `m` bins `1 .. m` on a verified grid `g`, `runCntBins g sz m 1 (initCntState sz) = some (c0, c1)`
    upper-bounds `binRosserSupportCount` for `gridBinsSpec g.step m N`! -/
theorem runCntBins_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {g : CoarsePrimeGrid} (hg : checkSingleCoarseGrid primes g = true)
    {sz : ℕ} (N : ℕ) :
    ∀ (m : ℕ) (c0 c1 : List SciHi),
      m ≤ g.maxBin → m * g.step ≤ 60000 →
      runCntBins g sz m 1 (initCntState sz) = some (c0, c1) →
      c0.length = sz ∧ c1.length = sz ∧
      (∀ k < sz, SciHi.MemUpper (binRosserSupportCount false k (gridBinsSpec g.step m N) : ℝ) (getListSciD c0 k)) ∧
      (∀ k < sz, (∀ b ∈ gridBinsSpec g.step m N, b.2.1 ≤ k) →
        SciHi.MemUpper (binRosserSupportCount true k (gridBinsSpec g.step m N) : ℝ) (getListSciD c1 k)) := by
  have hstep_ge2 : 2 ≤ g.step := by
    unfold checkSingleCoarseGrid at hg; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg; omega
  intro m
  induction m with
  | zero =>
    intro c0 c1 _ _ hrun
    simp only [runCntBins, initCntState, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    have h1S : SciHi.MemUpper (1 : ℝ) ⟨SCALE, -10⟩ := sciHi_one_mem
    refine ⟨List.length_replicate, List.length_replicate,
      fun k hk => by simpa [gridBinsSpec, binRosserSupportCount, getListSciD_replicate hk] using h1S,
      fun k hk _ => by simpa [gridBinsSpec, binRosserSupportCount, getListSciD_replicate hk] using h1S⟩
  | succ k ih =>
    intro c0 c1 hk_le hk60 hrun
    have hsplit : ∀ (a : ℕ) (j0 : ℕ) (st st2 : List SciHi × List SciHi),
        runCntBins g sz (a + 1) j0 st = some st2 →
        ∃ st1, runCntBins g sz a j0 st = some st1 ∧ stepCntBin g sz (j0 + a) st1 = some st2 := by
      intro a; induction a with
      | zero =>
        intro j0 st st2 h
        simp only [runCntBins, Nat.add_zero] at h ⊢
        cases hs : stepCntBin g sz j0 st with
        | none => simp [hs] at h
        | some s1 => simp only [hs, Option.some.injEq] at h; subst h; exact ⟨st, rfl, hs⟩
      | succ a' iha =>
        intro j0 st st2 h
        simp only [runCntBins] at h ⊢
        cases hs : stepCntBin g sz j0 st with
        | none => simp [hs] at h
        | some s1 =>
          simp only [hs] at h ⊢
          rcases iha (j0 + 1) s1 st2 h with ⟨st1, hr1, hst⟩
          exact ⟨st1, hr1, by simpa [Nat.add_assoc, Nat.add_comm 1] using hst⟩
    rcases hsplit k 1 (initCntState sz) (c0, c1) hrun with ⟨⟨p0, p1⟩, hrun0, hstep⟩
    rw [show 1 + k = k + 1 by omega] at hstep
    unfold stepCntBin at hstep
    cases hget : g.bins.get (k + 1) with
    | none => simp [hget] at hstep
    | some bx =>
      simp only [hget, Option.some.injEq] at hstep
      rw [addCountBinSciListFast_eq] at hstep
      have hbin := checkSingleCoarseGrid_bin_sound hGRH hprimes hg (by omega) hk_le hk60 hget
      obtain ⟨hp0l, hp1l, hp0c, hp1c⟩ := ih p0 p1 (by omega) (by nlinarith) hrun0
      have hgs := gridBinsSpec_valid hstep_ge2 (k + 1) N
      have hcard_sub : (gridBinPrimes g.step (k + 1) N).card ≤
          (binPrimes (if k + 1 == 1 then gridHeadCutoff g.step else k * g.step) ((k + 1) * g.step)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hcard_subR : ((gridBinPrimes g.step (k + 1) N).card : ℝ) ≤
          ((binPrimes (if k + 1 == 1 then gridHeadCutoff g.step else k * g.step) ((k + 1) * g.step)).card : ℝ) := by
        exact_mod_cast hcard_sub
      have hstep_cnt := addCountBinSciList_sound (sz := sz) (cost := k + 1) (ma0 := maxAcc0ForBin (k + 1))
        (P := gridBinPrimes g.step (k + 1) N) (rest := gridBinsSpec g.step k N)
        (states := (p0, p1)) (bx := bx)
        hgs.1
        (fun h8 => hcard_sub.trans (hbin.2.2.2.1 (hbin.2.1 ▸ h8)))
        ⟨hbin.2.2.2.2.1.1, hcard_subR.trans hbin.2.2.2.2.1.2⟩
        hp0l hp1l hp0c hp1c
      dsimp only at hstep_cnt
      rw [hstep] at hstep_cnt
      exact hstep_cnt

end BuchstabSwitchingK2.FiniteSlabs
