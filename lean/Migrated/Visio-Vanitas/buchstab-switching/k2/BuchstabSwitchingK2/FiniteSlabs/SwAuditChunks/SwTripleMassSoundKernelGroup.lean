import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundStrips

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators
noncomputable section

/-- The primes strictly above the second prime and still inside the profile's product cutoff. -/
def profileInnerPrimes (P : Finset ℕ) (r : ℕ) (X : ℝ) : Finset ℕ :=
  P.filter (fun s => r < s ∧ (s : ℝ) ≤ X)

def quadProfilePerQR (N : ℕ) (b : ℝ) (P : Finset ℕ) (q r : ℕ) : ℝ :=
  let X := (N : ℝ) / ((q : ℝ) * (r : ℝ))
  (1 / (b * X)) * ∑ s ∈ profileInnerPrimes P r X, quadMajorant 4 (Real.log (N : ℝ)) ((s : ℝ) / X)

def linearProfilePerQR (M : ℝ) (P : Finset ℕ) (q r : ℕ) : ℝ :=
  let X := M / ((q : ℝ) * (r : ℝ))
  (1 / X ^ 2) * ∑ s ∈ profileInnerPrimes P r X, (s : ℝ)

theorem linearProfilePerQR_nonneg (M : ℝ) (P : Finset ℕ) (q r : ℕ) :
    0 ≤ linearProfilePerQR M P q r := by
  unfold linearProfilePerQR
  positivity

theorem quadProfilePerQR_nonneg {N : ℕ} {b : ℝ} (hN : 2 ≤ N)
    (hH : harmonicSum 4 ≤ Real.log (N : ℝ)) (hb : 0 ≤ b) (P : Finset ℕ) (q r : ℕ) :
    0 ≤ quadProfilePerQR N b P q r := by
  let X := (N : ℝ) / ((q : ℝ) * (r : ℝ))
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hX : 0 ≤ X := by dsimp [X]; positivity
  unfold quadProfilePerQR
  refine mul_nonneg (by positivity) <| Finset.sum_nonneg fun s hs => ?_
  have hsX := ((Finset.mem_filter.mp hs).2).2
  change (s : ℝ) ≤ X at hsX
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.zero_le r) (Finset.mem_filter.mp hs).2.1
  have hX0 := (Nat.cast_pos.mpr hs0).trans_le hsX
  have hu : 0 ≤ (s : ℝ) / X := by positivity
  have hu1 : (s : ℝ) / X ≤ 1 := (div_le_one hX0).mpr hsX
  have ht := quadMajorant_lower_bound 4 hL hu hu1
  have hn : 0 ≤ ((s : ℝ) / X) * (1 - (s : ℝ) / X) * (1 - harmonicSum 4 / Real.log (N : ℝ)) :=
    mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hu1)) (sub_nonneg.mpr ((div_le_one hL).mpr hH))
  simpa only [zero_mul] using (le_div_iff₀ hL).mp (hn.trans ht)

private theorem innerPrimes_empty_of_lt {P : Finset ℕ} {M : ℝ} {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) (h : M < (q : ℝ) * (r : ℝ) * (r : ℝ)) :
    profileInnerPrimes P r (M / ((q : ℝ) * (r : ℝ))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  have hp := (Finset.mem_filter.mp hs).2
  have hrX := (Nat.cast_lt.mpr hp.1).trans_le hp.2
  rw [lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hr))] at hrX
  linarith only [h, show (q : ℝ) * r * r < M by simpa only [mul_comm (r : ℝ) ((q : ℝ)*r)] using hrX]

theorem quadProfilePerQR_support {P : Finset ℕ} {N q r : ℕ} {b : ℝ}
    (hq : 0 < q) (hr : 0 < r) (h : (N : ℝ) < (q : ℝ) * r * r) : quadProfilePerQR N b P q r = 0 := by
  simp [quadProfilePerQR, innerPrimes_empty_of_lt hq hr h]

theorem linearProfilePerQR_support {P : Finset ℕ} {M : ℝ} {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) (h : M < (q : ℝ) * r * r) : linearProfilePerQR M P q r = 0 := by
  simp [linearProfilePerQR, innerPrimes_empty_of_lt hq hr h]

private theorem innerPrimes_props {P : Finset ℕ} (hP : ∀ s ∈ P, s.Prime) (r : ℕ) (X : ℝ) :
    ∀ s ∈ profileInnerPrimes P r X, s.Prime ∧ r < s ∧ (s : ℝ) ≤ X := by
  intro s hs
  exact ⟨hP s (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩

private theorem profile_r_le {M : ℝ} {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (h : (q : ℝ) * r * r ≤ M) : (r : ℝ) ≤ M / ((q : ℝ) * r) :=
  (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hr))).mpr (by simpa only [mul_comm (r : ℝ) ((q : ℝ)*r)] using h)

theorem quadProfilePerQR_bounds (hGRH : CitedPremises.UpstreamGRHPremise)
    {P : Finset ℕ} (hP : ∀ s ∈ P, s.Prime) {N q r : ℕ} {b rLo : ℝ}
    (hN : 0 < N) (hq : 0 < q) (hr : 0 < r) (hb : Real.log (N : ℝ) ≤ b)
    (hH : harmonicSum 4 ≤ b) (h8 : 8 ≤ rLo) (hlo : Real.exp rLo < (r : ℝ))
    (hm : (q : ℝ) * r * r ≤ N) :
    let t := Real.log ((N : ℝ) / ((q : ℝ) * r))
    quadProfilePerQR N b P q r ≤ keptEnv false b t -
      (1 - harmonicSum 4 / b) * (Real.exp (-(2 * (t - rLo))) * normPrimePowerReal 1 rLo -
      Real.exp (-(3 * (t - rLo))) * normPrimePowerReal 2 rLo) ∧
    quadProfilePerQR N b P q r ≤ keptEnv false b t -
      (1 / Real.exp t) * ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp rLo))).filter Nat.Prime,
        quadMajorant 4 b ((p : ℝ) / Real.exp t) / b := by
  let X := (N : ℝ) / ((q : ℝ) * r)
  have hX : 0 < X := by dsimp [X]; positivity
  have hrX := profile_r_le hq hr hm
  have h₁ := inner_s_sum_quad_le hGRH hX hb hH h8 hlo hrX (innerPrimes_props hP r X)
  have h₂ := inner_s_sum_quad_le_prefix hGRH hX hb hH h8 hlo hrX (innerPrimes_props hP r X)
  exact ⟨h₁.trans (sub_le_sub_left (le_max_right _ _) _), h₂⟩

theorem linearProfilePerQR_bound (hGRH : CitedPremises.UpstreamGRHPremise)
    {P : Finset ℕ} (hP : ∀ s ∈ P, s.Prime) {M rLo : ℝ} {q r : ℕ}
    (hM : 0 < M) (hq : 0 < q) (hr : 0 < r) (h8 : 8 ≤ rLo)
    (hlo : Real.exp rLo < (r : ℝ)) (hm : (q : ℝ) * r * r ≤ M) :
    let t := Real.log (M / ((q : ℝ) * r))
    linearProfilePerQR M P q r ≤ keptEnv true 0 t -
      Real.exp (-(2 * (t - rLo))) * normPrimePowerReal 1 rLo := by
  let X := M / ((q : ℝ) * r)
  have hX : 0 < X := by dsimp [X]; positivity
  exact inner_s_sum_lin_le hGRH hX h8 hlo (profile_r_le hq hr hm) (innerPrimes_props hP r X)

/-- The normalized kernel contribution for a fixed pair of outer primes. -/
def profileKernelRow (c : FiniteCellCert) (N : ℕ) (P : Finset ℕ) (q r : ℕ) : ℝ :=
  (1 / weightNormalizer c.mode (N : ℝ)) *
    ∑ s ∈ P.filter (fun s => r < s), swKernelMaj c N (q * r * s)

private theorem profile_product_cutoff {M : ℝ} {q r s : ℕ} (hq : 0 < q) (hr : 0 < r) :
    ((q * r * s : ℕ) : ℝ) ≤ M ↔ (s : ℝ) ≤ M / ((q : ℝ) * r) := by
  rw [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hr))]
  push_cast
  rw [mul_comm (s : ℝ)]

private theorem profileClippedSum (P : Finset ℕ) {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (M : ℝ) (f : ℕ → ℝ) :
    (∑ s ∈ P.filter (fun s => r < s), if ((q * r * s : ℕ) : ℝ) ≤ M then f s else 0) =
    ∑ s ∈ profileInnerPrimes P r (M / ((q : ℝ) * r)), f s := by
  simp only [profile_product_cutoff hq hr, profileInnerPrimes, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp_all

theorem quad_profileKernelRow_eq {c : FiniteCellCert} {N q r : ℕ} {b : ℝ}
    (P : Finset ℕ) (hmode : c.mode = .quad) (h4 : c.primeLogSteps = 4)
    (hN : 2 ≤ N) (hq : 0 < q) (hr : 0 < r) (hb : 0 < b) :
    profileKernelRow c N P q r = (6 * b) * (1 / ((q : ℝ) * r)) * quadProfilePerQR N b P q r := by
  let X := (N : ℝ) / ((q : ℝ) * r)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsum : (∑ s ∈ P.filter (fun s => r < s), swKernelMaj c N (q*r*s)) =
      ∑ s ∈ profileInnerPrimes P r X, quadMajorant 4 (Real.log (N : ℝ)) ((s : ℝ) / X) := by
    apply Eq.trans _ (profileClippedSum P hq hr (N : ℝ) (fun s => quadMajorant 4 (Real.log (N : ℝ)) ((s : ℝ) / X)))
    apply Finset.sum_congr rfl
    intro s hs
    have hspos : 0 < s := hr.trans (Finset.mem_filter.mp hs).2
    split_ifs with h
    · rw [swKernelMaj_quad_eq hmode hN (Nat.mul_pos (Nat.mul_pos hq hr) hspos) (by exact_mod_cast h), h4]
      congr 1
      dsimp only [X]
      push_cast
      field_simp
    · exact swKernelMaj_quad_eq_zero_of_gt hmode (by omega) (by exact_mod_cast (lt_of_not_ge h))
  unfold profileKernelRow quadProfilePerQR
  rw [hsum, hmode]
  dsimp only [weightNormalizer]
  change 1 / ((N : ℝ) / 6) * _ = 6 * b * (1 / ((q : ℝ) * r)) *
    (1 / (b * X) * _)
  rw [← mul_assoc]
  congr 1
  dsimp [X]
  field_simp

/-- The profile support parameter includes the smoothing expansion before applying the inner sum bound. -/
def profileLinearM (N i : ℕ) : ℝ := linearProfileScale i * (N : ℝ) * Real.exp (1 / 1000 : ℝ)

theorem linear_profileKernelRow_le {c : FiniteCellCert} {N q r : ℕ} (P : Finset ℕ)
    (hmode : c.mode = .linear) (hN : 2 ≤ N) (hq : 0 < q) (hr : 0 < r)
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ)) :
    profileKernelRow c N P q r ≤
      ∑ i ∈ Finset.range (c.primeLogSteps + 1),
        linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i *
        ((2 * Real.log (N : ℝ) * (profileLinearM N i / (N : ℝ)) ^ 2) *
        (1 / ((q : ℝ) * r)) * linearProfilePerQR (profileLinearM N i) P q r) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  unfold profileKernelRow
  rw [Finset.mul_sum]
  have h := Finset.sum_le_sum (s := P.filter (fun s => r < s)) (fun s hs =>
    swKernelMaj_linear_le_profile_sum hmode hN (Nat.mul_pos (Nat.mul_pos hq hr)
      (hr.trans (Finset.mem_filter.mp hs).2)) hK)
  simp only [one_div_mul_eq_div]
  refine h.trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum]
  apply le_of_eq
  congr 1
  rw [profileClippedSum P hq hr (linearProfileScale i * (N : ℝ) * Real.exp (1 / 1000 : ℝ))
    (fun s => (2 * Real.log (N : ℝ) / N) * (((q * r * s : ℕ) : ℝ) / N))]
  unfold linearProfilePerQR
  let X := profileLinearM N i / ((q : ℝ) * r)
  have hM : 0 < profileLinearM N i := mul_pos (mul_pos (linearProfileScale_pos i) hNR) (Real.exp_pos _)
  have hX : 0 < X := div_pos hM (mul_pos hqR hrR)
  change _ = _ * _ * (1 / X ^ 2 * ∑ s ∈ profileInnerPrimes P r X, (s : ℝ))
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only [X]
  push_cast
  field_simp

/-- All possible inner primes for the sharp one-medium and zero-medium sums. -/
def profileSharpPrimes (N : ℕ) (y : ℝ) : Finset ℕ :=
  (Finset.Ioc (Nat.floor (Real.exp y)) (2*N)).filter Nat.Prime

/-- Weighted sum over the first two primes. The second-prime set may depend on the first. -/
def profileOuterSum (Q : Finset ℕ) (R : ℕ → Finset ℕ) (w : ℕ → ℝ) (F : ℕ → ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q, w q * ∑ r ∈ R q, F q r

theorem sharpOneMedMass_eq_rows (c : FiniteCellCert) (N : ℕ) (zs lo hi y : ℝ) :
    let P := profileSharpPrimes N y
    sharpOneMedMass c N zs lo hi y = (1 / 2 : ℝ) *
      profileOuterSum (swAllSharpPrimes lo hi) (fun _ => P) (qRemoval zs) (profileKernelRow c N P) := by
  dsimp only
  unfold sharpOneMedMass profileOuterSum profileKernelRow profileSharpPrimes
  dsimp only
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [mul_left_comm, Finset.mul_sum]

theorem sharpZeroMedMass_eq_rows (c : FiniteCellCert) (N : ℕ) (y : ℝ) :
    let P := profileSharpPrimes N y
    sharpZeroMedMass c N y = profileOuterSum P (fun q => P.filter (fun r => q < r))
      (fun _ => 1) (profileKernelRow c N P) := by
  dsimp only
  unfold sharpZeroMedMass profileOuterSum profileKernelRow profileSharpPrimes
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [one_mul, Finset.mul_sum]

theorem profileOuterSum_const_mul (Q : Finset ℕ) (R : ℕ → Finset ℕ) (w : ℕ → ℝ)
    (F : ℕ → ℕ → ℝ) (a : ℝ) :
    profileOuterSum Q R w (fun q r => a * F q r) = a * profileOuterSum Q R w F := by
  unfold profileOuterSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.mul_sum, mul_left_comm]

theorem profileOuterSum_sum (Q : Finset ℕ) (R : ℕ → Finset ℕ) (w : ℕ → ℝ)
    (I : Finset ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    profileOuterSum Q R w (fun q r => ∑ i ∈ I, F i q r) =
    ∑ i ∈ I, profileOuterSum Q R w (F i) := by
  unfold profileOuterSum
  rw [Finset.sum_comm (s := I)]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm, Finset.mul_sum]

theorem quad_profileOuterSum_eq {c : FiniteCellCert} {N : ℕ} {b : ℝ} (P Q : Finset ℕ)
    (R : ℕ → Finset ℕ) (w : ℕ → ℝ) (hmode : c.mode = .quad) (h4 : c.primeLogSteps = 4)
    (hN : 2 ≤ N) (hb : 0 < b) (hq : ∀ q ∈ Q, 0 < q) (hr : ∀ q ∈ Q, ∀ r ∈ R q, 0 < r) :
    profileOuterSum Q R w (profileKernelRow c N P) = (6 * b) *
      profileOuterSum Q R w (fun q r => (1 / ((q : ℝ) * r)) * quadProfilePerQR N b P q r) := by
  rw [← profileOuterSum_const_mul]
  apply Finset.sum_congr rfl
  intro q hqQ
  congr 1
  apply Finset.sum_congr rfl
  intro r hrR
  simpa only [mul_assoc] using quad_profileKernelRow_eq P hmode h4 hN (hq q hqQ) (hr q hqQ r hrR) hb

theorem linear_profileOuterSum_le {c : FiniteCellCert} {N : ℕ} (P Q : Finset ℕ)
    (R : ℕ → Finset ℕ) (w : ℕ → ℝ) (hmode : c.mode = .linear)
    (hN : 2 ≤ N) (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (hq : ∀ q ∈ Q, 0 < q) (hr : ∀ q ∈ Q, ∀ r ∈ R q, 0 < r) (hw : ∀ q ∈ Q, 0 ≤ w q) :
    profileOuterSum Q R w (profileKernelRow c N P) ≤
      ∑ i ∈ Finset.range (c.primeLogSteps+1), (linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i *
        (2 * Real.log (N : ℝ) * (profileLinearM N i / (N : ℝ)) ^ 2)) *
        profileOuterSum Q R w (fun q r => (1 / ((q : ℝ) * r)) * linearProfilePerQR (profileLinearM N i) P q r) := by
  simp_rw [← profileOuterSum_const_mul]
  rw [← profileOuterSum_sum]
  apply Finset.sum_le_sum
  intro q hqQ
  apply mul_le_mul_of_nonneg_left _ (hw q hqQ)
  apply Finset.sum_le_sum
  intro r hrR
  simpa only [mul_assoc] using linear_profileKernelRow_le P hmode hN (hq q hqQ) (hr q hqQ r hrR) hK

/-- Exact odd-prime membership for positive bins away from the exceptional first bin. -/
theorem profileBin_iff {f j p : ℕ} (_hf : 0 < f) (hj : 2 ≤ j) :
    p ∈ swBinPrimes f j ↔ p.Prime ∧ 3 ≤ p ∧
      ((j - 1 : ℕ) : ℝ) / f < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ (j : ℝ) / f := by
  simp only [swBinPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    show ¬ j ≤ 1 by omega, ↓reduceIte]
  constructor
  · rintro ⟨hup,hp,hp3,hlo⟩
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    exact ⟨hp, hp3, (Real.lt_log_iff_exp_lt hp0).2 hlo,
      (Real.log_le_iff_le_exp hp0).2 <| (Nat.cast_le.mpr hup).trans (Nat.floor_le (Real.exp_pos _).le)⟩
  · rintro ⟨hp,hp3,hlo,hup⟩
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    exact ⟨Nat.le_floor ((Real.log_le_iff_le_exp hp0).1 hup), hp, hp3, (Real.lt_log_iff_exp_lt hp0).1 hlo⟩

def profileLogBin (f p : ℕ) : ℕ := ⌈Real.log (p : ℝ) * (f : ℝ)⌉₊

theorem profileLogBin_mem {f p : ℕ} (hf : 0 < f) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hj : 2 ≤ profileLogBin f p) : p ∈ swBinPrimes f (profileLogBin f p) := by
  apply (profileBin_iff hf hj).2
  have hfR : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  refine ⟨hp, hp3, (div_lt_iff₀ hfR).2 ?_, (le_div_iff₀ hfR).2 (Nat.le_ceil _)⟩
  apply Nat.lt_ceil.1
  change profileLogBin f p - 1 < profileLogBin f p
  omega

private theorem sum_union_le_of_nonneg (A B : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ A ∪ B, w x ≤ (∑ x ∈ A, w x) + ∑ x ∈ B, w x := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hw x)

private theorem sum_cover_le {A D K : Finset ℕ} (B : ℕ → Finset ℕ) (w : ℕ → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hcover : ∀ x ∈ A, w x ≠ 0 → x ∈ D ∨ ∃ k ∈ K, x ∈ B k) :
    ∑ x ∈ A, w x ≤ (∑ x ∈ D, w x) + ∑ k ∈ K, ∑ x ∈ B k, w x := by
  classical
  have hsub : A.filter (fun x => w x ≠ 0) ⊆ D ∪ K.biUnion B := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨ha, hn⟩
    exact Finset.mem_union.mpr ((hcover x ha hn).imp id Finset.mem_biUnion.mpr)
  have huni : ∀ U : Finset ℕ, ∑ x ∈ U.biUnion B, w x ≤ ∑ k ∈ U, ∑ x ∈ B k, w x := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert k U h ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert h]
      exact (sum_union_le_of_nonneg _ _ w hw).trans (add_le_add (le_refl _) ih)
  rw [← Finset.sum_filter_ne_zero A]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hw x).trans
    ((sum_union_le_of_nonneg _ _ w hw).trans (add_le_add (le_refl _) (huni K)))

/-- The exact last r-bin used by the checker is an upper rounding of half the remaining logarithmic budget. -/
theorem profileKmax_upper {fQ fR j : ℕ} {b : RatQ} (hfQ : 0 < fQ) (hfR : 0 < fR) (hb : b.WF)
    (hn : 0 < b.num * (fQ : ℤ) - (((j-1)*b.den : ℕ) : ℤ)) :
    let n := (b.num * (fQ : ℤ) - (((j-1)*b.den : ℕ) : ℤ)).toNat
    let kmax := (n*fR-1)/(2*(b.den*fQ)) + 1
    b.val - ((j-1 : ℕ) : ℝ)/fQ ≤ 2 * ((kmax : ℝ)/fR) := by
  intro n kmax
  have hnN : 0 < n := by dsimp [n]; omega
  have hd : 0 < 2*(b.den*fQ) := Nat.mul_pos (by decide) (Nat.mul_pos hb hfQ)
  have hUp : n*fR ≤ (2*(b.den*fQ))*kmax := by
    have h := Nat.lt_mul_div_succ (n*fR-1) hd
    have := Nat.mul_pos hnN hfR
    dsimp [kmax]
    omega
  have hcast : (n : ℝ) = (b.num : ℝ)*fQ - ((j-1 : ℕ) : ℝ)*b.den := by
    have hEq : (n : ℤ) = b.num * (fQ : ℤ) - (((j-1)*b.den : ℕ) : ℤ) := Int.toNat_of_nonneg hn.le
    exact_mod_cast hEq
  have hD : (0 : ℝ) < b.den := Nat.cast_pos.mpr hb
  have hF : (0 : ℝ) < fQ := Nat.cast_pos.mpr hfQ
  have hR : (0 : ℝ) < fR := Nat.cast_pos.mpr hfR
  have hUpR : (n : ℝ)*fR ≤ (2*((b.den : ℝ)*fQ))*kmax := by exact_mod_cast hUp
  unfold RatQ.val
  rw [hcast] at hUpR
  field_simp
  nlinarith only [hUpR]

def profileRStart (fQ fR j yf yfR : ℕ) : ℕ :=
  if j ≤ yf then yfR+1 else max (yfR+1) ((j*fR)/fQ+1)

def profileRDomain (N : ℕ) (y : ℝ) (q j yf : ℕ) : Finset ℕ :=
  if j ≤ yf then profileSharpPrimes N y else (profileSharpPrimes N y).filter (fun r => q < r)

def profileDiagDomain (fQ j yf q : ℕ) : Finset ℕ :=
  if j ≤ yf then ∅ else (swBinPrimes fQ j).filter (fun r => q < r)

/-- A supported pair either stays in its diagonal q-bin or lies in the r-bin range traversed by the checker. -/
theorem profileBin_pair_cover {N fQ fR j yf yfR q r kmax : ℕ} {b M y : ℝ}
    (hfQ : 0 < fQ) (hfR : 0 < fR) (hj : 2 ≤ j) (hyf : 1 ≤ yfR)
    (hy : (yfR : ℝ)/fR = y) (hy8 : 8 ≤ y) (hb : Real.log M ≤ b)
    (hmax : b - ((j-1 : ℕ) : ℝ)/fQ ≤ 2*((kmax : ℝ)/fR))
    (hq : q ∈ swBinPrimes fQ j) (hr : r ∈ profileRDomain N y q j yf)
    (hs : (q : ℝ)*r*r ≤ M) :
    r ∈ profileDiagDomain fQ j yf q ∨
      ∃ m ∈ Finset.Icc (profileRStart fQ fR j yf yfR) kmax, r ∈ swBinPrimes fR m := by
  have hqB := (profileBin_iff hfQ hj).1 hq
  have hrP : r ∈ profileSharpPrimes N y := by
    by_cases hm : j ≤ yf
    · simpa only [profileRDomain, hm, ↓reduceIte] using hr
    · exact (Finset.mem_filter.mp (by simpa only [profileRDomain, hm, ↓reduceIte] using hr :
        r ∈ (profileSharpPrimes N y).filter (fun r => q < r))).1
  have hrS := Finset.mem_filter.mp hrP
  have hrp : r.Prime := hrS.2
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hrp.pos
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hqB.1.pos
  have hR : (0 : ℝ) < fR := Nat.cast_pos.mpr hfR
  have hQ : (0 : ℝ) < fQ := Nat.cast_pos.mpr hfQ
  have hre : Real.exp y < (r : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hrS.1).1
  have hrl : y < Real.log (r : ℝ) := (Real.lt_log_iff_exp_lt hr0).2 hre
  have hr3 : 3 ≤ r := by
    have ha := Real.add_one_le_exp y
    have hx : (2 : ℝ) < r := by linarith only [hre, ha, hy8]
    exact_mod_cast hx
  let m := profileLogBin fR r
  have him : yfR < m := by
    apply Nat.lt_ceil.2
    rw [← div_lt_iff₀ hR, hy]
    exact hrl
  have hrbin := profileLogBin_mem hfR hrp hr3 (show 2 ≤ m by omega)
  have hup : m ≤ kmax := by
    have hlog := (Real.log_le_log (mul_pos (mul_pos hq0 hr0) hr0) hs).trans hb
    rw [Real.log_mul (mul_pos hq0 hr0).ne' hr0.ne', Real.log_mul hq0.ne' hr0.ne'] at hlog
    apply Nat.ceil_le.2
    rw [← le_div_iff₀ hR]
    linarith only [hlog, hqB.2.2.1, hmax]
  by_cases hm : j ≤ yf
  · right
    refine ⟨m, Finset.mem_Icc.mpr ⟨?_, hup⟩, hrbin⟩
    simpa only [profileRStart, hm, ↓reduceIte] using (show yfR+1 ≤ m by omega)
  · have hqr : q < r := (Finset.mem_filter.mp (by simpa only [profileRDomain, hm, ↓reduceIte] using hr :
        r ∈ (profileSharpPrimes N y).filter (fun r => q < r))).2
    by_cases he : Real.log (r : ℝ) ≤ (j : ℝ)/fQ
    · left
      simp only [profileDiagDomain, hm, ↓reduceIte, Finset.mem_filter]
      exact ⟨(profileBin_iff hfQ hj).2 ⟨hrp, hr3, hqB.2.2.1.trans
        (Real.log_lt_log hq0 (Nat.cast_lt.mpr hqr)), he⟩, hqr⟩
    · right
      have hlo : (j*fR)/fQ < m := by
        apply Nat.lt_ceil.2
        have hfloor := floorDivN_le (j*fR) hfQ
        push_cast at hfloor
        have he' := mul_lt_mul_of_pos_right (lt_of_not_ge he) hR
        exact hfloor.trans_lt (by rwa [div_mul_eq_mul_div] at he')
      refine ⟨m, Finset.mem_Icc.mpr ⟨?_, hup⟩, hrbin⟩
      simpa only [profileRStart, hm, ↓reduceIte, max_le_iff] using And.intro (show yfR+1 ≤ m by omega) (show (j*fR)/fQ+1 ≤ m by omega)

/-- One q-bin of the sharp mass, split into exactly the diagonal and off-diagonal sums bounded by
    `diagS_sound` and `offS_sound`. The sets may overlap when the grids differ. -/
theorem profileBin_mass_le_diag_add_off {N fQ fR j yf yfR kmax : ℕ} {b M y : ℝ}
    (hfQ : 0 < fQ) (hfR : 0 < fR) (hj : 2 ≤ j) (hyf : 1 ≤ yfR)
    (hy : (yfR : ℝ)/fR = y) (hy8 : 8 ≤ y) (hb : Real.log M ≤ b)
    (hmax : b - ((j-1 : ℕ) : ℝ)/fQ ≤ 2*((kmax : ℝ)/fR))
    (w : ℕ → ℕ → ℝ) (hw : ∀ q r, 0 ≤ w q r)
    (hs : ∀ q ∈ swBinPrimes fQ j, ∀ r ∈ profileRDomain N y q j yf,
      M < (q : ℝ)*r*r → w q r = 0) :
    (∑ q ∈ swBinPrimes fQ j, ∑ r ∈ profileRDomain N y q j yf, w q r) ≤
    (if j ≤ yf then 0 else ∑ q ∈ swBinPrimes fQ j, ∑ r ∈ (swBinPrimes fQ j).filter (fun r => q<r), w q r) +
    ∑ q ∈ swBinPrimes fQ j, ∑ m ∈ Finset.Icc (profileRStart fQ fR j yf yfR) kmax, ∑ r ∈ swBinPrimes fR m, w q r := by
  have H := Finset.sum_le_sum (s := swBinPrimes fQ j) (fun q hq => sum_cover_le
    (A := profileRDomain N y q j yf) (D := profileDiagDomain fQ j yf q)
    (K := Finset.Icc (profileRStart fQ fR j yf yfR) kmax) (swBinPrimes fR) (w q) (hw q)
    (fun r hr hn => profileBin_pair_cover hfQ hfR hj hyf hy hy8 hb hmax hq hr
      (le_of_not_gt (fun h => hn (hs q hq r hr h)))))
  rw [Finset.sum_add_distrib] at H
  by_cases hm : j ≤ yf <;> simpa [profileDiagDomain, hm] using H

theorem profileBin_mass_eq_zero_of_bSub {N f j yf : ℕ} {M y : ℝ} {b : RatQ}
    (hf : 0 < f) (hj : 2 ≤ j) (hb : b.WF) (hMb : Real.log M ≤ b.val)
    (hn : b.num * (f : ℤ) - (((j-1)*b.den : ℕ) : ℤ) ≤ 0)
    (w : ℕ → ℕ → ℝ) (hs : ∀ q ∈ swBinPrimes f j, ∀ r ∈ profileRDomain N y q j yf,
      M < (q : ℝ)*r*r → w q r = 0) :
    (∑ q ∈ swBinPrimes f j, ∑ r ∈ profileRDomain N y q j yf, w q r) = 0 := by
  apply Finset.sum_eq_zero
  intro q hq
  apply Finset.sum_eq_zero
  intro r hr
  apply hs q hq r hr
  have hp := (profileBin_iff hf hj).1 hq
  have hrP : r ∈ profileSharpPrimes N y := by
    by_cases hm : j ≤ yf
    · simpa only [profileRDomain, hm, ↓reduceIte] using hr
    · exact (Finset.mem_filter.mp (by simpa only [profileRDomain, hm, ↓reduceIte] using hr :
        r ∈ (profileSharpPrimes N y).filter (fun r => q<r))).1
  have hrp : r.Prime := (Finset.mem_filter.mp hrP).2
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hrp.one_lt.le
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hp.1.pos
  have hbound : b.val ≤ ((j-1 : ℕ) : ℝ)/f := by
    unfold RatQ.val
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hf)]
    exact_mod_cast (show b.num * (f : ℤ) ≤ (((j-1)*b.den : ℕ) : ℤ) by omega)
  by_cases hM : 0 < M
  · have hMq := (Real.log_lt_log_iff hM hq0).1 ((hMb.trans hbound).trans_lt hp.2.2.1)
    exact hMq.trans_le ((le_mul_of_one_le_right hq0.le hr1).trans
      (le_mul_of_one_le_right (mul_nonneg hq0.le (Nat.cast_nonneg _)) hr1))
  · exact (le_of_not_gt hM).trans_lt (by positivity)

private theorem sum_by_log_bins {Q : Finset ℕ} {f lo hi : ℕ} (hf : 0 < f) (hlo : 1 ≤ lo)
    (w : ℕ → ℝ) (hw : ∀ q, 0 ≤ w q) (hQ : ∀ q ∈ Q, w q ≠ 0 → q.Prime ∧ 3 ≤ q ∧
      (lo : ℝ)/f < Real.log (q : ℝ) ∧ Real.log (q : ℝ) ≤ (hi : ℝ)/f) :
    ∑ q ∈ Q, w q ≤ ∑ j ∈ Finset.Icc (lo+1) hi, ∑ q ∈ swBinPrimes f j, w q := by
  have hfR : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have h := sum_cover_le (A := Q) (D := ∅) (K := Finset.Icc (lo+1) hi) (swBinPrimes f) w hw (by
    intro q hq hn
    right
    obtain ⟨hp, hp3, hlow, hupp⟩ := hQ q hq hn
    let j := profileLogBin f q
    have hjl : lo < j := Nat.lt_ceil.2 ((div_lt_iff₀ hfR).1 hlow)
    have hju : j ≤ hi := Nat.ceil_le.2 ((le_div_iff₀ hfR).1 hupp)
    exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, hju⟩, profileLogBin_mem hf hp hp3 (by omega : 2 ≤ j)⟩)
  simpa only [Finset.sum_empty, zero_add] using h

theorem profileOneMedium_qbins {f fq lq : ℕ} {lo hi : ℝ}
    (hf : 0 < f) (hfq : 1 ≤ fq) (hlo : (fq : ℝ)/f ≤ lo) (hlo4 : 4 ≤ lo) (hhi : hi ≤ (lq : ℝ)/f)
    (w : ℕ → ℝ) (hw : ∀ q, 0 ≤ w q) :
    ∑ q ∈ swAllSharpPrimes lo hi, w q ≤ ∑ j ∈ Finset.Icc (fq+1) lq, ∑ q ∈ swBinPrimes f j, w q := by
  apply sum_by_log_bins hf hfq w hw
  intro q hq _
  have hs := Finset.mem_filter.mp hq
  have hp : q.Prime := hs.2
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hp.pos
  have hl := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hs.1).1
  have hu := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hs.1).2).trans (Nat.floor_le (Real.exp_pos _).le)
  have hq3 : 3 ≤ q := by
    have := Real.add_one_le_exp lo
    exact_mod_cast (show (2 : ℝ) < q by linarith)
  exact ⟨hp,hq3,hlo.trans_lt ((Real.lt_log_iff_exp_lt hq0).2 hl), ((Real.log_le_iff_le_exp hq0).2 hu).trans hhi⟩

theorem profileZeroMedium_qbins {N f yf last : ℕ} {M y : ℝ}
    (hf : 0 < f) (hyf : 1 ≤ yf) (hy : (yf : ℝ)/f = y) (hy8 : 8 ≤ y)
    (hM : 0 < M) (hLast : Real.log M ≤ 3*((last : ℝ)/f))
    (w : ℕ → ℕ → ℝ) (hw : ∀ q r, 0 ≤ w q r) (hs : ∀ (q r : ℕ), q.Prime → r.Prime →
      M < (q : ℝ)*r*r → w q r = 0) :
    (∑ q ∈ profileSharpPrimes N y, ∑ r ∈ (profileSharpPrimes N y).filter (fun r => q < r), w q r) ≤
    ∑ j ∈ Finset.Icc (yf+1) last, ∑ q ∈ swBinPrimes f j, ∑ r ∈ profileRDomain N y q j yf, w q r := by
  let W := fun q => ∑ r ∈ (profileSharpPrimes N y).filter (fun r => q<r), w q r
  have hW (q : ℕ) : 0 ≤ W q := Finset.sum_nonneg fun r _ => hw q r
  have H := sum_by_log_bins (Q := profileSharpPrimes N y) (hi := last) hf hyf W hW (by
    intro q hq hn
    have hq' := Finset.mem_filter.mp hq
    have hp : q.Prime := hq'.2
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hp.pos
    have hl := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hq'.1).1
    have hq3 : 3 ≤ q := by
      have := Real.add_one_le_exp y
      exact_mod_cast (show (2 : ℝ) < q by linarith)
    refine ⟨hp,hq3,hy ▸ (Real.lt_log_iff_exp_lt hq0).2 hl, ?_⟩
    by_contra! hbig
    apply hn
    apply Finset.sum_eq_zero
    intro r hr
    have hrp : r.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    have hqr : (q : ℝ) < r := Nat.cast_lt.mpr (Finset.mem_filter.mp hr).2
    have hlog := Real.log_lt_log hq0 hqr
    have hh : Real.log M < Real.log ((q : ℝ)*r*r) := by
      rw [Real.log_mul (mul_pos hq0 (hq0.trans hqr)).ne' (hq0.trans hqr).ne', Real.log_mul hq0.ne' (hq0.trans hqr).ne']
      linarith only [hLast, hbig, hlog]
    exact hs q r hp hrp ((Real.log_lt_log_iff hM (mul_pos (mul_pos hq0 (hq0.trans hqr)) (hq0.trans hqr))).1 hh))
  refine H.trans_eq (Finset.sum_congr rfl fun j hj => ?_)
  have hn : ¬ j ≤ yf := by have := (Finset.mem_Icc.mp hj).1; omega
  simp only [profileRDomain, hn, ↓reduceIte, W]

/-- Coercion of a nonnegative rational numerator into an ordinary integer upper-bound calculation. -/
private theorem profile_num_toNat {v : RatQ} (hv : v.WF) (h0 : 0 ≤ v.val) :
    (v.num.toNat : ℝ) = (v.num : ℝ) := by
  have hd : (0 : ℝ) < v.den := Nat.cast_pos.mpr hv
  have hin : (0 : ℝ) ≤ v.num := by simpa only [zero_mul] using (le_div_iff₀ hd).mp (show 0 ≤ (v.num : ℝ)/v.den from h0)
  have hi : (0 : ℤ) ≤ v.num := by exact_mod_cast hin
  exact_mod_cast Int.toNat_of_nonneg hi

theorem profileLastQ_upper {f : ℕ} {b : RatQ} (hf : 0 < f) (hb : b.WF) (hb0 : 0 ≤ b.val) :
    b.val ≤ 3 * (((b.num.toNat*f/(3*b.den)+1 : ℕ) : ℝ)/f) := by
  have hF : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have hD : (0 : ℝ) < b.den := Nat.cast_pos.mpr hb
  let last := b.num.toNat*f/(3*b.den)+1
  have hL : b.num.toNat*f ≤ 3*b.den*last := (Nat.lt_mul_div_succ _ (Nat.mul_pos (by decide) hb)).le
  have hR : (b.num.toNat : ℝ)*f ≤ 3*(b.den : ℝ)*last := by exact_mod_cast hL
  rw [profile_num_toNat hb hb0] at hR
  change (b.num : ℝ)/b.den ≤ 3*((last : ℝ)/f)
  field_simp
  linarith only [hR]

theorem profileSpan_round {f yf : ℕ} {lo hi : RatQ} (hf : 0 < f)
    (hlo : lo.WF) (hhi : hi.WF) (h4 : 4 ≤ lo.val) (hh : 0 ≤ hi.val) (hy : hi.val ≤ (yf : ℝ)/f) :
    let fq := (lo.num.toNat*f)/lo.den
    let lq := min yf ((hi.num.toNat*f+hi.den-1)/hi.den)
    1 ≤ fq ∧ (fq : ℝ)/f ≤ lo.val ∧ hi.val ≤ (lq : ℝ)/f := by
  intro fq lq
  have hF : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have hD : (0 : ℝ) < lo.den := Nat.cast_pos.mpr hlo
  have hiD : (0 : ℝ) < hi.den := Nat.cast_pos.mpr hhi
  have h0 : 0 ≤ lo.val := by linarith
  have hloC := profile_num_toNat hlo h0
  have hhiC := profile_num_toNat hhi hh
  have hA := floorDivN_le (lo.num.toNat*f) hlo
  have hB := le_ceilDivN (hi.num.toNat*f) hhi
  push_cast at hA hB
  rw [hloC] at hA
  rw [hhiC] at hB
  have hnum : lo.den ≤ lo.num.toNat := by
    unfold RatQ.val at h4
    have hlt := (le_div_iff₀ hD).mp h4
    have hhR : (lo.den : ℝ) ≤ lo.num.toNat := by rw [hloC]; linarith
    exact_mod_cast hhR
  refine ⟨(Nat.le_div_iff_mul_le hlo).2 (by simpa using hnum.trans (Nat.le_mul_of_pos_right _ hf)), ?_, ?_⟩
  · apply (div_le_iff₀ hF).2
    change (fq : ℝ) ≤ ((lo.num : ℝ)/lo.den)*f
    rw [div_mul_eq_mul_div]
    exact hA
  · change hi.val ≤ ((min yf (ceilDivN (hi.num.toNat*f) hi.den) : ℕ) : ℝ)/f
    rw [Nat.cast_min, ← min_div_div_right hF.le]
    refine le_min hy ((le_div_iff₀ hF).2 ?_)
    change (hi.num : ℝ)/hi.den*f ≤ _
    rw [div_mul_eq_mul_div]
    exact hB

/-- Linear functional on normalized contributions of pairs, using precisely the group's sharp span. -/
def profileGroupRows (k : ℕ) (c : FiniteCellCert) (g : SwitchGroupCert) (N : ℕ) (zs : ℝ)
    (F : ℕ → ℕ → ℝ) : ℝ :=
  let yQ : RatQ := ⟨c.yBin,c.stepInv⟩
  let span := groupQSpan k yQ g
  let P := profileSharpPrimes N yQ.val
  (if span.1 then (1/2 : ℝ)*profileOuterSum (swAllSharpPrimes span.2.1.val span.2.2.1.val)
    (fun _ => P) (qRemoval zs) F else 0) +
  (if span.2.2.2.1 then profileOuterSum P (fun q => P.filter (fun r => q<r)) (fun _ => 1) F else 0)

theorem groupSharpCentreMass_eq_rows (k : ℕ) (c : FiniteCellCert) (g : SwitchGroupCert) (N : ℕ) (zs : ℝ) :
    groupSharpCentreMass k c g N zs = profileGroupRows k c g N zs
      (profileKernelRow c N (profileSharpPrimes N (⟨c.yBin,c.stepInv⟩ : RatQ).val)) := by
  simp only [groupSharpCentreMass, profileGroupRows, sharpOneMedMass_eq_rows, sharpZeroMedMass_eq_rows]

private theorem profile_qRemoval_nonneg (zs : ℝ) {q : ℕ} (hp : q.Prime) : 0 ≤ qRemoval zs q := by
  by_cases h3 : 3 ≤ q
  · exact qRemoval_nonneg zs h3
  · have h2 : q = 2 := by have := hp.two_le; omega
    simp [qRemoval, h2, apply_ite]

theorem profileGroupRows_mono (k : ℕ) (c : FiniteCellCert) (g : SwitchGroupCert) (N : ℕ) (zs : ℝ)
    {F G : ℕ → ℕ → ℝ} (h : ∀ q r, q.Prime → r.Prime → F q r ≤ G q r) :
    profileGroupRows k c g N zs F ≤ profileGroupRows k c g N zs G := by
  unfold profileGroupRows
  dsimp only
  apply add_le_add
  · split <;> try rfl
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro q hq
    have hp : q.Prime := (Finset.mem_filter.mp hq).2
    apply mul_le_mul_of_nonneg_left _ (profile_qRemoval_nonneg zs hp)
    apply Finset.sum_le_sum
    intro r hr
    exact h q r hp (Finset.mem_filter.mp hr).2
  · split <;> try rfl
    apply Finset.sum_le_sum
    intro q hq
    simp only [one_mul]
    apply Finset.sum_le_sum
    intro r hr
    exact h q r (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2

theorem profileGroupRows_const_mul (k : ℕ) (c : FiniteCellCert) (g : SwitchGroupCert) (N : ℕ)
    (zs a : ℝ) (F : ℕ → ℕ → ℝ) :
    profileGroupRows k c g N zs (fun q r => a*F q r) = a*profileGroupRows k c g N zs F := by
  simp only [profileGroupRows, profileOuterSum_const_mul]
  split <;> split <;> ring

theorem profileGroupRows_sum (k : ℕ) (c : FiniteCellCert) (g : SwitchGroupCert) (N : ℕ)
    (zs : ℝ) (I : Finset ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    profileGroupRows k c g N zs (fun q r => ∑ i ∈ I, F i q r) =
    ∑ i ∈ I, profileGroupRows k c g N zs (F i) := by
  simp only [profileGroupRows, profileOuterSum_sum]
  split <;> split <;> simp [Finset.mul_sum, Finset.sum_add_distrib, *]

theorem quad_groupSharpCentreMass_eq {c : FiniteCellCert} {N : ℕ} {b : ℝ}
    (k : ℕ) (g : SwitchGroupCert) (zs : ℝ) (hm : c.mode = .quad) (h4 : c.primeLogSteps = 4)
    (hN : 2 ≤ N) (hb : 0 < b) :
    let P := profileSharpPrimes N (⟨c.yBin,c.stepInv⟩ : RatQ).val
    groupSharpCentreMass k c g N zs = (6*b)*profileGroupRows k c g N zs
      (fun q r => (1 / ((q : ℝ)*r))*quadProfilePerQR N b P q r) := by
  intro P
  rw [groupSharpCentreMass_eq_rows, ← profileGroupRows_const_mul]
  apply le_antisymm <;> apply profileGroupRows_mono <;> intro q r hq hr
  · simpa only [mul_assoc] using (quad_profileKernelRow_eq P hm h4 hN hq.pos hr.pos hb).le
  · simpa only [mul_assoc] using (quad_profileKernelRow_eq P hm h4 hN hq.pos hr.pos hb).ge

theorem linear_groupSharpCentreMass_le {c : FiniteCellCert} {N : ℕ}
    (k : ℕ) (g : SwitchGroupCert) (zs : ℝ) (hm : c.mode = .linear)
    (hN : 2 ≤ N) (hK : (c.primeLogSteps : ℝ)*Real.log 2 ≤ Real.log (N : ℝ)) :
    let P := profileSharpPrimes N (⟨c.yBin,c.stepInv⟩ : RatQ).val
    groupSharpCentreMass k c g N zs ≤
      ∑ i ∈ Finset.range (c.primeLogSteps+1), (linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i *
        (2 * Real.log (N : ℝ) * (profileLinearM N i / (N : ℝ)) ^ 2)) *
        profileGroupRows k c g N zs (fun q r => (1 / ((q : ℝ)*r))*linearProfilePerQR (profileLinearM N i) P q r) := by
  intro P
  rw [groupSharpCentreMass_eq_rows]
  simp_rw [← profileGroupRows_const_mul]
  rw [← profileGroupRows_sum]
  apply profileGroupRows_mono
  intro q r hq hr
  simpa only [mul_assoc] using linear_profileKernelRow_le P hm hN hq.pos hr.pos hK

end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
