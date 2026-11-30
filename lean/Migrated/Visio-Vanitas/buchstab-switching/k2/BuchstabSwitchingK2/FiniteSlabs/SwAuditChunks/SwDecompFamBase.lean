import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwDecompSpectral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Switched Family Remainder Bounds: Shared Helpers, `.single` & `.double` (`SwDecompFamBase.lean`)

Layer 4a of the switched analytic decomposition bridge:
1. Exact normalized family remainder scalar `famRemReal` and its exact connection to
   `(swMellinNorm c N Z / P_R E_h N) * (X * V_N(Z))`.
2. Shared Cauchy-Schwarz, Minkowski (`L²` triangle), coprime `Q`-filtering, `QrEntryValid`
   extraction, and `GroupMomValid` + `P_R` deletion-contraction moment bundles.
3. Complete `FamilyAnalyticHyp` constructors for `.single` and `.double` families.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators Classical Topology
open Complex MeasureTheory Set Filter

noncomputable section

/-! ## Section 1: Family Remainder Scalar & `SwSieveTH` Bundle -/

/-- Exact normalized nonprincipal remainder scalar for one family `f`, matching
    `swNorm = swMellinNorm c N Z / P_R E_h N`. -/
def famRemReal (k : ℕ) (c : FiniteCellCert) (T H : List (ℕ × ℕ)) (cap N : ℕ)
    (sp : QrCertSpec) (f : FamilyWitness) : ℝ :=
  let T_N := T.filter (fun l => decide (¬ l.1 ∣ N))
  let H_N := H.filter (fun l => decide (¬ l.1 ∣ N))
  let E_h := (H.map Prod.fst).toFinset
  (1 / (fwFacDen f : ℝ)) * P_R E_h N *
    ((1 / (2 * Real.pi)) * ∫ t : ℝ, famSpecIntegrand k c T_N H_N cap N sp f t)

/-- Bundled tail/head sieve invariants for a group `g` in cell `c`. -/
structure SwSieveTH (c : FiniteCellCert) (g : SwitchGroupCert) (T H : List (ℕ × ℕ)) : Prop where
  T_eq : T = swCanonicalTail c.stepInv c.swFoldPrime ((g.cap - 1) / 3)
  H_eq : H = (headBlockFor c.stepInv c.swFoldPrime).reverse
  Et_pr : ∀ l ∈ T, l.1.Prime ∧ 3 ≤ l.1 ∧
    (l.1 : ℝ) ≤ Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))
  Eh_pr : ∀ l ∈ H, l.1.Prime ∧ 3 ≤ l.1 ∧
    (l.1 : ℝ) ≤ Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))
  disj_TH : ∀ a ∈ T, ∀ b ∈ H, a.1 ≠ b.1
  nd_TH : ((T ++ H).map Prod.fst).Nodup
  T_log : ∀ ℓ ∈ (T.map Prod.fst).toFinset,
    Real.log (ℓ : ℝ) ≤ (((T.lookup ℓ).getD 0 : ℕ) : ℝ) / (c.stepInv : ℝ)
  H_log : ∀ ℓ ∈ (H.map Prod.fst).toFinset,
    Real.log (ℓ : ℝ) ≤ ((headCostOf H.reverse ℓ : ℕ) : ℝ) / (c.stepInv : ℝ)
  TH_log_elem : ∀ x ∈ T ++ H, Real.log (x.1 : ℝ) ≤ (x.2 : ℝ) / (c.stepInv : ℝ)

theorem famSpecIntegrand_nonneg (k : ℕ) (c : FiniteCellCert) (T_N H_N : List (ℕ × ℕ))
    (cap N : ℕ) (sp : QrCertSpec) (f : FamilyWitness) (t : ℝ) :
    0 ≤ famSpecIntegrand k c T_N H_N cap N sp f t := by
  unfold famSpecIntegrand
  refine mul_nonneg (swMellinKerNorm_nonneg c.mode t) (Finset.sum_nonneg fun _ _ => ?_)
  refine mul_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by unfold famCharTripleNorm; positivity)

theorem famRemReal_nonneg {k : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert} {T H : List (ℕ × ℕ)}
    (hTH : SwSieveTH c g T H) (N : ℕ) (sp : QrCertSpec) (f : FamilyWitness) :
    0 ≤ famRemReal k c T H g.cap N sp f := by
  unfold famRemReal
  dsimp only
  set T_N := T.filter (fun l => decide (¬ l.1 ∣ N))
  set H_N := H.filter (fun l => decide (¬ l.1 ∣ N))
  have hEh3 : ∀ p ∈ (H.map Prod.fst).toFinset, 3 ≤ p := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact (hTH.Eh_pr x hx).2.1
  have hPR : 0 ≤ P_R (H.map Prod.fst).toFinset N := (P_R_pos hEh3 N).le
  have hint : 0 ≤ ∫ t : ℝ, famSpecIntegrand k c T_N H_N g.cap N sp f t :=
    integral_nonneg fun t => famSpecIntegrand_nonneg k c T_N H_N g.cap N sp f t
  positivity

theorem nonprinc_term_le_swNorm_mul_famRemReal {k N : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    {T H : List (ℕ × ℕ)} {sp : QrCertSpec} {f : FamilyWitness}
    (heven : Even N) (hN2 : 2 ≤ N)
    (hH_lt : c.mode = .quad → harmonicSum c.primeLogSteps < Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (hTH : SwSieveTH c g T H) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    let T_N := T.filter (fun l => decide (¬ l.1 ∣ N))
    let H_N := H.filter (fun l => decide (¬ l.1 ∣ N))
    let E_h := (H.map Prod.fst).toFinset
    (Real.log (N : ℝ) / (fwFacDen f : ℝ)) * ‖famNonPrincSum k c T_N H_N g.cap N sp f‖ ≤
      (swMellinNorm c N Z / P_R E_h N) * (weightNormalizer c.mode (N : ℝ) * sieveVolume N Z) *
        famRemReal k c T H g.cap N sp f := by
  intro Z T_N H_N E_h
  have hN_pos : 0 < N := by lia
  have hL_nn : 0 ≤ Real.log (N : ℝ) := (Real.log_pos (by exact_mod_cast (by lia : 1 < N))).le
  have hEh3 : ∀ p ∈ E_h, 3 ≤ p := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact (hTH.Eh_pr x hx).2.1
  have hPR : 0 < P_R E_h N := P_R_pos hEh3 N
  have hnorm_fac := norm_famNonPrincSum_le_integral (k := k) (c := c) (T_N := T_N) (H_N := H_N)
    (cap := g.cap) (N := N) (sp := sp) (f := f) hN2 hH_lt hK
  rw [swMellinNorm_div_PR_mul_normalizer c heven hN_pos hEh3]
  unfold famRemReal
  calc (Real.log (N : ℝ) / (fwFacDen f : ℝ)) * ‖famNonPrincSum k c T_N H_N g.cap N sp f‖
      ≤ (Real.log (N : ℝ) / (fwFacDen f : ℝ)) *
          (Real.sqrt (N : ℝ) * swMellinPref c N *
            ((1 / (2 * Real.pi)) * ∫ t : ℝ, famSpecIntegrand k c T_N H_N g.cap N sp f t)) :=
        mul_le_mul_of_nonneg_left hnorm_fac (div_nonneg hL_nn (Nat.cast_nonneg _))
    _ = ((Real.log (N : ℝ) * Real.sqrt (N : ℝ) * swMellinPref c N) / P_R E_h N) *
          ((1 / (fwFacDen f : ℝ)) * P_R E_h N *
            ((1 / (2 * Real.pi)) * ∫ t : ℝ, famSpecIntegrand k c T_N H_N g.cap N sp f t)) := by
        field_simp [hPR.ne']

/-! ## Section 2: Cauchy-Schwarz, Minkowski, Coprime Filtering & Moment Helpers -/

theorem finset_cauchy_schwarz_sqrt {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) :
    ∑ i ∈ S, a i * b i ≤ Real.sqrt (∑ i ∈ S, a i ^ 2) * Real.sqrt (∑ i ∈ S, b i ^ 2) := by
  have hsum_nn : 0 ≤ ∑ i ∈ S, a i * b i := Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (hb i hi)
  have ha2 : 0 ≤ ∑ i ∈ S, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb2 : 0 ≤ ∑ i ∈ S, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul ha2, Real.le_sqrt hsum_nn (mul_nonneg ha2 hb2)]
  exact Finset.sum_mul_sq_le_sq_mul_sq S a b

theorem finset_minkowski_add_sqrt {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) :
    Real.sqrt (∑ i ∈ S, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ S, a i ^ 2) + Real.sqrt (∑ i ∈ S, b i ^ 2) := by
  have hA : 0 ≤ ∑ i ∈ S, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∑ i ∈ S, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hexp : ∑ i ∈ S, (a i + b i) ^ 2 =
      (∑ i ∈ S, a i ^ 2) + 2 * (∑ i ∈ S, a i * b i) + (∑ i ∈ S, b i ^ 2) := by
    have hpt : ∀ i ∈ S, (a i + b i) ^ 2 = a i ^ 2 + 2 * (a i * b i) + b i ^ 2 := fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs := finset_cauchy_schwarz_sqrt S a b ha hb
  have hsq : (Real.sqrt (∑ i ∈ S, a i ^ 2) + Real.sqrt (∑ i ∈ S, b i ^ 2)) ^ 2 =
      (∑ i ∈ S, a i ^ 2) + 2 * (Real.sqrt (∑ i ∈ S, a i ^ 2) * Real.sqrt (∑ i ∈ S, b i ^ 2)) +
      (∑ i ∈ S, b i ^ 2) := by
    have h1 : Real.sqrt (∑ i ∈ S, a i ^ 2) ^ 2 = ∑ i ∈ S, a i ^ 2 := Real.sq_sqrt hA
    have h2 : Real.sqrt (∑ i ∈ S, b i ^ 2) ^ 2 = ∑ i ∈ S, b i ^ 2 := Real.sq_sqrt hB
    nlinarith only [h1, h2]
  rw [hexp, hsq]; linarith

/-- Filtering a prime character sum to primes coprime to modulus `d` leaves `primeCharSum` unchanged. -/
theorem primeCharSum_eq_filter_coprime (P : Finset ℕ) (w : ℕ → ℝ) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (t : ℝ) :
    primeCharSum P w χ t = primeCharSum (P.filter (fun p => Nat.Coprime p d)) w χ t := by
  unfold primeCharSum
  symm
  refine Finset.sum_subset (Finset.filter_subset _ P) fun p hp hnot => ?_
  have hnc : ¬ Nat.Coprime p d := fun hc => hnot (Finset.mem_filter.mpr ⟨hp, hc⟩)
  have hnu : ¬ IsUnit (p : ZMod d) := fun hu => hnc ((ZMod.isUnit_iff_coprime p d).mp hu)
  rw [χ.map_nonunit hnu, mul_zero, zero_mul]

/-- Any prime strictly greater than all prime factors of `u_h` and `d_t` is coprime to `u_h * d_t`. -/
theorem coprime_prod_of_prime_gt {U_h D_t : Finset ℕ} {X : ℝ} {p : ℕ}
    (hp : p.Prime) (hpX : X < (p : ℝ))
    (hUh : ∀ ℓ ∈ U_h, ℓ.Prime ∧ (ℓ : ℝ) ≤ X)
    (hDt : ∀ ℓ ∈ D_t, ℓ.Prime ∧ (ℓ : ℝ) ≤ X) :
    Nat.Coprime p ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ)) := by
  refine Nat.Coprime.mul_right ?_ ?_
  · refine Nat.Coprime.prod_right fun ℓ hℓ =>
      (Nat.coprime_primes hp (hUh ℓ hℓ).1).mpr fun heq => by
        subst heq; linarith [(hUh p hℓ).2]
  · refine Nat.Coprime.prod_right fun ℓ hℓ =>
      (Nat.coprime_primes hp (hDt ℓ hℓ).1).mpr fun heq => by
        subst heq; linarith [(hDt p hℓ).2]

/-- Extract `DecompPrimeL2Bounds` on `famQSet N sp` and `swRPrimes N sp` from `QrEntryValid k`. -/
theorem qr_Q_R_l2_bounds {k N : ℕ} {sp : QrCertSpec} {mp : ℕ} {idx : ℕ}
    (heven : Even N)
    (hQr : QrEntryValid k)
    (hget : (qrTreeOfChunk k).get idx = some (sp, mp))
    (hqHi_le_rHi : sp.qHi.val ≤ sp.rHi.val) :
    ∃ q0 qh r0 rh : ℝ,
      DecompPrimeL2Bounds (famQSet N sp) (fun _ => 1) q0 qh ∧
      DecompPrimeL2Bounds (swRPrimes N sp) (swRWeight sp) r0 rh ∧
      (∀ qr, (chunkQrTabOf k).get idx = some qr →
        SciHi.MemUpper q0 qr.q0 ∧ SciHi.MemUpper qh qr.qh ∧
        SciHi.MemUpper r0 qr.r0 ∧ SciHi.MemUpper rh qr.rh) := by
  obtain ⟨qr0, hqr0, ⟨q0, qh, hqBd, hq0M, hqhM⟩, ⟨r0, rh, hrBd, hr0M, hrhM⟩, _⟩ := hQr idx sp mp hget
  have hQsub : famQSet N sp ⊆ swOddSharpPrimes sp.qLo.val sp.qHi.val :=
    swSharpPrimes_subset_swOddSharpPrimes heven _ _
  have hQbd' : DecompPrimeL2Bounds (famQSet N sp) (fun _ => 1) q0 qh := by
    refine hqBd.mono_subset hQsub (fun _ _ => zero_le_one) (fun p hp => ?_) (fun p _ => ?_)
    · split_ifs with h1
      · dsimp only
        split_ifs with h2
        · exact le_rfl
        · exfalso
          exact h2 ((mem_swSharpPrimes_log_iff.mp hp).2.2.2.trans hqHi_le_rHi)
      · exact le_rfl
    · split_ifs
      · dsimp only; split_ifs
        · exact zero_le_one
        · exact le_max_left 0 _
      · exact zero_le_one
  have hRsub : swRPrimes N sp ⊆ swOddRPrimes sp := by
    unfold swRPrimes swOddRPrimes effTransVal
    cases htr : sp.trans.isPos
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact swSharpPrimes_subset_swOddSharpPrimes heven _ _
    · simp only [↓reduceIte]
      exact swSharpPrimes_subset_swOddSharpPrimes heven _ _
  have hRbd' : DecompPrimeL2Bounds (swRPrimes N sp) (swRWeight sp) r0 rh := by
    refine hrBd.mono_subset hRsub (fun r _ => swRWeight_nonneg sp r) (fun r _ => ?_) (fun r _ => ?_)
    · unfold swRWeight effTransVal
      cases htr : sp.trans.isPos
      · simp [swTaperWeight]
      · have htp : 0 < sp.trans.val := RatQ.isPos_val htr
        simp only [↓reduceIte]
        rw [swTaperWeight_eq_tapered htp]
    · split_ifs
      · dsimp only; split_ifs
        · exact zero_le_one
        · exact le_max_left 0 _
      · exact zero_le_one
  refine ⟨q0, qh, r0, rh, hQbd', hRbd', fun qr hqr => ?_⟩
  rw [hqr0] at hqr; injection hqr with heq; subst heq
  exact ⟨hq0M, hqhM, hr0M, hrhM⟩

/-- Select the `sn`-th moment target of a switch group (`0..4`). -/
def swGroupMomTarget (g : SwitchGroupCert) : ℕ → SciHi × SciHi
  | 0 => g.m0 | 1 => g.mQuarter | 2 => g.mHalf | 3 => g.mThreeQuarter | _ => g.m1

/-- Extract `P_R`-rescaled count and log moment bounds at `sn ∈ {0, 1, 2, 3, 4}` from `GroupMomValid`. -/
theorem groupMom_deletion_at {c : FiniteCellCert} {g : SwitchGroupCert} {T H : List (ℕ × ℕ)} {N : ℕ}
    (hsi : 0 < c.stepInv) (hTH : SwSieveTH c g T H) (hMom : GroupMomValid c g)
    {sn : ℕ} (hsn : sn ≤ 4)
    (hnz : swMomTargetNZ (swGroupMomTarget g sn) = true) :
    let T_N := T.filter (fun l => decide (¬ l.1 ∣ N))
    let H_N := H.filter (fun l => decide (¬ l.1 ∣ N))
    let E_tN := (T_N.map Prod.fst).toFinset
    let E_hN := (H_N.map Prod.fst).toFinset
    let E_h := (H.map Prod.fst).toFinset
    let σ : ℝ := (sn : ℝ) / 4
    let tgt : SciHi × SciHi := swGroupMomTarget g sn
    ∃ mVal lVal : ℝ,
      0 ≤ mVal ∧ 0 ≤ lVal ∧
      SciHi.MemUpper mVal tgt.1 ∧ SciHi.MemUpper lVal tgt.2 ∧
      (∀ S ⊆ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
        P_R E_h N *
          (∑ p ∈ S,
            (effInterpWeight c.swPrimMoments σ p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-σ)) *
              |upperConductorCoeff (fun D_h => rosserSubsetWeight false g.cap (T_N ++ H_N) (p.1 ∪ D_h) /
                  (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2|) ≤ mVal) ∧
      (∀ S ⊆ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
        P_R E_h N *
          (∑ p ∈ S,
            (effInterpWeight c.swPrimMoments σ p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-σ)) *
              |upperConductorCoeff (fun D_h => rosserSubsetWeight false g.cap (T_N ++ H_N) (p.1 ∪ D_h) /
                  (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2| *
              Real.log ((((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ) : ℕ) : ℝ))) ≤ lVal) := by
  intro T_N H_N E_tN E_hN E_h σ tgt
  have hσ0 : 0 ≤ σ := by dsimp [σ]; positivity
  have hσ1 : σ ≤ 1 := by
    dsimp [σ]
    have : (sn : ℝ) ≤ 4 := by exact_mod_cast hsn
    linarith
  have hEh3_list : ∀ x ∈ H, 3 ≤ x.1 := fun x hx => (hTH.Eh_pr x hx).2.1
  have hEt_pos : ∀ x ∈ T, 0 < x.1 := fun x hx => (hTH.Et_pr x hx).1.pos
  have hEh_pos : ∀ x ∈ H, 0 < x.1 := fun x hx => (hTH.Eh_pr x hx).1.pos
  have hcnt := nonprinc_count_deletion_le c.swPrimMoments hσ0 hσ1 T H g.cap N hEh3_list hTH.disj_TH
  have hlog := nonprinc_log_deletion_le c.swPrimMoments hσ0 hσ1 T H g.cap N c.stepInv hsi
    hEh3_list hTH.T_log hTH.H_log hEt_pos hEh_pos
  have hnz' : !((match sn with
      | 0 => g.m0 | 1 => g.mQuarter | 2 => g.mHalf | 3 => g.mThreeQuarter | _ => g.m1).1 == SciHi.zero &&
    (match sn with
      | 0 => g.m0 | 1 => g.mQuarter | 2 => g.mHalf | 3 => g.mThreeQuarter | _ => g.m1).2 == SciHi.zero) = true := by
    simpa [swMomTargetNZ, swGroupMomTarget] using hnz
  have hm0_raw := hMom sn hsn hnz'
  have hm : SciHi.MemUpper
      (momMassR c.swPrimMoments σ (swCanonicalTail c.stepInv c.swFoldPrime ((g.cap - 1) / 3))
          (headBlockFor c.stepInv c.swFoldPrime).reverse false g.cap -
        |upperConductorCoeff (headRosserCoeff c.stepInv c.swFoldPrime false g.cap)
            ((headBlockFor c.stepInv c.swFoldPrime).map Prod.fst).toFinset ∅|) tgt.1 ∧
      SciHi.MemUpper
      (momDegR c.swPrimMoments σ (swCanonicalTail c.stepInv c.swFoldPrime ((g.cap - 1) / 3))
          (headBlockFor c.stepInv c.swFoldPrime).reverse false g.cap / (c.stepInv : ℝ)) tgt.2 := by
    dsimp only [tgt, σ]
    cases sn with
    | zero => exact hm0_raw
    | succ n =>
      cases n with
      | zero => exact hm0_raw
      | succ n =>
        cases n with
        | zero => exact hm0_raw
        | succ n =>
          cases n <;> exact hm0_raw
  rw [← hTH.T_eq, ← hTH.H_eq] at hm
  have hEh_rev : ((headBlockFor c.stepInv c.swFoldPrime).map Prod.fst).toFinset = E_h := by
    dsimp [E_h]; rw [hTH.H_eq, List.map_reverse, List.toFinset_reverse]
  have hPhead_eq :
      |upperConductorCoeff (headRosserCoeff c.stepInv c.swFoldPrime false g.cap)
        ((headBlockFor c.stepInv c.swFoldPrime).map Prod.fst).toFinset ∅| =
      |upperConductorCoeff (fun D_h => rosserSubsetWeight false g.cap H D_h /
        (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h ∅| := by
    rw [hEh_rev]; unfold headRosserCoeff; rw [← hTH.H_eq]
  rw [hPhead_eq] at hm
  set mVal : ℝ := momMassR c.swPrimMoments σ T H false g.cap -
    |upperConductorCoeff (fun D_h => rosserSubsetWeight false g.cap H D_h /
      (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_h ∅|
  set lVal : ℝ := momDegR c.swPrimMoments σ T H false g.cap / (c.stepInv : ℝ)
  have hPR_nn : 0 ≤ P_R E_h N := (P_R_pos (fun p hp => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact hEh3_list x hx) N).le
  have hterm_nn : ∀ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
      0 ≤ (effInterpWeight c.swPrimMoments σ p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-σ)) *
        |upperConductorCoeff (fun D_h => rosserSubsetWeight false g.cap (T_N ++ H_N) (p.1 ∪ D_h) /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2| := by
    intro p hp
    have hUh3 : ∀ ℓ ∈ p.2, 3 ≤ ℓ := fun ℓ hℓ => by
      have hmem := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_erase.mp hp).2).2 hℓ
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      exact hEh3_list x (List.mem_filter.mp hx).1
    exact mul_nonneg (mul_nonneg (effInterpWeight_nonneg _ hUh3)
      (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) _)) (abs_nonneg _)
  have hlog_nn : ∀ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
      0 ≤ Real.log ((((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ) : ℕ) : ℝ)) := by
    intro p hp
    have hp1 := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_erase.mp hp).2).1
    have hp2 := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_erase.mp hp).2).2
    have h1 : 0 < ∏ ℓ ∈ p.2, ℓ := Finset.prod_pos fun ℓ hℓ => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hp2 hℓ))
      exact hEh_pos x (List.mem_filter.mp hx).1
    have h2 : 0 < ∏ ℓ ∈ p.1, ℓ := Finset.prod_pos fun ℓ hℓ => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hp1 hℓ))
      exact hEt_pos x (List.mem_filter.mp hx).1
    exact Real.log_nonneg (by exact_mod_cast (mul_pos h1 h2))
  have hm0 : 0 ≤ mVal :=
    (mul_nonneg hPR_nn (Finset.sum_nonneg hterm_nn)).trans hcnt
  have hl0 : 0 ≤ lVal :=
    (mul_nonneg hPR_nn (Finset.sum_nonneg fun p hp => mul_nonneg (hterm_nn p hp) (hlog_nn p hp))).trans hlog
  refine ⟨mVal, lVal, hm0, hl0, hm.1, hm.2, ?_, ?_⟩
  · intro S hS
    exact (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hS fun p hp _ => hterm_nn p hp) hPR_nn).trans hcnt
  · intro S hS
    exact (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hS fun p hp _ =>
        mul_nonneg (hterm_nn p hp) (hlog_nn p hp)) hPR_nn).trans hlog

/-! ## Section 3: `.single` Family `FamilyAnalyticHyp` Constructor -/

theorem build_familyAnalyticHyp_single
    {grids : SharedPrimeGrids} {k N : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    {T H : List (ℕ × ℕ)} {facDen qrIdx sIdx : ℕ} {sp : QrCertSpec} {mp : ℕ}
    {wS : EnvWin} {ciS mdS : ℕ}
    (heven : Even N) (hsi : 0 < c.stepInv) (hbDen : 0 < c.bDen)
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hkm : checkKernelMomentsCert grids = true)
    (hTH : SwSieveTH c g T H)
    (hEnv : EnvWindowValid k N) (hQr : QrEntryValid k) (hMom : GroupMomValid c g)
    (hqr : (qrTreeOfChunk k).get qrIdx = some (sp, mp))
    (hwS : envLookupBMax k sIdx = some (wS, ciS, mdS))
    (hbS : RatQ.le ⟨c.bNum, c.bDen⟩ wS.1 = true)
    (hqHi_le_rHi : sp.qHi.val ≤ sp.rHi.val)
    (hcut_lt_rLo : (((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ) < sp.rLo.val)
    (hextra : checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g
      (.single facDen qrIdx sIdx) = true) :
    FamilyAnalyticHyp grids (envTabOfChunk k) (chunkQrTabOf k) c.mode g c.stepInv
      (.single facDen qrIdx sIdx)
      (famRemReal k c T H g.cap N sp (.single facDen qrIdx sIdx)) 0 := by
  set f : FamilyWitness := .single facDen qrIdx sIdx
  set T_N := T.filter (fun l => decide (¬ l.1 ∣ N))
  set H_N := H.filter (fun l => decide (¬ l.1 ∣ N))
  set E_tN := (T_N.map Prod.fst).toFinset
  set E_hN := (H_N.map Prod.fst).toFinset
  set E_h := (H.map Prod.fst).toFinset
  set zs : ℝ := Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))
  set S_pairs := (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅)
  set wRos : Finset ℕ → ℝ := fun D => rosserSubsetWeight false g.cap (T_N ++ H_N) D
  set cAbs : Finset ℕ × Finset ℕ → ℝ := fun p =>
    |upperConductorCoeff (fun D_h => wRos (p.1 ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2|
  -- Extract QR bounds, S-window envelope, and moment targets `0, 2, 4`
  obtain ⟨q0, qh, r0, rh, hqBd, hrBd, hQr_encl⟩ := qr_Q_R_l2_bounds heven hQr hqr hqHi_le_rHi
  have hex_s := checkFamDecompExtra_sWin hextra
  have hwS_spec := checkEnvCutLo_spec (show (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).WF from hsi) hwS hex_s
  have hlogN_le_wS : Real.log (N : ℝ) ≤ wS.1.val := by
    have hbQ : (⟨c.bNum, c.bDen⟩ : RatQ).val ≤ wS.1.val := (RatQ.le_iff (show (⟨c.bNum, c.bDen⟩ : RatQ).WF from hbDen) hwS_spec.1).mp hbS
    have hbv : (⟨c.bNum, c.bDen⟩ : RatQ).val = (c.bNum : ℝ) / (c.bDen : ℝ) := rfl
    linarith
  obtain ⟨eS, heS_get, cS, sS, fS, hcS0, hsS0, hfS0, hcSM, hsSM, hfSM, hS_env⟩ :=
    hEnv sIdx wS ciS mdS hwS hlogN_le_wS
  have hex_un := hextra
  dsimp only [f] at hex_un
  unfold checkFamDecompExtra fwQrIdx at hex_un
  simp only [hqr, Bool.and_eq_true] at hex_un
  obtain ⟨m0, l0, hm0, hl0, hM0, hL0, hcnt0, hlog0⟩ :=
    groupMom_deletion_at hsi hTH hMom (sn := 0) (by lia) hex_un.1.1.2
  obtain ⟨mH, lH, hmH, hlH, hMH, hLH, hcntH, hlogH⟩ :=
    groupMom_deletion_at hsi hTH hMom (sn := 2) (by lia) hex_un.1.2
  obtain ⟨m1, l1, hm1, hl1, hM1, hL1, hcnt1, hlog1⟩ :=
    groupMom_deletion_at hsi hTH hMom (sn := 4) (by lia) hex_un.2
  -- Prime / bound properties of `E_tN, E_hN`
  have hEtN_info : ∀ ℓ ∈ E_tN, ℓ.Prime ∧ 3 ≤ ℓ ∧ (ℓ : ℝ) ≤ zs := fun ℓ hℓ => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hℓ)
    exact hTH.Et_pr x (List.mem_filter.mp hx).1
  have hEhN_info : ∀ ℓ ∈ E_hN, ℓ.Prime ∧ 3 ≤ ℓ ∧ (ℓ : ℝ) ≤ zs := fun ℓ hℓ => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hℓ)
    exact hTH.Eh_pr x (List.mem_filter.mp hx).1
  have hdisj_N : Disjoint E_tN E_hN := Finset.disjoint_left.mpr fun ℓ h1 h2 => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
    exact hTH.disj_TH a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hba.symm
  have hEh3 : ∀ p ∈ E_h, 3 ≤ p := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact (hTH.Eh_pr x hx).2.1
  have hPR_nn : 0 ≤ P_R E_h N := (P_R_pos hEh3 N).le
  -- Construct `FamilyAnalyticHyp` via `construct_familyAnalyticHyp_single`
  refine construct_familyAnalyticHyp_single hkm
    (famRemReal_nonneg hTH N sp f) hqBd.1 hqBd.2.1 hrBd.1 hrBd.2.1
    hm0 hl0 hmH hlH hm1 hl1 hcS0 hsS0 hfS0 hQr_encl
    (fun e he => by rw [heS_get] at he; injection he with h; subst h; exact ⟨hcSM, hsSM, hfSM⟩)
    hM0 hL0 hMH hLH hM1 hL1 ?_
  -- Spectral integral bound matching `singleEnvReal`!
  dsimp only
  unfold famRemReal
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpull : P_R E_h N * ((1 / (2 * Real.pi)) * ∫ t : ℝ, famSpecIntegrand k c T_N H_N g.cap N sp f t) =
      (1 / (2 * Real.pi)) * ∫ t : ℝ, P_R E_h N * famSpecIntegrand k c T_N H_N g.cap N sp f t := by
    rw [integral_const_mul]; ring
  rw [hpull]
  -- Define per-pair weight `wP` and log `logP`
  let wP : Finset ℕ × Finset ℕ → ℝ := fun p =>
    P_R E_h N * cAbs p *
      ((q0 * r0) * (effInterpWeight c.swPrimMoments 0 p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(0 : ℝ))) +
       (qh * r0 + q0 * rh) * (effInterpWeight c.swPrimMoments (1 / 2) p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(1 / 2 : ℝ))) +
       (qh * rh) * (effInterpWeight c.swPrimMoments 1 p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(1 : ℝ))))
  let logP : Finset ℕ × Finset ℕ → ℝ := fun p =>
    Real.log ((((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ) : ℕ) : ℝ))
  have hwP_nn : ∀ p ∈ S_pairs, 0 ≤ wP p := fun p hp => by
    have hUh3 : ∀ ℓ ∈ p.2, 3 ≤ ℓ := fun ℓ hℓ =>
      (hEhN_info ℓ (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_erase.mp hp).2).2 hℓ)).2.1
    have h0 := effInterpWeight_nonneg c.swPrimMoments (σ := 0) hUh3
    have h1 := effInterpWeight_nonneg c.swPrimMoments (σ := 1 / 2) hUh3
    have h2 := effInterpWeight_nonneg c.swPrimMoments (σ := 1) hUh3
    have hq0 := hqBd.1; have hqh := hqBd.2.1; have hr0 := hrBd.1; have hrh := hrBd.2.1
    dsimp [wP, cAbs]; positivity
  have hlogP_nn : ∀ p ∈ S_pairs, 0 ≤ logP p := fun p hp => by
    have hp1 := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_erase.mp hp).2).1
    have hp2 := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_erase.mp hp).2).2
    have h1 : 0 < ∏ ℓ ∈ p.2, ℓ := Finset.prod_pos fun ℓ hℓ => (hEhN_info ℓ (hp2 hℓ)).1.pos
    have h2 : 0 < ∏ ℓ ∈ p.1, ℓ := Finset.prod_pos fun ℓ hℓ => (hEtN_info ℓ (hp1 hℓ)).1.pos
    exact Real.log_nonneg (by exact_mod_cast (mul_pos h1 h2))
  have hmass_le : ∑ p ∈ S_pairs, wP p ≤ (q0 * r0) * m0 + (qh * r0 + q0 * rh) * mH + (qh * rh) * m1 := by
    have hexp : ∑ p ∈ S_pairs, wP p =
        (q0 * r0) * (P_R E_h N * ∑ p ∈ S_pairs, (effInterpWeight c.swPrimMoments 0 p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(0 : ℝ))) * cAbs p) +
        (qh * r0 + q0 * rh) * (P_R E_h N * ∑ p ∈ S_pairs, (effInterpWeight c.swPrimMoments (1 / 2) p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(1 / 2 : ℝ))) * cAbs p) +
        (qh * rh) * (P_R E_h N * ∑ p ∈ S_pairs, (effInterpWeight c.swPrimMoments 1 p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(1 : ℝ))) * cAbs p) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by dsimp [wP]; ring
    rw [hexp]
    have h0 := hcnt0 S_pairs (Finset.Subset.refl _)
    have h1 := hcntH S_pairs (Finset.Subset.refl _)
    have h2 := hcnt1 S_pairs (Finset.Subset.refl _)
    rw [show ((0 : ℕ) : ℝ) / 4 = 0 by norm_num] at h0
    rw [show ((2 : ℕ) : ℝ) / 4 = 1 / 2 by norm_num] at h1
    rw [show ((4 : ℕ) : ℝ) / 4 = 1 by norm_num] at h2
    have hq0 := hqBd.1; have hqh := hqBd.2.1; have hr0 := hrBd.1; have hrh := hrBd.2.1
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity))
      (mul_le_mul_of_nonneg_left h1 (by positivity)))
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hlogM_le : ∑ p ∈ S_pairs, wP p * logP p ≤ (q0 * r0) * l0 + (qh * r0 + q0 * rh) * lH + (qh * rh) * l1 := by
    have hexp : ∑ p ∈ S_pairs, wP p * logP p =
        (q0 * r0) * (P_R E_h N * ∑ p ∈ S_pairs, (effInterpWeight c.swPrimMoments 0 p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(0 : ℝ))) * cAbs p * logP p) +
        (qh * r0 + q0 * rh) * (P_R E_h N * ∑ p ∈ S_pairs, (effInterpWeight c.swPrimMoments (1 / 2) p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(1 / 2 : ℝ))) * cAbs p * logP p) +
        (qh * rh) * (P_R E_h N * ∑ p ∈ S_pairs, (effInterpWeight c.swPrimMoments 1 p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(1 : ℝ))) * cAbs p * logP p) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by dsimp [wP]; ring
    rw [hexp]
    have h0 := hlog0 S_pairs (Finset.Subset.refl _)
    have h1 := hlogH S_pairs (Finset.Subset.refl _)
    have h2 := hlog1 S_pairs (Finset.Subset.refl _)
    rw [show ((0 : ℕ) : ℝ) / 4 = 0 by norm_num] at h0
    rw [show ((2 : ℕ) : ℝ) / 4 = 1 / 2 by norm_num] at h1
    rw [show ((4 : ℕ) : ℝ) / 4 = 1 by norm_num] at h2
    have hq0 := hqBd.1; have hqh := hqBd.2.1; have hr0 := hrBd.1; have hrh := hrBd.2.1
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity))
      (mul_le_mul_of_nonneg_left h1 (by positivity)))
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  -- Pointwise integrand bound
  have hpt : ∀ t : ℝ, P_R E_h N * famSpecIntegrand k c T_N H_N g.cap N sp f t ≤
      swMellinKerNorm c.mode t * ∑ p ∈ S_pairs, wP p * (cS + sS * logP p + fS * Real.log (4 + |t|)) := by
    intro t
    unfold famSpecIntegrand
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (swMellinKerNorm_nonneg c.mode t)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prod := Finset.mem_product.mp (Finset.mem_erase.mp hp).2
    have hDt_sub : p.1 ⊆ E_tN := Finset.mem_powerset.mp hp_prod.1
    have hUh_sub : p.2 ⊆ E_hN := Finset.mem_powerset.mp hp_prod.2
    have hDt_pr : ∀ ℓ ∈ p.1, ℓ.Prime := fun ℓ hℓ => (hEtN_info ℓ (hDt_sub hℓ)).1
    have hDt3 : ∀ ℓ ∈ p.1, 3 ≤ ℓ := fun ℓ hℓ => (hEtN_info ℓ (hDt_sub hℓ)).2.1
    have hUh_pr : ∀ ℓ ∈ p.2, ℓ.Prime := fun ℓ hℓ => (hEhN_info ℓ (hUh_sub hℓ)).1
    have hUh3 : ∀ ℓ ∈ p.2, 3 ≤ ℓ := fun ℓ hℓ => (hEhN_info ℓ (hUh_sub hℓ)).2.1
    have hdisj_p : Disjoint p.2 p.1 := (hdisj_N.mono hDt_sub hUh_sub).symm
    have htot_dt : (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ) = ∏ ℓ ∈ p.1, ((ℓ : ℝ) - 1) :=
      totient_prod_primes_sw p.1 hDt_pr
    have hphi_u_pos : 0 < ∏ ℓ ∈ p.2, ((ℓ : ℝ) - 1) := Finset.prod_pos fun ℓ hℓ => by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hUh3 ℓ hℓ
      linarith
    have hphi_d_pos : 0 < ∏ ℓ ∈ p.1, ((ℓ : ℝ) - 1) := Finset.prod_pos fun ℓ hℓ => by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hDt3 ℓ hℓ
      linarith
    set d_mod := (∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)
    have hd_mod_pos : 0 < d_mod :=
      mul_pos (Finset.prod_pos fun ℓ hℓ => (hUh_pr ℓ hℓ).pos) (Finset.prod_pos fun ℓ hℓ => (hDt_pr ℓ hℓ).pos)
    have : NeZero d_mod := ⟨hd_mod_pos.ne'⟩
    -- Step 1: Bound `‖S_S‖ ≤ E_S(p, t)` uniformly for every nonprincipal `(ψ_h, χ_t)`
    have hS_cop : ∀ s ∈ swTrapPrimes N wS.2.1.val wS.2.2.1.val wS.2.2.2.1.val wS.2.2.2.2.val,
        Nat.Coprime s d_mod := fun s hs => by
      have hs_pr := (mem_swSharpPrimes_iff.mp hs).1
      have hs_log := (mem_swSharpPrimes_log_iff.mp hs).2.2.1
      have hcut_val : (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).val =
          (((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ) := by unfold RatQ.val; push_cast; rfl
      have hgt : zs < (s : ℝ) := (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hs_pr.pos)).mp
        ((hcut_val ▸ hwS_spec.2.2.2.2.2).trans hs_log)
      exact coprime_prod_of_prime_gt hs_pr hgt
        (fun ℓ hℓ => ⟨hUh_pr ℓ hℓ, (hEhN_info ℓ (hUh_sub hℓ)).2.2⟩)
        (fun ℓ hℓ => ⟨hDt_pr ℓ hℓ, (hEtN_info ℓ (hDt_sub hℓ)).2.2⟩)
    have hS_bd : ∀ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
        ∀ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ),
        ‖primeCharSum (famSSet k N f) (famSWeight k f) (coprimeDirichletCharMul ψ_h χ_t) t‖ ≤
          cS + sS * logP p + fS * Real.log (4 + |t|) := by
      intro ψ_h hψ χ_t hχ
      have hψp : ψ_h.IsPrimitive := (Finset.mem_filter.mp hψ).2
      have hcond := coprimeDirichletCharMul_cond_gt_one hUh_pr hDt_pr hdisj_p hψp hχ
      have hcond_pos : 0 < (coprimeDirichletCharMul ψ_h χ_t).conductor := by lia
      have : NeZero (coprimeDirichletCharMul ψ_h χ_t).conductor := ⟨hcond_pos.ne'⟩
      have hseq : primeCharSum (famSSet k N f) (famSWeight k f) (coprimeDirichletCharMul ψ_h χ_t) t =
          trapezoidPrimeSum wS.2.1.val wS.2.2.1.val wS.2.2.2.1.val wS.2.2.2.2.val N
            (coprimeDirichletCharMul ψ_h χ_t).primitiveCharacter t := by
        unfold famSSet famSWeight; dsimp only [f]; simp only [fwSWinIdx, hwS]
        exact swTrapPrimeCharSum_eq_trapezoidPrimeSum hS_cop _ t
      rw [hseq]
      have henv := hS_env (coprimeDirichletCharMul ψ_h χ_t).conductor
        (coprimeDirichletCharMul ψ_h χ_t).primitiveCharacter
        (coprimeDirichletCharMul ψ_h χ_t).primitiveCharacter_isPrimitive hcond.2.1 t
      exact henv.trans (by linarith [mul_le_mul_of_nonneg_left hcond.2.2 hsS0])
    -- Step 2: Pull `E_S` out and bound `∑ ‖S_Q‖ * ‖S_R‖` via Cauchy-Schwarz + `decompPrimeL2Bounds_to_mixed_l2`
    set S_char := ((Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive)) ×ˢ
      (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ)))
    have hsum_QR :
        (∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
          ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ),
            famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t) ≤
        (cS + sS * logP p + fS * Real.log (4 + |t|)) *
          (Real.sqrt (∑ idx ∈ S_char, ‖primeCharSum (famQSet N sp) (fun _ => 1) (coprimeDirichletCharMul idx.1 idx.2) t‖ ^ 2) *
           Real.sqrt (∑ idx ∈ S_char, ‖primeCharSum (swRPrimes N sp) (swRWeight sp) (coprimeDirichletCharMul idx.1 idx.2) t‖ ^ 2)) := by
      have h1 :
          (∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
            ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ),
              famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t) ≤
          (cS + sS * logP p + fS * Real.log (4 + |t|)) *
            ∑ idx ∈ S_char,
              ‖primeCharSum (famQSet N sp) (fun _ => 1) (coprimeDirichletCharMul idx.1 idx.2) t‖ *
              ‖primeCharSum (swRPrimes N sp) (swRWeight sp) (coprimeDirichletCharMul idx.1 idx.2) t‖ := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_le_sum fun ψ_h hψ => ?_
        have hsub_t : (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ) ⊆
            Finset.univ := by split_ifs <;> simp
        rw [Finset.mul_sum]
        calc ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ),
              famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t
            ≤ ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ),
              (cS + sS * logP p + fS * Real.log (4 + |t|)) *
                (‖primeCharSum (famQSet N sp) (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ *
                 ‖primeCharSum (swRPrimes N sp) (swRWeight sp) (coprimeDirichletCharMul ψ_h χ_t) t‖) := by
              refine Finset.sum_le_sum fun χ_t hχ => ?_
              unfold famCharTripleNorm
              have hreq : famRSet k N sp f = swRPrimes N sp := rfl
              have hrw : famRWeight k sp f = swRWeight sp := rfl
              rw [hreq, hrw, mul_comm (cS + sS * logP p + fS * Real.log (4 + |t|))]
              exact mul_le_mul_of_nonneg_left (hS_bd ψ_h hψ χ_t hχ) (by positivity)
          _ ≤ ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ),
              (cS + sS * logP p + fS * Real.log (4 + |t|)) *
                (‖primeCharSum (famQSet N sp) (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ *
                 ‖primeCharSum (swRPrimes N sp) (swRWeight sp) (coprimeDirichletCharMul ψ_h χ_t) t‖) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_t fun _ _ _ => by
                have hlog4 : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
                have hlp := hlogP_nn p hp
                positivity
      exact h1.trans (mul_le_mul_of_nonneg_left
        (finset_cauchy_schwarz_sqrt S_char _ _ (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _))
        (by have := Real.log_nonneg (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 4 + |t|); have := hlogP_nn p hp; positivity))
    -- Apply `decompPrimeL2Bounds_to_mixed_l2` to `Q_cop` and `swRPrimes`
    set Q_cop := (famQSet N sp).filter (fun q => Nat.Coprime q d_mod)
    have hQ_cop_bd : DecompPrimeL2Bounds Q_cop (fun _ => 1) q0 qh :=
      hqBd.mono_subset (Finset.filter_subset _ _) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) (fun _ _ => zero_le_one)
    have hQ_l2 := decompPrimeL2Bounds_to_mixed_l2 c.swPrimMoments hUh_pr hUh3 hDt_pr hDt3 hdisj_p
      (fun q hq => (mem_swSharpPrimes_iff.mp (Finset.mem_filter.mp hq).1).1.pos)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun _ _ => zero_le_one) hQ_cop_bd t
    have hR_cop : ∀ r ∈ swRPrimes N sp, Nat.Coprime r d_mod := fun r hr => by
      have hr_pr := (mem_swSharpPrimes_iff.mp hr).1
      have hr_log := (mem_swSharpPrimes_log_iff.mp hr).2.2.1
      have hgt : zs < (r : ℝ) := (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hr_pr.pos)).mp (hcut_lt_rLo.trans hr_log)
      exact coprime_prod_of_prime_gt hr_pr hgt
        (fun ℓ hℓ => ⟨hUh_pr ℓ hℓ, (hEhN_info ℓ (hUh_sub hℓ)).2.2⟩)
        (fun ℓ hℓ => ⟨hDt_pr ℓ hℓ, (hEtN_info ℓ (hDt_sub hℓ)).2.2⟩)
    have hR_l2 := decompPrimeL2Bounds_to_mixed_l2 c.swPrimMoments hUh_pr hUh3 hDt_pr hDt3 hdisj_p
      (fun r hr => (mem_swSharpPrimes_iff.mp hr).1.pos) hR_cop
      (fun r _ => swRWeight_nonneg sp r) hrBd t
    have hQ_eq_cop : (∑ idx ∈ S_char, ‖primeCharSum (famQSet N sp) (fun _ => 1) (coprimeDirichletCharMul idx.1 idx.2) t‖ ^ 2) =
        ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
          ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ),
            ‖primeCharSum Q_cop (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun ψ_h _ => Finset.sum_congr rfl fun χ_t _ => ?_
      rw [primeCharSum_eq_filter_coprime]
    have hR_eq_prod : (∑ idx ∈ S_char, ‖primeCharSum (swRPrimes N sp) (swRWeight sp) (coprimeDirichletCharMul idx.1 idx.2) t‖ ^ 2) =
        ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
          ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ),
            ‖primeCharSum (swRPrimes N sp) (swRWeight sp) (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 :=
      Finset.sum_product _ _ _
    set φ_u := ∏ ℓ ∈ p.2, ((ℓ : ℝ) - 1)
    set φ_d := ∏ ℓ ∈ p.1, ((ℓ : ℝ) - 1)
    have hdiv_prod :
        (1 / φ_d) * (Real.sqrt (∑ idx ∈ S_char, ‖primeCharSum (famQSet N sp) (fun _ => 1) (coprimeDirichletCharMul idx.1 idx.2) t‖ ^ 2) *
          Real.sqrt (∑ idx ∈ S_char, ‖primeCharSum (swRPrimes N sp) (swRWeight sp) (coprimeDirichletCharMul idx.1 idx.2) t‖ ^ 2)) =
        φ_u * (Real.sqrt ((1 / (φ_u * φ_d)) * ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
              ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ),
                ‖primeCharSum Q_cop (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2) *
          Real.sqrt ((1 / (φ_u * φ_d)) * ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
              ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ),
                ‖primeCharSum (swRPrimes N sp) (swRWeight sp) (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2)) := by
      rw [hQ_eq_cop, hR_eq_prod, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      have hsq : Real.sqrt (1 / (φ_u * φ_d)) * Real.sqrt (1 / (φ_u * φ_d)) = 1 / (φ_u * φ_d) :=
        Real.mul_self_sqrt (by positivity)
      have hphi_u_ne : φ_u ≠ 0 := hphi_u_pos.ne'
      have hphi_d_ne : φ_d ≠ 0 := hphi_d_pos.ne'
      set A := Real.sqrt (∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ),
          ‖primeCharSum Q_cop (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2)
      set B := Real.sqrt (∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ),
          ‖primeCharSum (swRPrimes N sp) (swRWeight sp) (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2)
      calc (1 / φ_d) * (A * B)
          = φ_u * ((1 / (φ_u * φ_d)) * (A * B)) := by field_simp [hphi_u_ne, hphi_d_ne]
        _ = φ_u * ((Real.sqrt (1 / (φ_u * φ_d)) * Real.sqrt (1 / (φ_u * φ_d))) * (A * B)) := by rw [hsq]
        _ = φ_u * (Real.sqrt (1 / (φ_u * φ_d)) * A * (Real.sqrt (1 / (φ_u * φ_d)) * B)) := by ring
    have hmul_l2 :
        φ_u * (Real.sqrt ((1 / (φ_u * φ_d)) * ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
              ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ),
                ‖primeCharSum Q_cop (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2) *
          Real.sqrt ((1 / (φ_u * φ_d)) * ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
              ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ),
                ‖primeCharSum (swRPrimes N sp) (swRWeight sp) (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2)) ≤
        (q0 * r0) * (effInterpWeight c.swPrimMoments 0 p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(0 : ℝ))) +
        (qh * r0 + q0 * rh) * (effInterpWeight c.swPrimMoments (1 / 2) p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(1 / 2 : ℝ))) +
        (qh * rh) * (effInterpWeight c.swPrimMoments 1 p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(1 : ℝ))) := by
      have hid := effInterpWeight_mul_identities c.swPrimMoments hUh3 (fun ℓ hℓ => (hDt_pr ℓ hℓ).pos)
      dsimp only at hid
      have hcast_dt : ((∏ ℓ ∈ p.1, ℓ : ℕ) : ℝ) = ∏ ℓ ∈ p.1, (ℓ : ℝ) := by push_cast; rfl
      rw [hcast_dt] at hid
      have hD_nn : 0 ≤ effDiagFactor c.swPrimMoments p.2 := effDiagFactor_nonneg _ hUh3
      have hS_nn : 0 ≤ effSpaceFactor c.swPrimMoments p.2 := effSpaceFactor_nonneg _ hUh3
      have hq_nn : 0 ≤ Real.sqrt (effDiagFactor c.swPrimMoments p.2) * q0 +
          Real.sqrt (effSpaceFactor c.swPrimMoments p.2 / (∏ ℓ ∈ p.1, (ℓ : ℝ))) * qh := by
        have := hqBd.1; have := hqBd.2.1; positivity
      have hprod_le := mul_le_mul hQ_l2 hR_l2 (Real.sqrt_nonneg _) (by
        have h1 : ((∏ ℓ ∈ p.1, ℓ : ℕ) : ℝ) = ∏ ℓ ∈ p.1, (ℓ : ℝ) := by push_cast; rfl
        rw [h1]; exact hq_nn)
      have hcast_l2 : ((∏ ℓ ∈ p.1, ℓ : ℕ) : ℝ) = ∏ ℓ ∈ p.1, (ℓ : ℝ) := by push_cast; rfl
      rw [hcast_l2] at hprod_le
      calc φ_u * _
          ≤ φ_u * ((Real.sqrt (effDiagFactor c.swPrimMoments p.2) * q0 +
              Real.sqrt (effSpaceFactor c.swPrimMoments p.2 / (∏ ℓ ∈ p.1, (ℓ : ℝ))) * qh) *
            (Real.sqrt (effDiagFactor c.swPrimMoments p.2) * r0 +
              Real.sqrt (effSpaceFactor c.swPrimMoments p.2 / (∏ ℓ ∈ p.1, (ℓ : ℝ))) * rh)) :=
            mul_le_mul_of_nonneg_left hprod_le hphi_u_pos.le
        _ = (q0 * r0) * (φ_u * Real.sqrt (effDiagFactor c.swPrimMoments p.2) * Real.sqrt (effDiagFactor c.swPrimMoments p.2)) +
            (qh * r0 + q0 * rh) * (φ_u * Real.sqrt (effDiagFactor c.swPrimMoments p.2) * Real.sqrt (effSpaceFactor c.swPrimMoments p.2 / (∏ ℓ ∈ p.1, (ℓ : ℝ)))) +
            (qh * rh) * (φ_u * Real.sqrt (effSpaceFactor c.swPrimMoments p.2 / (∏ ℓ ∈ p.1, (ℓ : ℝ))) * Real.sqrt (effSpaceFactor c.swPrimMoments p.2 / (∏ ℓ ∈ p.1, (ℓ : ℝ)))) := by ring
        _ = _ := by rw [hid.1, hid.2.2.1, hid.2.2.2.2]
    have hc_nn : 0 ≤ P_R E_h N * cAbs p := mul_nonneg hPR_nn (abs_nonneg _)
    have hE_nn : 0 ≤ cS + sS * logP p + fS * Real.log (4 + |t|) := by
      have := Real.log_nonneg (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 4 + |t|); have := hlogP_nn p hp; positivity
    calc P_R E_h N * ((cAbs p / (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ)) *
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
            ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ),
              famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t)
        = (P_R E_h N * cAbs p) * ((1 / φ_d) *
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
            ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ),
              famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t) := by
            rw [htot_dt]; dsimp [φ_d]; ring
      _ ≤ (P_R E_h N * cAbs p) * ((cS + sS * logP p + fS * Real.log (4 + |t|)) *
            ((1 / φ_d) * (Real.sqrt (∑ idx ∈ S_char, ‖primeCharSum (famQSet N sp) (fun _ => 1) (coprimeDirichletCharMul idx.1 idx.2) t‖ ^ 2) *
              Real.sqrt (∑ idx ∈ S_char, ‖primeCharSum (swRPrimes N sp) (swRWeight sp) (coprimeDirichletCharMul idx.1 idx.2) t‖ ^ 2)))) := by
            refine mul_le_mul_of_nonneg_left ?_ hc_nn
            calc (1 / φ_d) * _ ≤ (1 / φ_d) * ((cS + sS * logP p + fS * Real.log (4 + |t|)) * _) :=
                  mul_le_mul_of_nonneg_left hsum_QR (by positivity)
              _ = _ := by ring
      _ = (P_R E_h N * cAbs p) * ((cS + sS * logP p + fS * Real.log (4 + |t|)) * (φ_u * _)) := by
            rw [hdiv_prod]
      _ ≤ (P_R E_h N * cAbs p) * ((cS + sS * logP p + fS * Real.log (4 + |t|)) *
            ((q0 * r0) * (effInterpWeight c.swPrimMoments 0 p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(0 : ℝ))) +
             (qh * r0 + q0 * rh) * (effInterpWeight c.swPrimMoments (1 / 2) p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(1 / 2 : ℝ))) +
             (qh * rh) * (effInterpWeight c.swPrimMoments 1 p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(1 : ℝ))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul_l2 hE_nn) hc_nn
      _ = wP p * (cS + sS * logP p + fS * Real.log (4 + |t|)) := by dsimp [wP]; ring
  have hkm_sp := swKernelMomTuple_spec c.mode
  have hspec := single_spectral_integral_le S_pairs wP logP hwP_nn hlogP_nn
    (swMellinKerNorm_nonneg c.mode) (swMellinKerNorm_even c.mode)
    (integrableOn_swMellinKerNorm_Ioi c.mode) (integrableOn_log_mul_swMellinKerNorm_Ioi c.mode)
    hkm_sp.2.2.2.2.1.le hkm_sp.2.2.2.2.2.1.le hcS0 hsS0 hfS0 hmass_le hlogM_le
    ((integrable_famSpecIntegrand k c T_N H_N g.cap N sp f).const_mul (P_R E_h N)) hpt
  cases hmode : c.mode <;> simpa [swKernelMomTuple, hmode] using hspec

/-! ## Section 4: `.double` Family `FamilyAnalyticHyp` Constructor -/

theorem build_familyAnalyticHyp_double
    {grids : SharedPrimeGrids} {k N : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    {T H : List (ℕ × ℕ)} {facDen qrIdx rIdx sIdx : ℕ} {exHi : ℤ}
    {sp : QrCertSpec} {mp : ℕ} {wR wS : EnvWin} {ciR mdR ciS mdS : ℕ}
    {volRatio sieveGap : ℝ}
    (heven : Even N) (hsi : 0 < c.stepInv) (hbDen : 0 < c.bDen)
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hkm : checkKernelMomentsCert grids = true)
    (hTH : SwSieveTH c g T H)
    (hEnv : EnvWindowValid k N) (hQr : QrEntryValid k) (hMom : GroupMomValid c g)
    (hqr : (qrTreeOfChunk k).get qrIdx = some (sp, mp))
    (hwR : envLookupBMax k rIdx = some (wR, ciR, mdR))
    (hwS : envLookupBMax k sIdx = some (wS, ciS, mdS))
    (hbR : RatQ.le ⟨c.bNum, c.bDen⟩ wR.1 = true)
    (hbS : RatQ.le ⟨c.bNum, c.bDen⟩ wS.1 = true)
    (hqHi_le_rHi : sp.qHi.val ≤ sp.rHi.val)
    (hextra : checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g
      (.double facDen qrIdx rIdx sIdx exHi) = true)
    (hex0 : 0 ≤ famExtraPrincMass k c N (Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ)))
      sp (.double facDen qrIdx rIdx sIdx exHi) * (volRatio * (1 + sieveGap)))
    (hex_bd : famExtraPrincMass k c N (Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ)))
      sp (.double facDen qrIdx rIdx sIdx exHi) * (volRatio * (1 + sieveGap)) ≤
        (exHi : ℝ) / (SCALE : ℝ)) :
    FamilyAnalyticHyp grids (envTabOfChunk k) (chunkQrTabOf k) c.mode g c.stepInv
      (.double facDen qrIdx rIdx sIdx exHi)
      (famRemReal k c T H g.cap N sp (.double facDen qrIdx rIdx sIdx exHi))
      (famExtraPrincMass k c N (Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ)))
        sp (.double facDen qrIdx rIdx sIdx exHi) * (volRatio * (1 + sieveGap))) := by
  set f : FamilyWitness := .double facDen qrIdx rIdx sIdx exHi
  set T_N := T.filter (fun l => decide (¬ l.1 ∣ N))
  set H_N := H.filter (fun l => decide (¬ l.1 ∣ N))
  set E_tN := (T_N.map Prod.fst).toFinset
  set E_hN := (H_N.map Prod.fst).toFinset
  set E_h := (H.map Prod.fst).toFinset
  set zs : ℝ := Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))
  set wRos : Finset ℕ → ℝ := fun D => rosserSubsetWeight false g.cap (T_N ++ H_N) D
  set cAbs : Finset ℕ × Finset ℕ → ℝ := fun p =>
    |upperConductorCoeff (fun D_h => wRos (p.1 ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2|
  set S_act := ((E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅)).filter (fun p => cAbs p ≠ 0)
  -- Extract QR bounds, R/S window envelopes, and moment targets `0, 2`
  obtain ⟨q0, qh, _, _, hqBd, _, hQr_encl⟩ := qr_Q_R_l2_bounds heven hQr hqr hqHi_le_rHi
  have hex_un := hextra
  dsimp only [f] at hex_un
  unfold checkFamDecompExtra fwQrIdx at hex_un
  simp only [hqr, Bool.and_eq_true] at hex_un
  have hwR_spec := checkEnvCutLo_spec (show (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).WF from hsi) hwR hex_un.1.1.1.2
  have hwS_spec := checkEnvCutLo_spec (show (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).WF from hsi) hwS hex_un.1.1.2
  have hlogN_le_wR : Real.log (N : ℝ) ≤ wR.1.val := by
    have := (RatQ.le_iff (show (⟨c.bNum, c.bDen⟩ : RatQ).WF from hbDen) hwR_spec.1).mp hbR
    have hbv : (⟨c.bNum, c.bDen⟩ : RatQ).val = (c.bNum : ℝ) / (c.bDen : ℝ) := rfl
    linarith
  have hlogN_le_wS : Real.log (N : ℝ) ≤ wS.1.val := by
    have := (RatQ.le_iff (show (⟨c.bNum, c.bDen⟩ : RatQ).WF from hbDen) hwS_spec.1).mp hbS
    have hbv : (⟨c.bNum, c.bDen⟩ : RatQ).val = (c.bNum : ℝ) / (c.bDen : ℝ) := rfl
    linarith
  obtain ⟨eR, heR_get, cR, sR, fR, hcR0, hsR0, hfR0, hcRM, hsRM, hfRM, hR_env⟩ :=
    hEnv rIdx wR ciR mdR hwR hlogN_le_wR
  obtain ⟨eS, heS_get, cS, sS, fS, hcS0, hsS0, hfS0, hcSM, hsSM, hfSM, hS_env⟩ :=
    hEnv sIdx wS ciS mdS hwS hlogN_le_wS
  obtain ⟨m0, l0, hm0, hl0, hM0, hL0, hcnt0, hlog0⟩ :=
    groupMom_deletion_at hsi hTH hMom (sn := 0) (by lia) hex_un.1.2
  obtain ⟨mH, lH, hmH, hlH, hMH, hLH, hcntH, hlogH⟩ :=
    groupMom_deletion_at hsi hTH hMom (sn := 2) (by lia) hex_un.2
  -- Prime & log-cap properties on `S_act`
  have hEtN_info : ∀ ℓ ∈ E_tN, ℓ.Prime ∧ 3 ≤ ℓ ∧ (ℓ : ℝ) ≤ zs := fun ℓ hℓ => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hℓ)
    exact hTH.Et_pr x (List.mem_filter.mp hx).1
  have hEhN_info : ∀ ℓ ∈ E_hN, ℓ.Prime ∧ 3 ≤ ℓ ∧ (ℓ : ℝ) ≤ zs := fun ℓ hℓ => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hℓ)
    exact hTH.Eh_pr x (List.mem_filter.mp hx).1
  have hdisj_N : Disjoint E_tN E_hN := Finset.disjoint_left.mpr fun ℓ h1 h2 => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
    exact hTH.disj_TH a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hba.symm
  have hEh3 : ∀ p ∈ E_h, 3 ≤ p := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact (hTH.Eh_pr x hx).2.1
  have hPR_nn : 0 ≤ P_R E_h N := (P_R_pos hEh3 N).le
  refine construct_familyAnalyticHyp_double hsi hkm
    (famRemReal_nonneg hTH N sp f) hex0 hex_bd
    hqBd.1 hqBd.2.1 hm0 hl0 hmH hlH hcR0 hsR0 hfR0 hcS0 hsS0 hfS0
    (fun qr hqr' => ⟨(hQr_encl qr hqr').1, (hQr_encl qr hqr').2.1⟩)
    (fun e he => by rw [heR_get] at he; injection he with h; subst h; exact ⟨hcRM, hsRM, hfRM⟩)
    (fun e he => by rw [heS_get] at he; injection he with h; subst h; exact ⟨hcSM, hsSM, hfSM⟩)
    hM0 hL0 hMH hLH ?_
  dsimp only
  unfold famRemReal
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpull : P_R E_h N * ((1 / (2 * Real.pi)) * ∫ t : ℝ, famSpecIntegrand k c T_N H_N g.cap N sp f t) =
      (1 / (2 * Real.pi)) * ∫ t : ℝ, P_R E_h N * famSpecIntegrand k c T_N H_N g.cap N sp f t := by
    rw [integral_const_mul]; ring
  rw [hpull]
  let wP : Finset ℕ × Finset ℕ → ℝ := fun p =>
    P_R E_h N * cAbs p *
      (q0 * (effInterpWeight c.swPrimMoments 0 p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(0 : ℝ))) +
       qh * (effInterpWeight c.swPrimMoments (1 / 2) p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(1 / 2 : ℝ))))
  let logP : Finset ℕ × Finset ℕ → ℝ := fun p =>
    Real.log ((((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ) : ℕ) : ℝ))
  have hS_act_sub : S_act ⊆ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅) := Finset.filter_subset _ _
  have hwP_nn : ∀ p ∈ S_act, 0 ≤ wP p := fun p hp => by
    have hUh3 : ∀ ℓ ∈ p.2, 3 ≤ ℓ := fun ℓ hℓ =>
      (hEhN_info ℓ (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_erase.mp (hS_act_sub hp)).2).2 hℓ)).2.1
    have h0 := effInterpWeight_nonneg c.swPrimMoments (σ := 0) hUh3
    have h1 := effInterpWeight_nonneg c.swPrimMoments (σ := 1 / 2) hUh3
    have hq0 := hqBd.1; have hqh := hqBd.2.1
    dsimp [wP, cAbs]; positivity
  have hlogP_nn : ∀ p ∈ S_act, 0 ≤ logP p := fun p hp => by
    have hp1 := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_erase.mp (hS_act_sub hp)).2).1
    have hp2 := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_erase.mp (hS_act_sub hp)).2).2
    have h1 : 0 < ∏ ℓ ∈ p.2, ℓ := Finset.prod_pos fun ℓ hℓ => (hEhN_info ℓ (hp2 hℓ)).1.pos
    have h2 : 0 < ∏ ℓ ∈ p.1, ℓ := Finset.prod_pos fun ℓ hℓ => (hEtN_info ℓ (hp1 hℓ)).1.pos
    exact Real.log_nonneg (by exact_mod_cast (mul_pos h1 h2))
  have hlogP_le : ∀ p ∈ S_act, logP p ≤ (g.cap : ℝ) / (c.stepInv : ℝ) := fun p hp => by
    have hne : upperConductorCoeff (fun D_h => wRos (p.1 ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2 ≠ 0 := by
      intro hz; exact (Finset.mem_filter.mp hp).2 (by dsimp [cAbs]; rw [hz, abs_zero])
    have hp_prod := Finset.mem_product.mp (Finset.mem_erase.mp (hS_act_sub hp)).2
    have hnd_N : ((T_N ++ H_N).map Prod.fst).Nodup := by
      have hsub : T_N ++ H_N = (T ++ H).filter (fun l => decide (¬ l.1 ∣ N)) := by
        simp [T_N, H_N, List.filter_append]
      rw [hsub]
      exact (List.filter_sublist.map Prod.fst).nodup hTH.nd_TH
    have hpos_N : ∀ x ∈ T_N ++ H_N, 0 < x.1 := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact (hTH.Et_pr x (List.mem_filter.mp h1).1).1.pos
      · exact (hTH.Eh_pr x (List.mem_filter.mp h2).1).1.pos
    have hlog_N : ∀ x ∈ T_N ++ H_N, Real.log (x.1 : ℝ) ≤ (x.2 : ℝ) / (c.stepInv : ℝ) := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact hTH.TH_log_elem x (List.mem_append_left H (List.mem_filter.mp h1).1)
      · exact hTH.TH_log_elem x (List.mem_append_right T (List.mem_filter.mp h2).1)
    exact activePairs_log_le_cap hsi hnd_N hpos_N hlog_N
      (Finset.mem_powerset.mp hp_prod.1) (Finset.mem_powerset.mp hp_prod.2) hne
  have hmass_le : ∑ p ∈ S_act, wP p ≤ q0 * m0 + qh * mH := by
    have hexp : ∑ p ∈ S_act, wP p =
        q0 * (P_R E_h N * ∑ p ∈ S_act, (effInterpWeight c.swPrimMoments 0 p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(0 : ℝ))) * cAbs p) +
        qh * (P_R E_h N * ∑ p ∈ S_act, (effInterpWeight c.swPrimMoments (1 / 2) p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(1 / 2 : ℝ))) * cAbs p) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by dsimp [wP]; ring
    rw [hexp]
    have h0 := hcnt0 S_act hS_act_sub
    have h1 := hcntH S_act hS_act_sub
    rw [show ((0 : ℕ) : ℝ) / 4 = 0 by norm_num] at h0
    rw [show ((2 : ℕ) : ℝ) / 4 = 1 / 2 by norm_num] at h1
    have hq0 := hqBd.1; have hqh := hqBd.2.1
    nlinarith only [h0, h1, hq0, hqh]
  have hlogM_le : ∑ p ∈ S_act, wP p * logP p ≤ q0 * l0 + qh * lH := by
    have hexp : ∑ p ∈ S_act, wP p * logP p =
        q0 * (P_R E_h N * ∑ p ∈ S_act, (effInterpWeight c.swPrimMoments 0 p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(0 : ℝ))) * cAbs p * logP p) +
        qh * (P_R E_h N * ∑ p ∈ S_act, (effInterpWeight c.swPrimMoments (1 / 2) p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(1 / 2 : ℝ))) * cAbs p * logP p) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by dsimp [wP]; ring
    rw [hexp]
    have h0 := hlog0 S_act hS_act_sub
    have h1 := hlogH S_act hS_act_sub
    rw [show ((0 : ℕ) : ℝ) / 4 = 0 by norm_num] at h0
    rw [show ((2 : ℕ) : ℝ) / 4 = 1 / 2 by norm_num] at h1
    have hq0 := hqBd.1; have hqh := hqBd.2.1
    nlinarith only [h0, h1, hq0, hqh]
  have hpt : ∀ t : ℝ, P_R E_h N * famSpecIntegrand k c T_N H_N g.cap N sp f t ≤
      swMellinKerNorm c.mode t * ∑ p ∈ S_act, wP p *
        ((cR + sR * logP p + fR * Real.log (4 + |t|)) * (cS + sS * logP p + fS * Real.log (4 + |t|))) := by
    intro t
    unfold famSpecIntegrand
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (swMellinKerNorm_nonneg c.mode t)
    -- Restrict the sum to `S_act` (zero outside `S_act` because `cAbs p = 0`)
    have hsum_act :
        (∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
          (cAbs p / (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ)) *
            ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
              ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ),
                famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t) =
        ∑ p ∈ S_act,
          (cAbs p / (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ)) *
            ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
              ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ),
                famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t := by
      symm
      refine Finset.sum_subset hS_act_sub fun p hp hnot => ?_
      have hc0 : cAbs p = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hp, hne⟩)
      rw [hc0, zero_div, zero_mul]
    rw [show (∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
        (|upperConductorCoeff (fun D_h => rosserSubsetWeight false g.cap (T_N ++ H_N) (p.1 ∪ D_h) /
            (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2| / (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ)) *
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
            ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ),
              famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t) =
      ∑ p ∈ S_act,
        (cAbs p / (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ)) *
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
            ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ),
              famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t from hsum_act]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prod := Finset.mem_product.mp (Finset.mem_erase.mp (hS_act_sub hp)).2
    have hDt_sub : p.1 ⊆ E_tN := Finset.mem_powerset.mp hp_prod.1
    have hUh_sub : p.2 ⊆ E_hN := Finset.mem_powerset.mp hp_prod.2
    have hDt_pr : ∀ ℓ ∈ p.1, ℓ.Prime := fun ℓ hℓ => (hEtN_info ℓ (hDt_sub hℓ)).1
    have hDt3 : ∀ ℓ ∈ p.1, 3 ≤ ℓ := fun ℓ hℓ => (hEtN_info ℓ (hDt_sub hℓ)).2.1
    have hUh_pr : ∀ ℓ ∈ p.2, ℓ.Prime := fun ℓ hℓ => (hEhN_info ℓ (hUh_sub hℓ)).1
    have hUh3 : ∀ ℓ ∈ p.2, 3 ≤ ℓ := fun ℓ hℓ => (hEhN_info ℓ (hUh_sub hℓ)).2.1
    have hdisj_p : Disjoint p.2 p.1 := (hdisj_N.mono hDt_sub hUh_sub).symm
    have htot_dt : (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ) = ∏ ℓ ∈ p.1, ((ℓ : ℝ) - 1) :=
      totient_prod_primes_sw p.1 hDt_pr
    set d_mod := (∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)
    have hd_mod_pos : 0 < d_mod :=
      mul_pos (Finset.prod_pos fun ℓ hℓ => (hUh_pr ℓ hℓ).pos) (Finset.prod_pos fun ℓ hℓ => (hDt_pr ℓ hℓ).pos)
    have : NeZero d_mod := ⟨hd_mod_pos.ne'⟩
    have hcut_val : (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).val =
        (((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ) := by unfold RatQ.val; push_cast; rfl
    have hR_cop : ∀ r ∈ swTrapPrimes N wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val,
        Nat.Coprime r d_mod := fun r hr => by
      have hr_pr := (mem_swSharpPrimes_iff.mp hr).1
      have hgt : zs < (r : ℝ) := (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hr_pr.pos)).mp
        ((hcut_val ▸ hwR_spec.2.2.2.2.2).trans (mem_swSharpPrimes_log_iff.mp hr).2.2.1)
      exact coprime_prod_of_prime_gt hr_pr hgt
        (fun ℓ hℓ => ⟨hUh_pr ℓ hℓ, (hEhN_info ℓ (hUh_sub hℓ)).2.2⟩)
        (fun ℓ hℓ => ⟨hDt_pr ℓ hℓ, (hEtN_info ℓ (hDt_sub hℓ)).2.2⟩)
    have hS_cop : ∀ s ∈ swTrapPrimes N wS.2.1.val wS.2.2.1.val wS.2.2.2.1.val wS.2.2.2.2.val,
        Nat.Coprime s d_mod := fun s hs => by
      have hs_pr := (mem_swSharpPrimes_iff.mp hs).1
      have hgt : zs < (s : ℝ) := (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hs_pr.pos)).mp
        ((hcut_val ▸ hwS_spec.2.2.2.2.2).trans (mem_swSharpPrimes_log_iff.mp hs).2.2.1)
      exact coprime_prod_of_prime_gt hs_pr hgt
        (fun ℓ hℓ => ⟨hUh_pr ℓ hℓ, (hEhN_info ℓ (hUh_sub hℓ)).2.2⟩)
        (fun ℓ hℓ => ⟨hDt_pr ℓ hℓ, (hEtN_info ℓ (hDt_sub hℓ)).2.2⟩)
    set ER := cR + sR * logP p + fR * Real.log (4 + |t|)
    set ES := cS + sS * logP p + fS * Real.log (4 + |t|)
    have hlog4 : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    have hER_nn : 0 ≤ ER := by have := hlogP_nn p hp; dsimp [ER]; positivity
    have hES_nn : 0 ≤ ES := by have := hlogP_nn p hp; dsimp [ES]; positivity
    set Q_cop := (famQSet N sp).filter (fun q => Nat.Coprime q d_mod)
    have hQ_cop_bd : DecompPrimeL2Bounds Q_cop (fun _ => 1) q0 qh :=
      hqBd.mono_subset (Finset.filter_subset _ _) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) (fun _ _ => zero_le_one)
    have hQ_l1 := decompPrimeL2Bounds_to_mixed_l1 c.swPrimMoments hUh_pr hUh3 hDt_pr hDt3 hdisj_p
      (fun q hq => (mem_swSharpPrimes_iff.mp (Finset.mem_filter.mp hq).1).1.pos)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun _ _ => zero_le_one) hQ_cop_bd t
    have hsum_le :
        (∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
          ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ),
            famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t) ≤
        (ER * ES) *
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
            ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ),
              ‖primeCharSum Q_cop (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ψ_h hψ => ?_
      have hψp : ψ_h.IsPrimitive := (Finset.mem_filter.mp hψ).2
      have hsub_t : (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ) ⊆
          Finset.univ := by split_ifs <;> simp
      rw [Finset.mul_sum]
      calc ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ),
            famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t
          ≤ ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ),
            (ER * ES) * ‖primeCharSum Q_cop (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ := by
            refine Finset.sum_le_sum fun χ_t hχ => ?_
            have hcond := coprimeDirichletCharMul_cond_gt_one hUh_pr hDt_pr hdisj_p hψp hχ
            have hcond_pos : 0 < (coprimeDirichletCharMul ψ_h χ_t).conductor := by lia
            have : NeZero (coprimeDirichletCharMul ψ_h χ_t).conductor := ⟨hcond_pos.ne'⟩
            have hR_le : ‖primeCharSum (famRSet k N sp f) (famRWeight k sp f) (coprimeDirichletCharMul ψ_h χ_t) t‖ ≤ ER := by
              have hreq : primeCharSum (famRSet k N sp f) (famRWeight k sp f) (coprimeDirichletCharMul ψ_h χ_t) t =
                  trapezoidPrimeSum wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val N
                    (coprimeDirichletCharMul ψ_h χ_t).primitiveCharacter t := by
                unfold famRSet famRWeight; dsimp only [f]; simp only [hwR]
                exact swTrapPrimeCharSum_eq_trapezoidPrimeSum hR_cop _ t
              rw [hreq]
              exact (hR_env _ _ (coprimeDirichletCharMul ψ_h χ_t).primitiveCharacter_isPrimitive hcond.2.1 t).trans
                (by dsimp [ER]; linarith [mul_le_mul_of_nonneg_left hcond.2.2 hsR0])
            have hS_le : ‖primeCharSum (famSSet k N f) (famSWeight k f) (coprimeDirichletCharMul ψ_h χ_t) t‖ ≤ ES := by
              have hseq : primeCharSum (famSSet k N f) (famSWeight k f) (coprimeDirichletCharMul ψ_h χ_t) t =
                  trapezoidPrimeSum wS.2.1.val wS.2.2.1.val wS.2.2.2.1.val wS.2.2.2.2.val N
                    (coprimeDirichletCharMul ψ_h χ_t).primitiveCharacter t := by
                unfold famSSet famSWeight; dsimp only [f]; simp only [fwSWinIdx, hwS]
                exact swTrapPrimeCharSum_eq_trapezoidPrimeSum hS_cop _ t
              rw [hseq]
              exact (hS_env _ _ (coprimeDirichletCharMul ψ_h χ_t).primitiveCharacter_isPrimitive hcond.2.1 t).trans
                (by dsimp [ES]; linarith [mul_le_mul_of_nonneg_left hcond.2.2 hsS0])
            unfold famCharTripleNorm
            rw [primeCharSum_eq_filter_coprime (famQSet N sp)]
            have hRS : ‖primeCharSum (famRSet k N sp f) (famRWeight k sp f) (coprimeDirichletCharMul ψ_h χ_t) t‖ *
                ‖primeCharSum (famSSet k N f) (famSWeight k f) (coprimeDirichletCharMul ψ_h χ_t) t‖ ≤ ER * ES :=
              mul_le_mul hR_le hS_le (norm_nonneg _) hER_nn
            calc ‖primeCharSum Q_cop (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ *
                  ‖primeCharSum (famRSet k N sp f) (famRWeight k sp f) (coprimeDirichletCharMul ψ_h χ_t) t‖ *
                  ‖primeCharSum (famSSet k N f) (famSWeight k f) (coprimeDirichletCharMul ψ_h χ_t) t‖
                = ‖primeCharSum Q_cop (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ *
                  (‖primeCharSum (famRSet k N sp f) (famRWeight k sp f) (coprimeDirichletCharMul ψ_h χ_t) t‖ *
                   ‖primeCharSum (famSSet k N f) (famSWeight k f) (coprimeDirichletCharMul ψ_h χ_t) t‖) := by ring
              _ ≤ ‖primeCharSum Q_cop (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ * (ER * ES) :=
                  mul_le_mul_of_nonneg_left hRS (norm_nonneg _)
              _ = (ER * ES) * ‖primeCharSum Q_cop (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ := by ring
        _ ≤ ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ),
            (ER * ES) * ‖primeCharSum Q_cop (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_t fun _ _ _ => by positivity
    have hphi_d_pos : 0 < ∏ ℓ ∈ p.1, ((ℓ : ℝ) - 1) := Finset.prod_pos fun ℓ hℓ => by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hDt3 ℓ hℓ
      linarith
    have hcast_dt : ((∏ ℓ ∈ p.1, ℓ : ℕ) : ℝ) = ∏ ℓ ∈ p.1, (ℓ : ℝ) := by push_cast; rfl
    dsimp only at hQ_l1; rw [hcast_dt] at hQ_l1
    have hc_nn : 0 ≤ P_R E_h N * cAbs p := mul_nonneg hPR_nn (abs_nonneg _)
    set Ssum : ℝ := ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
      ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ),
        famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t
    set Qsum : ℝ := ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
      ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ),
        ‖primeCharSum Q_cop (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖
    calc P_R E_h N * ((cAbs p / (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ)) * Ssum)
        = (P_R E_h N * cAbs p) * ((1 / (∏ ℓ ∈ p.1, ((ℓ : ℝ) - 1))) * Ssum) := by rw [htot_dt]; ring
      _ ≤ (P_R E_h N * cAbs p) * ((ER * ES) * ((1 / (∏ ℓ ∈ p.1, ((ℓ : ℝ) - 1))) * Qsum)) := by
            refine mul_le_mul_of_nonneg_left ?_ hc_nn
            calc (1 / (∏ ℓ ∈ p.1, ((ℓ : ℝ) - 1))) * Ssum
                ≤ (1 / (∏ ℓ ∈ p.1, ((ℓ : ℝ) - 1))) * ((ER * ES) * Qsum) :=
                  mul_le_mul_of_nonneg_left hsum_le (by positivity)
              _ = (ER * ES) * ((1 / (∏ ℓ ∈ p.1, ((ℓ : ℝ) - 1))) * Qsum) := by ring
      _ ≤ (P_R E_h N * cAbs p) * ((ER * ES) *
            (effInterpWeight c.swPrimMoments 0 p.2 * q0 +
             effInterpWeight c.swPrimMoments (1 / 2) p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(1 / 2 : ℝ)) * qh)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ_l1 (mul_nonneg hER_nn hES_nn)) hc_nn
      _ = wP p * (ER * ES) := by
            dsimp [wP]; simp only [neg_zero, Real.rpow_zero, mul_one]; ring
  have hkm_sp := swKernelMomTuple_spec c.mode
  have hspec := double_spectral_integral_le S_act wP logP hwP_nn hlogP_nn
    (by positivity : 0 ≤ (g.cap : ℝ) / (c.stepInv : ℝ)) hlogP_le
    (swMellinKerNorm_nonneg c.mode) (swMellinKerNorm_even c.mode)
    (integrableOn_swMellinKerNorm_Ioi c.mode)
    (integrableOn_log_mul_swMellinKerNorm_Ioi c.mode)
    (integrableOn_log_sq_mul_swMellinKerNorm_Ioi c.mode)
    hkm_sp.2.2.2.2.1.le hkm_sp.2.2.2.2.2.1.le hkm_sp.2.2.2.2.2.2.le
    hcR0 hsR0 hfR0 hcS0 hsS0 hfS0 hmass_le hlogM_le
    ((integrable_famSpecIntegrand k c T_N H_N g.cap N sp f).const_mul (P_R E_h N)) hpt
  cases hmode : c.mode <;> simpa [swKernelMomTuple, hmode] using hspec

end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
