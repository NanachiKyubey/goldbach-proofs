import Goldbach.DoubleSieve5ProfilesAuxAtoms
import Goldbach.DoubleSieve5ProfilesAuxPhysical
import Goldbach.DoubleSieve5ProfilesAuxSymmetry

/-! The two concrete positive compensations obey the frozen physical comparison. -/

namespace Goldbach.DS5Profile

open Finset DS5Plan DS5Pieces
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical

attribute [local irreducible] mesh

noncomputable section

private theorem atomTuples_nonempty {k X n : ℕ} {g : Layout} {j : FineBox k}
    (h : primeBoxAtom g X n j ≠ 0) : (atomTuples g X n j).Nonempty := card_pos.mp (Nat.pos_of_ne_zero h)

private theorem atom_length {k X n : ℕ} {g : Layout} {j : FineBox k} (h : primeBoxAtom g X n j ≠ 0) :
    n.primeFactorsList.length = k := by
  obtain ⟨p, hp⟩ := atomTuples_nonempty h
  simpa only [List.length_ofFn] using (ofFn_prime_perm hp).length_eq.symm

private theorem atom_labels {k X n : ℕ} {g : Layout} {j : FineBox k}
    {p : Fin k → Fin (Y X + 1)} (hp : p ∈ atomTuples g X n j) (hs : Squarefree n) :
    ∃ e : Fin k ≃ PrimeLabel n, ∀ i, (p i).val = labelPrime n (e i) := by
  have hperm := ofFn_prime_perm hp
  have hlen : n.primeFactorsList.length = k := hperm.length_eq.symm.trans List.length_ofFn
  have hmem (i : Fin k) : (p i).val ∈ n.primeFactorsList := hperm.mem_iff.mp (List.mem_ofFn.mpr ⟨i, rfl⟩)
  let f (i : Fin k) := (List.mem_iff_get.mp (hmem i)).choose
  have hf (i : Fin k) : labelPrime n (f i) = (p i).val := (List.mem_iff_get.mp (hmem i)).choose_spec
  have hp' : Function.Injective (fun i => (p i).val) := List.nodup_ofFn.mp
    (hperm.nodup_iff.mpr hs.nodup_primeFactorsList)
  have hfi : Function.Injective f := fun i j h => hp' ((hf i).symm.trans ((congrArg (labelPrime n) h).trans (hf j)))
  let e : Fin k ≃ PrimeLabel n := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi, by simp [hlen]⟩)
  exact ⟨e, fun i => (hf i).symm⟩

private theorem enlarged_at_atom {k X n : ℕ} {g : Layout} {j : FineBox k} {p : Fin k → Fin (Y X + 1)}
    (hp : p ∈ atomTuples g X n j) (hX : 3 ≤ X) (hlog : 4 * (mesh : ℝ) ≤ Real.log (x X))
    (hn : 1 < n) (hn₀ : x X / 16 ≤ n) (hn₁ : n ≤ Y X) (hs : Squarefree n)
    (hopen : openType g (relativePrimeVector n)) :
    ∃ e : Fin k ≃ PrimeLabel n, (relativePrimeVector n ∘ e) ∈ enlargedSlice g (fun i => (j i).val) := by
  obtain ⟨e, he⟩ := atom_labels hp hs
  refine ⟨e, (e.sum_comp (relativePrimeVector n)).trans hopen.1, fun i => hopen.2.1 (e i), fun i => ?_⟩
  have hp' := (mem_filter.mp hp).2.2 i
  have hpx : (p i).val ≤ n := Nat.le_of_mem_primeFactorsList
    ((ofFn_prime_perm hp).mem_iff.mp (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have hℓ : 0 < Real.log (x X) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hm : (0 : ℝ) < mesh := Nat.cast_pos.mpr (by norm_num [mesh])
  have htol : 4 / Real.log (x X) ≤ 1 / (mesh : ℝ) := by
    rw [div_le_div_iff₀ hℓ hm, one_mul]
    exact hlog
  have hnear := (relative_abs_log_close hX hn hn₀ hn₁ hp'.1.one_le hpx).trans htol
  obtain ⟨h₀, h₁⟩ := abs_le.mp hnear
  change cellLo (j i).val - 2 / (mesh : ℝ) ≤ relativePrimeVector n (e i) ∧
    relativePrimeVector n (e i) ≤ cellHi (j i).val + 2 / (mesh : ℝ)
  rw [relativePrimeVector, ← he i]
  have hnon : 0 ≤ 1 / (mesh : ℝ) := by positivity
  have hlo : cellLo (j i).val ≤ Real.log ((p i).val : ℝ) / Real.log (x X) := hp'.2.2.1
  have hhi : Real.log ((p i).val : ℝ) / Real.log (x X) < cellHi (j i).val := hp'.2.2.2
  rw [show (2 : ℝ) / (mesh : ℝ) = 2 * (1 / (mesh : ℝ)) by ring]
  exact ⟨by linarith only [hlo, h₀, hnon], by linarith only [hhi, h₁, hnon]⟩

private theorem positiveWeight_between {X n : ℕ} {g : Layout} {τ : Table} {w : DSWeight} {neg : Bool}
    (hX : 3 ≤ X) (hn : 1 < n) (hnY : n ≤ Y X) (hs : Squarefree n)
    (hφ : srPhi (sr2Z (Y X) g.cutoff) n = 1) (hw : 0 ≤ w X n) (hlo : 2 ≤ n.primeFactorsList.length)
    (hhi : n.primeFactorsList.length ≤ 7) {A B : ℝ}
    (hbound : ∀ j : FineBox n.primeFactorsList.length, primeBoxAtom g X n j ≠ 0 →
      A ≤ boxShare neg g τ j ∧ boxShare neg g τ j ≤ B) :
    w X n * Real.log (x X) * A ≤ positiveWeight neg g τ w X n ∧
      positiveWeight neg g τ w X n ≤ w X n * Real.log (x X) * B := by
  let k := n.primeFactorsList.length - 1
  have hk : k + 1 = n.primeFactorsList.length := by dsimp [k]; omega
  have hkm : k ∈ Icc 1 6 := mem_Icc.mpr ⟨by omega, by omega⟩
  have hC (j : FineBox (k + 1)) (hj : primeBoxAtom g X n j ≠ 0) :=
    (show ∀ m, m = n.primeFactorsList.length → ∀ j : FineBox m, primeBoxAtom g X n j ≠ 0 →
      A ≤ boxShare neg g τ j ∧ boxShare neg g τ j ≤ B from fun _ hm => hm.symm ▸ hbound) _ hk j hj
  have hcount : (∑ j : FineBox (k + 1), (primeBoxAtom g X n j : ℝ)) = ((k + 1).factorial : ℝ) := by
    exact_mod_cast primeBoxAtom_sum_eq_factorial (g := g) hX (by omega : 0 < n) hnY hs hk.symm
      (fun q hq => (phi_eq_one_iff.mp hφ).2 q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq))
  have hex : positiveWeight neg g τ w X n = w X n * Real.log (x X) *
      ((1 / ((k + 1).factorial : ℝ)) * ∑ j : FineBox (k + 1), boxShare neg g τ j * primeBoxAtom g X n j) := by
    rw [positiveWeight, if_pos hs, positiveUndeleted, sum_eq_single_of_mem k hkm]
    intro r _ hr
    have hz (j : FineBox (r + 1)) : primeBoxAtom g X n j = 0 := by
      by_contra h
      exact hr (Nat.succ.inj ((atom_length h).symm.trans hk.symm))
    simp [hz]
  have hlower : A * ((k + 1).factorial : ℝ) ≤
      ∑ j : FineBox (k + 1), boxShare neg g τ j * (primeBoxAtom g X n j : ℝ) := by
    rw [← hcount, mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases h : primeBoxAtom g X n j = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (hC j h).1 (Nat.cast_nonneg _)
  have hupper : (∑ j : FineBox (k + 1), boxShare neg g τ j * (primeBoxAtom g X n j : ℝ)) ≤
      B * ((k + 1).factorial : ℝ) := by
    rw [← hcount, mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases h : primeBoxAtom g X n j = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (hC j h).2 (Nat.cast_nonneg _)
  have hF : 0 < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have c : 0 ≤ w X n * Real.log (x X) := mul_nonneg hw (Real.log_natCast_nonneg _)
  rw [hex, one_div_mul_eq_div]
  exact ⟨mul_le_mul_of_nonneg_left ((le_div_iff₀ hF).mpr hlower) c,
    mul_le_mul_of_nonneg_left ((div_le_iff₀ hF).mpr hupper) c⟩

private theorem lower_positiveWeight {X n : ℕ} {g : Layout} {τ : Table} {w : DSWeight} {neg : Bool}
    (hτ : TableOK τ) (hH : 0 < g.H) (ht : 1 / 8 < g.cutoff) (hX : 3 ≤ X)
    (hlog : 4 * (mesh : ℝ) ≤ Real.log (x X)) (hn₀ : x X / 16 ≤ n) (hnY : n ≤ Y X)
    (hn : 1 < n) (hp : ¬ n.Prime) (hs : Squarefree n)
    (hφ : srPhi (sr2Z (Y X) g.cutoff) n = 1) (hw : w X n = 1) :
    Real.log (x X) * positiveScore neg g τ (relativePrimeVector n) ≤ positiveWeight neg g τ w X n := by
  have hlen := primeFactorsList_length_ge_two_of_not_prime hn hp
  have hk := rough_length_le_seven hX (by omega) hnY ht hφ
  have hopen := relativePrimeVector_openType hH (by linarith) hn hnY hs hφ
  have hboxes (j : FineBox n.primeFactorsList.length) (hj : primeBoxAtom g X n j ≠ 0) :
      positiveScore neg g τ (relativePrimeVector n) ≤ boxShare neg g τ j ∧ boxShare neg g τ j ≤ 10 ^ 5 := by
    obtain ⟨p, hpr⟩ := atomTuples_nonempty hj
    obtain ⟨e, he⟩ := enlarged_at_atom hpr hX hlog hn hn₀ hnY hs hopen
    refine ⟨?_, (boxShare_bounds hk neg g hτ j).2⟩
    have heq : positiveScore neg g τ (relativePrimeVector n ∘ e) = positiveScore neg g τ (relativePrimeVector n) := by
      unfold positiveScore
      rw [score_reindex]
    rw [← heq]
    refine le_fineCoefficient g (F := positiveScore neg g τ) ?_ he
    intro y
    have h := score_abs_le_surcharge hk g hτ y
    unfold positiveScore
    refine max_le (by norm_num) ?_
    split_ifs
    · exact (neg_le_abs _).trans h
    · exact (le_abs_self _).trans h
  simpa only [hw, one_mul] using
    (positiveWeight_between hX hn hnY hs hφ (show 0 ≤ w X n by simp [hw]) hlen hk hboxes).1

private theorem upper_leftPositiveWeight {M Wp Qp : Table} {c : ℝ} (hc : Certificate M Wp Qp c)
    {X n : ℕ} (hX : 16 ≤ X) (hlog : 4 * (mesh : ℝ) ≤ Real.log (x X)) :
    leftPositiveWeight M X n ≤ augmented Qp X n := by
  by_cases hR : leftPositiveWeight M X n = 0
  · rw [hR]
    exact augmented_nonneg hc (by omega) n
  have hs : Squarefree n := by
    by_contra hh
    exact hR (positiveWeight_eq_zero (.inr hh))
  have hRU : positiveUndeleted false leftLayout M rampLeft X n ≠ 0 := by
    simpa only [leftPositiveWeight, positiveWeight, if_pos hs] using hR
  have ⟨hw, hn', hrough⟩ := positiveUndeleted_rough hRU
  have hI : n ∈ leftExtended X := by
    by_contra hnot
    exact hw (rampLeft_eq_zero_of_notMem (by omega) hnot)
  have ⟨hn₀, hnY⟩ := rampLeft_support (by omega) hw
  have hn : 1 < n := by omega
  have hnr : x X / 16 ≤ n := by
    have h : X ≤ n * 16 := by omega
    exact (div_le_iff₀ (by norm_num)).mpr (by unfold x; exact_mod_cast h)
  have hφ : srPhi (sr2Z (Y X) leftLayout.cutoff) n = 1 := phi_eq_one_iff.mpr
    ⟨hn', fun p hp => hrough p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩
  have hk := rough_length_le_seven (by omega) hn' hnY (by norm_num [Layout.cutoff, leftLayout]) hφ
  have hlen : 2 ≤ n.primeFactorsList.length := by
    have hsum : (∑ k ∈ Icc 1 6, 1 / ((k + 1).factorial : ℝ) *
        ∑ j : FineBox (k + 1), boxShare false leftLayout M j * primeBoxAtom leftLayout X n j) ≠ 0 := by
      intro h
      exact hRU (by unfold positiveUndeleted; rw [h, mul_zero])
    obtain ⟨k, hki, hterm⟩ := exists_ne_zero_of_sum_ne_zero hsum
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hterm)
    have he : primeBoxAtom leftLayout X n j ≠ 0 := by intro h; simp [h] at hj
    rw [atom_length he]
    exact Nat.succ_le_succ (mem_Icc.mp hki).1
  have hopen := relativePrimeVector_openType (by norm_num [leftLayout]) (by norm_num [Layout.cutoff, leftLayout]) hn hnY hs hφ
  obtain ⟨hQ, hMQ⟩ := hc.signs _ _ hlen hk hopen
  have hl : 0 < Real.log (x X) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  let B := score leftLayout Qp (relativePrimeVector n) + properCover X n / Real.log (x X)
  have hB : 0 ≤ B := add_nonneg hQ (div_nonneg (properCover_nonneg X n) hl.le)
  have hbound (j : FineBox n.primeFactorsList.length) (hj : primeBoxAtom leftLayout X n j ≠ 0) :
      0 ≤ boxShare false leftLayout M j ∧ boxShare false leftLayout M j ≤ B := by
    have hshare := boxShare_bounds hk false leftLayout hc.layout.1 j
    obtain ⟨p, hp⟩ := atomTuples_nonempty hj
    obtain ⟨e, he⟩ := enlarged_at_atom hp (by omega) hlog hn hnr hnY hs hopen
    refine ⟨hshare.1, ?_⟩
    by_cases hwall : meetsWall leftLayout (fun i => (j i).val)
    · obtain ⟨S, hS, a, ha, hstrip⟩ := enlarged_wall_strip he hwall
      have hS' := (map_mem_properGroups e S).mpr hS
      have heq : (∑ i ∈ S.map e.toEmbedding, relativePrimeVector n i) =
          ∑ i ∈ S, (relativePrimeVector n ∘ e) i := sum_map _ _ _
      have hcap : 5 * (n.primeFactorsList.length : ℝ) / mesh ≤ 256 / (mesh : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show 5 * n.primeFactorsList.length ≤ 256 by omega)) (Nat.cast_nonneg _)
      have hcover := properCover_ge_of_strip hI hn hs hφ hS' ha (heq ▸ hstrip.trans hcap)
      have hdiv : (10 : ℝ) ^ 5 ≤ properCover X n / Real.log (x X) := (le_div_iff₀ hl).mpr hcover
      exact hshare.2.trans (hdiv.trans (le_add_of_nonneg_left hQ))
    · have hco : boxShare false leftLayout M j = max 0 (score leftLayout M (relativePrimeVector n)) := by
        have heq := fineCoefficient_of_constant (F := positiveScore false leftLayout M) he hwall
          (fun z hz => by unfold positiveScore; rw [score_constant_enlargedSlice hlen (by norm_num [leftLayout])
            (by norm_num [Layout.cutoff, leftLayout]) M hz he hwall])
        simpa only [boxShare, positiveScore, Bool.false_eq_true, if_false, score_reindex] using heq
      rw [hco]
      exact (max_le hQ hMQ).trans (le_add_of_nonneg_right (div_nonneg (properCover_nonneg X n) hl.le))
  have h := (positiveWeight_between (w := rampLeft) (by omega) hn hnY hs hφ (ramp_nonneg ..) hlen hk hbound).2
  calc leftPositiveWeight M X n ≤ rampLeft X n * Real.log (x X) * B := h
    _ ≤ Real.log (x X) * B := by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg hl.le hB) (ramp_le_one ..)
    _ = augmented Qp X n := by
      rw [augmented, weight, if_pos hI, supportedScore, if_pos ⟨hn, hs, hφ⟩]
      dsimp [B, relativePrimeVector, labelPrime]
      rw [mul_add, show Real.log (x X) * (properCover X n / Real.log (x X)) = properCover X n by
        rw [mul_comm, div_mul_cancel₀ _ hl.ne']]
      rfl

private theorem leftPositive_on_core {M : Table} (hM : TableOK M) {X n : ℕ} (hX : 16 ≤ X)
    (hlog : 4 * (mesh : ℝ) ≤ Real.log (x X)) (hi : n ∈ dsIv false X) (hp : ¬ n.Prime) :
    weight leftLayout M (dsIv false) X n ≤ leftPositiveWeight M X n := by
  rw [weight, if_pos hi, supportedScore]
  by_cases hgate : 1 < n ∧ Squarefree n ∧ srPhi (sr2Z (Y X) leftLayout.cutoff) n = 1
  · rw [if_pos hgate]
    have hw := rampLeft_eq_one (by omega) hi
    have hs := rampLeft_support (by omega) (X := X) (n := n) (by simp [hw])
    have hnr : x X / 16 ≤ n := (div_le_iff₀ (by norm_num)).mpr (by unfold x; exact_mod_cast (show X ≤ n * 16 by omega))
    calc _ ≤ Real.log (x X) * positiveScore false leftLayout M (relativePrimeVector n) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.log_natCast_nonneg _)
      _ ≤ _ := lower_positiveWeight hM (by norm_num [leftLayout]) (by norm_num [Layout.cutoff, leftLayout])
        (by omega) hlog hnr hs.2 hgate.1 hp hgate.2.1 hgate.2.2 hw
  · rw [if_neg hgate]
    exact positiveWeight_nonneg hM false (fun _ _ => ramp_nonneg ..) X n

private theorem rightPositive_on_partner {Wp : Table} (hWp : TableOK Wp) {X n : ℕ} (hX : 16 ≤ X)
    (hlog : 4 * (mesh : ℝ) ≤ Real.log (x X)) (hp : ¬ n.Prime) :
    -(weight rightLayout Wp rightExtended X n) ≤ rightPositiveWeight Wp X n := by
  unfold weight supportedScore
  split_ifs with hi hg
  · have hw := rampRight_eq_one (by omega) hi
    have hs := rampRight_support (by omega) (X := X) (n := n) (by simp [hw])
    have hnr : x X / 16 ≤ n := (div_le_iff₀ (by norm_num)).mpr (by unfold x; exact_mod_cast (show X ≤ n * 16 by omega))
    rw [← mul_neg]
    calc _ ≤ Real.log (x X) * positiveScore true rightLayout Wp (relativePrimeVector n) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.log_natCast_nonneg _)
      _ ≤ _ := lower_positiveWeight hWp (by norm_num [rightLayout]) (by norm_num [Layout.cutoff, rightLayout])
        (by omega) hlog hnr hs.2 hg.1 hp hg.2.1 hg.2.2 hw
  · rw [neg_zero]
    exact positiveWeight_nonneg hWp true (fun _ _ => ramp_nonneg ..) X n
  · rw [neg_zero]
    exact positiveWeight_nonneg hWp true (fun _ _ => ramp_nonneg ..) X n

private theorem right_partner_prime {Wp : Table} (hWp : Wp.constant = 10 ^ 8) {X j p : ℕ} (hX : 16 ≤ X)
    (hj : j ∈ dsIv false X) (hN : j + p ∈ dsTargetSet X) (hp : p.Prime) :
    weight rightLayout Wp rightExtended X p = Real.log (x X) := by
  simp only [dsIv, dsLo, dsHi, Bool.false_eq_true, if_false, mem_Ioc] at hj
  have ⟨hN₁, hN₂⟩ := (mem_filter.mp hN).2
  have hp₁ : X / 2 < p := by omega
  have hp₂ : p ≤ X := by omega
  have hX₀ : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hX' : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hdelta := epsShoulder_pos (X := X) (by omega)
  have hp₁' : x X / 2 < (p : ℝ) := (div_lt_iff₀ (by norm_num)).mpr (by unfold x; exact_mod_cast (show X < p * 2 by omega))
  have hp₂' : (p : ℝ) ≤ x X := Nat.cast_le.mpr hp₂
  have hi : p ∈ rightExtended X := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, by unfold Y; omega⟩,
    ⟨by linarith, by linarith⟩⟩
  have hy : 1 < x (Y X) := Nat.one_lt_cast.mpr (by unfold Y; omega)
  have hZ : sr2Z (Y X) rightLayout.cutoff ≤ p := by
    apply Nat.ceil_le.mpr
    refine (Real.rpow_le_rpow_of_exponent_le hy.le (show rightLayout.cutoff ≤ 1 / 2 by norm_num [Layout.cutoff, rightLayout])).trans ?_
    rw [← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_left (Nat.cast_nonneg p)).mpr
    have hY : x (Y X) = 2 * x X := by simp [Y, x]
    rw [hY]
    nlinarith [sq_nonneg ((p : ℝ) - x X / 2)]
  have hφ : srPhi (sr2Z (Y X) rightLayout.cutoff) p = 1 := phi_eq_one_iff.mpr
    ⟨hp.pos, fun q hq => by
      rw [Nat.Prime.primeFactors hp, mem_singleton] at hq
      simpa [hq] using hZ⟩
  rw [weight, if_pos hi, supportedScore, if_pos ⟨hp.one_lt, hp.squarefree, hφ⟩]
  change Real.log (x X) * score rightLayout Wp (relativePrimeVector p) = _
  rw [score_prime (by norm_num [Layout.admit, rightLayout]) Wp hp, hWp]
  norm_num

/-- The physical comparison holds for the exact box weights, including atoms on a mesh edge. -/
theorem positivePointwiseInputs {M Wp Qp : Table} {c : ℝ} (hc : Certificate M Wp Qp c) :
    sr2Eventually (PointwiseInputs (weight leftLayout M (dsIv false)) (weight rightLayout Wp rightExtended)
      (augmented Qp) (leftPositiveWeight M) (rightPositiveWeight Wp)) := by
  refine ⟨max 16 ⌈Real.exp (4 * (mesh : ℝ))⌉₊, by omega, ?_⟩
  intro X hX
  have hX₁ : 16 ≤ X := (le_max_left ..).trans hX
  have hlog : 4 * (mesh : ℝ) ≤ Real.log (x X) := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans hX)))
  obtain ⟨hM, hWp, _, _, hWp1, _⟩ := hc.layout
  refine ⟨?_, fun n => ⟨positiveWeight_nonneg hM false (fun _ _ => ramp_nonneg ..) X n,
    positiveWeight_nonneg hWp true (fun _ _ => ramp_nonneg ..) X n, upper_leftPositiveWeight hc hX₁ hlog⟩,
    fun _ => leftPositive_on_core hM hX₁ hlog, ?_, fun _ => rightPositive_on_partner hWp hX₁ hlog,
    fun _ _ => right_partner_prime hWp1 hX₁⟩
  · intro n hn
    by_contra hi
    exact hn (if_neg hi)
  · intro p hp
    unfold weight supportedScore
    split_ifs
    · change 0 ≤ Real.log (x X) * score rightLayout Wp (relativePrimeVector p)
      rw [score_prime (by norm_num [Layout.admit, rightLayout]) Wp hp, hWp1]
      exact mul_nonneg (Real.log_natCast_nonneg _) (by norm_num)
    · exact le_rfl
    · exact le_rfl

end

end Goldbach.DS5Profile
