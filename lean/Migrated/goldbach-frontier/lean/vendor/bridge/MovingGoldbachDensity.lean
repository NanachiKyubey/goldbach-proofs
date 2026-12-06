import MovingGoldbach

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- Targets in the prescribed sum class attaining the absolute ordered-pair
threshold in a physical window of width `W`. -/
noncomputable def movingMultiplicityTargets (q a b X : ℕ) (W K : ℝ) : Finset ℕ :=
  (progressionTargetWindow q a b (W/X) X).filter fun Y =>
    K ≤ ((progressionLocalPrimePairs q a b (W/X) X Y).card : ℝ)

theorem mem_movingMultiplicityTargets {q a b X Y : ℕ} {W K : ℝ} (hX : 0 < X) (hW : 0 ≤ W) :
    Y ∈ movingMultiplicityTargets q a b X W K ↔
      X < Y ∧ (Y : ℝ) ≤ X+W ∧ Even Y ∧ Y ≡ a+b [MOD q] ∧
      K ≤ ((progressionLocalPrimePairs q a b (W/X) X Y).card : ℝ) := by
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hend : (1+W/X)*(X : ℝ) = X+W := by rw [add_mul, one_mul, div_mul_cancel₀ _ hx.ne']
  simp only [movingMultiplicityTargets, mem_filter, mem_progressionTargetWindow (div_nonneg hW hx.le),
    hend, and_assoc]

private theorem progression_fiber_card_le (q a b X Y : ℕ) (δ : ℝ) :
    (progressionLocalPrimePairs q a b δ X Y).card ≤ (progressionPairPrimes q a δ X).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro e he
    exact (mem_product.mp (mem_filter.mp he).1).1
  · rintro ⟨p,r⟩ he ⟨s,t⟩ hf hfst
    have heq : p+r = Y := (mem_filter.mp he).2
    have hfq : s+t = Y := (mem_filter.mp hf).2
    change p = s at hfst
    exact Prod.ext hfst (by omega)

/-- If targets below the threshold can absorb at most half the total,
at least half the second prime population occurs as a lower bound for the
number of targets reaching the threshold. -/
theorem moving_many_targets_from_prime_counts {q a b X : ℕ} {W K : ℝ}
    (hX : 4 ≤ X) (hW : 0 ≤ W) (hK : 0 ≤ K)
    (hpa : 0 < (progressionPairPrimes q a (W/X) X).card)
    (hbudget : ((progressionTargetWindow q a b (W/X) X).card : ℝ)*K ≤
      ((progressionPairPrimes q a (W/X) X).card : ℝ)*(progressionPairPrimes q b (W/X) X).card/2) :
    ((progressionPairPrimes q b (W/X) X).card : ℝ)/2 ≤
      ((movingMultiplicityTargets q a b X W K).card : ℝ) := by
  let δ := W/(X : ℝ)
  let A : ℝ := (progressionPairPrimes q a δ X).card
  let B : ℝ := (progressionPairPrimes q b δ X).card
  let S := progressionTargetWindow q a b δ X
  let G := movingMultiplicityTargets q a b X W K
  let F (Y : ℕ) : ℝ := (progressionLocalPrimePairs q a b δ X Y).card
  have hA : 0 < A := Nat.cast_pos.mpr hpa
  have hG : G ⊆ S := filter_subset ..
  have htotal : ∑ Y ∈ S, F Y = A*B :=
    progression_local_pairs_total q a b (div_nonneg hW (Nat.cast_nonneg X)) hX
  have bad : ∑ Y ∈ S \ G, F Y ≤ A*B/2 := calc
    _ ≤ ∑ _Y ∈ S \ G, K := by
      apply sum_le_sum
      intro Y hY
      obtain ⟨hs,hg⟩ := mem_sdiff.mp hY
      exact (lt_of_not_ge (fun hk => hg (mem_filter.mpr ⟨hs,hk⟩))).le
    _ = ((S \ G).card : ℝ)*K := by simp
    _ ≤ (S.card : ℝ)*K := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr <| card_le_card sdiff_subset) hK
    _ ≤ _ := hbudget
  have good : ∑ Y ∈ G, F Y ≤ (G.card : ℝ)*A := calc
    _ ≤ ∑ _Y ∈ G, A := sum_le_sum fun Y _ => Nat.cast_le.mpr (progression_fiber_card_le q a b X Y δ)
    _ = _ := by simp
  have split := sum_sdiff (f := F) hG
  change B/2 ≤ (G.card : ℝ)
  apply (mul_le_mul_iff_right₀ hA).mp
  linarith only [bad,good,split,htotal]

/-- A single GRH constant suffices for all moving moduli, widths and reduced
classes. Both the number of targets and the required multiplicity are linear
in the physical window length. -/
theorem moving_progression_goldbach_density (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ (X q a b : ℕ) (W : ℝ), 4 ≤ X → 0 < q →
      a.Coprime q → b.Coprime q → W ≤ X →
      C*(q.totient : ℝ)*Real.sqrt X*Real.log (2*(q : ℝ)*X)^2 ≤ W →
      W/(8*(q.totient : ℝ)*Real.log X) ≤ ((movingMultiplicityTargets q a b X W
        (W*q/(64*(q.totient : ℝ)^2*(Real.log X)^2))).card : ℝ) := by
  obtain ⟨C,hC,h₄⟩ := grh_progression_pair_primes_lower_four H
  let C' := max 2 C
  refine ⟨C',le_max_left ..,?_⟩
  intro X q a b W hX hq ha hb htop hw
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hx₄ : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hL := Real.log_pos (show (1 : ℝ) < X by linarith)
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hl : 0 < Real.log (2*(q : ℝ)*X) :=
    Real.log_pos (by nlinarith only [hx₄,mul_le_mul_of_nonneg_right hqr hx.le])
  have hW : 0 < W := lt_of_lt_of_le (by dsimp [C']; positivity) hw
  let δ := W/(X : ℝ)
  have hδ : 0 < δ := div_pos hW hx
  have hδ₁ : δ ≤ 1 := (div_le_one hx).mpr htop
  have hwidth : δ*(X : ℝ) = W := div_mul_cancel₀ _ hx.ne'
  have hbnd : C*(q.totient : ℝ)*Real.sqrt X*Real.log (2*(q : ℝ)*X)^2 ≤ δ*X := by
    rw [hwidth]
    exact le_trans (by dsimp [C'] at hw ⊢; gcongr; exact le_max_right 2 C) hw
  have hqW : (q : ℝ) ≤ W := hwidth ▸
    grh_window_modulus_le hX hq (le_max_left 2 C) hδ₁ (hwidth.symm ▸ hw)
  let N := W/(4*(q.totient : ℝ)*Real.log X)
  let K := W*q/(64*(q.totient : ℝ)^2*(Real.log X)^2)
  have hN : 0 < N := by dsimp [N]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have count (r : ℕ) (hr : r.Coprime q) : N ≤ ((progressionPairPrimes q r δ X).card : ℝ) := by
    have h := h₄ X q r δ hX hq hr hδ hδ₁ hbnd
    rw [show δ/(4*(q.totient : ℝ))*X = W/(4*q.totient) by rw [← hwidth]; ring] at h
    dsimp only [N]
    rw [← div_div]
    exact (div_le_iff₀ hL).mpr h
  have hsize : ((progressionTargetWindow q a b δ X).card : ℝ) ≤ 2*(W/q) := calc
    _ ≤ 1+δ*X/q := progression_target_window_card_le hq a b X hδ.le
    _ ≤ _ := by rw [hwidth]; linarith only [(one_le_div hq').mpr hqW]
  have hbudget : ((progressionTargetWindow q a b δ X).card : ℝ)*K ≤
      ((progressionPairPrimes q a δ X).card : ℝ)*(progressionPairPrimes q b δ X).card/2 := calc
    _ ≤ (2*(W/q))*K := mul_le_mul_of_nonneg_right hsize hK
    _ = N*N/2 := by dsimp [K,N]; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul (count a ha) (count b hb) hN.le (Nat.cast_nonneg _)) (by norm_num)
  have hpa := Nat.cast_pos.mp (hN.trans_le (count a ha))
  calc
    _ = N/2 := by dsimp [N]; ring
    _ ≤ ((progressionPairPrimes q b δ X).card : ℝ)/2 :=
      div_le_div_of_nonneg_right (count b hb) (by norm_num)
    _ ≤ _ := moving_many_targets_from_prime_counts hX hW.le hK hpa hbudget

/-- On every sufficiently large square-root times logarithm-squared window
there are at least `sqrt(X) log(X)` distinct even targets, each having at
least `sqrt(X)` ordered prime pairs inside the same half-scale window. -/
theorem sqrt_window_many_targets_and_pairs (H : DirichletLZerosOnLine) :
    ∃ D : ℝ, 0 < D ∧ ∃ T : ℕ, ∀ X ≥ T,
      let W := D*Real.sqrt X*(Real.log X)^2
      Real.sqrt X*Real.log X ≤
        ((movingMultiplicityTargets 1 1 1 X W (Real.sqrt X)).card : ℝ) := by
  obtain ⟨C,hC,h⟩ := moving_progression_goldbach_density H
  let D := max 64 (4*C)
  have hD₆₄ : 64 ≤ D := le_max_left ..
  have hD : 0 < D := lt_of_lt_of_le (by norm_num : (0 : ℝ)<64) hD₆₄
  obtain ⟨U,hU⟩ := exists_nat_ge (Real.exp (48*D))
  refine ⟨D,hD,max 4 U,?_⟩
  intro X hX
  have h4 := (le_max_left 4 U).trans hX
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  let L := Real.log (X : ℝ)
  let W := D*Real.sqrt X*L^2
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hbig : 48*D ≤ L := (Real.le_log_iff_exp_le hx).mpr
    (hU.trans (Nat.cast_le.mpr ((le_max_right 4 U).trans hX)))
  have hTaylor := Real.pow_div_factorial_le_exp (L/2) (by positivity) 3
  rw [Real.exp_half,Real.exp_log hx] at hTaylor
  norm_num at hTaylor
  have hDL : D*L^2 ≤ Real.sqrt X := by
    nlinarith only [mul_le_mul_of_nonneg_right hbig (sq_nonneg L),hTaylor]
  have htop : W ≤ X := calc
    _ = (D*L^2)*Real.sqrt X := by dsimp [W]; ring
    _ ≤ Real.sqrt X*Real.sqrt X := mul_le_mul_of_nonneg_right hDL (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hx.le
  have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ)<2)
    (show (2 : ℝ) ≤ X by exact_mod_cast (by omega : 2 ≤ X))
  have hlog₂ : Real.log (2*(X : ℝ))^2 ≤ 4*L^2 := by
    rw [Real.log_mul (by norm_num) hx.ne']
    calc
      _ ≤ (2*L)^2 := pow_le_pow_left₀ (add_nonneg (by positivity) hL.le)
        (by dsimp [L]; linarith only [hlog2]) 2
      _ = _ := by ring
  have hw : C*((1 : ℕ).totient : ℝ)*Real.sqrt X*Real.log (2*(1 : ℝ)*X)^2 ≤ W := by
    simp only [Nat.totient_one,Nat.cast_one,mul_one]
    calc
      _ ≤ C*Real.sqrt X*(4*L^2) := mul_le_mul_of_nonneg_left hlog₂ (by positivity)
      _ = 4*C*Real.sqrt X*L^2 := by ring
      _ ≤ W := by dsimp [W,D]; gcongr; exact le_max_right ..
  have hmany := h X 1 1 1 W h4 (by decide) (by decide) (by decide) htop
    (by simpa only [Nat.cast_one] using hw)
  simp only [Nat.totient_one, Nat.cast_one, one_pow, mul_one] at hmany
  have hprice : 64*(Real.sqrt X*L^2) ≤ W := calc
    _ ≤ D*(Real.sqrt X*L^2) := mul_le_mul_of_nonneg_right hD₆₄ (by positivity)
    _ = _ := by dsimp [W]; ring
  have hpairs : Real.sqrt X ≤ W/(64*L^2) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hprice])
  calc
    _ ≤ W/(8*L) := (le_div_iff₀ (by positivity)).mpr (by
      nlinarith only [hprice,mul_nonneg (Real.sqrt_nonneg (X : ℝ)) (sq_nonneg L)])
    _ ≤ _ := hmany
    _ ≤ _ := Nat.cast_le.mpr (card_le_card (by
      intro Y hY
      obtain ⟨hs,hk⟩ := mem_filter.mp hY
      exact mem_filter.mpr ⟨hs,hpairs.trans hk⟩))

end GoldbachBridge.RoughReflection
