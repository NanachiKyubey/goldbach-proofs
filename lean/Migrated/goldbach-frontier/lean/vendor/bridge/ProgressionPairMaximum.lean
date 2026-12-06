import ProgressionGoldbachDensity

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

theorem mem_progressionTargetWindow {q a b X Y : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    Y ∈ progressionTargetWindow q a b δ X ↔
      X < Y ∧ (Y : ℝ) ≤ (1+δ)*X ∧ Even Y ∧ Y ≡ a+b [MOD q] := by
  simp only [progressionTargetWindow, mem_filter, mem_Ioc,
    Nat.le_floor_iff (by positivity : 0 ≤ (1+δ)*(X : ℝ)), and_assoc]

/-- Distinct targets in the prescribed sum class occupy distinct blocks of
length `q` counted from the left endpoint. -/
theorem progression_target_window_card_le {q : ℕ} (hq : 0 < q) (a b X : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) : ((progressionTargetWindow q a b δ X).card : ℝ) ≤ 1+δ*X/q := by
  let S := progressionTargetWindow q a b δ X
  let w := δ*(X : ℝ)/q
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hinj : S.card ≤ (range (⌊w⌋₊+1)).card := by
    apply card_le_card_of_injOn (fun Y => (Y-X)/q)
    · intro Y hY
      obtain ⟨hl,hu,_,_⟩ := (mem_progressionTargetWindow hδ).mp hY
      have hidx : (↑((Y-X)/q) : ℝ)*q ≤ ↑(Y-X) := by exact_mod_cast Nat.div_mul_le_self (Y-X) q
      rw [Nat.cast_sub hl.le] at hidx
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply (Nat.le_floor_iff hw).mpr
      exact (le_div_iff₀ hq').mpr (by linarith only [hidx,hu])
    · intro Y hY Z hZ hquot
      obtain ⟨hxl,_,_,hy⟩ := (mem_progressionTargetWindow hδ).mp hY
      obtain ⟨hxz,_,_,hz⟩ := (mem_progressionTargetWindow hδ).mp hZ
      have hrem : (Y-X)%q = (Z-X)%q := Nat.ModEq.sub_right hxl.le hxz.le (hy.trans hz.symm)
      change (Y-X)/q = (Z-X)/q at hquot
      have hdiff : Y-X = Z-X := by
        calc
          _ = (Y-X)%q + q*((Y-X)/q) := (Nat.mod_add_div _ _).symm
          _ = (Z-X)%q + q*((Z-X)/q) := by rw [hrem,hquot]
          _ = _ := Nat.mod_add_div _ _
      omega
  rw [card_range] at hinj
  have hn : (S.card : ℝ) ≤ (⌊w⌋₊ : ℝ)+1 := by exact_mod_cast hinj
  change (S.card : ℝ) ≤ 1+w
  linarith only [hn,Nat.floor_le hw]

/-- Arbitrary lower bounds for the two prime populations give a target with
at least their product divided by the number of available residue blocks. -/
theorem progression_pair_maximum_from_counts {q a b X : ℕ} (hq : 0 < q)
    {δ A B : ℝ} (hδ : 0 ≤ δ) (hX : 4 ≤ X) (hA : 0 < A) (hB : 0 < B)
    (hpa : A ≤ ((progressionPairPrimes q a δ X).card : ℝ))
    (hpb : B ≤ ((progressionPairPrimes q b δ X).card : ℝ)) :
    ∃ Y ∈ progressionTargetWindow q a b δ X,
      A*B/(1+δ*X/q) ≤ ((progressionLocalPrimePairs q a b δ X Y).card : ℝ) := by
  let S := progressionTargetWindow q a b δ X
  let F (Y : ℕ) : ℝ := (progressionLocalPrimePairs q a b δ X Y).card
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmean : A*B ≤ ∑ Y ∈ S, F Y :=
    (mul_le_mul hpa hpb hB.le (Nat.cast_nonneg _)).trans_eq (progression_local_pairs_total q a b hδ hX).symm
  have hne : S.Nonempty := by
    by_contra hs
    rw [not_nonempty_iff_eq_empty.mp hs, sum_empty] at hmean
    exact (mul_pos hA hB).not_ge hmean
  obtain ⟨Y,hY,hmax⟩ := S.exists_max_image F hne
  refine ⟨Y,hY,(div_le_iff₀ (by positivity : 0 < 1+δ*X/q)).mpr ?_⟩
  calc
    A*B ≤ ∑ Z ∈ S, F Z := hmean
    _ ≤ ∑ _Z ∈ S, F Y := sum_le_sum hmax
    _ = (S.card : ℝ)*F Y := by simp
    _ ≤ (1+δ*X/q)*F Y := mul_le_mul_of_nonneg_right
      (progression_target_window_card_le hq a b X hδ) (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

/-- When the target window has length at least the modulus, a single target
has at least `δ X q/(128 φ(q)^2 log(X)^2)` ordered representations from the
two prescribed classes. The width and modulus may vary with the scale. -/
theorem progression_pair_maximum {q a b X : ℕ} (hq : 0 < q) {δ : ℝ}
    (hδ : 0 < δ) (hX : 4 ≤ X) (hwidth : (q : ℝ) ≤ δ*X)
    (hpa : δ/(8*(q.totient : ℝ))*(X : ℝ) ≤ ((progressionPairPrimes q a δ X).card : ℝ)*Real.log X)
    (hpb : δ/(8*(q.totient : ℝ))*(X : ℝ) ≤ ((progressionPairPrimes q b δ X).card : ℝ)*Real.log X) :
    ∃ Y : ℕ, X < Y ∧ (Y : ℝ) ≤ (1+δ)*X ∧ Even Y ∧ Y ≡ a+b [MOD q] ∧
      δ*X*q/(128*(q.totient : ℝ)^2*(Real.log X)^2) ≤
        ((progressionLocalPrimePairs q a b δ X Y).card : ℝ) := by
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hL := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast (show 1 < X by omega))
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  let A := δ/(8*(q.totient : ℝ))*(X : ℝ)/Real.log X
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨Y,hY,hpeak⟩ := progression_pair_maximum_from_counts hq hδ.le hX hA hA
    ((div_le_iff₀ hL).mpr hpa) ((div_le_iff₀ hL).mpr hpb)
  obtain ⟨hl,hu,he,hc⟩ := (mem_progressionTargetWindow hδ.le).mp hY
  refine ⟨Y,hl,hu,he,hc,le_trans ?_ hpeak⟩
  have hw : 1 ≤ δ*(X : ℝ)/q := (one_le_div hq').mpr hwidth
  calc
    _ = A*A/(2*(δ*X/q)) := by dsimp [A]; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hA.le hA.le) (by positivity) (by linarith only [hw])

end GoldbachBridge.RoughReflection
