import MellinPrimeCenters

namespace GoldbachBridge.GRHTransfer

open Finset Filter Formalism.MainNotions
open scoped Classical

noncomputable section

/-- Central windows whose ordinary-prime population after deleting `F` is below the threshold. -/
def mellinPoorSurvivingCenters (X h : ℕ) (F : Finset ℕ) : Finset ℕ :=
  (mellinCentralCenters X).filter fun y =>
    ((((Ioc y (y+h)).filter Nat.Prime) \ F).card : ℝ) <
      (h:ℝ)/(128*Real.log (2*(X:ℝ)))

theorem mellin_surviving_primes_at_good_center {X h y : ℕ} {F : Finset ℕ}
    (hy : y ∈ mellinCentralCenters X) (hgood : y ∉ mellinPoorSurvivingCenters X h F) :
    (h:ℝ)/(128*Real.log (2*(X:ℝ))) ≤ ((((Ioc y (y+h)).filter Nat.Prime) \ F).card : ℝ) :=
  le_of_not_gt (fun e => hgood (mem_filter.mpr ⟨hy,e⟩))

/-- Each deleted integer occurs in at most `h` of the prime windows, for any
choice of distinct nonnegative integer centers. -/
theorem mellin_deleted_prime_incidence (P F : Finset ℕ) (h : ℕ) :
    ∑ y ∈ P, (((Ioc y (y+h)).filter Nat.Prime) ∩ F).card ≤ h*F.card := by
  let W (y : ℕ) := (Ioc y (y+h)).filter Nat.Prime
  have row (y : ℕ) : ((W y) ∩ F).card = ∑ q ∈ F, if q ∈ W y then 1 else 0 := by
    rw [sum_boole]
    change ((W y) ∩ F).card = (F.filter (fun q => q ∈ W y)).card
    congr 1
    ext q
    simp [and_comm]
  have col (q : ℕ) : (∑ y ∈ P, if q ∈ W y then 1 else 0) ≤ h := by
    rw [sum_boole]
    have sub : P.filter (fun y => q ∈ W y) ⊆ Ico (q-h) q := by
      intro y hy
      obtain ⟨hl,hr⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hy).2).1
      exact mem_Ico.mpr ⟨by omega,hl⟩
    apply (card_le_card sub).trans
    rw [Nat.card_Ico]
    omega
  calc
    _ = ∑ y ∈ P, ∑ q ∈ F, if q ∈ W y then 1 else 0 := sum_congr rfl (fun y _ => row y)
    _ = ∑ q ∈ F, ∑ y ∈ P, if q ∈ W y then 1 else 0 := sum_comm
    _ ≤ _ := (sum_le_sum (fun q _ => col q)).trans_eq (by simp [mul_comm])

/-- Finite deletion cost, uniform in the interval length and in every deleted set. -/
theorem mellin_poor_surviving_centers_finite {X h : ℕ} (hX : 2 ≤ X) (hh : 0 < h)
    (F : Finset ℕ) :
    ((mellinPoorSurvivingCenters X h F).card : ℝ) ≤ ((mellinPoorPrimeCenters X h).card : ℝ) +
      128*Real.log (2*(X:ℝ))*(F.card:ℝ) := by
  let S := mellinPoorSurvivingCenters X h F
  let B := mellinPoorPrimeCenters X h
  let D := S \ B
  let L := Real.log (2*(X:ℝ))
  let W (y : ℕ) := (Ioc y (y+h)).filter Nat.Prime
  have hXr : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hL : 0 < L := Real.log_pos (by linarith)
  have hh0 : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  have each (y : ℕ) (hy : y ∈ D) : (h:ℝ)/(128*L) ≤ (((W y) ∩ F).card:ℝ) := by
    obtain ⟨hyS,hyB⟩ := mem_sdiff.mp hy
    obtain ⟨hycentral, hfail⟩ := mem_filter.mp hyS
    have hordinary := mellin_primes_at_good_center hycentral hyB
    have hcard : (((W y) \ F).card:ℝ) + (((W y) ∩ F).card:ℝ) = ((W y).card:ℝ) := by
      exact_mod_cast card_sdiff_add_card_inter (W y) F
    change (h:ℝ)/(64*L) ≤ ((W y).card:ℝ) at hordinary
    change (((W y) \ F).card:ℝ) < (h:ℝ)/(128*L) at hfail
    have hscale : (h:ℝ)/(64*L) = 2*((h:ℝ)/(128*L)) := by ring
    linarith only [hcard, hordinary, hfail, hscale]
  have count : (D.card:ℝ)*((h:ℝ)/(128*L)) ≤ (h:ℝ)*(F.card:ℝ) := calc
    _ = ∑ _y ∈ D, (h:ℝ)/(128*L) := by simp
    _ ≤ ∑ y ∈ D, (((W y) ∩ F).card:ℝ) := sum_le_sum each
    _ ≤ _ := by exact_mod_cast mellin_deleted_prime_incidence D F h
  have hd : (D.card:ℝ) ≤ 128*L*(F.card:ℝ) := by
    apply (mul_le_mul_iff_left₀ (div_pos hh0 (show 0 < 128*L by positivity))).mp
    apply count.trans_eq
    field_simp
  have hs : (S.card:ℝ) ≤ (D.card:ℝ) + (B.card:ℝ) := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := S) (t := B))
  change (S.card:ℝ) ≤ (B.card:ℝ) + 128*L*(F.card:ℝ)
  linarith only [hs,hd]

/-- At most `ε X` central centers fail after arbitrary deletions of at most
`(ε/256) X/log(2X)` integers. The deleted set may depend on the length and on `X`. -/
theorem mellin_poor_surviving_centers_explicit (hζ : MellinZetaStrip) {K : ℝ}
    (hK : 0 < K) (energy : MellinFixedHeightEnergy K) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ,
      A*(1+Real.log (4*(X:ℝ)))^2 ≤ (h:ℝ) → h ≤ X → ∀ F : Finset ℕ,
      (F.card:ℝ) ≤ (ε/256)*(X:ℝ)/Real.log (2*(X:ℝ)) →
        ((mellinPoorSurvivingCenters X h F).card:ℝ) ≤ ε*(X:ℝ) := by
  obtain ⟨A,hA,rows⟩ := mellin_poor_prime_centers hζ hK energy (half_pos hε)
  refine ⟨A,hA,?_⟩
  filter_upwards [rows, eventually_ge_atTop (2:ℕ)] with X hrows hX
  intro h hsize hhX F hF
  have hXr : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hlog : 0 < Real.log (2*(X:ℝ)) := Real.log_pos (by linarith)
  have hlog₄ : 0 < Real.log (4*(X:ℝ)) := Real.log_pos (by linarith)
  have hh : 0 < h := by
    have ha : 0 < A := by linarith
    have hx : (0:ℝ) < h := lt_of_lt_of_le (by positivity) hsize
    exact Nat.cast_pos.mp hx
  have hdel := (le_div_iff₀ hlog).mp hF
  have hsplit := mellin_poor_surviving_centers_finite hX hh F
  have hpoor := hrows h hsize hhX
  nlinarith only [hdel, hpoor, hsplit]

theorem mellin_poor_surviving_centers (hζ : MellinZetaStrip) {K : ℝ}
    (hK : 0 < K) (energy : MellinFixedHeightEnergy K) {ε : ℝ} (hε : 0 < ε) :
    ∃ A d : ℝ, 1 ≤ A ∧ 0 < d ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ,
      A*(1+Real.log (4*(X:ℝ)))^2 ≤ (h:ℝ) → h ≤ X → ∀ F : Finset ℕ,
      (F.card:ℝ) ≤ d*(X:ℝ)/Real.log (2*(X:ℝ)) →
        ((mellinPoorSurvivingCenters X h F).card:ℝ) ≤ ε*(X:ℝ) := by
  obtain ⟨A,hA,rows⟩ := mellin_poor_surviving_centers_explicit hζ hK energy hε
  exact ⟨A, ε/256, hA, by positivity, rows⟩

end
end GoldbachBridge.GRHTransfer
