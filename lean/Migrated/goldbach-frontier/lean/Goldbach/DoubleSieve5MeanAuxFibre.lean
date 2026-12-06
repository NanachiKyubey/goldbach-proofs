import Goldbach.DoubleSieve5MeanAuxClasses
import Goldbach.DoubleSieve5ProfilesAuxCells

/-! Uniform variation of a signed marked score on a largest-prime fibre. -/

namespace Goldbach.DS5Mean

open Finset DS5Plan DS5Profile Ds3Signs
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical

noncomputable section

private def variation (a b : ℕ) (f : ℕ → ℝ) : ℝ := ∑ q ∈ Ico a b, |f (q + 1) - f q|

private theorem sum_diff (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ q ∈ Ico a b, (f (q + 1) - f q)) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [sum_Ico_succ_top hab, ih]; ring

private theorem variation_mono (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) (hf : Monotone f) :
    variation a b f = f b - f a := by
  unfold variation
  rw [← sum_diff f hab]
  exact sum_congr rfl fun q _ => abs_of_nonneg (sub_nonneg.mpr (hf (Nat.le_succ q)))

private theorem variation_anti (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) (hf : Antitone f) :
    variation a b f = f a - f b := by
  unfold variation
  rw [← neg_sub (f b) (f a), ← sum_diff f hab, ← sum_neg_distrib]
  exact sum_congr rfl fun q _ => abs_of_nonpos (sub_nonpos.mpr (hf (Nat.le_succ q)))

private theorem variation_sub {a b : ℕ} (f g : ℕ → ℝ) :
    variation a b (fun q => f q - g q) ≤ variation a b f + variation a b g := by
  unfold variation
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [show f (q + 1) - g (q + 1) - (f q - g q) = (f (q + 1) - f q) - (g (q + 1) - g q) by ring]
  exact abs_sub _ _

/-- Restricting to an order-convex Boolean test costs at most two jumps. -/
private theorem variation_bit_of_convex {P : ℕ → Prop} [DecidablePred P] {a b : ℕ} (hab : a ≤ b)
    (hconv : ∀ ⦃i j k⦄, i ≤ j → j ≤ k → P i → P k → P j) :
    variation a b (fun q => if P q then 1 else 0) ≤ 2 := by
  let S := (Icc a b).filter P
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    let M := S.max' hS
    have hm := mem_filter.mp (min'_mem S hS)
    have hM := mem_filter.mp (max'_mem S hS)
    have hmM : m ≤ M := min'_le _ _ (max'_mem S hS)
    let lo (q : ℕ) : ℝ := if m ≤ q then 1 else 0
    let hi (q : ℕ) : ℝ := if M < q then 1 else 0
    have he (q : ℕ) (hq : q ∈ Icc a b) : (if P q then (1 : ℝ) else 0) = lo q - hi q := by
      have hn : P q ↔ m ≤ q ∧ q ≤ M := by
        constructor
        · intro hq'
          have h := mem_filter.mpr ⟨hq, hq'⟩
          exact ⟨min'_le _ _ h, le_max' _ _ h⟩
        · exact fun h => hconv h.1 h.2 hm.2 hM.2
      by_cases h : m ≤ q
      · by_cases h' : q ≤ M
        · simp [lo, hi, hn, h, h', not_lt_of_ge h']
        · simp [lo, hi, hn, h, h', Nat.lt_of_not_ge h']
      · have h' : q ≤ M := (Nat.lt_of_not_ge h).le.trans hmM
        simp [lo, hi, hn, h, not_lt_of_ge h']
    have hv (f : ℕ → ℝ) (hf : Monotone f) (ha : 0 ≤ f a) (hb : f b ≤ 1) : variation a b f ≤ 1 := by
      rw [variation_mono f hab hf]
      linarith
    have hl := hv lo (fun q r h => by dsimp [lo]; split_ifs <;> norm_num at * <;> omega)
      (by dsimp [lo]; split_ifs <;> norm_num) (by dsimp [lo]; split_ifs <;> norm_num)
    have hh := hv hi (fun q r h => by dsimp [hi]; split_ifs <;> norm_num at * <;> omega)
      (by dsimp [hi]; split_ifs <;> norm_num) (by dsimp [hi]; split_ifs <;> norm_num)
    have heq : variation a b (fun q => if P q then 1 else 0) = variation a b (fun q => lo q - hi q) := by
      unfold variation
      refine sum_congr rfl fun q hq => ?_
      obtain ⟨h₁, h₂⟩ := mem_Ico.mp hq
      dsimp only
      rw [he q (mem_Icc.mpr ⟨h₁, h₂.le⟩), he (q + 1) (mem_Icc.mpr ⟨by omega, h₂⟩)]
    rw [heq]
    exact (variation_sub lo hi).trans (by linarith)
  · have hzero (q : ℕ) (hq : q ∈ Icc a b) : ¬ P q := fun h => hS ⟨q, mem_filter.mpr ⟨hq, h⟩⟩
    have heq : variation a b (fun q => if P q then 1 else 0) = 0 := by
      unfold variation
      refine sum_eq_zero fun q hq => ?_
      obtain ⟨h₁, h₂⟩ := mem_Ico.mp hq
      dsimp only
      rw [if_neg (hzero q (mem_Icc.mpr ⟨h₁, h₂.le⟩)),
        if_neg (hzero (q + 1) (mem_Icc.mpr ⟨by omega, h₂⟩)), sub_self, abs_zero]
    rw [heq]
    norm_num

private theorem variation_filter {P : ℕ → Prop} [DecidablePred P] {a b : ℕ} {B : ℝ} {f : ℕ → ℝ}
    (_hB : 0 ≤ B) (hf : ∀ q, |f q| ≤ B) :
    variation a b (fun q => if P q then f q else 0) ≤
      variation a b f + B * variation a b (fun q => if P q then 1 else 0) := by
  unfold variation
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  dsimp only
  split_ifs <;> simp_all <;>
    linarith [abs_nonneg (f (q + 1) - f q), hf q, hf (q + 1)]

private theorem variation_of_tags {ι : Type*} [Fintype ι] {tag : ι → ℕ → ℕ} {f : ℕ → ℝ}
    {a b T : ℕ} {B : ℝ} (hab : a ≤ b) (hB : 0 ≤ B) (hf : ∀ q, |f q| ≤ B)
    (htag : ∀ i q, tag i q ≤ T) (hmono : ∀ i, Monotone (tag i) ∨ Antitone (tag i))
    (hdet : ∀ q r, (∀ i, tag i q = tag i r) → f q = f r) :
    variation a b f ≤ 2 * B * (Fintype.card ι : ℝ) * T := by
  classical
  have hpoint (q : ℕ) : |f (q + 1) - f q| ≤
      2 * B * ∑ i, |(tag i (q + 1) : ℝ) - tag i q| := by
    by_cases h : ∀ i, tag i (q + 1) = tag i q
    · rw [hdet _ _ h, sub_self, abs_zero]
      positivity
    · obtain ⟨i, hi⟩ := not_forall.mp h
      have hd : (1 : ℝ) ≤ |(tag i (q + 1) : ℝ) - tag i q| := by
        rcases lt_or_gt_of_ne hi with hh | hh
        · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hh.le))]
          have h : (tag i (q + 1) : ℝ) + 1 ≤ tag i q := by exact_mod_cast hh
          linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hh.le))]
          have h : (tag i q : ℝ) + 1 ≤ tag i (q + 1) := by exact_mod_cast hh
          linarith
      have hs : (1 : ℝ) ≤ ∑ j, |(tag j (q + 1) : ℝ) - tag j q| := hd.trans
        (single_le_sum (f := fun j => |(tag j (q + 1) : ℝ) - tag j q|)
          (fun _ _ => abs_nonneg _) (mem_univ i))
      calc _ ≤ |f (q + 1)| + |f q| := abs_sub _ _
        _ ≤ 2 * B := by linarith [hf (q + 1), hf q]
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hs
  have hvar (i : ι) : variation a b (fun q => (tag i q : ℝ)) ≤ T := by
    rcases hmono i with h | h
    · rw [variation_mono _ hab (fun _ _ hqr => Nat.cast_le.mpr (h hqr))]
      exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (htag i b))
    · rw [variation_anti _ hab (fun _ _ hqr => Nat.cast_le.mpr (h hqr))]
      exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (htag i a))
  unfold variation at ⊢
  calc _ ≤ ∑ q ∈ Ico a b, 2 * B * ∑ i, |(tag i (q + 1) : ℝ) - tag i q| := sum_le_sum fun q _ => hpoint q
    _ = 2 * B * ∑ i, variation a b (fun q => (tag i q : ℝ)) := by rw [← mul_sum, sum_comm]; rfl
    _ ≤ _ := by
      rw [mul_assoc _ _ (T : ℝ), ← nsmul_eq_mul, ← card_univ, ← sum_const]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hvar i) (by positivity)

private def fibreLog (q : ℕ) : ℝ := Real.log ((max 2 q : ℕ) : ℝ)

private theorem fibreLog_pos (q : ℕ) : 0 < fibreLog q := by
  apply Real.log_pos
  exact_mod_cast (show 1 < max 2 q by omega)

private theorem fibreLog_mono : Monotone fibreLog := by
  intro q r h
  apply Real.log_le_log
  · exact_mod_cast (show 0 < max 2 q by omega)
  · exact_mod_cast max_le_max_left 2 h

private def fibreCoordinates (u q : ℕ) : Fin (u.primeFactorsList.length + 1) → ℝ :=
  Fin.lastCases (fibreLog q / (Real.log u + fibreLog q))
    (fun i => Real.log (u.primeFactorsList.get i) / (Real.log u + fibreLog q))

private theorem log_prime_list (u : ℕ) (hu : u ≠ 0) :
    ∑ i : Fin u.primeFactorsList.length, Real.log (u.primeFactorsList.get i) = Real.log u := by
  have h₀ (i : Fin u.primeFactorsList.length) : (u.primeFactorsList.get i : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactorsList (List.get_mem _ _)).ne_zero
  have hprod : (∏ i : Fin u.primeFactorsList.length, (u.primeFactorsList.get i : ℝ)) = (u : ℝ) := by
    rw [← Nat.cast_prod]
    have hN : (∏ i : Fin u.primeFactorsList.length, u.primeFactorsList.get i) = u := by
      rw [← List.prod_ofFn, List.ofFn_get, Nat.prod_primeFactorsList hu]
    exact congrArg (fun n : ℕ => (n : ℝ)) hN
  rw [← Real.log_prod (fun i _ => h₀ i), hprod]

private theorem fibre_sum {u : ℕ} (hu : u ≠ 0) (q : ℕ) : ∑ i, fibreCoordinates u q i = 1 := by
  unfold fibreCoordinates
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, ← sum_div, log_prime_list u hu, ← add_div]
  exact div_self (add_pos_of_nonneg_of_pos (Real.log_natCast_nonneg _) (fibreLog_pos q)).ne'

private theorem fibre_nonneg (u q : ℕ) (i : Fin (u.primeFactorsList.length + 1)) :
    0 ≤ fibreCoordinates u q i := by
  induction i using Fin.lastCases <;>
    simp only [fibreCoordinates, Fin.lastCases_last, Fin.lastCases_castSucc] <;>
    exact div_nonneg (by first | exact (fibreLog_pos q).le | exact Real.log_natCast_nonneg _)
      (add_nonneg (Real.log_natCast_nonneg _) (fibreLog_pos q).le)

private theorem fibre_group_mono {u : ℕ} (hu : u ≠ 0) (S : Finset (Fin (u.primeFactorsList.length + 1))) :
    Monotone (fun q => ∑ i ∈ S, fibreCoordinates u q i) ∨
      Antitone (fun q => ∑ i ∈ S, fibreCoordinates u q i) := by
  let last := Fin.last u.primeFactorsList.length
  let c (i : Fin (u.primeFactorsList.length + 1)) : ℝ :=
    Fin.lastCases 0 (fun i => Real.log (u.primeFactorsList.get i)) i
  have hc (i : Fin (u.primeFactorsList.length + 1)) : 0 ≤ c i := by
    induction i using Fin.lastCases <;> simp [c, Real.log_natCast_nonneg]
  have heq (q : ℕ) (S : Finset (Fin (u.primeFactorsList.length + 1))) (hS : last ∉ S) :
      (∑ i ∈ S, fibreCoordinates u q i) = (∑ i ∈ S, c i) / (Real.log u + fibreLog q) := by
    rw [sum_div]
    refine sum_congr rfl fun i hi => ?_
    induction i using Fin.lastCases
    · exact (hS hi).elim
    · simp [fibreCoordinates, c]
  have hant (S : Finset (Fin (u.primeFactorsList.length + 1))) (hS : last ∉ S) :
      Antitone (fun q => ∑ i ∈ S, fibreCoordinates u q i) := by
    intro q r h
    dsimp only
    rw [heq q S hS, heq r S hS]
    exact div_le_div_of_nonneg_left (sum_nonneg fun i _ => hc i)
      (add_pos_of_nonneg_of_pos (Real.log_natCast_nonneg _) (fibreLog_pos q))
      (add_le_add le_rfl (fibreLog_mono h))
  by_cases hS : last ∉ S
  · exact Or.inr (hant S hS)
  · have hS' : last ∉ (univ \ S) := by simp [not_not.mp hS]
    have hcomp (q : ℕ) : (∑ i ∈ S, fibreCoordinates u q i) = 1 - ∑ i ∈ (univ \ S), fibreCoordinates u q i := by
      have he := sum_sdiff (subset_univ S) (f := fibreCoordinates u q)
      rw [fibre_sum hu q] at he
      linarith
    exact Or.inl fun q r h => by dsimp only; rw [hcomp q, hcomp r]; linarith [hant _ hS' h]

private theorem score_variation_fibre {u : ℕ} (hu : u ≠ 0) (hdeg : u.primeFactorsList.length + 1 ≤ 7)
    {g : Layout} {τ : Table} (hτ : TableOK τ) {a b : ℕ} (hab : a ≤ b) :
    variation a b (fun q => score g τ (fibreCoordinates u q)) ≤ 2 * 10 ^ 5 * 128 * g.H := by
  let L₀ := u.primeFactorsList.length + 1
  let tag (S : Finset (Fin L₀)) (q : ℕ) := groupFloor g (fibreCoordinates u q) S
  have htag (S : Finset (Fin L₀)) (q : ℕ) : tag S q ≤ g.H := by
    have hsum : (∑ i ∈ S, fibreCoordinates u q i) ≤ 1 := by
      rw [← fibre_sum hu q]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => fibre_nonneg u q i)
    unfold tag groupFloor Layout.floor
    have hm := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg g.H : 0 ≤ (g.H : ℝ))
    simpa using Nat.floor_mono hm
  have hmono (S : Finset (Fin L₀)) : Monotone (tag S) ∨ Antitone (tag S) := by
    rcases fibre_group_mono hu S with hm | hm
    · exact Or.inl fun q r h => Nat.floor_mono (mul_le_mul_of_nonneg_left (hm h) (Nat.cast_nonneg _))
    · exact Or.inr fun q r h => Nat.floor_mono (mul_le_mul_of_nonneg_left (hm h) (Nat.cast_nonneg _))
  have he (q r : ℕ) (h : ∀ S, tag S q = tag S r) : score g τ (fibreCoordinates u q) =
      score g τ (fibreCoordinates u r) :=
    score_congr_floors g τ (fun i => by simpa [tag, groupFloor] using h {i}) h
  have hvar := variation_of_tags hab (by norm_num : (0 : ℝ) ≤ 10 ^ 5)
    (fun q => score_abs_le_surcharge hdeg g hτ (fibreCoordinates u q)) htag hmono he
  have hcard : Fintype.card (Finset (Fin L₀)) ≤ 128 := by
    rw [Fintype.card_finset, Fintype.card_fin]
    exact pow_le_pow_right₀ (by norm_num) hdeg
  exact hvar.trans (by gcongr; exact_mod_cast hcard)

private theorem cofactor_degree {X u : ℕ} {t : ℝ} (hX : 3 ≤ X) (ht : 1 / 8 < t)
    (hu : u ∈ cofactors X (sr2Z (Y X) t)) : u.primeFactorsList.length + 1 ≤ 7 := by
  let z := sr2Z (Y X) t
  obtain ⟨hsize, hrough⟩ := mem_filter.mp hu
  obtain ⟨hu0, hfac⟩ := phi_eq_one_iff.mp hrough
  have hy : 1 < x (Y X) := Nat.one_lt_cast.mpr (by unfold Y; omega)
  have hp : z ^ u.primeFactorsList.length ≤ u := by
    calc _ ≤ u.primeFactorsList.prod := u.primeFactorsList.pow_card_le_prod z fun q hq =>
          hfac q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq)
      _ = _ := Nat.prod_primeFactorsList hu0.ne'
  have hz0 : x (Y X) ^ t ≤ (z : ℝ) := Nat.le_ceil _
  have hprod : z ^ (u.primeFactorsList.length + 1) ≤ Y X := by
    rw [pow_succ]
    exact (Nat.mul_le_mul_right z hp).trans ((Nat.mul_le_mul_right z (mem_Icc.mp hsize).2).trans
      (Nat.div_mul_le_self (Y X) z))
  have hpow : x (Y X) ^ (t * ((u.primeFactorsList.length + 1 : ℕ) : ℝ)) ≤ x (Y X) := by
    rw [Real.rpow_mul_natCast (by linarith : 0 ≤ x (Y X))]
    exact (pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hz0 _).trans (by unfold x; exact_mod_cast hprod)
  by_contra hn
  have hlen : (8 : ℝ) ≤ (↑(u.primeFactorsList.length + 1) : ℝ) := by
    exact_mod_cast (show 8 ≤ u.primeFactorsList.length + 1 by omega)
  have hgt : 1 < t * (↑(u.primeFactorsList.length + 1) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlen (show 0 ≤ t by linarith)
    linarith
  have hb := Real.rpow_lt_rpow_of_exponent_lt hy hgt
  rw [Real.rpow_one] at hb
  exact hb.not_ge hpow

/-- Order-convexity in the physical integer variable suffices for the support test. -/
def IntervalSupport (I : ℕ → Finset ℕ) : Prop :=
  ∀ X ⦃a b c : ℕ⦄, a ≤ b → b ≤ c → a ∈ I X → c ∈ I X → b ∈ I X

theorem core_interval_support : IntervalSupport (dsIv false) := by
  intro X a b c hab hbc ha hc
  exact mem_Ioc.mpr ⟨(mem_Ioc.mp ha).1.trans_le hab, hbc.trans (mem_Ioc.mp hc).2⟩

theorem extended_interval_support (right : Bool) :
    IntervalSupport (if right then rightExtended else leftExtended) := by
  cases right <;> intro X a b c hab hbc ha hc <;>
    obtain ⟨haI, haL, _⟩ := mem_filter.mp ha <;>
    obtain ⟨hcI, _, hcR⟩ := mem_filter.mp hc <;>
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp haI).1.trans hab, hbc.trans (mem_Icc.mp hcI).2⟩,
      haL.trans_le (Nat.cast_le.mpr hab), (Nat.cast_le.mpr hbc).trans hcR⟩

private theorem score_eq_fibre {u q : ℕ} (hu : 0 < u) (hq : q.Prime) (htop : topPrime u < q)
    (g : Layout) (τ : Table) :
    score g τ (fun i : Fin (u * q).primeFactorsList.length =>
      Real.log ((u * q).primeFactorsList.get i) / Real.log (u * q : ℕ)) =
    score g τ (fibreCoordinates u q) := by
  have hlist := pfl_mul_top hu hq (fun p hp => (le_topPrime hp).trans_lt htop)
  have hlog : Real.log ((u * q : ℕ) : ℝ) = Real.log u + fibreLog q := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hu.ne') (by exact_mod_cast hq.ne_zero)]
    simp [fibreLog, max_eq_right hq.two_le]
  rw [hlog]
  let den := Real.log u + fibreLog q
  let S (l : List ℕ) := DS5Plan.score g τ (fun i : Fin l.length => Real.log (l.get i) / den)
  change S (u * q).primeFactorsList = _
  rw [hlist]
  let l := u.primeFactorsList ++ [q]
  have hlen : u.primeFactorsList.length + 1 = l.length := by simp [l]
  have hcast (m : ℕ) (hm : m = l.length) :
      DS5Plan.score g τ (fun i : Fin m => Real.log (l.get (i.cast hm)) / den) = S l := by
    subst m
    rfl
  change S l = _
  rw [← hcast _ hlen]
  have hcoord : (fun i : Fin (u.primeFactorsList.length + 1) => Real.log (l.get (i.cast hlen)) / den) =
      fibreCoordinates u q := by
    funext i
    induction i using Fin.lastCases
    · simp [l, den, fibreCoordinates, fibreLog, max_eq_right hq.two_le,
        List.get_eq_getElem, List.getElem_append_right]
    · simp [l, den, fibreCoordinates, List.get_eq_getElem, List.getElem_append_left]
  rw [hcoord]

/-- The frozen signed table weight has bounded variation on the largest-prime fibres over
every integer subinterval. Only the normalized floors and the interval support contribute jumps. -/
theorem signed_table_fibre_regular {g : Layout} {τ : Table} (hτ : TableOK τ)
    (ht : 1 / 8 < g.cutoff) {I : ℕ → Finset ℕ} (hI : IntervalSupport I) :
    FibreRegular (weight g τ I) g.cutoff := by
  let B : ℝ := 10 ^ 5 + (2 * 10 ^ 5 * 128 * g.H + 10 ^ 5 * 2)
  refine ⟨B, by positivity, 3, le_rfl, ?_⟩
  intro X hX lo hi u hhi hu
  dsimp only
  intro hab
  let z := sr2Z (Y X) g.cutoff
  let a := primeFibreLo z lo u
  let b := hi / u
  have hsize := (mem_filter.mp hu).1
  have hu0 : 0 < u := (mem_Icc.mp hsize).1
  have huRough : srPhi z u = 1 := (mem_filter.mp hu).2
  have hdeg := cofactor_degree hX ht hu
  by_cases hsf : Squarefree u
  · let P (q : ℕ) := topPrime u < q ∧ u * q ∈ I X
    let F (q : ℕ) := score g τ (fibreCoordinates u q)
    let G (q : ℕ) := if P q then F q else 0
    refine ⟨fun q => Real.log (x X) * G q, ?_, ?_⟩
    · intro q hq
      obtain ⟨hp, _, hzq, htop⟩ := (mem_primeFibre hu0).mp hq
      by_cases hlt : topPrime u < q
      · have hcop := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
          (not_dvd_of_top hu0 hp hlt)))
        have hsf' := Nat.squarefree_mul_iff.mpr ⟨hcop, hsf, hp.squarefree⟩
        have hrough : srPhi (sr2Z (Y X) g.cutoff) (u * q) = 1 := phi_mul_prime' huRough hp hzq
        have hn : 1 < u * q := by have := hp.two_le; nlinarith
        by_cases hqI : u * q ∈ I X
        · simp only [G, P, hlt, hqI, F, weight, supportedScore, hsf', hrough, hn, and_self, if_true]
          rw [score_eq_fibre hu0 hp hlt]
        · simp [G, P, hqI, weight]
      · have heq : q = topPrime u := by omega
        have hdiv : q ∣ u := by
          have hne : u.primeFactors.Nonempty := by
            by_contra h0
            have : topPrime u = 0 := by simp [topPrime, not_nonempty_iff_eq_empty.mp h0]
            exact hp.ne_zero (heq.trans this)
          exact Nat.dvd_of_mem_primeFactors (heq ▸ topPrime_mem hne)
        have hnsf : ¬ Squarefree (u * q) := fun hsf' =>
          ((Nat.Prime.coprime_iff_not_dvd hp).mp (Nat.squarefree_mul_iff.mp hsf').1.symm) hdiv
        simp [G, P, hlt, weight, supportedScore, hnsf]
    · have hconv : ∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k → P i → P k → P j :=
        fun _ _ _ hij hjk hi hk => ⟨hi.1.trans_le hij,
          hI X (Nat.mul_le_mul_left u hij) (Nat.mul_le_mul_left u hjk) hi.2 hk.2⟩
      have hF (q : ℕ) : |F q| ≤ 10 ^ 5 := score_abs_le_surcharge hdeg g hτ _
      have hG (q : ℕ) : |G q| ≤ 10 ^ 5 := by simp only [G]; split_ifs <;> first | exact hF q | norm_num
      have hvar := (variation_filter (a := a) (b := b) (by norm_num : (0 : ℝ) ≤ 10 ^ 5) hF
        (P := P)).trans (add_le_add (score_variation_fibre hu0.ne' hdeg hτ hab)
          (mul_le_mul_of_nonneg_left (variation_bit_of_convex hab hconv) (by positivity)))
      have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
      have hlogL := SieveRangeGap.log_X_le_L (X := X) (by omega)
      have he : |Real.log (x X) * G b| + ∑ q ∈ Ico a b,
          |Real.log (x X) * G (q + 1) - Real.log (x X) * G q| =
          Real.log (x X) * (|G b| + variation a b G) := by
        rw [mul_add, abs_mul, abs_of_nonneg hlog, variation, mul_sum]
        congr 1
        exact sum_congr rfl fun q _ => by rw [← mul_sub, abs_mul, abs_of_nonneg hlog]
      change _ ≤ B * L X
      rw [he]
      exact (mul_le_mul_of_nonneg_left (add_le_add (hG b) hvar) hlog).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlogL (by positivity))
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro q _
      have hnsf : ¬ Squarefree (u * q) := fun h => hsf (Nat.squarefree_mul_iff.mp h).2.1
      simp [weight, supportedScore, hnsf]
    · simp only [abs_zero, sub_zero, sum_const_zero, add_zero]
      exact mul_nonneg (by positivity) (zero_le_one.trans (PowerSavingGap.one_le_L X))

theorem signed_table_classEstimate {g : Layout} {τ : Table} (hτ : TableOK τ)
    (ht : 1 / 8 < g.cutoff) {I : ℕ → Finset ℕ} (hI : IntervalSupport I) :
    classEstimate (weight g τ I) g.cutoff :=
  classEstimate_of_fibre ((by norm_num : (1 / 30 : ℝ) < 1 / 8).trans ht)
    (weight_rough g τ I) (signed_table_fibre_regular hτ ht hI)

private theorem variation_sum {ι : Type*} (S : Finset ι) (F : ι → ℕ → ℝ) (a b : ℕ) :
    variation a b (fun q => ∑ i ∈ S, F i q) ≤ ∑ i ∈ S, variation a b (F i) := by
  unfold variation
  rw [sum_comm]
  refine sum_le_sum fun q _ => ?_
  dsimp only
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

private theorem variation_exists {ι : Type*} (S : Finset ι) (P : ι → ℕ → Prop) {a b : ℕ}
    (hab : a ≤ b) (hconv : ∀ i ∈ S, ∀ ⦃q r s : ℕ⦄, q ≤ r → r ≤ s → P i q → P i s → P i r) :
    variation a b (fun q => if ∃ i ∈ S, P i q then 1 else 0) ≤ 2 * S.card := by
  classical
  let F (i : ι) (q : ℕ) : ℝ := if P i q then 1 else 0
  have hstep (q : ℕ) : |(if ∃ i ∈ S, P i (q + 1) then (1 : ℝ) else 0) -
      (if ∃ i ∈ S, P i q then (1 : ℝ) else 0)| ≤ ∑ i ∈ S, |F i (q + 1) - F i q| := by
    by_cases h₁ : ∃ i ∈ S, P i (q + 1)
    · by_cases h₂ : ∃ i ∈ S, P i q
      · rw [if_pos h₁, if_pos h₂, sub_self, abs_zero]
        exact sum_nonneg fun _ _ => abs_nonneg _
      · obtain ⟨i, hi, hip⟩ := h₁
        have hnot : ¬ P i q := fun h => h₂ ⟨i, hi, h⟩
        have h := single_le_sum (f := fun j => |F j (q + 1) - F j q|) (fun _ _ => abs_nonneg _) hi
        simpa [F, hip, hnot, h₂, show ∃ i ∈ S, P i (q + 1) from ⟨i, hi, hip⟩] using h
    · by_cases h₂ : ∃ i ∈ S, P i q
      · obtain ⟨i, hi, hip⟩ := h₂
        have hnot : ¬ P i (q + 1) := fun h => h₁ ⟨i, hi, h⟩
        have h := single_le_sum (f := fun j => |F j (q + 1) - F j q|) (fun _ _ => abs_nonneg _) hi
        simpa [F, hip, hnot, h₁, show ∃ i ∈ S, P i q from ⟨i, hi, hip⟩] using h
      · rw [if_neg h₁, if_neg h₂, sub_self, abs_zero]
        exact sum_nonneg fun _ _ => abs_nonneg _
  unfold variation
  calc _ ≤ ∑ q ∈ Ico a b, ∑ i ∈ S, |F i (q + 1) - F i q| := sum_le_sum fun q _ => hstep q
    _ = ∑ i ∈ S, variation a b (F i) := sum_comm
    _ ≤ ∑ _i ∈ S, (2 : ℝ) := sum_le_sum fun i hi => variation_bit_of_convex hab (hconv i hi)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

private def coverFibreTest (X u e : ℕ) (moving : Bool) (b q : ℕ) : Prop :=
  2 ≤ q ∧ topPrime u < q ∧ u * q ∈ leftExtended X ∧
  (if moving then 1 < e * q ∧ e < u ∧ e ^ 2 * q ≤ u else 1 < e ∧ e < u * q ∧ e ^ 2 ≤ u * q) ∧
  |(Real.log e + (if moving then fibreLog q else 0)) / (Real.log u + fibreLog q) -
    (b : ℝ) / leftLayout.H| ≤ 256 / (10 : ℝ) ^ 36

private theorem coverFibre_convex {X u e : ℕ} (hu : 0 < u) (he : e ∈ u.divisors) (moving : Bool) (b : ℕ) :
    ∀ ⦃q r s : ℕ⦄, q ≤ r → r ≤ s → coverFibreTest X u e moving b q → coverFibreTest X u e moving b s →
      coverFibreTest X u e moving b r := by
  let f (q : ℕ) := (Real.log e + (if moving then fibreLog q else 0)) / (Real.log u + fibreLog q)
  have hpos (q : ℕ) : 0 < Real.log u + fibreLog q :=
    add_pos_of_nonneg_of_pos (Real.log_natCast_nonneg _) (fibreLog_pos q)
  have hden (q r : ℕ) (hqr : q ≤ r) : Real.log u + fibreLog q ≤ Real.log u + fibreLog r :=
    add_le_add le_rfl (fibreLog_mono hqr)
  have hf : Monotone f ∨ Antitone f := by
    cases moving
    · exact Or.inr fun q r hqr => div_le_div_of_nonneg_left
        (by simp [Real.log_natCast_nonneg]) (hpos q) (hden q r hqr)
    · have he0 := Nat.pos_of_mem_divisors he
      have hle := Nat.le_of_dvd hu (Nat.dvd_of_mem_divisors he)
      have hlog : Real.log e ≤ Real.log u := Real.log_le_log (Nat.cast_pos.mpr he0) (Nat.cast_le.mpr hle)
      have hEq (q : ℕ) : f q = 1 - (Real.log u - Real.log e) / (Real.log u + fibreLog q) := by
        simp only [f, if_true]
        field_simp [(hpos q).ne']
        ring
      exact Or.inl fun q r hqr => by
        change f q ≤ f r
        rw [hEq, hEq]
        linarith [div_le_div_of_nonneg_left (sub_nonneg.mpr hlog) (hpos q) (hden q r hqr)]
  intro q r s hqr hrs hq hs
  obtain ⟨hq₂, hqt, hqI, hqd, hqf⟩ := hq
  obtain ⟨_, _, hsI, hsd, hsf⟩ := hs
  refine ⟨hq₂.trans hqr, hqt.trans_le hqr,
    (extended_interval_support false) X (Nat.mul_le_mul_left u hqr) (Nat.mul_le_mul_left u hrs) hqI hsI, ?_, ?_⟩
  · cases moving
    · exact ⟨hqd.1, hqd.2.1.trans_le (Nat.mul_le_mul_left _ hqr), hqd.2.2.trans (Nat.mul_le_mul_left _ hqr)⟩
    · exact ⟨hqd.1.trans_le (Nat.mul_le_mul_left _ hqr), hqd.2.1,
        (Nat.mul_le_mul_left _ hrs).trans hsd.2.2⟩
  · change |f q - _| ≤ _ at hqf
    change |f s - _| ≤ _ at hsf
    change |f r - _| ≤ _
    obtain ⟨hq₁, hq₂⟩ := abs_le.mp hqf
    obtain ⟨hs₁, hs₂⟩ := abs_le.mp hsf
    rcases hf with hf | hf
    · exact abs_le.mpr ⟨by linarith [hf hqr], by linarith [hf hrs]⟩
    · exact abs_le.mpr ⟨by linarith [hf hrs], by linarith [hf hqr]⟩

private def coverFibre (X u q : ℕ) : ℝ :=
  ∑ e ∈ u.divisors, ∑ moving : Bool,
    if ∃ b ∈ Icc 0 leftLayout.H, coverFibreTest X u e moving b q then 1 else 0

private theorem coverFibre_divisors_card {X u : ℕ} (hX : 3 ≤ X) (hu : u ∈ cofactors X (sr2Z (Y X) leftLayout.cutoff))
    (hsf : Squarefree u) : u.divisors.card ≤ 128 := by
  have hu₀ : 0 < u := (mem_Icc.mp (mem_filter.mp hu).1).1
  have hdeg := cofactor_degree hX (by norm_num [leftLayout, Layout.cutoff]) hu
  have hsub : u.primeFactors ⊆ u.primeFactorsList.toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
  have hcount := (card_le_card hsub).trans (List.toFinset_card_le _)
  have h := card_sqfree_le hu₀.ne' (hcount.trans (by omega))
  have he : u.divisors.filter Squarefree = u.divisors := by
    apply filter_eq_self.mpr
    exact fun d hd => hsf.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
  rwa [he] at h

private theorem coverFibre_bounds {X u : ℕ} (hX : 3 ≤ X) (hu : u ∈ cofactors X (sr2Z (Y X) leftLayout.cutoff))
    (hsf : Squarefree u) {a b : ℕ} (hab : a ≤ b) :
    |coverFibre X u b| + variation a b (coverFibre X u) ≤ 256 + 512 * (leftLayout.H + 1) := by
  classical
  have hu₀ := (mem_Icc.mp (mem_filter.mp hu).1).1
  have hcard : (u.divisors.card : ℝ) ≤ 128 := by exact_mod_cast coverFibre_divisors_card hX hu hsf
  have hval : |coverFibre X u b| ≤ 256 := by
    unfold coverFibre
    have h₀ : ∀ e moving, 0 ≤ (if ∃ i ∈ Icc 0 leftLayout.H, coverFibreTest X u e moving i b then (1 : ℝ) else 0) :=
      fun _ _ => by split_ifs <;> norm_num
    rw [abs_of_nonneg (sum_nonneg fun e _ => sum_nonneg fun moving _ => h₀ e moving)]
    calc _ ≤ ∑ _e ∈ u.divisors, ∑ _moving : Bool, (1 : ℝ) :=
           sum_le_sum fun e _ => sum_le_sum fun moving _ => by split_ifs <;> norm_num
      _ = (u.divisors.card : ℝ) * 2 := by norm_num [sum_const, nsmul_eq_mul]
      _ ≤ 256 := by linarith
  have hvar : variation a b (coverFibre X u) ≤ 512 * (leftLayout.H + 1) := by
    unfold coverFibre
    refine (variation_sum _ _ _ _).trans ?_
    calc _ ≤ ∑ _e ∈ u.divisors, ∑ _moving : Bool, 2 * ((Icc 0 leftLayout.H).card : ℝ) := by
           refine sum_le_sum fun e he => (variation_sum _ _ _ _).trans (sum_le_sum fun moving _ => ?_)
           have hv := variation_exists (Icc 0 leftLayout.H) (coverFibreTest X u e moving) hab
             fun i _ => coverFibre_convex hu₀ he moving i
           have heq : (fun q => @ite ℝ (∃ i ∈ Icc 0 leftLayout.H, coverFibreTest X u e moving i q)
               (Classical.propDecidable _) 1 0) =
               (fun q => @ite ℝ (∃ i ∈ Icc 0 leftLayout.H, coverFibreTest X u e moving i q)
                 decidableExistsAndFinsetCoe 1 0) := by
             funext q
             exact congrArg (fun d : Decidable _ => @ite ℝ _ d 1 0) (Subsingleton.elim _ _)
           calc _ = _ := congrArg (variation a b) heq
             _ ≤ _ := hv
      _ = (u.divisors.card : ℝ) * (4 * (leftLayout.H + 1)) := by
           simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul,
             Nat.card_Icc, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
           ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  exact add_le_add hval hvar

private theorem coverFibre_matches {X u q : ℕ} (hu : 0 < u) (hq : q.Prime) (htop : topPrime u < q)
    (hrough : srPhi (sr2Z (Y X) leftLayout.cutoff) (u * q) = 1) (hsf : Squarefree (u * q)) :
    properCover X (u * q) = (10 ^ 5 * Real.log (x X)) * coverFibre X u q := by
  classical
  have hq0 : 0 < q := hq.pos
  have hn : 1 < u * q := by have := hq.two_le; nlinarith
  have htop' := not_dvd_of_top hu hq htop
  by_cases hI : u * q ∈ leftExtended X
  · simp only [properCover, hI, hn, hsf, hrough, and_self, if_true]
    congr 1
    let test (d : ℕ) : Prop := 1 < d ∧ d < u * q ∧ d ^ 2 ≤ u * q ∧
      ∃ b ∈ Icc 0 leftLayout.H,
        |Real.log d / Real.log (u * q : ℕ) - (b : ℝ) / leftLayout.H| ≤ 256 / (10 : ℝ) ^ 36
    change (((u * q).divisors.filter test).card : ℝ) = coverFibre X u q
    rw [show (((u * q).divisors.filter test).card : ℝ) =
        ∑ d ∈ (u * q).divisors, (if test d then (1 : ℝ) else 0) by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one], sum_divisors_mul_prime hu hq htop']
    unfold coverFibre
    refine sum_congr rfl fun e he => ?_
    have he0 := Nat.pos_of_mem_divisors he
    have hqLog : fibreLog q = Real.log q := by simp [fibreLog, max_eq_right hq.two_le]
    have hlog : Real.log (u * q : ℕ) = Real.log u + fibreLog q := by
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hu.ne') (by exact_mod_cast hq.ne_zero), hqLog]
    have helog : Real.log (e * q : ℕ) = Real.log e + fibreLog q := by
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast he0.ne') (by exact_mod_cast hq.ne_zero), hqLog]
    have hlt : e * q < u * q ↔ e < u := Nat.mul_lt_mul_right hq0
    have hsq : (e * q) ^ 2 ≤ u * q ↔ e ^ 2 * q ≤ u := by
      rw [mul_pow, pow_two q, ← mul_assoc]
      exact ⟨fun h => Nat.le_of_mul_le_mul_right h hq0, Nat.mul_le_mul_right q⟩
    have hfalse : test e ↔ ∃ b ∈ Icc 0 leftLayout.H, coverFibreTest X u e false b q := by
      simp only [test, coverFibreTest, hq.two_le, htop, hI, true_and, Bool.false_eq_true, if_false, add_zero, hlog]
      tauto
    have htrue : test (e * q) ↔ ∃ b ∈ Icc 0 leftLayout.H, coverFibreTest X u e true b q := by
      simp only [test, coverFibreTest, hq.two_le, htop, hI, true_and, if_true, hlt, hsq, hlog, helog]
      constructor
      · rintro ⟨h₁, h₂, h₃, b, hb, h₄⟩
        exact ⟨b, hb, ⟨h₁, h₂, h₃⟩, h₄⟩
      · rintro ⟨b, hb, ⟨h₁, h₂, h₃⟩, h₄⟩
        exact ⟨h₁, h₂, h₃, b, hb, h₄⟩
    rw [Fintype.sum_bool]
    simp [hfalse, htrue, add_comm]
  · simp [properCover, hI, coverFibre, coverFibreTest]

theorem properCover_fibre_regular : FibreRegular properCover leftLayout.cutoff := by
  let B : ℝ := 10 ^ 5 * (256 + 512 * (leftLayout.H + 1))
  refine ⟨B, by positivity, 3, le_rfl, ?_⟩
  intro X hX lo hi u _ hu
  dsimp only
  intro hab
  let z := sr2Z (Y X) leftLayout.cutoff
  let a := primeFibreLo z lo u
  let b := hi / u
  let c := (10 ^ 5 : ℝ) * Real.log (x X)
  have hu₀ : 0 < u := (mem_Icc.mp (mem_filter.mp hu).1).1
  have huz : srPhi z u = 1 := (mem_filter.mp hu).2
  by_cases hsf : Squarefree u
  · refine ⟨fun q => c * coverFibre X u q, ?_, ?_⟩
    · intro q hq
      obtain ⟨hp, _, hqz, htop⟩ := (mem_primeFibre hu₀).mp hq
      by_cases hlt : topPrime u < q
      · have huq := (Nat.Prime.coprime_iff_not_dvd hp).mpr (not_dvd_of_top hu₀ hp hlt)
        exact (coverFibre_matches hu₀ hp hlt (phi_mul_prime' huz hp hqz)
          (Nat.squarefree_mul_iff.mpr ⟨huq.symm, hsf, hp.squarefree⟩)).symm
      · have heq : q = topPrime u := by omega
        have hdiv : q ∣ u := by
          have hne : u.primeFactors.Nonempty := by
            by_contra h0
            have : topPrime u = 0 := by simp [topPrime, not_nonempty_iff_eq_empty.mp h0]
            exact hp.ne_zero (heq.trans this)
          exact Nat.dvd_of_mem_primeFactors (heq ▸ topPrime_mem hne)
        have hnsf : ¬ Squarefree (u * q) := fun hsf' =>
          ((Nat.Prime.coprime_iff_not_dvd hp).mp (Nat.squarefree_mul_iff.mp hsf').1.symm) hdiv
        simp [properCover, hnsf, coverFibre, coverFibreTest, hlt]
    · have hc : 0 ≤ c := mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
      change |c * coverFibre X u b| + ∑ q ∈ Ico a b,
        |c * coverFibre X u (q + 1) - c * coverFibre X u q| ≤ B * L X
      have he : (∑ q ∈ Ico a b, |c * coverFibre X u (q + 1) - c * coverFibre X u q|) =
          c * variation a b (coverFibre X u) := by
        rw [variation, mul_sum]
        exact sum_congr rfl fun q _ => by rw [← mul_sub, abs_mul, abs_of_nonneg hc]
      rw [abs_mul, abs_of_nonneg hc, he, ← mul_add]
      calc _ ≤ c * (256 + 512 * (leftLayout.H + 1)) :=
            mul_le_mul_of_nonneg_left (coverFibre_bounds hX hu hsf hab) hc
        _ = B * Real.log (x X) := by dsimp [c, B]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (SieveRangeGap.log_X_le_L (by omega)) (by positivity)
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro q _
      have hneq : ¬ Squarefree (u * q) := fun h => hsf (Nat.squarefree_mul_iff.mp h).2.1
      simp [properCover, hneq]
    · simp only [abs_zero, sub_zero, sum_const_zero, add_zero]
      exact mul_nonneg (by positivity) (zero_le_one.trans (PowerSavingGap.one_le_L X))

theorem FibreRegular.add {W V : DSWeight} {t : ℝ} (hW : FibreRegular W t) (hV : FibreRegular V t) :
    FibreRegular (fun X n => W X n + V X n) t := by
  obtain ⟨A, hA, X₁, h₁, hW₁⟩ := hW
  obtain ⟨B, hB, X₂, h₂, hV₂⟩ := hV
  refine ⟨A + B, by positivity, max X₁ X₂, h₁.trans (le_max_left ..), ?_⟩
  intro X hX lo hi u hhi hu
  dsimp only
  intro hab
  obtain ⟨f, hf, hvarF⟩ := hW₁ X ((le_max_left ..).trans hX) lo hi u hhi hu hab
  obtain ⟨g, hg, hvarG⟩ := hV₂ X ((le_max_right ..).trans hX) lo hi u hhi hu hab
  refine ⟨fun q => f q + g q, fun q hq => by dsimp only; rw [hf q hq, hg q hq], ?_⟩
  have hv := variation_sum (univ : Finset Bool) (fun x => if x then g else f)
      (primeFibreLo (sr2Z (Y X) t) lo u) (hi / u)
  simp only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true] at hv
  simp_rw [show (fun q => g q + f q) = (fun q => f q + g q) from funext fun q => add_comm (g q) (f q)] at hv
  change |f (hi / u) + g (hi / u)| + variation _ _ (fun q => f q + g q) ≤ _
  have habs := abs_add_le (f (hi / u)) (g (hi / u))
  change |f (hi / u)| + variation _ _ f ≤ A * L X at hvarF
  change |g (hi / u)| + variation _ _ g ≤ B * L X at hvarG
  linarith

theorem table_class_inputs : DS5Plan.allClasses := by
  intro M Wp Qp hM hP hQ
  have hl : (1 / 8 : ℝ) < leftLayout.cutoff := by norm_num [leftLayout, Layout.cutoff]
  have hr : (1 / 8 : ℝ) < rightLayout.cutoff := by norm_num [rightLayout, Layout.cutoff]
  refine ⟨signed_table_classEstimate hM hl core_interval_support,
    signed_table_classEstimate hP hr (extended_interval_support true), ?_⟩
  apply classEstimate_of_fibre ((by norm_num : (1 / 30 : ℝ) < 1 / 8).trans hl) (augmented_rough Qp)
  exact (signed_table_fibre_regular hQ hl (extended_interval_support false)).add properCover_fibre_regular

end

end Goldbach.DS5Mean

namespace Goldbach

/-- Uniform class inputs for the signed partner, the minorant and the augmented companion. -/
theorem ds5_classes_of : DS5Plan.allClasses := DS5Mean.table_class_inputs

end Goldbach
