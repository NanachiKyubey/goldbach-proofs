import ProgressionPrimeIntervals
import ShortGoldbachDensity

namespace GoldbachBridge.RoughReflection

open Finset Filter
open scoped Classical

/-- Primes available for one summand in the indicated residue class. -/
noncomputable def progressionPairPrimes (q a : ℕ) (δ : ℝ) (X : ℕ) : Finset ℕ :=
  (shortPairPrimes δ X).filter (fun p => p ≡ a [MOD q])

/-- Ordered prime pairs with a prescribed residue for each coordinate. -/
noncomputable def progressionLocalPrimePairs (q a b : ℕ) (δ : ℝ) (X Y : ℕ) : Finset (ℕ × ℕ) :=
  (progressionPairPrimes q a δ X ×ˢ progressionPairPrimes q b δ X).filter
    (fun e => e.1+e.2 = Y)

theorem mem_progressionLocalPrimePairs {q a b : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {X Y p r : ℕ} :
    (p,r) ∈ progressionLocalPrimePairs q a b δ X Y ↔
      ((X : ℝ)/2 < p ∧ (p : ℝ) ≤ (1+δ)*X/2 ∧ p.Prime ∧ p ≡ a [MOD q]) ∧
      ((X : ℝ)/2 < r ∧ (r : ℝ) ≤ (1+δ)*X/2 ∧ r.Prime ∧ r ≡ b [MOD q]) ∧ p+r = Y := by
  simp only [progressionLocalPrimePairs, progressionPairPrimes, mem_filter, mem_product,
    mem_shortPairPrimes hδ, and_assoc]

/-- Even targets in the short interval and the sum of the two specified classes. -/
noncomputable def progressionTargetWindow (q a b : ℕ) (δ : ℝ) (X : ℕ) : Finset ℕ :=
  (Ioc X ⌊(1+δ)*(X : ℝ)⌋₊).filter (fun Y => Even Y ∧ Y ≡ a+b [MOD q])

/-- Targets in the required class having at least the stated fraction of
their singular-series scale in ordered pairs of primes of the prescribed classes. -/
noncomputable def progressionRichTargets (q a b : ℕ) (δ θ : ℝ) (X : ℕ) : Finset ℕ :=
  (progressionTargetWindow q a b δ X).filter fun Y =>
    0 < goldbachCentralScale Y ∧
      θ*goldbachCentralScale Y ≤ ((progressionLocalPrimePairs q a b δ X Y).card : ℝ)

theorem mem_progressionRichTargets {q a b : ℕ} {δ θ : ℝ} (hδ : 0 ≤ δ) {X Y : ℕ} :
    Y ∈ progressionRichTargets q a b δ θ X ↔
      X < Y ∧ (Y : ℝ) ≤ (1+δ)*X ∧ Even Y ∧ Y ≡ a+b [MOD q] ∧
      0 < goldbachCentralScale Y ∧
      θ*goldbachCentralScale Y ≤ ((progressionLocalPrimePairs q a b δ X Y).card : ℝ) := by
  simp only [progressionRichTargets, progressionTargetWindow, mem_filter, mem_Ioc,
    Nat.le_floor_iff (by positivity : 0 ≤ (1+δ)*(X : ℝ)), and_assoc]

private theorem progression_pairs_subset (q a b : ℕ) (δ : ℝ) (X Y : ℕ) :
    progressionLocalPrimePairs q a b δ X Y ⊆ shortLocalPrimePairs δ X Y := by
  intro e he
  obtain ⟨hp,hr⟩ := mem_product.mp (mem_filter.mp he).1
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hr).1⟩,
    (mem_filter.mp he).2⟩

/-- Every ordered pair contributes once to its sum in the target window. -/
theorem progression_local_pairs_total (q a b : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    {X : ℕ} (hX : 4 ≤ X) :
    (∑ Y ∈ progressionTargetWindow q a b δ X, ((progressionLocalPrimePairs q a b δ X Y).card : ℝ)) =
      ((progressionPairPrimes q a δ X).card : ℝ)*(progressionPairPrimes q b δ X).card := by
  let P := progressionPairPrimes q a δ X
  let Q := progressionPairPrimes q b δ X
  have maps : Set.MapsTo (fun e : ℕ × ℕ => e.1+e.2) (↑(P ×ˢ Q))
      (↑(progressionTargetWindow q a b δ X)) := by
    rintro ⟨p,r⟩ he
    obtain ⟨hp,hr⟩ := mem_product.mp he
    obtain ⟨hbandp,hpa⟩ := mem_filter.mp hp
    obtain ⟨hbandr,hrb⟩ := mem_filter.mp hr
    obtain ⟨hpl,hpu,hpPrime⟩ := (mem_shortPairPrimes hδ).mp hbandp
    obtain ⟨hrl,hru,hrPrime⟩ := (mem_shortPairPrimes hδ).mp hbandr
    have hx : (4 : ℝ) ≤ X := by exact_mod_cast hX
    have hsum : X < p+r := by exact_mod_cast (show (X : ℝ) < p+r by linarith)
    have hu : p+r ≤ ⌊(1+δ)*(X : ℝ)⌋₊ := (Nat.le_floor_iff (by positivity)).mpr
      (by push_cast; linarith)
    have hp₂ : 2 < p := by exact_mod_cast (show (2 : ℝ) < p by linarith only [hpl,hx])
    have hr₂ : 2 < r := by exact_mod_cast (show (2 : ℝ) < r by linarith only [hrl,hx])
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hsum,hu⟩,
      (hpPrime.odd_of_ne_two hp₂.ne').add_odd (hrPrime.odd_of_ne_two hr₂.ne'),Nat.ModEq.add hpa hrb⟩
  calc
    _ = ((P ×ˢ Q).card : ℝ) := by exact_mod_cast (card_eq_sum_card_fiberwise maps).symm
    _ = _ := by simp [P,Q,card_product]

private theorem progression_scale_cap {X Y : ℕ} (hx : 1 < X) (hxy : X < Y)
    (hy : Y ≤ 2*X) (he : Even Y) :
    goldbachCentralScale Y*((Real.log X)^2/X) ≤ 4*oddPrimeMultiplier Y := by
  have hx' : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hL := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast hx)
  have hlog := Real.log_le_log hx' (Nat.cast_le.mpr hxy.le : (X : ℝ) ≤ Y)
  have hLY := hL.trans_le hlog
  have hs := pow_le_pow_left₀ hL.le hlog 2
  have hc : (central Y).card ≤ Y := by
    calc
      _ ≤ (Icc 1 Y).card := card_le_card (by
        intro n hn
        obtain ⟨hr,hl,hh⟩ := mem_filter.mp hn
        rw [mem_range] at hr
        exact mem_Icc.mpr ⟨by omega,by omega⟩)
      _ = _ := by simp
  have hc' : ((central Y).card : ℝ) ≤ 2*X := by exact_mod_cast hc.trans hy
  obtain ⟨_,h₀,h₁⟩ := twin_prime_product_bounds
  have ht : 0 ≤ twinPrimeProduct := by linarith
  have hw := zero_le_one.trans (one_le_oddPrimeMultiplier Y)
  have htop : 2*twinPrimeProduct*oddPrimeMultiplier Y*(central Y).card ≤
      2*1*oddPrimeMultiplier Y*(2*X) := by gcongr
  rw [goldbachCentralScale, if_pos he, div_mul_div_comm,
    div_le_iff₀ (mul_pos (sq_pos_of_pos hLY) hx')]
  calc
    _ ≤ (2*1*oddPrimeMultiplier Y*(2*X))*(Real.log Y)^2 :=
      mul_le_mul htop hs (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- A product of two prime counts supplies the first moment of the ordered
pair count, including when the two classes coincide. -/
theorem progression_goldbach_local_pair_density_at {q a b : ℕ} {δ α : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hα : 0 < α) {X : ℕ} (hX : 4 ≤ X)
    (hL : 128 ≤ Real.log X)
    (hpa : α*(X : ℝ) ≤ ((progressionPairPrimes q a δ X).card : ℝ)*Real.log X)
    (hpb : α*(X : ℝ) ≤ ((progressionPairPrimes q b δ X).card : ℝ)*Real.log X) :
    α^4/(64*(4*1179712 : ℝ)^2)*X ≤
      ((progressionRichTargets q a b δ (α^2/32) X).card : ℝ) := by
  let η := α^2
  let F (Y : ℕ) : ℝ := (progressionLocalPrimePairs q a b δ X Y).card
  let R := (Real.log X)^2/(X : ℝ)
  let S := progressionTargetWindow q a b δ X
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log X := by linarith
  have hR : 0 < R := by dsimp [R]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hend : ⌊(1+δ)*(X : ℝ)⌋₊ ≤ 2*X := by
    have hend' := (Nat.floor_le (by positivity : 0 ≤ (1+δ)*(X : ℝ))).trans
      (mul_le_mul_of_nonneg_right (by linarith : 1+δ ≤ 2) hx.le)
    exact_mod_cast hend'
  have sub : S ⊆ Icc 1 (2*X) := by
    intro Y hY
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hY).1
    exact mem_Icc.mpr ⟨by omega,hu.trans hend⟩
  have cap {Y : ℕ} (hY : Y ∈ S) : goldbachCentralScale Y*R ≤ 4*oddPrimeMultiplier Y := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hY).1
    exact progression_scale_cap (by omega) hl (hu.trans hend) (mem_filter.mp hY).2.1
  have upper {Y : ℕ} (hY : Y ∈ S) : F Y ≤ 1179712*goldbachCentralScale Y := by
    have hxy := (mem_Ioc.mp (mem_filter.mp hY).1).1
    calc
      _ ≤ ((shortLocalPrimePairs δ X Y).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card (progression_pairs_subset q a b δ X Y))
      _ ≤ _ := (short_local_pairs_le_goldbach hδ.le hδ₁ X Y).trans
        (central_goldbach_count_uniform_upper (hL.trans (Real.log_le_log hx (Nat.cast_le.mpr hxy.le)))
          (mem_filter.mp hY).2.1)
  have bound (Y : ℕ) (hY : Y ∈ S) : F Y*R ≤ (4*1179712)*oddPrimeMultiplier Y := calc
    _ ≤ (1179712*goldbachCentralScale Y)*R := mul_le_mul_of_nonneg_right (upper hY) hR.le
    _ = 1179712*(goldbachCentralScale Y*R) := mul_assoc ..
    _ ≤ 1179712*(4*oddPrimeMultiplier Y) := mul_le_mul_of_nonneg_left (cap hY) (by norm_num)
    _ = _ := by ring
  have mean : η*X ≤ ∑ Y ∈ S, F Y*R := by
    have hprod := mul_le_mul hpa hpb (mul_nonneg hα.le hx.le)
      (mul_nonneg (Nat.cast_nonneg _) hlog.le)
    rw [← sum_mul, show (∑ Y ∈ S, F Y) = _ from progression_local_pairs_total q a b hδ.le hX]
    dsimp only [η,R]
    rw [mul_div_assoc', le_div_iff₀ hx]
    nlinarith only [hprod]
  have hdensity := target_density_from_mean (M := 2*X) (A := 2) (η := η)
    S (fun Y => F Y*R) (by omega) (by norm_num) (by norm_num : (0 : ℝ) < 4*1179712)
    hη sub (by simp) bound mean (oddPrimeMultiplier_sq_sum_le _)
  calc
    _ = η^2*X/(32*2*(4*1179712)^2) := by dsimp [η]; ring
    _ ≤ _ := hdensity
    _ ≤ _ := Nat.cast_le.mpr (card_le_card (by
      intro Y hY
      obtain ⟨hY,hm,hpos⟩ := mem_filter.mp hY
      have hf : 0 < F Y := pos_of_mul_pos_left hpos hR.le
      have hs : 0 < goldbachCentralScale Y := pos_of_mul_pos_right (hf.trans_le (upper hY))
        (by norm_num : (0 : ℝ) ≤ 1179712)
      refine mem_filter.mpr ⟨hY,hs,(mul_le_mul_iff_left₀ hR).mp ?_⟩
      calc
        α^2/32*goldbachCentralScale Y*R = (η/32)*(goldbachCentralScale Y*R) := mul_assoc ..
        _ ≤ (η/32)*(4*oddPrimeMultiplier Y) := mul_le_mul_of_nonneg_left (cap hY) (by positivity)
        _ = (η/(4*2))*oddPrimeMultiplier Y := by ring
        _ ≤ _ := hm))

/-- For a fixed positive modulus and width, one threshold and the same two
explicit positive fractions work for every pair of reduced classes. -/
theorem progression_goldbach_local_pair_density_uniform {q : ℕ} (hq : 0 < q)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ a b : ℕ, a.Coprime q → b.Coprime q →
      (δ/(8*(q.totient : ℝ)))^4/(64*(4*1179712 : ℝ)^2)*X ≤
        ((progressionRichTargets q a b δ ((δ/(8*(q.totient : ℝ)))^2/32) X).card : ℝ) := by
  let α := δ/(8*(q.totient : ℝ))
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hα : 0 < α := by dsimp [α]; positivity
  have hall : ∀ᶠ X : ℕ in atTop, ∀ r : Fin q, r.val.Coprime q →
      α*(X : ℝ) ≤ ((progressionPairPrimes q r.val δ X).card : ℝ)*Real.log X := by
    apply eventually_all.mpr
    intro r
    by_cases hr : r.val.Coprime q
    · obtain ⟨T,hT⟩ := progression_prime_interval_count_lower hq hr
        (u := 1/2) (v := (1+δ)/2) (by norm_num) (by linarith) (by linarith)
      filter_upwards [eventually_ge_atTop T] with X hX
      intro _
      simpa only [show ((1+δ)/2-1/2)/(4*(q.totient : ℝ)) = α by dsimp [α]; ring,
        progressionPairPrimes, shortPairPrimes] using hT X hX
    · exact Filter.Eventually.of_forall (fun _ h => (hr h).elim)
  obtain ⟨T,hT⟩ := eventually_atTop.mp hall
  refine ⟨max (max T 4) ⌈Real.exp 128⌉₊,?_⟩
  intro X hX a b ha hb
  have hTX := (le_max_left T 4).trans ((le_max_left _ _).trans hX)
  have hx := (le_max_right T 4).trans ((le_max_left _ _).trans hX)
  have hlarge := (Nat.le_ceil (Real.exp 128)).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hX))
  have count (c : ℕ) (hc : c.Coprime q) :
      α*(X : ℝ) ≤ ((progressionPairPrimes q c δ X).card : ℝ)*Real.log X := by
    have h := hT X hTX ⟨c%q,Nat.mod_lt c hq⟩ ((ZMod.coprime_mod_iff_coprime c q).mpr hc)
    have hset : progressionPairPrimes q (c%q) δ X = progressionPairPrimes q c δ X := by
      ext p
      constructor <;> intro hp
      · obtain ⟨hband,hc'⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hband,by simpa only [Nat.ModEq, Nat.mod_mod] using hc'⟩
      · obtain ⟨hband,hc'⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hband,by simpa only [Nat.ModEq, Nat.mod_mod] using hc'⟩
    exact hset ▸ h
  exact progression_goldbach_local_pair_density_at hδ hδ₁ hα hx
    ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hlarge)).mpr hlarge) (count a ha) (count b hb)

/-- The density bound for a prescribed ordered pair of classes. -/
theorem progression_goldbach_local_pair_density_explicit {q a b : ℕ} (hq : 0 < q)
    (ha : a.Coprime q) (hb : b.Coprime q) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      (δ/(8*(q.totient : ℝ)))^4/(64*(4*1179712 : ℝ)^2)*X ≤
        ((progressionRichTargets q a b δ ((δ/(8*(q.totient : ℝ)))^2/32) X).card : ℝ) := by
  obtain ⟨T,hT⟩ := progression_goldbach_local_pair_density_uniform hq hδ hδ₁
  exact ⟨T,fun X hX => hT X hX a b ha hb⟩

end GoldbachBridge.RoughReflection
