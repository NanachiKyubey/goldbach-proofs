import ShortPrimeIntervals
import GoldbachBridge.GoldbachPositiveDensity

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- The primes available for each summand in a fixed relative window. -/
noncomputable def shortPairPrimes (δ : ℝ) (X : ℕ) : Finset ℕ :=
  Nat.primesLE ⌊((1+δ)/2)*(X:ℝ)⌋₊ \ Nat.primesLE ⌊(1/2:ℝ)*X⌋₊

theorem mem_shortPairPrimes {δ : ℝ} (hδ : 0 ≤ δ) {X p : ℕ} :
    p ∈ shortPairPrimes δ X ↔
      (X:ℝ)/2 < p ∧ (p:ℝ) ≤ (1+δ)*X/2 ∧ p.Prime := by
  have hlo : 0 ≤ (X:ℝ)/2 := by positivity
  have hhi : 0 ≤ (1+δ)*(X:ℝ)/2 := by positivity
  simp only [shortPairPrimes, mem_sdiff, Nat.mem_primesLE,
    show (1/2:ℝ)*X = (X:ℝ)/2 by ring,
    show ((1+δ)/2)*(X:ℝ) = (1+δ)*X/2 by ring, Nat.le_floor_iff hlo, Nat.le_floor_iff hhi]
  constructor
  · rintro ⟨⟨hu,hp⟩,hl⟩
    exact ⟨lt_of_not_ge (fun h => hl ⟨h,hp⟩),hu,hp⟩
  · rintro ⟨hl,hu,hp⟩
    exact ⟨⟨hu,hp⟩,fun h => hl.not_ge h.1⟩

/-- Ordered representations of the target with both primes in the window. -/
noncomputable def shortLocalPrimePairs (δ : ℝ) (X Y : ℕ) : Finset (ℕ × ℕ) :=
  (shortPairPrimes δ X ×ˢ shortPairPrimes δ X).filter fun e => e.1+e.2 = Y

theorem mem_shortLocalPrimePairs {δ : ℝ} (hδ : 0 ≤ δ) {X Y p q : ℕ} :
    (p,q) ∈ shortLocalPrimePairs δ X Y ↔
      ((X:ℝ)/2 < p ∧ (p:ℝ) ≤ (1+δ)*X/2 ∧ p.Prime) ∧
      ((X:ℝ)/2 < q ∧ (q:ℝ) ≤ (1+δ)*X/2 ∧ q.Prime) ∧ p+q = Y := by
  simp only [shortLocalPrimePairs, mem_filter, mem_product, mem_shortPairPrimes hδ, and_assoc]

/-- Every short-window pair is counted by the project's ordered central Goldbach sum. -/
theorem short_local_pairs_le_goldbach {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (X Y : ℕ) :
    ((shortLocalPrimePairs δ X Y).card:ℝ) ≤ reflectedSum Y primeIndicator primeIndicator := by
  let P := (central Y).filter fun p => p.Prime ∧ (Y-p).Prime
  have htop : (1+δ)*(X:ℝ) ≤ 2*X :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg X)
  have hinj : (shortLocalPrimePairs δ X Y).card ≤ P.card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨p,q⟩ he
      obtain ⟨⟨hpl,hpu,hp⟩,⟨hql,hqu,hq⟩,rfl⟩ := (mem_shortLocalPrimePairs hδ).mp he
      have hpq : p ≤ 2*q := by exact_mod_cast (show (p:ℝ) ≤ 2*q by linarith)
      have hqp : q ≤ 2*p := by exact_mod_cast (show (q:ℝ) ≤ 2*p by linarith)
      have hc : p ∈ central (p+q) := by simp only [central,mem_filter,mem_range]; omega
      exact mem_filter.mpr ⟨hc,hp,by simpa using hq⟩
    · rintro ⟨p,q⟩ he ⟨r,s⟩ hf hfst
      have h₁ : p+q = Y := (mem_filter.mp he).2
      have h₂ : r+s = Y := (mem_filter.mp hf).2
      change p = r at hfst
      exact Prod.ext hfst (by omega)
  calc
    _ ≤ (P.card:ℝ) := Nat.cast_le.mpr hinj
    _ = ∑ p ∈ central Y, if p.Prime ∧ (Y-p).Prime then (1:ℝ) else 0 := by
      rw [← sum_filter]; simp [P]
    _ = _ := by
      apply sum_congr rfl
      intro p _
      by_cases hp : p.Prime <;> by_cases hq : (Y-p).Prime <;> simp [primeIndicator,hp,hq]

/-- The sum of the local counts over the even targets is exactly the square
of the number of primes in the summand window. -/
theorem short_local_pairs_total {δ : ℝ} (hδ : 0 ≤ δ) {X : ℕ} (hX : 4 ≤ X) :
    (∑ Y ∈ (Ioc X ⌊(1+δ)*(X:ℝ)⌋₊).filter Even, ((shortLocalPrimePairs δ X Y).card:ℝ)) =
      ((shortPairPrimes δ X).card:ℝ)^2 := by
  let P := shortPairPrimes δ X
  let S := (Ioc X ⌊(1+δ)*(X:ℝ)⌋₊).filter Even
  have maps : Set.MapsTo (fun e : ℕ × ℕ => e.1+e.2) (↑(P ×ˢ P)) (↑S) := by
    rintro ⟨p,q⟩ he
    obtain ⟨hp,hq⟩ := mem_product.mp he
    obtain ⟨hpl,hpu,hp⟩ := (mem_shortPairPrimes hδ).mp hp
    obtain ⟨hql,hqu,hq⟩ := (mem_shortPairPrimes hδ).mp hq
    have hx : (4:ℝ) ≤ X := by exact_mod_cast hX
    have hpsum : X < p+q := by exact_mod_cast (show (X:ℝ) < p+q by linarith)
    have hu : p+q ≤ ⌊(1+δ)*(X:ℝ)⌋₊ := (Nat.le_floor_iff (by positivity)).mpr
      (by push_cast; linarith)
    have hptwo : 2 < p := by exact_mod_cast (show (2:ℝ) < p by linarith only [hpl,hx])
    have hqtwo : 2 < q := by exact_mod_cast (show (2:ℝ) < q by linarith only [hql,hx])
    have hoddp := hp.odd_of_ne_two hptwo.ne'
    have hoddq := hq.odd_of_ne_two hqtwo.ne'
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpsum,hu⟩,hoddp.add_odd hoddq⟩
  calc
    _ = ((P ×ˢ P).card:ℝ) := by exact_mod_cast (card_eq_sum_card_fiberwise maps).symm
    _ = _ := by simp [P,card_product,pow_two]

/-- Even targets in the short interval at which the statistic reaches the
given fraction of the positive Goldbach scale. -/
noncomputable def shortScaleRichTargets (δ : ℝ) (X : ℕ) (F : ℕ → ℝ) (θ : ℝ) : Finset ℕ :=
  ((Ioc X ⌊(1+δ)*(X:ℝ)⌋₊).filter Even).filter fun Y =>
    0 < goldbachCentralScale Y ∧ θ*goldbachCentralScale Y ≤ F Y

theorem mem_shortScaleRichTargets {δ : ℝ} (hδ : 0 ≤ δ) {X Y : ℕ} {F : ℕ → ℝ} {θ : ℝ} :
    Y ∈ shortScaleRichTargets δ X F θ ↔ X < Y ∧ (Y:ℝ) ≤ (1+δ)*X ∧ Even Y ∧
      0 < goldbachCentralScale Y ∧ θ*goldbachCentralScale Y ≤ F Y := by
  simp only [shortScaleRichTargets, mem_filter, mem_Ioc, Nat.le_floor_iff (by positivity :
    0 ≤ (1+δ)*(X:ℝ)), and_assoc]

private theorem short_normalized_scale_upper {X Y : ℕ} (hX : 1 < X) (hxy : X < Y)
    (hy : Y ≤ 2*X) (he : Even Y) :
    goldbachCentralScale Y*((Real.log X)^2/X) ≤ 4*oddPrimeMultiplier Y := by
  have hx' : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hL := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hX)
  have hlog := Real.log_le_log hx' (Nat.cast_le.mpr hxy.le : (X:ℝ) ≤ Y)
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
  have hc' : ((central Y).card:ℝ) ≤ 2*X := by exact_mod_cast hc.trans hy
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

/-- Transfer from the prime count in a single summand window to target density
on that very scale. -/
theorem short_goldbach_local_pair_density_at {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    {X : ℕ} (hX : 4 ≤ X) (hL : 128 ≤ Real.log X)
    (hp : (δ/16)*(X:ℝ) ≤ ((shortPairPrimes δ X).card:ℝ)*Real.log X) :
    ((δ/16)^4/(64*(4*1179712:ℝ)^2))*X ≤
      ((shortScaleRichTargets δ X (fun Y => ((shortLocalPrimePairs δ X Y).card:ℝ))
        ((δ/16)^2/32)).card:ℝ) := by
  let η := (δ/16)^2
  let F (Y : ℕ) : ℝ := (shortLocalPrimePairs δ X Y).card
  let R := (Real.log X)^2/(X:ℝ)
  let S := (Ioc X ⌊(1+δ)*(X:ℝ)⌋₊).filter Even
  have hx : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log X := by linarith
  have hR : 0 < R := by dsimp [R]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hend : ⌊(1+δ)*(X:ℝ)⌋₊ ≤ 2*X := by
    have hend' := (Nat.floor_le (by positivity : 0 ≤ (1+δ)*(X:ℝ))).trans
      (mul_le_mul_of_nonneg_right (by linarith : 1+δ ≤ 2) hx.le)
    exact_mod_cast hend'
  have sub : S ⊆ Icc 1 (2*X) := by
    intro Y hY
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hY).1
    exact mem_Icc.mpr ⟨by omega,hu.trans hend⟩
  have cap {Y : ℕ} (hY : Y ∈ S) : goldbachCentralScale Y*R ≤ 4*oddPrimeMultiplier Y := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hY).1
    exact short_normalized_scale_upper (by omega) hl (hu.trans hend) (mem_filter.mp hY).2
  have upper {Y : ℕ} (hY : Y ∈ S) : F Y ≤ 1179712*goldbachCentralScale Y := by
    have hxy := (mem_Ioc.mp (mem_filter.mp hY).1).1
    exact (short_local_pairs_le_goldbach hδ.le hδ₁ X Y).trans
      (central_goldbach_count_uniform_upper (hL.trans (Real.log_le_log hx (Nat.cast_le.mpr hxy.le)))
        (mem_filter.mp hY).2)
  have bound (Y : ℕ) (hY : Y ∈ S) : F Y*R ≤ (4*1179712)*oddPrimeMultiplier Y := calc
    _ ≤ (1179712*goldbachCentralScale Y)*R := mul_le_mul_of_nonneg_right (upper hY) hR.le
    _ = 1179712*(goldbachCentralScale Y*R) := mul_assoc ..
    _ ≤ 1179712*(4*oddPrimeMultiplier Y) := mul_le_mul_of_nonneg_left (cap hY) (by norm_num)
    _ = _ := by ring
  have mean : η*X ≤ ∑ Y ∈ S, F Y*R := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (δ/16)*(X:ℝ)) hp 2
    rw [← sum_mul, show (∑ Y ∈ S, F Y) = ((shortPairPrimes δ X).card:ℝ)^2 from
      short_local_pairs_total hδ.le hX]
    dsimp only [η,R]
    rw [mul_div_assoc', le_div_iff₀ hx]
    nlinarith only [hsq]
  have hdensity := target_density_from_mean (M := 2*X) (A := 2) (η := η)
    S (fun Y => F Y*R) (by omega) (by norm_num) (by norm_num : (0:ℝ) < 4*1179712)
    hη sub (by simp) bound mean (oddPrimeMultiplier_sq_sum_le _)
  calc
    _ = η^2*X/(32*2*(4*1179712)^2) := by dsimp [η]; ring
    _ ≤ _ := hdensity
    _ ≤ _ := Nat.cast_le.mpr (card_le_card (by
      intro Y hY
      obtain ⟨hY,hm,hpos⟩ := mem_filter.mp hY
      have hf : 0 < F Y := pos_of_mul_pos_left hpos hR.le
      have hs : 0 < goldbachCentralScale Y := pos_of_mul_pos_right (hf.trans_le (upper hY))
        (by norm_num : (0:ℝ) ≤ 1179712)
      refine mem_filter.mpr ⟨hY,hs,(mul_le_mul_iff_left₀ hR).mp ?_⟩
      calc
        (δ/16)^2/32*goldbachCentralScale Y*R = (η/32)*(goldbachCentralScale Y*R) := mul_assoc ..
        _ ≤ (η/32)*(4*oddPrimeMultiplier Y) := mul_le_mul_of_nonneg_left (cap hY) (by positivity)
        _ = (η/(4*2))*oddPrimeMultiplier Y := by ring
        _ ≤ _ := hm))

/-- The prime number theorem gives explicit fractions in every sufficiently
large interval with the prescribed fixed relative length. -/
theorem short_goldbach_local_pair_density_explicit {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      ((δ/16)^4/(64*(4*1179712:ℝ)^2))*X ≤
        ((shortScaleRichTargets δ X (fun Y => ((shortLocalPrimePairs δ X Y).card:ℝ))
          ((δ/16)^2/32)).card:ℝ) := by
  obtain ⟨T,hT⟩ := prime_proportional_interval_count_lower (a := 1/2) (b := (1+δ)/2)
    (by norm_num) (by linarith) (by linarith)
  refine ⟨max (max T 4) ⌈Real.exp 128⌉₊,?_⟩
  intro X hX
  have hTX := (le_max_left T 4).trans ((le_max_left _ _).trans hX)
  have hx := (le_max_right T 4).trans ((le_max_left _ _).trans hX)
  have hexp := (Nat.le_ceil (Real.exp 128)).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hX))
  apply short_goldbach_local_pair_density_at hδ hδ₁ hx
    ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hexp)).mpr hexp)
  simpa only [show ((1+δ)/2-1/2)/8 = δ/16 by ring, shortPairPrimes] using hT X hTX

/-- A positive density of even targets has many representations with both
primes in the same short interval. The threshold and fractions may depend on δ. -/
theorem short_goldbach_local_pair_density {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ θ > (0:ℝ), ∃ κ > (0:ℝ), ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      κ*X ≤ ((shortScaleRichTargets δ X (fun Y => ((shortLocalPrimePairs δ X Y).card:ℝ))
        θ).card:ℝ) :=
  ⟨_,by positivity,_,by positivity,short_goldbach_local_pair_density_explicit hδ hδ₁⟩

/-- The same density conclusion for the full ordered central Goldbach count. -/
theorem short_goldbach_target_density {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ θ > (0:ℝ), ∃ κ > (0:ℝ), ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      κ*X ≤ ((shortScaleRichTargets δ X (fun Y => reflectedSum Y primeIndicator primeIndicator)
        θ).card:ℝ) := by
  obtain ⟨θ,hθ,κ,hκ,T,hT⟩ := short_goldbach_local_pair_density hδ hδ₁
  refine ⟨θ,hθ,κ,hκ,T,fun X hX => (hT X hX).trans (Nat.cast_le.mpr (card_le_card ?_))⟩
  intro Y hY
  obtain ⟨hY,hpos,hlocal⟩ := mem_filter.mp hY
  exact mem_filter.mpr ⟨hY,hpos,hlocal.trans (short_local_pairs_le_goldbach hδ.le hδ₁ X Y)⟩

end GoldbachBridge.RoughReflection
