import Mathlib
import Conjectures.Goldbach.ExplicitPsiSubTheta

-- child 1 zh: 在广义黎曼猜想下，分母不超过 N 的十分之一次幂的窄主弧上，冯·芒戈尔特双移位核积分的实部至少为统一正常数乘以 N 与 gcd(W,N) 奇异因子的乘积。
-- child 1 en: Under GRH, on narrow major arcs of denominator up to N to the one-tenth, the real part of the two-shift von Mangoldt integral is at least a uniform positive multiple of N times the gcd(W,N) singular factor.
-- child 2 zh: 在广义黎曼猜想下，上述窄主弧补集上的冯·芒戈尔特双移位核积分实部具有最终单侧下界负 ε 乘以 N。
-- child 2 en: Under GRH, on the complementary minor arcs, the real part of the two-shift von Mangoldt integral has eventual one-sided floor minus epsilon times N.

set_option maxHeartbeats 1600000 in
theorem Conjectures.Cuts.Cuta3a0e0f1c4134ff0f333d680
    (hMajor : (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
        0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S := fun (M : ℕ) (t : ℝ) =>
        Finset.sum (Finset.range (M + 1)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ) * E ((k : ℝ) * t))
      let A := fun N : ℕ => {t : ℝ | ∃ q a : ℕ,
        1 ≤ q ∧ q ≤ ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊ ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (Real.log (N : ℝ)) ^ 4 / (N : ℝ)}
      ∃ (c₀ : ℝ) (N₁ : ℕ), 0 < c₀ ∧ ∀ N W : ℕ,
        N₁ ≤ N → Even N → 2 ≤ W → Even W → Squarefree W → W ^ 12 ≤ N →
        c₀ * (N : ℝ) * (Finset.prod (Nat.gcd W N).primeFactors (fun p => (p : ℝ) / ((p : ℝ) - 1))) ≤
          (intervalIntegral (fun t => (A N).indicator
            (fun u => (S (N + W) u) ^ 2 * (E (-(N : ℝ) * u) + E (-((N + W : ℕ) : ℝ) * u))) t)
            (0 : ℝ) 1 MeasureTheory.volume).re)
    (hMinor : (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
        0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S := fun (M : ℕ) (t : ℝ) =>
        Finset.sum (Finset.range (M + 1)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ) * E ((k : ℝ) * t))
      let A := fun N : ℕ => {t : ℝ | ∃ q a : ℕ,
        1 ≤ q ∧ q ≤ ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊ ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (Real.log (N : ℝ)) ^ 4 / (N : ℝ)}
      ∀ ε : ℝ, 0 < ε → ∃ N₂ : ℕ, ∀ N W : ℕ,
        N₂ ≤ N → Even N → 2 ≤ W → Even W → Squarefree W → W ^ 12 ≤ N →
        -(ε * (N : ℝ)) ≤
          (intervalIntegral (fun t => (A N)ᶜ.indicator
            (fun u => (S (N + W) u) ^ 2 * (E (-(N : ℝ) * u) + E (-((N + W : ℕ) : ℝ) * u))) t)
            (0 : ℝ) 1 MeasureTheory.volume).re) :
    ((∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0; let R := fun n : ℕ => Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p)); let U := fun W n : ℕ => (Finset.range W).filter (fun a => Nat.Coprime a W ∧ Nat.Coprime (n + W - a) W); ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ N W : ℕ, N₀ ≤ N → Even N → 2 ≤ W → Even W → Squarefree W → W ^ 12 ≤ N → c * (N : ℝ) * W * ((U W N).card : ℝ) ≤ (Nat.totient W : ℝ) ^ 2 * (R N + R (N + W))) := by
  classical
  intro hGRH w R U
  let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let Λ : ℕ → ℝ := ArithmeticFunction.vonMangoldt
  let S : ℕ → ℝ → ℂ := fun M t =>
    Finset.sum (Finset.range (M + 1)) (fun k => (Λ k : ℂ) * E ((k : ℝ) * t))
  let A : ℕ → Set ℝ := fun N => {t : ℝ | ∃ q a : ℕ,
    1 ≤ q ∧ q ≤ ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊ ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (Real.log (N : ℝ)) ^ 4 / (N : ℝ)}
  let F : ℕ → ℕ → ℝ := fun W N =>
    Finset.prod (Nat.gcd W N).primeFactors (fun p => (p : ℝ) / ((p : ℝ) - 1))
  let RΛ : ℕ → ℝ := fun n =>
    Finset.sum (Finset.range (n + 1)) (fun k => Λ k * Λ (n - k))

  -- 1. Singular factor lower bound: F W N >= 2 for even W >= 2 and even N >= 2.
  have hF_nonneg : ∀ W N : ℕ, 0 ≤ F W N := by
    intro W N
    apply Finset.prod_nonneg
    intro p hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
    exact div_nonneg (by linarith) (by linarith)

  have hF_ge_two : ∀ N W : ℕ, 2 ≤ N → Even N → 2 ≤ W → Even W → 2 ≤ F W N := by
    intro N W hN2 hNeven _hW2 hWeven
    have h2g : 2 ∣ Nat.gcd W N := Nat.dvd_gcd (even_iff_two_dvd.mp hWeven) (even_iff_two_dvd.mp hNeven)
    have hg0 : Nat.gcd W N ≠ 0 := Nat.gcd_ne_zero_right (by omega)
    have hmem2 : 2 ∈ (Nat.gcd W N).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2g, hg0⟩
    have hone_le_prod : ∀ s : Finset ℕ, (∀ p ∈ s, (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1)) →
        (1 : ℝ) ≤ Finset.prod s (fun p => (p : ℝ) / ((p : ℝ) - 1)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro _
          simp
      | insert a s ha ih =>
          intro hs
          rw [Finset.prod_insert ha]
          have ha1 : (1 : ℝ) ≤ (a : ℝ) / ((a : ℝ) - 1) := hs a (Finset.mem_insert_self a s)
          have hs1 : (1 : ℝ) ≤ Finset.prod s (fun p => (p : ℝ) / ((p : ℝ) - 1)) :=
            ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
          nlinarith
    have hrest : (1 : ℝ) ≤ Finset.prod ((Nat.gcd W N).primeFactors.erase 2)
        (fun p => (p : ℝ) / ((p : ℝ) - 1)) := by
      apply hone_le_prod
      intro p hp
      have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
      rw [one_le_div (by linarith)]
      linarith
    have hsplit := Finset.mul_prod_erase (Nat.gcd W N).primeFactors
      (fun p => (p : ℝ) / ((p : ℝ) - 1)) hmem2
    dsimp only [F]
    rw [← hsplit]
    have htwo : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
    rw [htwo]
    linarith

  -- 2. Chinese Remainder Theorem local wheel-density bound (Discussion 5206):
  --    For every squarefree W >= 1 and N >= 1, W * #U_W(N) <= totient(W)^2 * F(W, N).
  have hcop_mod : ∀ a d : ℕ, Nat.Coprime (Nat.mod a d) d ↔ Nat.Coprime a d := by
    intro a d
    change Nat.gcd (HMod.hMod a d) d = 1 ↔ Nat.gcd a d = 1
    rw [← Nat.gcd_rec d a, Nat.gcd_comm]

  have hmod_shift : ∀ N d q a : ℕ, 1 ≤ d → 1 ≤ q → a < d * q →
      Nat.Coprime a (d * q) → Nat.Coprime (N + d * q - a) (d * q) →
      Nat.mod a d ∈ U d N := by
    intro N d q a hd1 _hq1 ha_lt ha_cop hsub_cop
    let r := Nat.mod a d
    let k := a / d
    have hr_lt : r < d := Nat.mod_lt a (by omega)
    have hdiv : r + d * k = a := Nat.mod_add_div a d
    have hk_lt : k < q := by
      by_contra hkq
      have hkq' : q ≤ k := Nat.le_of_not_lt hkq
      have hle : d * q ≤ d * k := Nat.mul_le_mul_left d hkq'
      omega
    have hs_eq : (N + d - r) + d * (q - 1 - k) = N + d * q - a := by
      have hk1 : (q - 1 - k) + 1 + k = q := by omega
      have hmul : d * (q - 1 - k) + d + d * k = d * q := by
        calc d * (q - 1 - k) + d + d * k
            = d * ((q - 1 - k) + 1 + k) := by ring
          _ = d * q := by rw [hk1]
      omega
    have hc1 : Nat.Coprime r d := (hcop_mod a d).mpr (Nat.coprime_mul_iff_right.mp ha_cop).1
    have hc2_full : Nat.Coprime (N + d * q - a) d := (Nat.coprime_mul_iff_right.mp hsub_cop).1
    have hc2 : Nat.Coprime (N + d - r) d := by
      rw [← hs_eq] at hc2_full
      rw [← hcop_mod] at hc2_full ⊢
      have hmod_eq : Nat.mod ((N + d - r) + d * (q - 1 - k)) d = Nat.mod (N + d - r) d :=
        Nat.add_mul_mod_self_left (N + d - r) d (q - 1 - k)
      rwa [hmod_eq] at hc2_full
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hc1, hc2⟩

  have hCRT_wheel : ∀ W : ℕ, 1 ≤ W → Squarefree W → ∀ N : ℕ, 1 ≤ N →
      (W : ℝ) * ((U W N).card : ℝ) ≤ (Nat.totient W : ℝ) ^ 2 * F W N := by
    intro W
    induction W using Nat.strong_induction_on with
    | ind W ih =>
      intro hW1 hWsq N hN1
      by_cases hW_one : W = 1
      · subst hW_one
        have hU1 : (U 1 N).card ≤ 1 := (Finset.card_filter_le _ _).trans (by simp)
        have hg1 : Nat.gcd 1 N = 1 := Nat.gcd_one_left N
        have hF1 : F 1 N = 1 := by simp [F, hg1]
        rw [Nat.totient_one, hF1]
        norm_num
        exact hU1
      · let p := W.minFac
        let m := W / p
        have hp : Nat.Prime p := Nat.minFac_prime hW_one
        have hdvd : p ∣ W := Nat.minFac_dvd W
        have hW_eq : p * m = W := Nat.mul_div_cancel' hdvd
        have hm_lt : m < W := Nat.div_lt_self (by omega) hp.one_lt
        have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
        have hm_sq : Squarefree m := by
          have hsq' : Squarefree (p * m) := by rwa [hW_eq]
          exact hsq'.of_mul_right
        have hpm_ndvd : ¬ (p ∣ m) := by
          intro hpm
          obtain ⟨k, hk⟩ := hpm
          have hpp : p * p ∣ W := ⟨k, by rw [← hW_eq, hk]; ring⟩
          exact hp.not_isUnit (hWsq p hpp)
        have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm_ndvd
        have hcard_mul : (U (p * m) N).card ≤ (U p N).card * (U m N).card := by
          rw [← Finset.card_product]
          refine Finset.card_le_card_of_injOn (fun a => (Nat.mod a p, Nat.mod a m)) ?_ ?_
          · intro a ha
            obtain ⟨ha_rng, ha_cop, hsub_cop⟩ := Finset.mem_filter.mp ha
            have ha_lt : a < p * m := Finset.mem_range.mp ha_rng
            have h1 : Nat.mod a p ∈ U p N :=
              hmod_shift N p m a hp.one_lt.le hm_pos ha_lt ha_cop hsub_cop
            have ha_lt' : a < m * p := by rwa [Nat.mul_comm]
            have ha_cop' : Nat.Coprime a (m * p) := by rwa [Nat.mul_comm]
            have hsub_cop' : Nat.Coprime (N + m * p - a) (m * p) := by rwa [Nat.mul_comm]
            have h2 : Nat.mod a m ∈ U m N :=
              hmod_shift N m p a hm_pos hp.one_lt.le ha_lt' ha_cop' hsub_cop'
            exact Finset.mem_product.mpr ⟨h1, h2⟩
          · intro a₁ ha₁ a₂ ha₂ heq
            have hlt₁ : a₁ < p * m := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
            have hlt₂ : a₂ < p * m := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
            have hp_mod : Nat.mod a₁ p = Nat.mod a₂ p := congrArg Prod.fst heq
            have hm_mod : Nat.mod a₁ m = Nat.mod a₂ m := congrArg Prod.snd heq
            have hdiff_zero : ∀ x y : ℕ, x ≤ y → y < p * m →
                Nat.mod x p = Nat.mod y p → Nat.mod x m = Nat.mod y m → x = y := by
              intro x y hxy hy_lt hxp hxm
              have hpd : p ∣ y - x := by
                have hx_eq := Nat.mod_add_div x p
                have hy_eq := Nat.mod_add_div y p
                change Nat.mod x p + p * (x / p) = x at hx_eq
                change Nat.mod y p + p * (y / p) = y at hy_eq
                have hdiv_le : x / p ≤ y / p := Nat.div_le_div_right hxy
                refine ⟨y / p - x / p, ?_⟩
                rw [Nat.mul_sub_left_distrib]
                omega
              have hmd : m ∣ y - x := by
                have hx_eq := Nat.mod_add_div x m
                have hy_eq := Nat.mod_add_div y m
                change Nat.mod x m + m * (x / m) = x at hx_eq
                change Nat.mod y m + m * (y / m) = y at hy_eq
                have hdiv_le : x / m ≤ y / m := Nat.div_le_div_right hxy
                refine ⟨y / m - x / m, ?_⟩
                rw [Nat.mul_sub_left_distrib]
                omega
              have hpmd : p * m ∣ y - x := hcop.mul_dvd_of_dvd_of_dvd hpd hmd
              have hsub_zero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hpmd (by omega)
              omega
            rcases le_total a₁ a₂ with hle | hle
            · exact hdiff_zero a₁ a₂ hle hlt₂ hp_mod hm_mod
            · exact (hdiff_zero a₂ a₁ hle hlt₁ hp_mod.symm hm_mod.symm).symm
        have hih := ih m hm_lt hm_pos hm_sq N hN1
        have htot_mul : Nat.totient (p * m) = (p - 1) * Nat.totient m := by
          rw [Nat.totient_mul hcop, Nat.totient_prime hp]
        have hp2_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hcast_pm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
        by_cases hdvdN : p ∣ N
        · have hUp_le : (U p N).card ≤ p - 1 := by
            have hsub : U p N ⊆ (Finset.range p).erase 0 := by
              intro a ha
              obtain ⟨ha_rng, ha_cop, _⟩ := Finset.mem_filter.mp ha
              refine Finset.mem_erase.mpr ⟨?_, ha_rng⟩
              intro ha0
              subst ha0
              exact hp.ne_one (Nat.coprime_zero_left p |>.mp ha_cop)
            calc (U p N).card ≤ ((Finset.range p).erase 0).card := Finset.card_le_card hsub
              _ = p - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos), Finset.card_range]
          have hpf_eq : (Nat.gcd (p * m) N).primeFactors =
              insert p (Nat.gcd m N).primeFactors := by
            ext q
            simp only [Nat.mem_primeFactors, Finset.mem_insert, Nat.dvd_gcd_iff]
            have hg_pm : Nat.gcd (p * m) N ≠ 0 := Nat.gcd_ne_zero_right (by omega)
            have hg_m : Nat.gcd m N ≠ 0 := Nat.gcd_ne_zero_right (by omega)
            constructor
            · rintro ⟨hq, ⟨hqpm, hqN⟩, _⟩
              rcases hq.dvd_mul.mp hqpm with hqp | hqm
              · left
                exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
              · right
                exact ⟨hq, ⟨hqm, hqN⟩, hg_m⟩
            · rintro (rfl | ⟨hq, ⟨hqm, hqN⟩, _⟩)
              · exact ⟨hp, ⟨dvd_mul_right p m, hdvdN⟩, hg_pm⟩
              · exact ⟨hq, ⟨dvd_mul_of_dvd_right hqm p, hqN⟩, hg_pm⟩
          have hp_not_mem : p ∉ (Nat.gcd m N).primeFactors := by
            intro hmem
            exact hpm_ndvd ((Nat.dvd_gcd_iff.mp (Nat.mem_primeFactors.mp hmem).2.1).1)
          have hF_mul : F (p * m) N = ((p : ℝ) / ((p : ℝ) - 1)) * F m N := by
            dsimp only [F]
            rw [hpf_eq, Finset.prod_insert hp_not_mem]
          have hp_fac : (p : ℝ) * ((U p N).card : ℝ) ≤
              ((p - 1 : ℕ) : ℝ) ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) := by
            have hUp_r : ((U p N).card : ℝ) ≤ (p : ℝ) - 1 := by
              rw [← hcast_pm1]
              exact_mod_cast hUp_le
            rw [hcast_pm1]
            calc (p : ℝ) * ((U p N).card : ℝ)
                ≤ (p : ℝ) * ((p : ℝ) - 1) := mul_le_mul_of_nonneg_left hUp_r (by positivity)
              _ = ((p : ℝ) - 1) ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) := by
                  field_simp [hpm1_pos.ne']
          rw [← hW_eq]
          have hcard_r : ((U (p * m) N).card : ℝ) ≤ ((U p N).card : ℝ) * ((U m N).card : ℝ) := by
            exact_mod_cast hcard_mul
          calc ((p * m : ℕ) : ℝ) * ((U (p * m) N).card : ℝ)
              ≤ ((p : ℝ) * (m : ℝ)) * (((U p N).card : ℝ) * ((U m N).card : ℝ)) := by
                push_cast
                exact mul_le_mul_of_nonneg_left hcard_r (by positivity)
            _ = ((p : ℝ) * ((U p N).card : ℝ)) * ((m : ℝ) * ((U m N).card : ℝ)) := by ring
            _ ≤ (((p - 1 : ℕ) : ℝ) ^ 2 * ((p : ℝ) / ((p : ℝ) - 1))) *
                  ((Nat.totient m : ℝ) ^ 2 * F m N) :=
                mul_le_mul hp_fac hih (by positivity) (by positivity)
            _ = (Nat.totient (p * m) : ℝ) ^ 2 * F (p * m) N := by
                rw [htot_mul, hF_mul]
                push_cast
                ring
        · have hUp_le : (U p N).card ≤ p - 2 := by
            let r₀ := Nat.mod N p
            have hr₀_lt : r₀ < p := Nat.mod_lt N hp.pos
            have hr₀_ne : r₀ ≠ 0 := by
              intro hr0
              exact hdvdN (Nat.dvd_of_mod_eq_zero hr0)
            have hsub : U p N ⊆ ((Finset.range p).erase 0).erase r₀ := by
              intro a ha
              obtain ⟨ha_rng, ha_cop, hsub_cop⟩ := Finset.mem_filter.mp ha
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, ha_rng⟩⟩
              · intro har
                subst har
                have hdivN := Nat.mod_add_div N p
                change r₀ + p * (N / p) = N at hdivN
                have hmul_succ : p * (N / p + 1) = p * (N / p) + p := by ring
                have hp_dvd_sub : p ∣ N + p - r₀ := ⟨N / p + 1, by omega⟩
                have hg_dvd : p ∣ Nat.gcd (N + p - r₀) p := Nat.dvd_gcd hp_dvd_sub (dvd_refl p)
                rw [Nat.coprime_iff_gcd_eq_one.mp hsub_cop] at hg_dvd
                exact hp.not_dvd_one hg_dvd
              · intro ha0
                subst ha0
                exact hp.ne_one (Nat.coprime_zero_left p |>.mp ha_cop)
            have hr₀_mem : r₀ ∈ (Finset.range p).erase 0 :=
              Finset.mem_erase.mpr ⟨hr₀_ne, Finset.mem_range.mpr hr₀_lt⟩
            calc (U p N).card
                ≤ (((Finset.range p).erase 0).erase r₀).card := Finset.card_le_card hsub
              _ = p - 2 := by
                  rw [Finset.card_erase_of_mem hr₀_mem,
                    Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos), Finset.card_range]
                  omega
          have hpf_eq : (Nat.gcd (p * m) N).primeFactors = (Nat.gcd m N).primeFactors := by
            ext q
            simp only [Nat.mem_primeFactors, Nat.dvd_gcd_iff]
            have hg_pm : Nat.gcd (p * m) N ≠ 0 := Nat.gcd_ne_zero_right (by omega)
            have hg_m : Nat.gcd m N ≠ 0 := Nat.gcd_ne_zero_right (by omega)
            constructor
            · rintro ⟨hq, ⟨hqpm, hqN⟩, _⟩
              rcases hq.dvd_mul.mp hqpm with hqp | hqm
              · exfalso
                have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
                subst hqp_eq
                exact hdvdN hqN
              · exact ⟨hq, ⟨hqm, hqN⟩, hg_m⟩
            · rintro ⟨hq, ⟨hqm, hqN⟩, _⟩
              exact ⟨hq, ⟨dvd_mul_of_dvd_right hqm p, hqN⟩, hg_pm⟩
          have hF_eq : F (p * m) N = F m N := by
            dsimp only [F]
            rw [hpf_eq]
          have hp_fac : (p : ℝ) * ((U p N).card : ℝ) ≤ ((p - 1 : ℕ) : ℝ) ^ 2 := by
            have hcast_pm2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by
              rw [Nat.cast_sub hp.two_le, Nat.cast_ofNat]
            have hUp_r : ((U p N).card : ℝ) ≤ (p : ℝ) - 2 := by
              rw [← hcast_pm2]
              exact_mod_cast hUp_le
            rw [hcast_pm1]
            calc (p : ℝ) * ((U p N).card : ℝ)
                ≤ (p : ℝ) * ((p : ℝ) - 2) := mul_le_mul_of_nonneg_left hUp_r (by positivity)
              _ ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
          rw [← hW_eq]
          have hcard_r : ((U (p * m) N).card : ℝ) ≤ ((U p N).card : ℝ) * ((U m N).card : ℝ) := by
            exact_mod_cast hcard_mul
          calc ((p * m : ℕ) : ℝ) * ((U (p * m) N).card : ℝ)
              ≤ ((p : ℝ) * (m : ℝ)) * (((U p N).card : ℝ) * ((U m N).card : ℝ)) := by
                push_cast
                exact mul_le_mul_of_nonneg_left hcard_r (by positivity)
            _ = ((p : ℝ) * ((U p N).card : ℝ)) * ((m : ℝ) * ((U m N).card : ℝ)) := by ring
            _ ≤ ((p - 1 : ℕ) : ℝ) ^ 2 * ((Nat.totient m : ℝ) ^ 2 * F m N) :=
                mul_le_mul hp_fac hih (by positivity) (by positivity)
            _ = (Nat.totient (p * m) : ℝ) ^ 2 * F (p * m) N := by
                rw [htot_mul, hF_eq]
                push_cast
                ring

  -- 3. Unified-cutoff Fourier convolution identity and measurable major/minor arc split.
  have hphase_add : ∀ u v : ℝ, E (u + v) = E u * E v := by
    intro u v
    dsimp only [E]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

  have hfourier_mode : ∀ z : ℤ,
      intervalIntegral (fun t => E ((z : ℝ) * t)) (0 : ℝ) 1 MeasureTheory.volume =
        if z = 0 then 1 else 0 := by
    intro z
    by_cases hz : z = 0
    · subst hz
      simp [E]
    · let c : ℂ := (z : ℂ) * (2 * Real.pi * Complex.I)
      have he : ∀ t : ℝ, E ((z : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
        intro t
        dsimp only [E, c]
        congr 1
        push_cast
        ring
      have hc : c ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hz)
          (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
      simp_rw [he]
      rw [integral_exp_mul_complex hc]
      simp [hz, c, Complex.exp_int_mul_two_pi_mul_I]

  have hcoeff_le : ∀ M n : ℕ, n ≤ M →
      intervalIntegral (fun t => (S M t) ^ 2 * E (-(n : ℝ) * t)) (0 : ℝ) 1 MeasureTheory.volume =
        (RΛ n : ℂ) := by
    intro M n hnM
    let IM := Finset.range (M + 1)
    let term := fun (k j : ℕ) (t : ℝ) =>
      ((Λ k : ℂ) * (Λ j : ℂ)) * E (((((k : ℤ) + j - n) : ℤ) : ℝ) * t)
    have hcont : ∀ k j : ℕ, Continuous (term k j) := by
      intro k j
      dsimp only [term, E]
      fun_prop
    have hpoint : ∀ t : ℝ, (S M t) ^ 2 * E (-(n : ℝ) * t) =
        Finset.sum IM (fun k => Finset.sum IM (fun j => term k j t)) := by
      intro t
      dsimp only [S]
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
      dsimp only [term]
      push_cast
      rw [show ((k : ℝ) + j - n) * t = ((k : ℝ) * t + j * t) + -(n : ℝ) * t by ring,
        hphase_add, hphase_add]
      ring
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum
      (fun k _ => (continuous_finsetSum IM (fun j _ => hcont k j)).intervalIntegrable 0 1)]
    have hrow : ∀ k ∈ IM,
        intervalIntegral (fun t => Finset.sum IM (fun j => term k j t)) (0 : ℝ) 1 MeasureTheory.volume =
          if k ≤ n then (Λ k : ℂ) * (Λ (n - k) : ℂ) else 0 := by
      intro k _hk
      rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont k j).intervalIntegrable 0 1)]
      simp only [term, intervalIntegral.integral_const_mul, hfourier_mode]
      by_cases hkn : k ≤ n
      · simp only [hkn, ↓reduceIte]
        have hsub : n - k ∈ IM := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single_of_mem (n - k) hsub]
        · simp [show (k : ℤ) + ((n - k : ℕ) : ℤ) - n = 0 by omega]
        · intro j _ hjne
          simp [show (k : ℤ) + j - n ≠ 0 by omega]
      · simp only [hkn, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro j _
        simp [show (k : ℤ) + j - n ≠ 0 by omega]
    rw [Finset.sum_congr rfl hrow]
    have hsub_range : Finset.range (n + 1) ⊆ IM :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub_range]
    · dsimp only [RΛ]
      push_cast
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [hkn, ↓reduceIte]
    · intro k _ hk_not
      have hkn : ¬ (k ≤ n) := fun hle => hk_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      simp only [hkn, ↓reduceIte]

  have hmeas_arcs : ∀ N : ℕ, MeasurableSet (A N) := by
    intro N
    have hset : A N = ⋃ q : ℕ, ⋃ a : ℕ,
        {t : ℝ | 1 ≤ q ∧ q ≤ ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊ ∧ a ≤ q ∧ Nat.Coprime a q} ∩
        {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (Real.log (N : ℝ)) ^ 4 / (N : ℝ)} := by
      ext t
      simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨q, a, h1, h2, h3, h4, h5⟩
        exact ⟨q, a, ⟨h1, h2, h3, h4⟩, h5⟩
      · rintro ⟨q, a, ⟨h1, h2, h3, h4⟩, h5⟩
        exact ⟨q, a, h1, h2, h3, h4, h5⟩
    rw [hset]
    refine MeasurableSet.iUnion (fun q => MeasurableSet.iUnion (fun a => ?_))
    exact (MeasurableSet.const _).inter (measurableSet_le (by fun_prop) (by fun_prop))

  have htwo_shift_split : ∀ N W : ℕ,
      (intervalIntegral (fun t => (A N).indicator
        (fun u => (S (N + W) u) ^ 2 * (E (-(N : ℝ) * u) + E (-((N + W : ℕ) : ℝ) * u))) t)
        (0 : ℝ) 1 MeasureTheory.volume).re +
      (intervalIntegral (fun t => (A N)ᶜ.indicator
        (fun u => (S (N + W) u) ^ 2 * (E (-(N : ℝ) * u) + E (-((N + W : ℕ) : ℝ) * u))) t)
        (0 : ℝ) 1 MeasureTheory.volume).re =
      RΛ N + RΛ (N + W) := by
    intro N W
    let K : ℝ → ℂ := fun u => (S (N + W) u) ^ 2 * (E (-(N : ℝ) * u) + E (-((N + W : ℕ) : ℝ) * u))
    have hcontK : Continuous K := by
      dsimp only [K, S, E]
      fun_prop
    have hfK : IntervalIntegrable K MeasureTheory.volume 0 1 := hcontK.intervalIntegrable 0 1
    have hs : MeasurableSet (A N) := hmeas_arcs N
    have hiA : IntervalIntegrable ((A N).indicator K) MeasureTheory.volume 0 1 :=
      ⟨hfK.1.indicator hs, hfK.2.indicator hs⟩
    have hiAc : IntervalIntegrable ((A N)ᶜ.indicator K) MeasureTheory.volume 0 1 :=
      ⟨hfK.1.indicator hs.compl, hfK.2.indicator hs.compl⟩
    have hsum_ind : (fun t => (A N).indicator K t + (A N)ᶜ.indicator K t) = K := by
      funext t
      by_cases ht : t ∈ A N <;> simp [ht]
    have hfull_eq : intervalIntegral K (0 : ℝ) 1 MeasureTheory.volume =
        (RΛ N : ℂ) + (RΛ (N + W) : ℂ) := by
      have hK_expand : K = fun u =>
          (S (N + W) u) ^ 2 * E (-(N : ℝ) * u) +
          (S (N + W) u) ^ 2 * E (-((N + W : ℕ) : ℝ) * u) := by
        funext u
        dsimp only [K]
        ring
      have hc1 : Continuous (fun u => (S (N + W) u) ^ 2 * E (-(N : ℝ) * u)) := by
        dsimp only [S, E]; fun_prop
      have hc2 : Continuous (fun u => (S (N + W) u) ^ 2 * E (-((N + W : ℕ) : ℝ) * u)) := by
        dsimp only [S, E]; fun_prop
      rw [hK_expand, intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
        hcoeff_le (N + W) N (Nat.le_add_right N W), hcoeff_le (N + W) (N + W) le_rfl]
    change (intervalIntegral ((A N).indicator K) (0 : ℝ) 1 MeasureTheory.volume).re +
      (intervalIntegral ((A N)ᶜ.indicator K) (0 : ℝ) 1 MeasureTheory.volume).re = RΛ N + RΛ (N + W)
    rw [← Complex.add_re, ← intervalIntegral.integral_add hiA hiAc, hsum_ind, hfull_eq]
    simp

  -- 4. Proper prime-power subtraction: RΛ n - R n <= 8 * sqrt(n) * (log n)^2 for n >= 2.
  have hw_nonneg : ∀ k : ℕ, 0 ≤ w k := by
    intro k
    dsimp only [w]
    split_ifs with hk
    · exact Real.log_nonneg (by exact_mod_cast hk.one_lt.le)
    · exact le_rfl

  have hw_le_Λ : ∀ k : ℕ, w k ≤ Λ k := by
    intro k
    dsimp only [w, Λ]
    split_ifs with hk
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hk]
    · exact ArithmeticFunction.vonMangoldt_nonneg

  have hΛ_le_log : ∀ n k : ℕ, 1 ≤ n → k ≤ n → Λ k ≤ Real.log (n : ℝ) := by
    intro n k hn1 hkn
    dsimp only [Λ]
    by_cases hk0 : k = 0
    · subst hk0
      rw [ArithmeticFunction.map_zero]
      exact Real.log_nonneg (by exact_mod_cast hn1)
    · exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hk0)) (by exact_mod_cast hkn))

  have hRΛ_sub_R : ∀ n : ℕ, 2 ≤ n →
      RΛ n - R n ≤ 8 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    intro n hn2
    have hn1 : 1 ≤ n := by omega
    have hpt : ∀ k ∈ Finset.range (n + 1),
        Λ k * Λ (n - k) - w k * w (n - k) ≤
          Real.log (n : ℝ) * ((Λ k - w k) + (Λ (n - k) - w (n - k))) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hd1 : 0 ≤ Λ k - w k := sub_nonneg.mpr (hw_le_Λ k)
      have hd2 : 0 ≤ Λ (n - k) - w (n - k) := sub_nonneg.mpr (hw_le_Λ (n - k))
      have hb1 : Λ (n - k) ≤ Real.log (n : ℝ) := hΛ_le_log n (n - k) hn1 (Nat.sub_le n k)
      have hb2 : w k ≤ Real.log (n : ℝ) := (hw_le_Λ k).trans (hΛ_le_log n k hn1 hkn)
      have hid : Λ k * Λ (n - k) - w k * w (n - k) =
          (Λ k - w k) * Λ (n - k) + w k * (Λ (n - k) - w (n - k)) := by ring
      rw [hid, mul_add]
      exact add_le_add (by nlinarith) (by nlinarith)
    have hrefl : Finset.sum (Finset.range (n + 1)) (fun k => Λ (n - k) - w (n - k)) =
        Finset.sum (Finset.range (n + 1)) (fun k => Λ k - w k) :=
      Finset.sum_range_reflect (fun k => Λ k - w k) (n + 1)
    have hIcc_ins : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hsum_Icc_Λ : Finset.sum (Finset.range (n + 1)) Λ =
        Finset.sum (Finset.Icc 1 ⌊(n : ℝ)⌋₊) Λ := by
      rw [Nat.floor_natCast, hIcc_ins, Finset.sum_insert (by simp)]
      simp [Λ]
    have hsum_Icc_w : Finset.sum (Finset.range (n + 1)) w =
        Finset.sum ((Finset.Icc 1 ⌊(n : ℝ)⌋₊).filter Nat.Prime) (fun p => Real.log (p : ℝ)) := by
      rw [Nat.floor_natCast, Finset.sum_filter, hIcc_ins, Finset.sum_insert (by simp)]
      simp [Nat.not_prime_zero]
    have hpsi_theta := (Conjectures.Goldbach.ExplicitPsiSubTheta (n : ℝ) (by exact_mod_cast hn2)).2
    dsimp only at hpsi_theta
    have htail_sum : Finset.sum (Finset.range (n + 1)) (fun k => Λ k - w k) ≤
        4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
      rw [Finset.sum_sub_distrib, hsum_Icc_Λ, hsum_Icc_w]
      have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hnr_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hlog_pos : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnr_ge1
      have hlog4_le : Real.log 4 ≤ 2 * Real.log (n : ℝ) := by
        have h4le : (4 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
          have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          nlinarith
        calc Real.log 4 ≤ Real.log ((n : ℝ) ^ (2 : ℕ)) := Real.log_le_log (by norm_num) h4le
          _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
      have hrpow_le : (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hnr_ge1 (by norm_num)
      have h1 : Real.log 4 * Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      have h2 : 2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) ≤
          2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
        nlinarith [hlog_pos]
      linarith [hpsi_theta, h1, h2]
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    calc RΛ n - R n
        = Finset.sum (Finset.range (n + 1)) (fun k => Λ k * Λ (n - k) - w k * w (n - k)) := by
            dsimp only [RΛ, R]
            rw [← Finset.sum_sub_distrib]
      _ ≤ Finset.sum (Finset.range (n + 1))
            (fun k => Real.log (n : ℝ) * ((Λ k - w k) + (Λ (n - k) - w (n - k)))) :=
            Finset.sum_le_sum hpt
      _ = Real.log (n : ℝ) * (Finset.sum (Finset.range (n + 1)) (fun k => Λ k - w k) +
            Finset.sum (Finset.range (n + 1)) (fun k => Λ (n - k) - w (n - k))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 * Real.log (n : ℝ) * Finset.sum (Finset.range (n + 1)) (fun k => Λ k - w k) := by
            rw [hrefl]; ring
      _ ≤ 2 * Real.log (n : ℝ) * (4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left htail_sum (by positivity)
      _ = 8 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring

  -- 5. Asymptotic absorption of the proper prime-power error and final assembly.
  obtain ⟨c₀, N₁, hc₀, hMaj⟩ := hMajor hGRH
  obtain ⟨N₂, hMin⟩ := hMinor hGRH (c₀ / 2) (by linarith)

  have herr_small : ∃ N₃ : ℕ, ∀ n : ℕ, N₃ ≤ n →
      8 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (c₀ / 16) * (n : ℝ) := by
    have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have hl := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto ht).bound
      (show (0 : ℝ) < c₀ / 128 by positivity)
    obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hl
    refine ⟨max N₃ 2, fun n hn => ?_⟩
    have hnN₃ : N₃ ≤ n := (le_max_left N₃ 2).trans hn
    have hn2 : 2 ≤ n := (le_max_right N₃ 2).trans hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hb := hN₃ n hnN₃
    change ‖Real.log (n : ℝ) ^ (2 : ℝ)‖ ≤ (c₀ / 128) * ‖(n : ℝ) ^ (1 / 2 : ℝ)‖ at hb
    rw [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnpos.le _), ← Real.sqrt_eq_rpow] at hb
    have hsq_mul : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnpos.le
    calc 8 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2
        ≤ 8 * Real.sqrt (n : ℝ) * ((c₀ / 128) * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (c₀ / 16) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = (c₀ / 16) * (n : ℝ) := by rw [hsq_mul]

  obtain ⟨N₃, hN₃⟩ := herr_small
  refine ⟨c₀ / 2, max 2 (max N₁ (max N₂ N₃)), by linarith, ?_⟩
  intro N W hN hNeven hW2 hWeven hWsq hW12
  have hN2 : 2 ≤ N := (le_max_left 2 _).trans hN
  have hNN₁ : N₁ ≤ N := (le_trans (le_max_left N₁ _) (le_max_right 2 _)).trans hN
  have hNN₂ : N₂ ≤ N := (le_trans (le_max_left N₂ N₃) (le_trans (le_max_right N₁ _) (le_max_right 2 _))).trans hN
  have hNN₃ : N₃ ≤ N := (le_trans (le_max_right N₂ N₃) (le_trans (le_max_right N₁ _) (le_max_right 2 _))).trans hN
  have hWN : W ≤ N := by
    have hpow : W ^ 1 ≤ W ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
    simpa using hpow.trans hW12

  have hMaj_at := hMaj N W hNN₁ hNeven hW2 hWeven hWsq hW12
  have hMin_at := hMin N W hNN₂ hNeven hW2 hWeven hWsq hW12
  have hSplit_at := htwo_shift_split N W
  have hF2 := hF_ge_two N W hN2 hNeven hW2 hWeven
  have hCRT_at := hCRT_wheel W (by omega) hWsq N (by omega)

  have herr1 : RΛ N - R N ≤ (c₀ / 16) * (N : ℝ) :=
    (hRΛ_sub_R N hN2).trans (hN₃ N hNN₃)
  have herr2 : RΛ (N + W) - R (N + W) ≤ (c₀ / 8) * (N : ℝ) := by
    have hNW3 : N₃ ≤ N + W := le_trans hNN₃ (Nat.le_add_right N W)
    have hNW2 : 2 ≤ N + W := le_trans hN2 (Nat.le_add_right N W)
    have hNW_le : ((N + W : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have : N + W ≤ 2 * N := by omega
      exact_mod_cast this
    calc RΛ (N + W) - R (N + W)
        ≤ (c₀ / 16) * ((N + W : ℕ) : ℝ) := (hRΛ_sub_R (N + W) hNW2).trans (hN₃ (N + W) hNW3)
      _ ≤ (c₀ / 16) * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hNW_le (by positivity)
      _ = (c₀ / 8) * (N : ℝ) := by ring

  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNF_ge : 2 * (N : ℝ) ≤ (N : ℝ) * F W N := by
    nlinarith

  have hR_sum_ge : (c₀ / 2) * (N : ℝ) * F W N ≤ R N + R (N + W) := by
    have hRΛ_ge : c₀ * (N : ℝ) * F W N - (c₀ / 2) * (N : ℝ) ≤ RΛ N + RΛ (N + W) := by
      linarith [hMaj_at, hMin_at, hSplit_at]
    have hbudget : (c₀ / 2) * (N : ℝ) + (c₀ / 16) * (N : ℝ) + (c₀ / 8) * (N : ℝ) ≤
        (c₀ / 2) * (N : ℝ) * F W N := by
      nlinarith [hc₀, hNF_ge]
    linarith [hRΛ_ge, herr1, herr2, hbudget]

  calc (c₀ / 2) * (N : ℝ) * (W : ℝ) * ((U W N).card : ℝ)
      = ((c₀ / 2) * (N : ℝ)) * ((W : ℝ) * ((U W N).card : ℝ)) := by ring
    _ ≤ ((c₀ / 2) * (N : ℝ)) * ((Nat.totient W : ℝ) ^ 2 * F W N) :=
        mul_le_mul_of_nonneg_left hCRT_at (by positivity)
    _ = (Nat.totient W : ℝ) ^ 2 * ((c₀ / 2) * (N : ℝ) * F W N) := by ring
    _ ≤ (Nat.totient W : ℝ) ^ 2 * (R N + R (N + W)) :=
        mul_le_mul_of_nonneg_left hR_sum_ge (sq_nonneg _)
