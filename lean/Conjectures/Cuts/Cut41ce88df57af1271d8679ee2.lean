import Mathlib
import Conjectures.Goldbach.DeepThreeQuartersFromFareyError

open Finset
open Conjectures.Goldbach.DeepThreeQuartersFromFareyError_aux

-- The divisor expansion follows heiheimofeng-beep, commits e6c5eee56043 and 914f85110a94.
-- The geometric-sum estimate is due to SaladDay, commit 2ba1a2d92084.
-- The harmonic residue argument follows zsc907, commit 43effe8ed5ca.

-- child 1 zh: 对每个带内素分母 q，仅在 q 不整除 m 时保留长除数 d≥q 且余因子 k=m/d 满足 k⁴≤N 的项。在各选定既约分子上，证明这些和的截断四阶矩至多为 N 的 199/60+δ 次幂的一半。
-- child 1 en: For each prime denominator in the band, restrict to q ∤ m and retain divisors d ≥ q with cofactor k = m/d satisfying k⁴ ≤ N. Bound the clipped fourth moment at the selected reduced fractions by half of N to the power 199/60+δ.
-- child 2 zh: 对每个带内素分母 q，在 q 不整除 m 时保留长除数 d≥q 且余因子 k=m/d 满足 N<k⁴ 的项。对这一双线性区间证明相同的截断四阶矩估计。
-- child 2 en: On q ∤ m retain divisors d ≥ q whose cofactor k = m/d satisfies N < k⁴. Prove the same clipped fourth-moment bound for this bilinear range.

theorem Conjectures.Cuts.Cut41ce88df57af1271d8679ee2
    (hSmall :
      let E := fun (m : ℕ) (x : ℝ) => Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)
      let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
      let L := fun (N q : ℕ) (x : ℝ) => ∑ m ∈ (Finset.range N).filter (fun m => ¬ q ∣ m),
        ((∑ d ∈ (m.divisors.filter (fun d => q ≤ d)).filter (fun d => (m / d) ^ 4 ≤ N), w d : ℝ) : ℂ) * E m x
      ∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ N ≥ T, 2 ≤ N → ∀ a : ℕ → ℕ,
        (∀ q : ℕ, q.Prime → a q < q ∧ (a q).Coprime q) →
        (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => q.Prime ∧ N ≤ 4 * q ^ 2),
          min ((N : ℝ) ^ 3) ((4 * ‖L N q ((a q : ℝ) / q)‖) ^ 4)) ≤
            (N : ℝ) ^ ((199 / 60 : ℝ) + δ) / 2)
    (hLarge :
      let E := fun (m : ℕ) (x : ℝ) => Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)
      let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
      let L := fun (N q : ℕ) (x : ℝ) => ∑ m ∈ (Finset.range N).filter (fun m => ¬ q ∣ m),
        ((∑ d ∈ (m.divisors.filter (fun d => q ≤ d)).filter (fun d => N < (m / d) ^ 4), w d : ℝ) : ℂ) * E m x
      ∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ N ≥ T, 2 ≤ N → ∀ a : ℕ → ℕ,
        (∀ q : ℕ, q.Prime → a q < q ∧ (a q).Coprime q) →
        (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => q.Prime ∧ N ≤ 4 * q ^ 2),
          min ((N : ℝ) ^ 3) ((4 * ‖L N q ((a q : ℝ) / q)‖) ^ 4)) ≤
            (N : ℝ) ^ ((199 / 60 : ℝ) + δ) / 2) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * (↑x3 : ℝ) * x2) : ℂ) * Complex.I); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         x4 ≤ x5 →           (2 : ℕ) ≤ x5 →             ∀ (x8 : ℕ → ℕ),               (∀ (x9 : ℕ), Nat.Prime x9 → x8 x9 < x9 ∧ (x8 x9).Coprime x9) →                 have x10 : Finset ℕ := {x10 ∈ Finset.Icc (2 : ℕ) x5.sqrt | Nat.Prime x10 ∧ x5 ≤ (4 : ℕ) * x10 ^ (2 : ℕ)};                 have x11 : ℕ → ℝ := fun (x11 : ℕ) => ‖x1 x5 ((↑(x8 x11) : ℝ) / (↑x11 : ℝ))‖;                 (↑{x12 ∈ x10 | (↑x5 : ℝ) ^ (3 / 4 : ℝ) < x11 x12}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((19 / 60 : ℝ) + x2)) := by
  classical
  have geometric_input :
      let E := fun (m : ℕ) (x : ℝ) => Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)
      ∃ C : ℝ, 0 < C ∧ ∀ N q r : ℕ, 2 ≤ N → q.Prime → r < q → r.Coprime q →
        (∑ d ∈ Finset.Ico 1 q, ‖∑ m ∈ (Finset.range N).filter (fun m => d ∈ m.divisors),
          E m ((r : ℝ) / q)‖) ≤ C * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    classical
    intro E
    refine ⟨2, by norm_num, ?_⟩
    intro N q r hN hq _hr hcop
    have hqR : 0 < (q : ℝ) := by exact_mod_cast hq.pos
    let D := Ico 1 q
    let rho := fun d : ℕ => Nat.mod (d * r) q
    let gap := fun s : ℕ => min s (q - s)
    let invGap := fun s : ℕ => ((gap s : ℕ) : ℝ)⁻¹
    have inResidues (d : ℕ) (hd : d ∈ D) : rho d ∈ Ioo 0 q := by
      obtain ⟨hd₁,hdq⟩ := mem_Ico.mp hd
      refine mem_Ioo.mpr ⟨?_, Nat.mod_lt _ hq.pos⟩
      apply Nat.pos_of_ne_zero
      intro hz
      exact (Nat.not_dvd_of_pos_of_lt hd₁ hdq) (hcop.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hz))
    have inj : Set.InjOn rho (D : Set ℕ) := by
      intro u hu v hv he
      have hmod : u ≡ v [MOD q] := Nat.ModEq.cancel_right_of_coprime hcop.symm.gcd_eq_one he
      change Nat.mod u q = Nat.mod v q at hmod
      have hu' : Nat.mod u q = u := Nat.mod_eq_of_lt (mem_Ico.mp hu).2
      have hv' : Nat.mod v q = v := Nat.mod_eq_of_lt (mem_Ico.mp hv).2
      exact hu'.symm.trans (hmod.trans hv')

    have sine_lower {w b : ℝ} (hb : 0 ≤ b) (hw : b ≤ w) (hw' : b ≤ 1 - w) :
        2 * b ≤ |Real.sin (Real.pi * w)| := by
      have lower {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) :
          2 * u ≤ Real.sin (Real.pi * u) := by
        have h := Real.mul_le_sin (x := Real.pi * u) (mul_nonneg Real.pi_pos.le hu)
          (by nlinarith only [mul_le_mul_of_nonneg_left hu' Real.pi_pos.le])
        have id : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp
        rwa [id] at h
      by_cases h : w ≤ 1/2
      · exact (mul_le_mul_of_nonneg_left hw (by norm_num)).trans ((lower (hb.trans hw) h).trans (le_abs_self _))
      · have h' := lower (hb.trans hw') (by linarith : 1 - w ≤ 1/2)
        rw [show Real.pi * (1 - w) = Real.pi - Real.pi * w by ring, Real.sin_pi_sub] at h'
        exact (mul_le_mul_of_nonneg_left hw' (by norm_num)).trans (h'.trans (le_abs_self _))

    have perStep (d : ℕ) (hd : d ∈ D) :
        ‖∑ m ∈ (range N).filter (fun m => d ∈ m.divisors), E m ((r : ℝ)/q)‖ ≤
          (q : ℝ) * invGap (rho d) := by
      let theta : ℝ := (d : ℝ) * ((r : ℝ) / q)
      let z := Complex.exp (Complex.I * (2 * Real.pi * theta : ℝ))
      let L := (N - 1) / d
      have hdpos : 0 < d := (mem_Ico.mp hd).1
      have phaseEq (k : ℕ) : E (d * k) ((r : ℝ) / q) = z ^ k := by
        dsimp only [E, z, theta]
        rw [← Complex.exp_nat_mul]
        push_cast
        congr 1
        ring
      have reindex : (∑ k ∈ range L, E (d*(k+1)) ((r : ℝ) / q)) =
          ∑ m ∈ (range N).filter (fun m => d ∈ m.divisors), E m ((r : ℝ) / q) := by
        apply sum_bij (fun k _ => d*(k+1))
        · intro k hk
          have hk' : k + 1 ≤ (N - 1) / d := mem_range.mp hk
          have hb := (Nat.le_div_iff_mul_le hdpos).mp hk'
          have hpos : 0 < d * (k+1) := Nat.mul_pos hdpos (by omega)
          refine mem_filter.mpr ⟨mem_range.mpr ?_, Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hpos.ne'⟩⟩
          rw [Nat.mul_comm] at hb
          omega
        · intro k _ j _ he
          have := Nat.eq_of_mul_eq_mul_left hdpos he
          omega
        · intro m hm
          obtain ⟨hmN,hmd⟩ := mem_filter.mp hm
          obtain ⟨⟨k,rfl⟩,hnz⟩ := Nat.mem_divisors.mp hmd
          cases k with
          | zero => simp at hnz
          | succ k =>
            refine ⟨k, mem_range.mpr ?_, rfl⟩
            apply (Nat.le_div_iff_mul_le hdpos).mpr
            rw [Nat.mul_comm]
            exact Nat.le_sub_one_of_lt (mem_range.mp hmN)
        · intro _ _
          rfl
      let s := rho d
      let j := d * r / q
      have hs := mem_Ioo.mp (inResidues d hd)
      have hg : 0 < gap s := lt_min (show 0 < s from hs.1) (Nat.sub_pos_of_lt hs.2)
      have hgR : 0 < (gap s : ℝ) := by exact_mod_cast hg
      have hsmall : (gap s : ℝ) / q ≤ (s : ℝ) / q :=
        div_le_div_of_nonneg_right (by exact_mod_cast min_le_left s (q-s)) hqR.le
      have hlarge : (gap s : ℝ) / q ≤ 1 - (s : ℝ) / q := by
        rw [show 1 - (s : ℝ) / q = ((q : ℝ) - s) / q by field_simp [hqR.ne']]
        apply div_le_div_of_nonneg_right _ hqR.le
        rw [← Nat.cast_sub hs.2.le]
        exact_mod_cast min_le_right s (q-s)
      have hsplit : theta = (s : ℝ) / q + j := by
        have he : (s : ℝ) + (q : ℝ) * j = (d : ℝ) * r := by exact_mod_cast Nat.mod_add_div (d*r) q
        dsimp only [theta]
        field_simp [hqR.ne']
        linarith only [he]
      have hsinEq : |Real.sin (Real.pi * theta)| = |Real.sin (Real.pi * ((s : ℝ) / q))| := by
        rw [hsplit, mul_add, mul_comm Real.pi (j : ℝ), Real.sin_add_nat_mul_pi, abs_mul, abs_pow]
        norm_num
      have hdist : (gap s : ℝ)/q ≤ |Real.sin (Real.pi * theta)| := by
        rw [hsinEq]
        linarith only [sine_lower (div_nonneg hgR.le hqR.le) hsmall hlarge, div_nonneg hgR.le hqR.le]
      have hsin : Real.sin (Real.pi * theta) ≠ 0 := abs_pos.mp ((div_pos hgR hqR).trans_le hdist)
      calc
        _ = ‖∑ k ∈ range L, z ^ (k+1)‖ := by rw [← reindex]; simp only [phaseEq]
        _ = ‖∑ k ∈ range L, z ^ k‖ := by
          rw [show (∑ k ∈ range L, z ^ (k+1)) = (∑ k ∈ range L, z ^ k)*z by simp [sum_mul, pow_succ]]
          rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
        _ ≤ 1 / |Real.sin (Real.pi * theta)| := norm_geometric_phase_sum_le hsin _
        _ ≤ 1 / ((gap s : ℝ) / q) := one_div_le_one_div_of_le (div_pos hgR hqR) hdist
        _ = _ := by simp [div_eq_mul_inv, invGap, s, mul_comm]

    have invsum : (∑ s ∈ Ioo 0 q, invGap s) ≤ 2*(1+Real.log q) := by
      have incl : Ioo 0 q ⊆ Icc 1 q := by
        intro s hs
        exact mem_Icc.mpr ⟨(mem_Ioo.mp hs).1,(mem_Ioo.mp hs).2.le⟩
      have hsum : (∑ s ∈ Ioo 0 q, (s : ℝ)⁻¹) ≤ 1 + Real.log q := by
        have h := harmonic_le_one_add_log q
        rw [harmonic_eq_sum_Icc] at h
        push_cast at h
        exact (sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by positivity)).trans h
      have flip : (∑ s ∈ Ioo 0 q, ((q-s : ℕ) : ℝ)⁻¹) = ∑ s ∈ Ioo 0 q, (s : ℝ)⁻¹ := by
        refine sum_bij (fun s _ => q-s) ?_ ?_ ?_ ?_
        · intro s hs
          have := mem_Ioo.mp hs
          exact mem_Ioo.mpr (by omega)
        · intro s hs t ht he
          have := mem_Ioo.mp hs
          have := mem_Ioo.mp ht
          omega
        · intro t ht
          have := mem_Ioo.mp ht
          exact ⟨q-t, mem_Ioo.mpr (by omega), by omega⟩
        · intro s _
          rfl
      calc
        _ ≤ ∑ s ∈ Ioo 0 q, ((s : ℝ)⁻¹ + ((q-s : ℕ) : ℝ)⁻¹) := by
          apply sum_le_sum
          intro s _
          dsimp only [invGap, gap]
          rcases le_total s (q-s) with h|h
          · rw [min_eq_left h]
            exact le_add_of_nonneg_right (by positivity)
          · rw [min_eq_right h]
            exact le_add_of_nonneg_left (by positivity)
        _ ≤ _ := by rw [sum_add_distrib, flip]; linarith only [hsum]
    have rangeIncl : D.image rho ⊆ Ioo 0 q := by
      intro s hs
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
      exact inResidues d hd
    calc
      _ ≤ ∑ d ∈ D, (q : ℝ) * invGap (rho d) := sum_le_sum perStep
      _ = (q : ℝ) * ∑ s ∈ D.image rho, invGap s := by
        rw [sum_image inj, mul_sum]
      _ ≤ (q : ℝ) * ∑ s ∈ Ioo 0 q, invGap s := by
        apply mul_le_mul_of_nonneg_left _ hqR.le
        exact sum_le_sum_of_subset_of_nonneg rangeIncl (fun s _ _ => by dsimp [invGap]; positivity)
      _ ≤ (q : ℝ) * (2 * (1 + Real.log q)) := mul_le_mul_of_nonneg_left invsum hqR.le
      _ = _ := by ring

  let wave (m : ℕ) (x : ℝ) : ℂ :=
    Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)

  let weight (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)

  let shortSum (N q : ℕ) (x : ℝ) : ℂ :=
    ∑ m ∈ range N, ((∑ d ∈ m.divisors.filter (fun d => d < q), weight d : ℝ) : ℂ) * wave m x

  let longSum (N q : ℕ) (x : ℝ) : ℂ :=
    ∑ m ∈ range N, ((∑ d ∈ m.divisors.filter (fun d => q ≤ d), weight d : ℝ) : ℂ) * wave m x

  let smallCofactor (N q : ℕ) (x : ℝ) : ℂ :=
    ∑ m ∈ (range N).filter (fun m => ¬ q ∣ m), ((∑ d ∈ (m.divisors.filter (fun d => q ≤ d)).filter (fun d => (m / d) ^ 4 ≤ N), weight d : ℝ) : ℂ) * wave m x

  let largeCofactor (N q : ℕ) (x : ℝ) : ℂ :=
    ∑ m ∈ (range N).filter (fun m => ¬ q ∣ m), ((∑ d ∈ (m.divisors.filter (fun d => q ≤ d)).filter (fun d => N < (m / d) ^ 4), weight d : ℝ) : ℂ) * wave m x

  let resonant (N q : ℕ) (x : ℝ) : ℂ :=
    ∑ m ∈ (range N).filter (fun m => q ∣ m),
      ((∑ d ∈ m.divisors.filter (fun d => q ≤ d), weight d : ℝ) : ℂ) * wave m x

  let progression (N d : ℕ) (x : ℝ) : ℂ :=
    ∑ m ∈ (range N).filter (fun m => d ∈ m.divisors), wave m x

  let mangoldtSum (N : ℕ) (x : ℝ) : ℂ :=
    ∑ m ∈ range N, (ArithmeticFunction.vonMangoldt m : ℂ) * wave m x

  have divisor_split (N q : ℕ) (x : ℝ) :
      shortSum N q x + longSum N q x = -mangoldtSum N x := by
    unfold shortSum longSum mangoldtSum
    rw [← sum_add_distrib, ← sum_neg_distrib]
    apply sum_congr rfl
    intro m _
    have swap : m.divisors.filter (fun d => q ≤ d) =
        m.divisors.filter (fun d => ¬ d < q) := by ext d; simp
    rw [swap, ← add_mul, ← Complex.ofReal_add, sum_filter_add_sum_filter_not]
    have h : (∑ d ∈ m.divisors, weight d) = -ArithmeticFunction.vonMangoldt m :=
      ArithmeticFunction.sum_moebius_mul_log_eq
    rw [h, Complex.ofReal_neg, neg_mul]

  have cofactor_split (N q : ℕ) (x : ℝ) :
      smallCofactor N q x + largeCofactor N q x + resonant N q x = longSum N q x := by
    calc
      _ = (∑ m ∈ (range N).filter (fun m => ¬ q ∣ m),
            ((∑ d ∈ m.divisors.filter (fun d => q ≤ d), weight d : ℝ) : ℂ) * wave m x) +
            resonant N q x := by
        apply congrArg (fun z : ℂ => z + resonant N q x)
        unfold smallCofactor largeCofactor
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro m _
        have h : ((m.divisors.filter (fun d => q ≤ d)).filter (fun d => N < (m / d) ^ 4)) =
            (m.divisors.filter (fun d => q ≤ d)).filter (fun d => ¬ (m / d) ^ 4 ≤ N) := by
          simp only [not_le]
        rw [h, ← add_mul, ← Complex.ofReal_add, sum_filter_add_sum_filter_not]
      _ = _ := by
        unfold resonant longSum
        rw [add_comm, sum_filter_add_sum_filter_not]

  have short_reindex (N q : ℕ) (x : ℝ) :
      shortSum N q x = ∑ d ∈ Ico 1 q, (weight d : ℂ) * progression N d x := by
    unfold shortSum
    calc
      _ = ∑ m ∈ range N, ∑ d ∈ Ico 1 q,
          if d ∈ m.divisors then (weight d : ℂ) * wave m x else 0 := by
        apply sum_congr rfl
        intro m _
        have eq : m.divisors.filter (fun d => d < q) =
            (Ico 1 q).filter (fun d => d ∈ m.divisors) := by
          ext d
          simp only [mem_filter, mem_Ico]
          exact ⟨fun h => ⟨⟨Nat.pos_of_mem_divisors h.1, h.2⟩, h.1⟩,
            fun h => ⟨h.2, h.1.2⟩⟩
        rw [eq, Complex.ofReal_sum, sum_mul, sum_filter]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro d _
        simp only [progression, mul_sum, sum_filter, mul_ite, mul_zero]

  have weight_le {d N : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
      ‖(weight d : ℂ)‖ ≤ Real.log (N : ℝ) := by
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    have hdR : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [weight]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg hdR)]
    calc
      _ ≤ 1 * Real.log (d : ℝ) := mul_le_mul_of_nonneg_right hmu (Real.log_nonneg hdR)
      _ ≤ _ := by rw [one_mul]; exact Real.log_le_log (by linarith) (by exact_mod_cast hdN)

  have prime_product_divisor_count (q k : ℕ) (hq : q.Prime) (hk : 0 < k) :
      (q*k).divisors.card ≤ 2*k.divisors.card := by
    classical
    let shifted := k.divisors.image (fun e => q*e)
    have subs : (q*k).divisors ⊆ k.divisors ∪ shifted := by
      intro d hd
      obtain ⟨⟨a,ha⟩,_⟩ := Nat.mem_divisors.mp hd
      by_cases hdq : q ∣ d
      · obtain ⟨e,he⟩ := hdq
        have hka : k = e*a := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa only [he,Nat.mul_assoc] using ha)
        exact mem_union_right _ (mem_image.mpr ⟨e,Nat.mem_divisors.mpr ⟨⟨a,hka⟩,hk.ne'⟩,he.symm⟩)
      · have hqa : q ∣ a := (hq.dvd_mul.mp (ha ▸ dvd_mul_right q k)).resolve_left hdq
        obtain ⟨b,hb⟩ := hqa
        have hk' : k = d*b := Nat.eq_of_mul_eq_mul_left hq.pos (by rw [ha,hb]; ac_rfl)
        exact mem_union_left _ (Nat.mem_divisors.mpr ⟨⟨b,hk'⟩,hk.ne'⟩)
    have hshift : shifted.card ≤ k.divisors.card := card_image_le
    calc
      _ ≤ _ := card_le_card subs
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := by omega

  have average_divisor_count (M : ℕ) :
      (∑ k ∈ Icc 1 M, (k.divisors.card : ℝ)) ≤ (M : ℝ) * (1 + Real.log M) := by
    classical
    let A := Icc 1 M
    have perK (k : ℕ) (hk : k ∈ A) :
        (k.divisors.card : ℝ) = ∑ d ∈ A, if d ∣ k then (1 : ℝ) else 0 := by
      obtain ⟨hkpos,hkM⟩ := mem_Icc.mp hk
      have he : A.filter (fun d => d ∣ k) = k.divisors := by
        ext d
        simp only [A,mem_filter,mem_Icc,Nat.mem_divisors]
        constructor
        · intro h
          exact ⟨h.2,by omega⟩
        · intro h
          exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hkpos, (Nat.le_of_dvd hkpos h.1).trans hkM⟩,h.1⟩
      rw [← sum_filter,he]
      simp
    have count (d : ℕ) : (A.filter (fun k => d ∣ k)).card = M / d := by
      have he : A.filter (fun k => d ∣ k) = (range M.succ).filter (fun k => k ≠ 0 ∧ d ∣ k) := by
        ext k
        simp only [A,mem_filter,mem_Icc,mem_range]
        omega
      rw [he,Nat.card_multiples']
    have hh := harmonic_le_one_add_log M
    rw [harmonic_eq_sum_Icc] at hh
    push_cast at hh
    calc
      _ = ∑ k ∈ A, ∑ d ∈ A, if d ∣ k then (1 : ℝ) else 0 := sum_congr rfl perK
      _ = ∑ d ∈ A, ((M / d : ℕ) : ℝ) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro d _
        rw [← sum_filter]
        simp [count]
      _ ≤ ∑ d ∈ A, (M : ℝ) * (d : ℝ)⁻¹ := by
        apply sum_le_sum
        intro d _
        simpa only [div_eq_mul_inv] using (Nat.cast_div_le (m := M) (n := d) (α := ℝ))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg M)

  have averaged_prime_multiples (N q : ℕ) (hq : q.Prime) :
      (∑ m ∈ (range N).filter (fun m => q ∣ m), (m.divisors.card : ℝ)) ≤
        2 * ((N / q : ℕ) : ℝ) * (1 + Real.log (N / q : ℕ)) := by
    classical
    let M := N / q
    let A := Icc 1 M
    let B := (range N).filter (fun m => 0 < m ∧ q ∣ m)
    have hzero :
        (∑ m ∈ (range N).filter (fun m => q ∣ m), (m.divisors.card : ℝ)) =
          ∑ m ∈ B, (m.divisors.card : ℝ) := by
      rw [sum_filter, show (∑ m ∈ B, (m.divisors.card : ℝ)) =
        ∑ m ∈ range N, if 0 < m ∧ q ∣ m then (m.divisors.card : ℝ) else 0 from sum_filter ..]
      apply sum_congr rfl
      intro m _
      cases m with
      | zero => simp
      | succ t => simp
    have subset : B ⊆ A.image (fun k => q*k) := by
      intro m hm
      obtain ⟨hmN,hmpos,⟨k,hk⟩⟩ := mem_filter.mp hm
      have hkpos : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h,hk] at hmpos
      have hkM : k ≤ M := (Nat.le_div_iff_mul_le hq.pos).mpr (by rw [Nat.mul_comm, ← hk]; exact (mem_range.mp hmN).le)
      exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨hkpos,hkM⟩,hk.symm⟩
    calc
      _ = _ := hzero
      _ ≤ ∑ m ∈ A.image (fun k => q*k), (m.divisors.card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.cast_nonneg _)
      _ = ∑ k ∈ A, ((q*k).divisors.card : ℝ) := sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq.pos h)
      _ ≤ ∑ k ∈ A, 2 * (k.divisors.card : ℝ) := by
        apply sum_le_sum
        intro k hk
        exact_mod_cast prime_product_divisor_count q k hq (mem_Icc.mp hk).1
      _ ≤ _ := by
        rw [← mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left (average_divisor_count M) (by norm_num)

  have resonant_bound (N q : ℕ) (x : ℝ) (hN : 2 ≤ N) (hq : q.Prime)
      (hqN : q ≤ N.sqrt) (hband : N ≤ 4 * q ^ 2) :
      ‖resonant N q x‖ ≤ Real.log N * (32 * (q : ℝ) * (1 + Real.log q)) := by
    have logN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have waveUnit (m : ℕ) : ‖wave m x‖ = 1 := by
      dsimp only [wave]
      rw [mul_comm]
      exact Complex.norm_exp_I_mul_ofReal _
    have perTerm (m : ℕ) (hm : m ∈ range N) :
        ‖((∑ d ∈ m.divisors.filter (fun d => q ≤ d), weight d : ℝ) : ℂ) * wave m x‖ ≤
          Real.log N * (m.divisors.card : ℝ) := by
      rw [norm_mul,waveUnit,mul_one,Complex.ofReal_sum]
      calc
        _ ≤ ∑ d ∈ m.divisors.filter (fun d => q ≤ d), ‖(weight d : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _d ∈ m.divisors.filter (fun d => q ≤ d), Real.log (N : ℝ) := by
          apply sum_le_sum
          intro d hd
          have hmd := (mem_filter.mp hd).1
          have hdvd := Nat.mem_divisors.mp hmd
          exact weight_le (Nat.pos_of_mem_divisors hmd)
            ((Nat.le_of_dvd (Nat.pos_of_ne_zero hdvd.2) hdvd.1).trans (mem_range.mp hm).le)
        _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card (filter_subset _ _)) logN
    let M := N / q
    have hM1 : 1 ≤ M := (Nat.le_div_iff_mul_le hq.pos).mpr (by simpa using hqN.trans (Nat.sqrt_le_self N))
    have hM1R : 1 ≤ (M : ℝ) := by exact_mod_cast hM1
    have hqR : 0 < (q : ℝ) := by exact_mod_cast hq.pos
    have hM4 : M ≤ 4*q := Nat.div_le_of_le_mul (by nlinarith only [hband])
    have hM4R : (M : ℝ) ≤ 4*(q : ℝ) := by exact_mod_cast hM4
    have logq := Real.log_nonneg (show 1 ≤ (q : ℝ) by exact_mod_cast hq.pos)
    have logM : Real.log (M : ℝ) ≤ 3 + Real.log (q : ℝ) := calc
      _ ≤ Real.log (4*(q : ℝ)) := Real.log_le_log (by linarith only [hM1R]) hM4R
      _ = Real.log 4 + Real.log (q : ℝ) := Real.log_mul (by norm_num) hqR.ne'
      _ ≤ _ := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    have hh : 2 * (M : ℝ) * (1 + Real.log M) ≤ 32 * (q : ℝ) * (1 + Real.log q) := calc
      _ ≤ (2 * (4 * (q : ℝ))) * (4 * (1 + Real.log q)) := by
        apply mul_le_mul
        · linarith only [hM4R]
        · linarith only [logM,logq]
        · linarith only [Real.log_nonneg hM1R]
        · positivity
      _ = _ := by ring
    calc
      _ ≤ ∑ m ∈ (range N).filter (fun m => q ∣ m),
          ‖((∑ d ∈ m.divisors.filter (fun d => q ≤ d), weight d : ℝ) : ℂ) * wave m x‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ (range N).filter (fun m => q ∣ m), Real.log N * (m.divisors.card : ℝ) :=
        sum_le_sum fun m hm => perTerm m (mem_filter.mp hm).1
      _ ≤ Real.log N * (2 * (M : ℝ) * (1 + Real.log M)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (averaged_prime_multiples N q hq) logN
      _ ≤ _ := mul_le_mul_of_nonneg_left hh logN

  have eventually_short_budget (C : ℝ) (hC : 0 < C) :
      ∃ T : ℕ, ∀ N ≥ T, ∀ q : ℕ, 1 ≤ q → q ≤ N.sqrt →
        Real.log (N : ℝ) * (C * q * (1 + Real.log (q : ℝ))) ≤
          (N : ℝ) ^ (3 / 4 : ℝ) / 2 := by
    have smallLog := tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 16 by norm_num)).bound zero_lt_one)
    have grow := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    obtain ⟨T₁,h₁⟩ := Filter.eventually_atTop.mp smallLog
    obtain ⟨T₂,h₂⟩ := Filter.eventually_atTop.mp (grow.eventually_ge_atTop (4 * C))
    refine ⟨max 2 (max T₁ T₂), ?_⟩
    intro N hN q hq hqN
    have hNat : 2 ≤ N := (le_max_left _ _).trans hN
    have htop : max T₁ T₂ ≤ N := (le_max_right _ _).trans hN
    have h1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hn : 0 < (N : ℝ) := by linarith
    let y := (N : ℝ) ^ (1 / 16 : ℝ)
    have y1 : 1 ≤ y := Real.one_le_rpow h1 (by norm_num)
    have small : Real.log (N : ℝ) ≤ y := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1),
        abs_of_nonneg (Real.rpow_nonneg hn.le _), one_mul] using h₁ N ((le_max_left _ _).trans htop)
    have qRoot : (q : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (show (q : ℝ) ≤ (N.sqrt : ℝ) by exact_mod_cast hqN).trans Real.nat_sqrt_le_real_sqrt
    have logq : Real.log (q : ℝ) ≤ y :=
      (Real.log_le_log (by exact_mod_cast (show 0 < q by omega))
        (by exact_mod_cast hqN.trans (Nat.sqrt_le_self N))).trans small
    have coeff : 4 * C ≤ (N : ℝ) ^ (1 / 8 : ℝ) :=
      h₂ N ((le_max_right _ _).trans htop)
    have nonneg : 0 ≤ 1 + Real.log (q : ℝ) := by
      have := Real.log_nonneg (show 1 ≤ (q : ℝ) by exact_mod_cast hq)
      linarith
    calc
      _ ≤ y * (C * ((N : ℝ) ^ (1 / 2 : ℝ)) * (2 * y)) := by
        gcongr
        linarith
      _ = (4 * C) * (N : ℝ) ^ (5 / 8 : ℝ) / 2 := by
        have h : y * (N : ℝ) ^ (1 / 2 : ℝ) * y = (N : ℝ) ^ (5 / 8 : ℝ) := by
          dsimp only [y]
          rw [← Real.rpow_add hn, ← Real.rpow_add hn]
          norm_num
        rw [← h]
        ring
      _ ≤ (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (5 / 8 : ℝ) / 2 := by gcongr
      _ = _ := by rw [← Real.rpow_add hn]; norm_num
  obtain ⟨C,hC,hKernel⟩ := geometric_input
  obtain ⟨T₁,hBudget⟩ := eventually_short_budget (C + 32) (by linarith)
  intro _ δ hδ
  obtain ⟨T₂,hEnergySmall⟩ := hSmall δ hδ
  obtain ⟨T₃,hEnergyLarge⟩ := hLarge δ hδ
  refine ⟨max T₁ (max T₂ T₃), ?_⟩
  intro N hN hN₂ a ha
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let Q := (Icc 2 N.sqrt).filter (fun q => q.Prime ∧ N ≤ 4 * q ^ 2)
  let freq := fun q : ℕ => (a q : ℝ) / q
  let high := Q.filter (fun q => (N : ℝ) ^ (3 / 4 : ℝ) < ‖mangoldtSum N (freq q)‖)
  let energySmall := fun q : ℕ => min ((N : ℝ) ^ 3) ((4 * ‖smallCofactor N q (freq q)‖) ^ 4)
  let energyLarge := fun q : ℕ => min ((N : ℝ) ^ 3) ((4 * ‖largeCofactor N q (freq q)‖) ^ 4)
  let energy := fun q : ℕ => energySmall q + energyLarge q
  have eSmallNonneg (q : ℕ) : 0 ≤ energySmall q := le_min (by positivity) (by positivity)
  have eLargeNonneg (q : ℕ) : 0 ≤ energyLarge q := le_min (by positivity) (by positivity)
  have saturates {b : ℝ} (hb : (N : ℝ) ^ (3 / 4 : ℝ) ≤ 4 * b) :
      min ((N : ℝ) ^ 3) ((4 * b) ^ 4) = (N : ℝ) ^ 3 := by
    have powId : ((N : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (N : ℝ) ^ 3 := by
      rw [← Real.rpow_mul_natCast hn.le]; norm_num
    exact min_eq_left (powId ▸ pow_le_pow_left₀ (Real.rpow_nonneg hn.le _) hb 4)
  have hs (q : ℕ) (hq : q ∈ Q) :
      ‖shortSum N q (freq q)‖ + ‖resonant N q (freq q)‖ ≤ (N : ℝ) ^ (3 / 4 : ℝ) / 2 := by
    obtain ⟨hqI,hp,hband⟩ := mem_filter.mp hq
    obtain ⟨hq₂,hqN⟩ := mem_Icc.mp hqI
    obtain ⟨hr,hcop⟩ := ha q hp
    have hshort : ‖shortSum N q (freq q)‖ ≤ Real.log N * (C * q * (1 + Real.log q)) := by
      calc
        _ = ‖∑ d ∈ Ico 1 q, (weight d : ℂ) * progression N d (freq q)‖ :=
          congrArg _ (short_reindex N q (freq q))
        _ ≤ ∑ d ∈ Ico 1 q, ‖(weight d : ℂ) * progression N d (freq q)‖ := norm_sum_le _ _
        _ ≤ ∑ d ∈ Ico 1 q, Real.log (N : ℝ) * ‖progression N d (freq q)‖ := by
          apply sum_le_sum
          intro d hd
          obtain ⟨hd₁,hdq⟩ := mem_Ico.mp hd
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (weight_le hd₁ (hdq.le.trans (hqN.trans (Nat.sqrt_le_self N)))) (norm_nonneg _)
        _ ≤ Real.log (N : ℝ) * (C * q * (1 + Real.log (q : ℝ))) := by
          rw [← mul_sum]
          apply mul_le_mul_of_nonneg_left (hKernel N q (a q) hN₂ hp hr hcop)
          exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hres := resonant_bound N q (freq q) hN₂ hp hqN hband
    calc
      _ ≤ Real.log N * (C * q * (1 + Real.log q)) + Real.log N * (32 * q * (1 + Real.log q)) := by
        linarith only [hshort, hres]
      _ = Real.log N * ((C + 32) * q * (1 + Real.log q)) := by ring
      _ ≤ _ := hBudget N ((le_max_left _ _).trans hN) q (by omega) hqN
  have mass (q : ℕ) (hq : q ∈ high) : (N : ℝ) ^ 3 ≤ energy q := by
    obtain ⟨hQ,hlarge⟩ := mem_filter.mp hq
    have htriangle : ‖mangoldtSum N (freq q)‖ ≤
        ‖shortSum N q (freq q)‖ + ‖longSum N q (freq q)‖ := by
      calc
        _ = ‖-mangoldtSum N (freq q)‖ := (norm_neg _).symm
        _ = _ := congrArg _ (divisor_split N q (freq q)).symm
        _ ≤ _ := norm_add_le _ _
    have hlong : ‖longSum N q (freq q)‖ ≤
        ‖smallCofactor N q (freq q)‖ + ‖largeCofactor N q (freq q)‖ + ‖resonant N q (freq q)‖ := by
      rw [← cofactor_split]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    by_cases hx : (N : ℝ) ^ (3 / 4 : ℝ) ≤ 4 * ‖smallCofactor N q (freq q)‖
    · have he : energySmall q = (N : ℝ) ^ 3 := saturates hx
      exact he ▸ le_add_of_nonneg_right (eLargeNonneg q)
    · have hy : (N : ℝ) ^ (3 / 4 : ℝ) ≤ 4 * ‖largeCofactor N q (freq q)‖ := by
        linarith only [hs q hQ, htriangle, hlong, hlarge, hx]
      have he : energyLarge q = (N : ℝ) ^ 3 := saturates hy
      exact he ▸ le_add_of_nonneg_left (eSmallNonneg q)
  have hNT : max T₂ T₃ ≤ N := (le_max_right _ _).trans hN
  have hES : (∑ q ∈ Q, energySmall q) ≤ (N : ℝ) ^ ((199 / 60 : ℝ) + δ) / 2 :=
    hEnergySmall N ((le_max_left _ _).trans hNT) hN₂ a ha
  have hEL : (∑ q ∈ Q, energyLarge q) ≤ (N : ℝ) ^ ((199 / 60 : ℝ) + δ) / 2 :=
    hEnergyLarge N ((le_max_right _ _).trans hNT) hN₂ a ha
  have hAll : (∑ q ∈ Q, energy q) ≤ (N : ℝ) ^ ((199 / 60 : ℝ) + δ) := by
    dsimp only [energy]
    rw [sum_add_distrib]
    linarith only [hES,hEL]
  have hMass : (high.card : ℝ) * (N : ℝ) ^ 3 ≤ (N : ℝ) ^ ((199 / 60 : ℝ) + δ) := calc
    _ = ∑ _q ∈ high, (N : ℝ) ^ 3 := by simp
    _ ≤ ∑ q ∈ high, energy q := sum_le_sum fun q hq => mass q hq
    _ ≤ ∑ q ∈ Q, energy q := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun q _ _ => add_nonneg (eSmallNonneg q) (eLargeNonneg q))
    _ ≤ _ := hAll
  change (high.card : ℝ) ≤ (N : ℝ) ^ ((19 / 60 : ℝ) + δ)
  apply (le_of_mul_le_mul_right ?_ (pow_pos hn 3))
  calc
    _ ≤ _ := hMass
    _ = (N : ℝ) ^ ((19 / 60 : ℝ) + δ) * (N : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hn]
      congr 1
      ring
