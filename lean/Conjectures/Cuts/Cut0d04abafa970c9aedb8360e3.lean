import Mathlib
import Conjectures.Goldbach.QuarticSquareSlice

-- child 1 zh: 对有序三元组的多项式值之和相等、坐标和不同的配对，证明一致的计数上界 C M^ε |A|³。
-- child 1 en: Bound ordered pairs of triples with equal polynomial sums and unequal coordinate sums by C M^ε |A|³.
-- child 2 zh: 对多项式值之和与坐标和均相等、坐标平方和不同的有序三元组配对，证明同一量级的上界。
-- child 2 en: Bound ordered pairs of triples with equal polynomial sums and equal coordinate sums but unequal sums of squares by C M^ε |A|³.
set_option maxHeartbeats 4000000 in
theorem Conjectures.Cuts.Cut0d04abafa970c9aedb8360e3
    (h₁ : (by
      classical
      exact ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
          let weight := fun x : Fin 3 → ↥A => ∑ i : Fin 3, P.eval ((x i : ℕ) : ℤ)
          let linear := fun x : Fin 3 → ↥A => ∑ i : Fin 3, (x i : ℕ)
          let u : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := Finset.univ
          ((u.filter
            (fun z => weight z.1 = weight z.2 ∧ linear z.1 ≠ linear z.2)).card : ℝ) ≤
            C*(M:ℝ)^ε*(A.card:ℝ)^3))
    (h₂ : (by
      classical
      exact ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
          let weight := fun x : Fin 3 → ↥A => ∑ i : Fin 3, P.eval ((x i : ℕ) : ℤ)
          let linear := fun x : Fin 3 → ↥A => ∑ i : Fin 3, (x i : ℕ)
          let quadratic := fun x : Fin 3 → ↥A => ∑ i : Fin 3, (x i : ℕ)^2
          let u : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := Finset.univ
          ((u.filter
            (fun z => weight z.1 = weight z.2 ∧ linear z.1 = linear z.2 ∧
              quadratic z.1 ≠ quadratic z.2)).card : ℝ) ≤ C*(M:ℝ)^ε*(A.card:ℝ)^3)) : (by
  classical
  exact ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
    let weight := fun x : Fin 3 → (↥A) => ∑ j : Fin 3, P.eval ((x j : ℕ) : ℤ)
    (((Finset.univ : Finset ((Fin 3 → (↥A)) × (Fin 3 → (↥A)))).filter (fun z => weight z.1 = weight z.2)).card : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^3) := by
  classical
  have root_factor_dvd {d a t : ℕ} (hat : a ≤ t)
      (ha : d ∣ a^2 + 3) (ht : d ∣ t^2 + 3) :
      d / d.gcd (t-a) ∣ t+a := by
    have hsub := Nat.dvd_sub ht ha
    have hs : t^2 + 3 - (a^2 + 3) = (t-a)*(t+a) := by
      have h' := Nat.sub_add_cancel hat
      apply Nat.sub_eq_of_eq_add
      nlinarith only [congrArg (fun v : ℕ => v * (t+a)) h']
    rw [hs] at hsub
    have hp := Nat.dvd_gcd_mul_iff_dvd_mul.mpr hsub
    by_cases hd : d = 0
    · subst d
      simp at ha
    have hh := Nat.gcd_dvd_left d (t-a)
    have hhpos := Nat.pos_of_dvd_of_pos hh (Nat.pos_of_ne_zero hd)
    apply Nat.dvd_of_mul_dvd_mul_left hhpos
    rwa [Nat.mul_div_cancel' hh]

  have root_gcd_dvd_six {d a t h e : ℕ} (hat : a ≤ t) (ha : d ∣ a^2 + 3)
      (hd : h*e=d) (hm : h ∣ t-a) (hp : e ∣ t+a) : h.gcd e ∣ 6 := by
    let g := h.gcd e
    have gm : g ∣ t-a := (Nat.gcd_dvd_left h e).trans hm
    have gp : g ∣ t+a := (Nat.gcd_dvd_right h e).trans hp
    have g2a : g ∣ 2*a := by
      have hh := Nat.dvd_sub gp gm
      rwa [show t+a-(t-a)=2*a by omega] at hh
    have gd : g ∣ d := hd ▸ (Nat.gcd_dvd_left h e).trans (Nat.dvd_mul_right h e)
    have g2d : g ∣ 2*d := gd.trans (dvd_mul_left _ _)
    have g2 := Nat.dvd_gcd g2a g2d
    rw [Nat.gcd_mul_left] at g2
    have ag : a.gcd d ∣ a^2 := (Nat.gcd_dvd_left a d).trans (by simp [pow_two])
    have q3 := Nat.dvd_sub ((Nat.gcd_dvd_right a d).trans ha) ag
    simp at q3
    exact g2.trans (Nat.mul_dvd_mul_left 2 q3)

  have root_same_bucket {d a t u : ℕ} (hd : 0 < d)
      (hat : a ≤ t) (htu : t ≤ u) (ha : d ∣ a^2 + 3)
      (ht : d ∣ t^2 + 3) (hu : d ∣ u^2 + 3)
      (hg : d.gcd (t-a) = d.gcd (u-a)) (hb : 6*t/d = 6*u/d) : t = u := by
    let h := d.gcd (t-a)
    let e := d/h
    have hhd : h ∣ d := Nat.gcd_dvd_left _ _
    have hde : h*e = d := Nat.mul_div_cancel' hhd
    have hm : h ∣ t-a := Nat.gcd_dvd_right _ _
    have hm' : h ∣ u-a := by
      dsimp only [h]
      rw [hg]
      exact Nat.gcd_dvd_right _ _
    have hp : e ∣ t+a := root_factor_dvd hat ha ht
    have hp' : e ∣ u+a := by
      dsimp only [e,h]; rw [hg]; exact root_factor_dvd (hat.trans htu) ha hu
    have dh : h ∣ u-t := by
      have h' := Nat.dvd_sub hm' hm
      rwa [show u-a-(t-a)=u-t by omega] at h'
    have de : e ∣ u-t := by
      simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hp' hp
    have hdivide : d ∣ 6*(u-t) := by
      calc d = h.gcd e * h.lcm e := hde.symm.trans (Nat.gcd_mul_lcm h e).symm
           _ ∣ 6*(u-t) := Nat.mul_dvd_mul (root_gcd_dvd_six hat ha hde hm hp) (Nat.lcm_dvd dh de)
    by_contra hne
    have hpos : 0 < 6*(u-t) := by omega
    have hlow := Nat.le_of_dvd hpos hdivide
    have hleft := Nat.div_mul_le_self (6*t) d
    have hright : 6*u < (6*t/d+1)*d :=
      (Nat.div_lt_iff_lt_mul hd).mp (by omega)
    rw [Nat.add_mul, one_mul] at hright
    omega

  have root_count (d : ℕ) (hd : 0 < d) :
      ((Finset.range d).filter (fun t => d ∣ t^2 + 3)).card ≤ 6 * d.divisors.card := by
    let R := (Finset.range d).filter (fun t => d ∣ t^2 + 3)
    change R.card ≤ _
    by_cases hR : R.Nonempty
    · let a := R.min' hR
      have ha : d ∣ a^2 + 3 := (Finset.mem_filter.mp (R.min'_mem hR)).2
      let f (t : ℕ) := (6*t/d, d.gcd (t-a))
      have hf : Set.MapsTo f R ((Finset.range 6).product d.divisors) := by
        intro t ht
        obtain ⟨hlt, _⟩ := Finset.mem_filter.mp ht
        apply Finset.mem_product.mpr
        refine ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr ?_),
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hd.ne'⟩⟩
        exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hlt) (by decide)
      have hinj : (R : Set ℕ).InjOn f := by
        intro t ht u hu he
        have hg := congrArg Prod.snd he
        have hb := congrArg Prod.fst he
        rcases le_total t u with htu | hut
        · exact root_same_bucket hd (R.min'_le t ht) htu ha
            (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hu).2 hg hb
        · exact (root_same_bucket hd (R.min'_le u hu) hut ha
            (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp ht).2 hg.symm hb.symm).symm
      simpa using Finset.card_le_card_of_injOn f hf hinj
    · simp [Finset.not_nonempty_iff_eq_empty.mp hR]


  have primitive_second_coprime {d u v : ℕ}
      (h : u^2 + 3*v^2 = d) (hc : u.Coprime v) : v.Coprime d := by
    rw [← h, show 3*v^2 = (3*v)*v by ring, Nat.coprime_add_mul_right_right]
    exact hc.symm.pow_right 2

  have cross_lt {d u v x y : ℕ} (hd : 0 < d)
      (hu : u^2 + 3*v^2 = d) (hx : x^2 + 3*y^2 = d) : u*y < d := by
    have hy : y^2 < d := by
      by_cases h : y = 0
      · simpa [h] using hd
      · have hypos : 0 < y^2 := pow_pos (by omega) _
        omega
    have hu' : (u : ℤ)^2 ≤ (d : ℤ) := by exact_mod_cast (show u^2 ≤ d by omega)
    have hy' : (y : ℤ)^2 < (d : ℤ) := by exact_mod_cast hy
    have h : (u : ℤ)*y < d := by nlinarith only [hu', hy', sq_nonneg ((u : ℤ)-y)]
    exact_mod_cast h

  have primitive_count (d : ℕ) (hd : 0 < d) (s : Finset (ℕ × ℕ))
      (hs : ∀ p ∈ s, p.1^2 + 3*p.2^2 = d ∧ Nat.Coprime p.1 p.2) :
      s.card ≤ ((Finset.range d).filter (fun t => d ∣ t^2 + 3)).card := by
    let : NeZero d := ⟨hd.ne'⟩
    let slope (p : ℕ × ℕ) : ZMod d := (p.1 : ZMod d) * (p.2 : ZMod d)⁻¹
    have hInv (p : ℕ × ℕ) (hp : p ∈ s) :
        (p.2 : ZMod d) * (p.2 : ZMod d)⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one _ (primitive_second_coprime (hs p hp).1 (hs p hp).2)
    have slope_mul (p : ℕ × ℕ) (hp : p ∈ s) : slope p * (p.2 : ZMod d) = p.1 := by
      dsimp [slope]
      rw [mul_right_comm, mul_assoc, hInv p hp, mul_one]
    apply Finset.card_le_card_of_injOn (fun p => (slope p).val)
    · intro p hp
      have heq := congrArg (fun n : ℕ => (n : ZMod d)) (hs p hp).1
      push_cast at heq
      rw [ZMod.natCast_self] at heq
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (slope p).val_lt, ?_⟩
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [ZMod.natCast_zmod_val]
      calc
        slope p^2 + 3 =
            ((p.1 : ZMod d)^2 + 3*(p.2 : ZMod d)^2) * ((p.2 : ZMod d)⁻¹)^2 := by
          dsimp [slope]
          have hi := congrArg (fun z : ZMod d => z^2) (hInv p hp)
          ring_nf at hi ⊢
          linear_combination -3 * hi
        _ = 0 := by rw [heq, zero_mul]
    · intro p hp q hq heq
      have hmod : slope p = slope q := by
        have h := congrArg (fun n : ℕ => (n : ZMod d)) heq
        simpa only [ZMod.natCast_zmod_val] using h
      have hcross : ((p.1*q.2 : ℕ) : ZMod d) = ((q.1*p.2 : ℕ) : ZMod d) := by
        push_cast
        rw [← slope_mul p hp, ← slope_mul q hq, hmod]
        ring
      have hdet := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcross
      rw [Nat.mod_eq_of_lt (cross_lt hd (hs p hp).1 (hs q hq).1),
          Nat.mod_eq_of_lt (cross_lt hd (hs q hq).1 (hs p hp).1)] at hdet
      have hprod : d*p.2^2 = d*q.2^2 := by
        calc
          d*p.2^2 = (q.1^2 + 3*q.2^2)*p.2^2 := by rw [(hs q hq).1]
          _ = (p.1^2 + 3*p.2^2)*q.2^2 := by
            nlinarith only [congrArg (fun n : ℕ => n^2) hdet]
          _ = d*q.2^2 := by rw [(hs p hp).1]
      have hv2 := Nat.eq_of_mul_eq_mul_left hd hprod
      have hv : p.2 = q.2 := Nat.pow_left_injective (by decide : 2 ≠ 0) hv2
      have hu2 : p.1^2 = q.1^2 := by
        have h1 := (hs p hp).1
        have h2 := (hs q hq).1
        rw [hv] at h1
        omega
      exact Prod.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) hu2) hv


  have norm_count
      (hp : ∀ d : ℕ, 0 < d → ∀ T : Finset (ℕ × ℕ),
        (∀ p ∈ T, p.1 ^ 2 + 3 * p.2 ^ 2 = d ∧ Nat.Coprime p.1 p.2) →
          T.card ≤ 6 * d.divisors.card)
      (D : ℕ) (hD : 0 < D) (s : Finset (ℕ × ℕ))
      (hs : ∀ p ∈ s, p.1 ^ 2 + 3 * p.2 ^ 2 = D) :
      s.card ≤ 6 * D.divisors.card ^ 2 := by
    classical
    let gcdOf (p : ℕ × ℕ) := Nat.gcd p.1 p.2
    have maps (p) (h : p ∈ s) : gcdOf p ∈ D.divisors := by
      apply Nat.mem_divisors.mpr
      refine ⟨?_, hD.ne'⟩
      rw [← hs p h]
      simpa only [pow_two] using dvd_add
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_left p.1 p.2) p.1)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right p.1 p.2) p.2) 3)
    have fibers (g) (hg : g ∈ D.divisors) :
        (s.filter (fun p => gcdOf p = g)).card ≤ 6 * D.divisors.card := by
      let F := s.filter (fun p => gcdOf p = g)
      change F.card ≤ _
      by_cases hex : F.Nonempty
      · obtain ⟨p₀, hp₀⟩ := hex
        have hgpos : 0 < g := Nat.pos_of_mem_divisors hg
        let red (p : ℕ × ℕ) : ℕ × ℕ := (p.1 / g, p.2 / g)
        have coord (p) (h : p ∈ F) :
            (red p).1 * g = p.1 ∧ (red p).2 * g = p.2 := by
          change p.1 / g * g = p.1 ∧ p.2 / g * g = p.2
          rw [← (Finset.mem_filter.mp h).2]
          exact ⟨Nat.div_mul_cancel (Nat.gcd_dvd_left ..),
                 Nat.div_mul_cancel (Nat.gcd_dvd_right ..)⟩
        let N (p : ℕ × ℕ) := p.1 ^ 2 + 3 * p.2 ^ 2
        have factor (p) (h : p ∈ F) : D = g ^ 2 * N (red p) := by
          obtain ⟨hu, hv⟩ := coord p h
          calc
            D = ((red p).1*g)^2 + 3*((red p).2*g)^2 := by
              rw [hu, hv]
              exact (hs p (Finset.mem_filter.mp h).1).symm
            _ = _ := by dsimp [N]; ring
        let d := N (red p₀)
        have hfactor : D = g ^ 2 * d := factor p₀ hp₀
        have hd : 0 < d := by
          by_contra! hz
          simp [show d = 0 by omega] at hfactor
          omega
        have hdiv : d ∣ D := ⟨g^2, hfactor.trans (Nat.mul_comm ..)⟩
        have hinj : Set.InjOn red (F : Set (ℕ × ℕ)) := by
          intro p hp q hq he
          obtain ⟨hpu, hpv⟩ := coord p hp
          obtain ⟨hqu, hqv⟩ := coord q hq
          exact Prod.ext (hpu.symm.trans (he ▸ hqu)) (hpv.symm.trans (he ▸ hqv))
        have hred : ∀ v ∈ F.image red, N v = d ∧ Nat.Coprime v.1 v.2 := by
          intro v hv
          obtain ⟨p, h, rfl⟩ := Finset.mem_image.mp hv
          refine ⟨Nat.eq_of_mul_eq_mul_left (pow_pos hgpos 2)
            ((factor p h).symm.trans hfactor), ?_⟩
          change Nat.Coprime (p.1 / g) (p.2 / g)
          have he : Nat.gcd p.1 p.2 = g := (Finset.mem_filter.mp h).2
          rw [← he]
          exact Nat.coprime_div_gcd_div_gcd (he ▸ hgpos)
        have hcard : d.divisors.card ≤ D.divisors.card :=
          Finset.card_le_card fun j hj => Nat.mem_divisors.mpr
            ⟨(Nat.mem_divisors.mp hj).1.trans hdiv, hD.ne'⟩
        calc F.card = (F.image red).card := (Finset.card_image_of_injOn hinj).symm
             _ ≤ 6*d.divisors.card := hp d hd _ hred
             _ ≤ _ := Nat.mul_le_mul_left _ hcard
      · simp [Finset.not_nonempty_iff_eq_empty.mp hex]
    calc s.card ≤ (6 * D.divisors.card) * D.divisors.card :=
           Finset.card_le_mul_card_image_of_maps_to maps _ fibers
         _ = _ := by ring


  let fiber (M S Q : ℕ) : Finset (Fin 3 → ℕ) :=
    (Fintype.piFinset (fun _ : Fin 3 => Finset.Icc 1 M)).filter
      (fun p => (∑ i, p i) = S ∧ (∑ i, p i ^ 2) = Q)

  let fstCoord (p : Fin 3 → ℕ) : ℤ := 2*(p 0 : ℤ) - p 1 - p 2
  let sndCoord (p : Fin 3 → ℕ) : ℤ := (p 1 : ℤ) - p 2
  let magnitudes (p : Fin 3 → ℕ) : ℕ × ℕ :=
    ((fstCoord p).natAbs, (sndCoord p).natAbs)
  let signs (p : Fin 3 → ℕ) : Bool × Bool :=
    (decide (0 ≤ fstCoord p), decide (0 ≤ sndCoord p))

  have int_signed_inj {a b : ℤ}
      (hs : decide (0 ≤ a) = decide (0 ≤ b)) (hm : a.natAbs = b.natAbs) : a = b := by
    by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := by simpa [ha] using hs.symm
      exact (Int.natAbs_inj_of_nonneg_of_nonneg ha hb).mp hm
    · have hb : ¬ 0 ≤ b := by simpa [ha] using hs.symm
      exact (Int.natAbs_inj_of_nonpos_of_nonpos (by omega) (by omega)).mp hm

  have weight_identity {M S Q : ℕ} {p : Fin 3 → ℕ} (hp : p ∈ fiber M S Q) :
      (((magnitudes p).1^2 + 3*(magnitudes p).2^2 : ℕ) : ℤ) =
        6*(Q : ℤ) - 2*(S : ℤ)^2 := by
    obtain ⟨hs,hq⟩ := (Finset.mem_filter.mp hp).2
    rw [Fin.sum_univ_three] at hs hq
    rw [← hs, ← hq]
    simp only [magnitudes, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Int.natCast_natAbs, sq_abs, fstCoord, sndCoord]
    ring

  have fiber_bound
      (hN : ∀ D : ℕ, 0 < D → ∀ s : Finset (ℕ × ℕ),
        (∀ p ∈ s, p.1^2 + 3*p.2^2 = D) → s.card ≤ 6*D.divisors.card^2)
      (M S Q : ℕ) (hs : (fiber M S Q).Nonempty) :
      ∃ D : ℕ, D ≤ 18*M^2 ∧
        (D = 0 ∧ (fiber M S Q).card ≤ 4 ∨ 0 < D ∧ (fiber M S Q).card ≤ 24*D.divisors.card^2) := by
    classical
    obtain ⟨p₀, hp₀⟩ := hs
    let T := (fiber M S Q).image magnitudes
    let D := (magnitudes p₀).1^2 + 3*(magnitudes p₀).2^2
    have hD : (D : ℤ) = 6*(Q : ℤ) - 2*(S : ℤ)^2 := weight_identity hp₀
    have hQT : Q ≤ 3*M^2 := by
      have hQ := (Finset.mem_filter.mp hp₀).2.2
      have hM (i : Fin 3) : p₀ i ^ 2 ≤ M ^ 2 := by
        apply Nat.pow_le_pow_left _ 2
        exact (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp
          (Finset.mem_filter.mp hp₀).1) i)).2
      rw [Fin.sum_univ_three] at hQ
      linarith only [hQ, hM 0, hM 1, hM 2]
    have hDle : D ≤ 6*Q := by
      have : (D : ℤ) ≤ 6*Q := by nlinarith only [hD, sq_nonneg (S : ℤ)]
      exact_mod_cast this
    refine ⟨D, by omega, ?_⟩
    have hnorm (p) (hp : p ∈ T) : p.1^2 + 3*p.2^2 = D := by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact_mod_cast (weight_identity hx).trans hD.symm
    have hcard : (fiber M S Q).card ≤ 4*T.card := by
      let F (p : Fin 3 → ℕ) := (signs p, magnitudes p)
      have h : (fiber M S Q).card ≤ ((Finset.univ : Finset (Bool × Bool)).product T).card := by
        apply Finset.card_le_card_of_injOn F
        · intro p hp
          exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩
        · intro p hp q hq he
          have hfst := int_signed_inj
            (show decide (0 ≤ fstCoord p) = decide (0 ≤ fstCoord q) from
              congrArg (fun e : (Bool × Bool) × (ℕ × ℕ) => e.1.1) he)
            (show (fstCoord p).natAbs = (fstCoord q).natAbs from
              congrArg (fun e : (Bool × Bool) × (ℕ × ℕ) => e.2.1) he)
          have hsnd := int_signed_inj
            (show decide (0 ≤ sndCoord p) = decide (0 ≤ sndCoord q) from
              congrArg (fun e : (Bool × Bool) × (ℕ × ℕ) => e.1.2) he)
            (show (sndCoord p).natAbs = (sndCoord q).natAbs from
              congrArg (fun e : (Bool × Bool) × (ℕ × ℕ) => e.2.2) he)
          have hsum := (Finset.mem_filter.mp hp).2.1.trans (Finset.mem_filter.mp hq).2.1.symm
          simp only [Fin.sum_univ_three] at hsum
          dsimp [fstCoord, sndCoord] at hfst hsnd
          funext i
          fin_cases i <;> simp <;> omega
      simpa [Finset.card_product, Fintype.card_prod] using h
    by_cases hz : D = 0
    · left
      refine ⟨hz, ?_⟩
      have hsmall : T ⊆ {((0,0) : ℕ × ℕ)} := by
        intro p hp
        have v := hnorm p hp
        rw [hz] at v
        obtain ⟨a,b⟩ := p
        simp only [Finset.mem_singleton, Prod.mk.injEq]
        dsimp at v
        constructor <;> nlinarith only [v]
      have hle := Finset.card_le_card hsmall
      simp only [Finset.card_singleton] at hle
      omega
    · right
      have hd : 0 < D := by omega
      exact ⟨hd, by have := hN D hd T hnorm; omega⟩


  have absorb_divisors (ε : ℝ) (hε : 0 < ε) :
      ∃ C : ℝ, 0 < C ∧ ∀ (M D A : ℕ), 2 ≤ M → D ≤ 18*M^2 →
        (A ≤ 4 ∨ A ≤ 24*D.divisors.card^2) → (A:ℝ) ≤ C*(M:ℝ)^ε := by
    obtain ⟨K, hK, hd⟩ := Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound
      (ε/4) (by positivity)
    let B := 24*K^2*(18:ℝ)^(ε/2)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    refine ⟨4+B, by linarith, ?_⟩
    intro M D A hM hDM hA
    have hM1 : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    have hmain := Real.one_le_rpow hM1 hε.le
    rcases hA with ha | ha
    · calc
        (A:ℝ) ≤ 4 := by exact_mod_cast ha
        _ ≤ (4+B)*(M:ℝ)^ε := by
          nlinarith only [hB, hmain, mul_nonneg hB (Real.rpow_nonneg (Nat.cast_nonneg M) ε)]
    · have hh : (D:ℝ)^(ε/2) ≤ ((18:ℝ)*(M:ℝ)^2)^(ε/2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg D) (by exact_mod_cast hDM) (by positivity)
      have hpow : ((M:ℝ)^2)^(ε/2) = (M:ℝ)^ε := by
        rw [← Real.rpow_natCast_mul (Nat.cast_nonneg M)]
        congr 1
        push_cast
        ring
      have hsq : ((D:ℝ)^(ε/4))^2 = (D:ℝ)^(ε/2) := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg D)]
        congr 1
        push_cast
        ring
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 18) (by positivity), hpow] at hh
      calc
        (A:ℝ) ≤ 24*(D.divisors.card:ℝ)^2 := by exact_mod_cast ha
        _ ≤ 24*(K*(D:ℝ)^(ε/4))^2 := by gcongr; exact hd D
        _ = 24*K^2*(D:ℝ)^(ε/2) := by rw [mul_pow, hsq]; ring
        _ ≤ 24*K^2*((18:ℝ)^(ε/2)*(M:ℝ)^ε) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
        _ ≤ (4+B)*(M:ℝ)^ε := by dsimp [B]; nlinarith only [hmain]


  have fiber_saving (ε : ℝ) (hε : 0 < ε) :
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ S Q : ℕ,
        ((fiber M S Q).card : ℝ) ≤ C * (M : ℝ) ^ ε := by
    obtain ⟨C, hC, hA⟩ := absorb_divisors ε hε
    refine ⟨C, hC, ?_⟩
    intro M hM S Q
    by_cases hs : (fiber M S Q).Nonempty
    · have hN := norm_count (fun d hd s hs =>
          (primitive_count d hd s hs).trans (root_count d hd))
      obtain ⟨D, hD, hcases⟩ := fiber_bound hN M S Q hs
      exact hA M D _ hM hD (hcases.imp And.right And.right)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity


  have diagonal_bound (M : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M) (B : ℝ)
      (hB : ∀ S Q : ℕ, (((Fintype.piFinset fun _ : Fin 3 => Finset.Icc 1 M).filter
        (fun p => (∑ i, p i) = S ∧ (∑ i, p i ^ 2) = Q)).card : ℝ) ≤ B) :
      (((Finset.univ : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A))).filter
        (fun z => (∑ i, (z.1 i : ℕ)) = (∑ i, (z.2 i : ℕ)) ∧
                  (∑ i, (z.1 i : ℕ)^2) = (∑ i, (z.2 i : ℕ)^2))).card : ℝ) ≤
        B * (A.card : ℝ)^3 := by
    classical
    let D := (Finset.univ : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A))).filter
      (fun z => (∑ i, (z.1 i : ℕ)) = (∑ i, (z.2 i : ℕ)) ∧
                (∑ i, (z.1 i : ℕ)^2) = (∑ i, (z.2 i : ℕ)^2))
    change (D.card : ℝ) ≤ _
    let F (x : Fin 3 → ↥A) := D.filter (fun z => z.1 = x)
    have partition : D.card = ∑ x, (F x).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
    have bound (x : Fin 3 → ↥A) : ((F x).card : ℝ) ≤ B := by
      apply le_trans _ (hB (∑ i, (x i : ℕ)) (∑ i, (x i : ℕ)^2))
      apply Nat.cast_le.mpr
      apply Finset.card_le_card_of_injOn (fun z i => (z.2 i : ℕ))
      · intro z hz
        obtain ⟨hzD, hzx⟩ := Finset.mem_filter.mp hz
        obtain ⟨hs, hq⟩ := (Finset.mem_filter.mp hzD).2
        exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hA (z.2 i).property),
          hzx ▸ hs.symm, hzx ▸ hq.symm⟩
      · intro z hz w hw he
        apply Prod.ext ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm)
        funext i
        exact Subtype.ext (congrFun he i)
    rw [partition, Nat.cast_sum]
    calc
      _ ≤ ∑ _ : Fin 3 → ↥A, B := Finset.sum_le_sum (fun x _ => bound x)
      _ = B * (A.card : ℝ)^3 := by simp [mul_comm]


  have balanced_support (ε : ℝ) (hε : 0 < ε) :
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
        (((Finset.univ : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A))).filter
          (fun z => (∑ i, (z.1 i : ℕ)) = (∑ i, (z.2 i : ℕ)) ∧
            (∑ i, (z.1 i : ℕ)^2) = (∑ i, (z.2 i : ℕ)^2))).card : ℝ) ≤
          C*(M:ℝ)^ε*(A.card:ℝ)^3 := by
    obtain ⟨C, hC, h⟩ := fiber_saving ε hε
    exact ⟨C, hC, fun M hM A hA => diagonal_bound M A hA _ (h M hM)⟩
  intro P hP ε hε
  obtain ⟨C₁, hC₁, bound₁⟩ := h₁ P hP ε hε
  obtain ⟨C₂, hC₂, bound₂⟩ := h₂ P hP ε hε
  obtain ⟨C₃, hC₃, bound₃⟩ := balanced_support ε hε
  refine ⟨C₁+C₂+C₃, by positivity, ?_⟩
  intro M hM A hA
  let T := Fin 3 → ↥A
  let U : Finset (T × T) := Finset.univ
  let weight (x : T) := ∑ i : Fin 3, P.eval ((x i : ℕ) : ℤ)
  let linear (x : T) := ∑ i : Fin 3, (x i : ℕ)
  let quadratic (x : T) := ∑ i : Fin 3, (x i : ℕ)^2
  let total := U.filter (fun z => weight z.1 = weight z.2)
  let first := U.filter (fun z => weight z.1 = weight z.2 ∧ linear z.1 ≠ linear z.2)
  let second := U.filter (fun z => weight z.1 = weight z.2 ∧ linear z.1 = linear z.2 ∧
    quadratic z.1 ≠ quadratic z.2)
  let balanced := U.filter (fun z => linear z.1 = linear z.2 ∧ quadratic z.1 = quadratic z.2)
  have cover : total ⊆ first ∪ (second ∪ balanced) := by
    intro z hz
    obtain ⟨hu, hw⟩ := Finset.mem_filter.mp hz
    by_cases hl : linear z.1 = linear z.2
    · apply Finset.mem_union.mpr ∘ Or.inr
      by_cases hq : quadratic z.1 = quadratic z.2
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hu, hl, hq⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hu, hw, hl, hq⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hu, hw, hl⟩))
  have hc : total.card ≤ first.card + (second.card + balanced.card) :=
    (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have hb₁ : (first.card:ℝ) ≤ C₁*(M:ℝ)^ε*(A.card:ℝ)^3 := bound₁ M hM A hA
  have hb₂ : (second.card:ℝ) ≤ C₂*(M:ℝ)^ε*(A.card:ℝ)^3 := bound₂ M hM A hA
  have hb₃ : (balanced.card:ℝ) ≤ C₃*(M:ℝ)^ε*(A.card:ℝ)^3 := bound₃ M hM A hA
  change (total.card:ℝ) ≤ _
  calc
    _ ≤ (first.card:ℝ) + ((second.card:ℝ) + (balanced.card:ℝ)) := by exact_mod_cast hc
    _ ≤ C₁*(M:ℝ)^ε*(A.card:ℝ)^3 + (C₂*(M:ℝ)^ε*(A.card:ℝ)^3 + C₃*(M:ℝ)^ε*(A.card:ℝ)^3) :=
      by exact add_le_add hb₁ (add_le_add hb₂ hb₃)
    _ = _ := by ring
