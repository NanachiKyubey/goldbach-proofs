import Mathlib

-- child 1 zh: 当互素正整数 u < v 满足 v - u 为奇数时，u、v、v - u、v + u 两两互素，将平方三元组根基化简为四因子根基乘积并给出对每个正 ε 的统一 abc 高度上界。
-- child 1 en: When coprime positive integers u < v have odd difference v - u, the four factors u, v, v - u, v + u are pairwise coprime; prove the uniform abc height bound with their factored radical product for every positive epsilon.
-- child 2 zh: 当互素正整数 u < v 满足 v - u 为偶数时，剥离公共因子 2 后 u、v、(v - u)/2、(v + u)/2 两两互素且 2 仍含于后两项之一，将平方三元组根基化简为该四因子根基乘积并给出对每个正 ε 的统一 abc 高度上界。
-- child 2 en: When coprime positive integers u < v have even difference v - u, dividing out the common factor 2 yields pairwise coprime u, v, (v - u)/2, (v + u)/2 still containing the prime 2; prove the uniform abc height bound with this factored radical product for every positive epsilon.

theorem Conjectures.Cuts.Cutd82b007c520eb489a8c93086
    (h₁ : ∀ (ε : ℝ), (0 : ℝ) < ε → ∃ (C : ℝ), ∀ (u v : ℕ), (0 : ℕ) < u → u < v → u.Coprime v → Odd (v - u) →
      Real.log ↑(v ^ (2 : ℕ)) ≤ ((1 : ℝ) + ε) * Real.log ↑(u.primeFactors.prod id * v.primeFactors.prod id * (v - u).primeFactors.prod id * (v + u).primeFactors.prod id) + C)
    (h₂ : ∀ (ε : ℝ), (0 : ℝ) < ε → ∃ (C : ℝ), ∀ (u v : ℕ), (0 : ℕ) < u → u < v → u.Coprime v → Even (v - u) →
      Real.log ↑(v ^ (2 : ℕ)) ≤ ((1 : ℝ) + ε) * Real.log ↑(u.primeFactors.prod id * v.primeFactors.prod id * ((v - u) / 2).primeFactors.prod id * ((v + u) / 2).primeFactors.prod id) + C) :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) => x1.primeFactors.prod id; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℝ), ∀ (x5 x6 : ℕ), (0 : ℕ) < x5 → x5 < x6 → x5.Coprime x6 → Real.log ↑(x6 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x2) * Real.log ↑(x1 (x5 ^ (2 : ℕ) * (x6 ^ (2 : ℕ) - x5 ^ (2 : ℕ)) * x6 ^ (2 : ℕ))) + x4) := by
  dsimp only
  intro ε hε
  obtain ⟨C₁, hC₁⟩ := h₁ ε hε
  obtain ⟨C₂, hC₂⟩ := h₂ ε hε
  refine ⟨max C₁ C₂, ?_⟩
  intro u v hu huv hcop
  have hv0 : v ≠ 0 := by omega
  have hu0 : u ≠ 0 := by omega
  have hsub0 : v - u ≠ 0 := by omega
  have hadd0 : v + u ≠ 0 := by omega
  have hdiff_sq : v ^ 2 - u ^ 2 = (v - u) * (v + u) := by
    zify [huv.le, show u ^ 2 ≤ v ^ 2 by nlinarith]
    ring
  have hsq_pos : v ^ 2 - u ^ 2 ≠ 0 := by
    rw [hdiff_sq]
    exact mul_ne_zero hsub0 hadd0
  have hpf_main :
      (u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2).primeFactors =
        u.primeFactors ∪ (v - u).primeFactors ∪ (v + u).primeFactors ∪ v.primeFactors := by
    rw [Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero 2 hu0) hsq_pos) (pow_ne_zero 2 hv0)]
    rw [Nat.primeFactors_mul (pow_ne_zero 2 hu0) hsq_pos]
    rw [hdiff_sq, Nat.primeFactors_mul hsub0 hadd0]
    rw [Nat.primeFactors_pow u (by norm_num : 2 ≠ 0)]
    rw [Nat.primeFactors_pow v (by norm_num : 2 ≠ 0)]
    ext p
    simp [Finset.mem_union]
  have hcop_u_sub : u.Coprime (v - u) := by
    have hg1 : Nat.gcd u (v - u) ∣ u := Nat.gcd_dvd_left _ _
    have hg2 : Nat.gcd u (v - u) ∣ v := by
      have h := Nat.dvd_add hg1 (Nat.gcd_dvd_right u (v - u))
      rwa [Nat.add_sub_of_le huv.le] at h
    exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg1 hg2)
  have hcop_v_sub : v.Coprime (v - u) := by
    have hg2 : Nat.gcd v (v - u) ∣ v := Nat.gcd_dvd_left _ _
    have hg1 : Nat.gcd v (v - u) ∣ u := by
      have h := Nat.dvd_sub hg2 (Nat.gcd_dvd_right v (v - u))
      rwa [show v - (v - u) = u by omega] at h
    exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg1 hg2)
  have hcop_u_add : u.Coprime (v + u) := by
    have hg1 : Nat.gcd u (v + u) ∣ u := Nat.gcd_dvd_left _ _
    have hg2 : Nat.gcd u (v + u) ∣ v := by
      have h := Nat.dvd_sub (Nat.gcd_dvd_right u (v + u)) hg1
      rwa [show v + u - u = v by omega] at h
    exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg1 hg2)
  have hcop_v_add : v.Coprime (v + u) := by
    have hg2 : Nat.gcd v (v + u) ∣ v := Nat.gcd_dvd_left _ _
    have hg1 : Nat.gcd v (v + u) ∣ u := by
      have h := Nat.dvd_sub (Nat.gcd_dvd_right v (v + u)) hg2
      rwa [show v + u - v = u by omega] at h
    exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg1 hg2)
  rcases Nat.even_or_odd (v - u) with heven | hodd
  · obtain ⟨d, hd⟩ := heven
    have hd_eq : (v - u) / 2 = d := by omega
    have hadd_even : Even (v + u) := by
      refine ⟨d + u, ?_⟩
      omega
    obtain ⟨s, hs⟩ := hadd_even
    have hs_eq : (v + u) / 2 = s := by omega
    have hd0 : d ≠ 0 := by omega
    have hs0 : s ≠ 0 := by omega
    have huv_ds : s - d = u ∧ s + d = v := by omega
    have hcop_ds : d.Coprime s := by
      have hg1 : Nat.gcd d s ∣ u := by
        rw [← huv_ds.1]
        exact Nat.dvd_sub (Nat.gcd_dvd_right d s) (Nat.gcd_dvd_left d s)
      have hg2 : Nat.gcd d s ∣ v := by
        rw [← huv_ds.2]
        exact Nat.dvd_add (Nat.gcd_dvd_right d s) (Nat.gcd_dvd_left d s)
      exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg1 hg2)
    have hcop_u_d : u.Coprime d := by
      have hdv : d ∣ v - u := ⟨2, by omega⟩
      exact hcop_u_sub.coprime_dvd_right hdv
    have hcop_v_d : v.Coprime d := by
      have hdv : d ∣ v - u := ⟨2, by omega⟩
      exact hcop_v_sub.coprime_dvd_right hdv
    have hcop_u_s : u.Coprime s := by
      have hdv : s ∣ v + u := ⟨2, by omega⟩
      exact hcop_u_add.coprime_dvd_right hdv
    have hcop_v_s : v.Coprime s := by
      have hdv : s ∣ v + u := ⟨2, by omega⟩
      exact hcop_v_add.coprime_dvd_right hdv
    have h2_mem_ds : 2 ∈ d.primeFactors ∪ s.primeFactors := by
      have hu_odd : Odd u := by
        by_contra hu_not_odd
        have hu_even : Even u := Nat.not_odd_iff_even.mp hu_not_odd
        have hv_even : Even v := by
          obtain ⟨k, hk⟩ := hu_even
          refine ⟨k + d, ?_⟩
          omega
        have h2u : 2 ∣ u := even_iff_two_dvd.mp hu_even
        have h2v : 2 ∣ v := even_iff_two_dvd.mp hv_even
        have h21 : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd h2u h2v
        omega
      rcases Nat.even_or_odd d with hd_ev | hd_od
      · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp hd_ev, hd0⟩)
      · have hs_ev : Even s := by
          obtain ⟨a, ha⟩ := hu_odd
          obtain ⟨b, hb⟩ := hd_od
          refine ⟨a + b + 1, ?_⟩
          omega
        exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp hs_ev, hs0⟩)
    have hpf_eq :
        (u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2).primeFactors =
          u.primeFactors ∪ v.primeFactors ∪ d.primeFactors ∪ s.primeFactors := by
      rw [hpf_main]
      have hsub_pf : (v - u).primeFactors = ({2} : Finset ℕ) ∪ d.primeFactors := by
        have h2d : v - u = 2 * d := by omega
        rw [h2d, Nat.primeFactors_mul (by norm_num : (2 : ℕ) ≠ 0) hd0, Nat.Prime.primeFactors Nat.prime_two]
      have hadd_pf : (v + u).primeFactors = ({2} : Finset ℕ) ∪ s.primeFactors := by
        have h2s : v + u = 2 * s := by omega
        rw [h2s, Nat.primeFactors_mul (by norm_num : (2 : ℕ) ≠ 0) hs0, Nat.Prime.primeFactors Nat.prime_two]
      rw [hsub_pf, hadd_pf]
      ext p
      simp only [Finset.mem_union, Finset.mem_singleton]
      constructor
      · intro hp
        rcases hp with (((hp | rfl | hp) | (rfl | hp)) | hp)
        · exact Or.inl (Or.inl (Or.inl hp))
        · rcases Finset.mem_union.mp h2_mem_ds with h2d | h2s
          · exact Or.inl (Or.inr h2d)
          · exact Or.inr h2s
        · exact Or.inl (Or.inr hp)
        · rcases Finset.mem_union.mp h2_mem_ds with h2d | h2s
          · exact Or.inl (Or.inr h2d)
          · exact Or.inr h2s
        · exact Or.inr hp
        · exact Or.inl (Or.inl (Or.inr hp))
      · intro hp
        rcases hp with (((hp | hp) | hp) | hp)
        · exact Or.inl (Or.inl (Or.inl hp))
        · exact Or.inr hp
        · exact Or.inl (Or.inl (Or.inr (Or.inr hp)))
        · exact Or.inl (Or.inr (Or.inr hp))
    have hrad_eq :
        (u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2).primeFactors.prod id =
          u.primeFactors.prod id * v.primeFactors.prod id *
            ((v - u) / 2).primeFactors.prod id * ((v + u) / 2).primeFactors.prod id := by
      rw [hpf_eq, hd_eq, hs_eq]
      have hdisj1 : Disjoint u.primeFactors v.primeFactors := hcop.disjoint_primeFactors
      have hdisj2 : Disjoint (u.primeFactors ∪ v.primeFactors) d.primeFactors :=
        Finset.disjoint_union_left.mpr ⟨hcop_u_d.disjoint_primeFactors, hcop_v_d.disjoint_primeFactors⟩
      have hdisj3 : Disjoint (u.primeFactors ∪ v.primeFactors ∪ d.primeFactors) s.primeFactors :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hcop_u_s.disjoint_primeFactors, hcop_v_s.disjoint_primeFactors⟩,
            hcop_ds.disjoint_primeFactors⟩
      rw [Finset.prod_union hdisj3, Finset.prod_union hdisj2, Finset.prod_union hdisj1]
    rw [hrad_eq]
    have hbound := hC₂ u v hu huv hcop ⟨d, hd⟩
    linarith [le_max_right C₁ C₂]
  · have hcop_sub_add : (v - u).Coprime (v + u) := by
      have hg2u : Nat.gcd (v - u) (v + u) ∣ 2 * u := by
        have heq : (v + u) - (v - u) = 2 * u := by omega
        rw [← heq]
        exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hg2v : Nat.gcd (v - u) (v + u) ∣ 2 * v := by
        have heq : (v + u) + (v - u) = 2 * v := by omega
        rw [← heq]
        exact Nat.dvd_add (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hg2 : Nat.gcd (v - u) (v + u) ∣ 2 := by
        have hgcd2 : Nat.gcd (2 * u) (2 * v) = 2 := by
          rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
        rw [← hgcd2]
        exact Nat.dvd_gcd hg2u hg2v
      have hodd_g : Odd (Nat.gcd (v - u) (v + u)) := hodd.of_dvd_nat (Nat.gcd_dvd_left _ _)
      have hle2 : Nat.gcd (v - u) (v + u) ≤ 2 := Nat.le_of_dvd (by norm_num) hg2
      obtain ⟨k, hk⟩ := hodd_g
      omega
    have hpf_eq :
        (u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2).primeFactors =
          u.primeFactors ∪ v.primeFactors ∪ (v - u).primeFactors ∪ (v + u).primeFactors := by
      rw [hpf_main]
      ext p
      simp only [Finset.mem_union]
      tauto
    have hrad_eq :
        (u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2).primeFactors.prod id =
          u.primeFactors.prod id * v.primeFactors.prod id *
            (v - u).primeFactors.prod id * (v + u).primeFactors.prod id := by
      rw [hpf_eq]
      have hdisj1 : Disjoint u.primeFactors v.primeFactors := hcop.disjoint_primeFactors
      have hdisj2 : Disjoint (u.primeFactors ∪ v.primeFactors) (v - u).primeFactors :=
        Finset.disjoint_union_left.mpr ⟨hcop_u_sub.disjoint_primeFactors, hcop_v_sub.disjoint_primeFactors⟩
      have hdisj3 : Disjoint (u.primeFactors ∪ v.primeFactors ∪ (v - u).primeFactors) (v + u).primeFactors :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hcop_u_add.disjoint_primeFactors, hcop_v_add.disjoint_primeFactors⟩,
            hcop_sub_add.disjoint_primeFactors⟩
      rw [Finset.prod_union hdisj3, Finset.prod_union hdisj2, Finset.prod_union hdisj1]
    rw [hrad_eq]
    have hbound := hC₁ u v hu huv hcop hodd
    linarith [le_max_left C₁ C₂]
