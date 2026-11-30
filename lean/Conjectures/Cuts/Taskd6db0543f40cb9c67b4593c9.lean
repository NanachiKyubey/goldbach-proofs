import Mathlib

theorem Conjectures.Cuts.Taskd6db0543f40cb9c67b4593c9 :
    (∀ (x1 x2 : ℕ), (0 : ℕ) < x1 → x1 < x2 → x1.Coprime x2 → Odd (x2 - x1) → (x1 * x2 * (x2 - x1) * (x2 + x1)).primeFactors.prod id = x1.primeFactors.prod id * x2.primeFactors.prod id * (x2 - x1).primeFactors.prod id * (x2 + x1).primeFactors.prod id) := by
  intro u v hu huv hcop hodd
  have rad_mul : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → a.Coprime b →
      (a * b).primeFactors.prod id = a.primeFactors.prod id * b.primeFactors.prod id := by
    intro a b ha hb hab
    rw [Nat.primeFactors_mul ha hb]
    apply Finset.prod_union
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpa
    have hdvd_a : p ∣ a := Nat.dvd_of_mem_primeFactors hpa
    have hdvd_b : p ∣ b := Nat.dvd_of_mem_primeFactors hpb
    exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hdvd_a hdvd_b)
  have hu0 : u ≠ 0 := by omega
  have hv0 : v ≠ 0 := by omega
  have hsub0 : v - u ≠ 0 := by omega
  have hadd0 : v + u ≠ 0 := by omega
  have hcop_u_sub : u.Coprime (v - u) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← hcop.gcd_eq_one]
    have hd_v : u.gcd (v - u) ∣ v := by
      have hv_eq : u + (v - u) = v := by omega
      have hsum : u.gcd (v - u) ∣ u + (v - u) :=
        dvd_add (Nat.gcd_dvd_left u (v - u)) (Nat.gcd_dvd_right u (v - u))
      rwa [hv_eq] at hsum
    exact Nat.dvd_gcd (Nat.gcd_dvd_left u (v - u)) hd_v
  have hcop_v_sub : v.Coprime (v - u) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← hcop.gcd_eq_one]
    have hd_u : v.gcd (v - u) ∣ u := by
      have hv_eq : (v - u) + u = v := by omega
      have hdv : v.gcd (v - u) ∣ (v - u) + u := by
        rw [hv_eq]
        exact Nat.gcd_dvd_left v (v - u)
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right v (v - u))).mp hdv
    exact Nat.dvd_gcd hd_u (Nat.gcd_dvd_left v (v - u))
  have hcop_u_add : u.Coprime (v + u) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← hcop.gcd_eq_one]
    have hd_v : u.gcd (v + u) ∣ v :=
      (Nat.dvd_add_left (Nat.gcd_dvd_left u (v + u))).mp (Nat.gcd_dvd_right u (v + u))
    exact Nat.dvd_gcd (Nat.gcd_dvd_left u (v + u)) hd_v
  have hcop_v_add : v.Coprime (v + u) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← hcop.gcd_eq_one]
    have hd_u : v.gcd (v + u) ∣ u :=
      (Nat.dvd_add_right (Nat.gcd_dvd_left v (v + u))).mp (Nat.gcd_dvd_right v (v + u))
    exact Nat.dvd_gcd hd_u (Nat.gcd_dvd_left v (v + u))
  have hcop_sub_add : (v - u).Coprime (v + u) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← hcop.gcd_eq_one]
    set d : ℕ := (v - u).gcd (v + u)
    have hd_sub : d ∣ v - u := Nat.gcd_dvd_left (v - u) (v + u)
    have hd_add : d ∣ v + u := Nat.gcd_dvd_right (v - u) (v + u)
    have hd_2v : d ∣ 2 * v := by
      have h2v : (v - u) + (v + u) = 2 * v := by omega
      rw [← h2v]
      exact dvd_add hd_sub hd_add
    have hd_2u : d ∣ 2 * u := by
      have h2u : (v - u) + 2 * u = v + u := by omega
      have hsum : d ∣ (v - u) + 2 * u := by
        rw [h2u]
        exact hd_add
      exact (Nat.dvd_add_right hd_sub).mp hsum
    have hnot2 : ¬ (2 ∣ d) := by
      intro h2
      have h2sub : 2 ∣ v - u := dvd_trans h2 hd_sub
      rcases hodd with ⟨k, hk⟩
      rcases h2sub with ⟨m, hm⟩
      omega
    have hd_cop2 : d.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
    have hd_v : d ∣ v := hd_cop2.dvd_of_dvd_mul_left hd_2v
    have hd_u : d ∣ u := hd_cop2.dvd_of_dvd_mul_left hd_2u
    exact Nat.dvd_gcd hd_u hd_v
  have hcop_uv_sub : (u * v).Coprime (v - u) := hcop_u_sub.mul_left hcop_v_sub
  have hcop_uvsub_add : (u * v * (v - u)).Coprime (v + u) :=
    (hcop_u_add.mul_left hcop_v_add).mul_left hcop_sub_add
  have huv0 : u * v ≠ 0 := mul_ne_zero hu0 hv0
  have huvsub0 : u * v * (v - u) ≠ 0 := mul_ne_zero huv0 hsub0
  rw [rad_mul huvsub0 hadd0 hcop_uvsub_add, rad_mul huv0 hsub0 hcop_uv_sub, rad_mul hu0 hv0 hcop]
