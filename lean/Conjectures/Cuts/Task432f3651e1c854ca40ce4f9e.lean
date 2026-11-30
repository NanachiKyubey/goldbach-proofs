import Mathlib

theorem Conjectures.Cuts.Task432f3651e1c854ca40ce4f9e :
    (∀ (x1 x2 : ℕ), (0 : ℕ) < x1 → x1 < x2 → x1.Coprime x2 → Even (x2 - x1) → (x1 * x2 * ((x2 - x1) / (2 : ℕ)) * ((x2 + x1) / (2 : ℕ))).primeFactors.prod id = x1.primeFactors.prod id * x2.primeFactors.prod id * ((x2 - x1) / (2 : ℕ)).primeFactors.prod id * ((x2 + x1) / (2 : ℕ)).primeFactors.prod id) := by
  intro u v hu huv hcop heven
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
  rcases heven with ⟨k, hk⟩
  set a : ℕ := (v - u) / (2 : ℕ)
  set b : ℕ := (v + u) / (2 : ℕ)
  have ha_eq : a = k := by omega
  have hb_eq : b = k + u := by omega
  have hba_eq : b + a = v := by omega
  have hau_eq : a + u = b := by omega
  have hu0 : u ≠ 0 := by omega
  have hv0 : v ≠ 0 := by omega
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hcop_u_a : u.Coprime a := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← hcop.gcd_eq_one]
    have hd_b : u.gcd a ∣ b := by
      rw [← hau_eq]
      exact dvd_add (Nat.gcd_dvd_right u a) (Nat.gcd_dvd_left u a)
    have hd_v : u.gcd a ∣ v := by
      rw [← hba_eq]
      exact dvd_add hd_b (Nat.gcd_dvd_right u a)
    exact Nat.dvd_gcd (Nat.gcd_dvd_left u a) hd_v
  have hcop_v_a : v.Coprime a := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← hcop.gcd_eq_one]
    have hd_b : v.gcd a ∣ b := by
      have hdv : v.gcd a ∣ b + a := by
        rw [hba_eq]
        exact Nat.gcd_dvd_left v a
      exact (Nat.dvd_add_left (Nat.gcd_dvd_right v a)).mp hdv
    have hd_u : v.gcd a ∣ u := by
      have hdb : v.gcd a ∣ a + u := by
        rw [hau_eq]
        exact hd_b
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right v a)).mp hdb
    exact Nat.dvd_gcd hd_u (Nat.gcd_dvd_left v a)
  have hcop_u_b : u.Coprime b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← hcop.gcd_eq_one]
    have hd_a : u.gcd b ∣ a := by
      have hdb : u.gcd b ∣ a + u := by
        rw [hau_eq]
        exact Nat.gcd_dvd_right u b
      exact (Nat.dvd_add_left (Nat.gcd_dvd_left u b)).mp hdb
    have hd_v : u.gcd b ∣ v := by
      rw [← hba_eq]
      exact dvd_add (Nat.gcd_dvd_right u b) hd_a
    exact Nat.dvd_gcd (Nat.gcd_dvd_left u b) hd_v
  have hcop_v_b : v.Coprime b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← hcop.gcd_eq_one]
    have hd_a : v.gcd b ∣ a := by
      have hdv : v.gcd b ∣ b + a := by
        rw [hba_eq]
        exact Nat.gcd_dvd_left v b
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right v b)).mp hdv
    have hd_u : v.gcd b ∣ u := by
      have hdb : v.gcd b ∣ a + u := by
        rw [hau_eq]
        exact Nat.gcd_dvd_right v b
      exact (Nat.dvd_add_right hd_a).mp hdb
    exact Nat.dvd_gcd hd_u (Nat.gcd_dvd_left v b)
  have hcop_a_b : a.Coprime b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← hcop.gcd_eq_one]
    have hd_v : a.gcd b ∣ v := by
      rw [← hba_eq]
      exact dvd_add (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
    have hd_u : a.gcd b ∣ u := by
      have hdb : a.gcd b ∣ a + u := by
        rw [hau_eq]
        exact Nat.gcd_dvd_right a b
      exact (Nat.dvd_add_right (Nat.gcd_dvd_left a b)).mp hdb
    exact Nat.dvd_gcd hd_u hd_v
  have hcop_uv_a : (u * v).Coprime a := hcop_u_a.mul_left hcop_v_a
  have hcop_uva_b : (u * v * a).Coprime b := (hcop_u_b.mul_left hcop_v_b).mul_left hcop_a_b
  have huv0 : u * v ≠ 0 := mul_ne_zero hu0 hv0
  have huva0 : u * v * a ≠ 0 := mul_ne_zero huv0 ha0
  rw [rad_mul huva0 hb0 hcop_uva_b, rad_mul huv0 ha0 hcop_uv_a, rad_mul hu0 hv0 hcop]
