import Mathlib

theorem Conjectures.Cuts.Taska6c4b3f4cec77bc0ceea988d :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) => x1.primeFactors.prod id; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℝ), ∀ (x5 x6 : ℕ), (0 : ℕ) < x5 → x5 < x6 → x5.Coprime x6 → Squarefree x6 ∧ Squarefree (x6 ^ (2 : ℕ) - x5 ^ (2 : ℕ)) → Real.log ↑(x6 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x2) * Real.log ↑(x1 (x5 ^ (2 : ℕ) * (x6 ^ (2 : ℕ) - x5 ^ (2 : ℕ)) * x6 ^ (2 : ℕ))) + x4) := by
  classical
  dsimp only
  intro ε hε
  refine ⟨0, fun u v hu huv hcop ⟨hsf_v, hsf_diff⟩ => ?_⟩
  have hv_pos : 1 ≤ v := by omega
  have hu2_le_v2 : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left huv.le 2
  have hv_le_diff : v ≤ v ^ 2 - u ^ 2 := by
    calc
      v = v * 1 := by ring
      _ ≤ (v + u) * (v - u) := Nat.mul_le_mul (by omega) (by omega)
      _ = v ^ 2 - u ^ 2 := (Nat.sq_sub_sq v u).symm
  have hv2_le_prod : v ^ 2 ≤ v * (v ^ 2 - u ^ 2) := by
    calc
      v ^ 2 = v * v := by ring
      _ ≤ v * (v ^ 2 - u ^ 2) := Nat.mul_le_mul_left v hv_le_diff
  have hcop_vd : Nat.Coprime v (v ^ 2 - u ^ 2) := by
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    set g := Nat.gcd v (v ^ 2 - u ^ 2)
    have hgv : g ∣ v := Nat.gcd_dvd_left _ _
    have hgd : g ∣ v ^ 2 - u ^ 2 := Nat.gcd_dvd_right _ _
    have hgv2 : g ∣ v ^ 2 := by
      rw [sq]
      exact dvd_mul_of_dvd_left hgv v
    have hsum : (v ^ 2 - u ^ 2) + u ^ 2 = v ^ 2 := Nat.sub_add_cancel hu2_le_v2
    have hgu2 : g ∣ u ^ 2 := (Nat.dvd_add_right hgd).mp (hsum.symm ▸ hgv2)
    have hcop_u2v : Nat.Coprime (u ^ 2) v := hcop.pow_left 2
    exact Nat.eq_one_of_dvd_one (hcop_u2v.gcd_eq_one ▸ Nat.dvd_gcd hgu2 hgv)
  have hdisj : Disjoint v.primeFactors (v ^ 2 - u ^ 2).primeFactors := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hp_prime := Nat.prime_of_mem_primeFactors hp1
    have hd1 : p ∣ v := Nat.dvd_of_mem_primeFactors hp1
    have hd2 : p ∣ v ^ 2 - u ^ 2 := Nat.dvd_of_mem_primeFactors hp2
    have hd_one : p ∣ 1 := hcop_vd.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2
    exact hp_prime.not_dvd_one hd_one
  set M : ℕ := u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2
  have hM_pos : 0 < M := by
    have h1 : 0 < u ^ 2 := by positivity
    have h2 : 0 < v ^ 2 - u ^ 2 := lt_of_lt_of_le Nat.zero_lt_one (hv_pos.trans hv_le_diff)
    have h3 : 0 < v ^ 2 := by positivity
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  have hsub_pf : v.primeFactors ∪ (v ^ 2 - u ^ 2).primeFactors ⊆ M.primeFactors := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpv | hpd
    · have hp_pr := Nat.prime_of_mem_primeFactors hpv
      have hdv : p ∣ v := Nat.dvd_of_mem_primeFactors hpv
      have hdv2 : p ∣ v ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hdv v
      exact Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_of_dvd_right hdv2 _, hM_pos.ne'⟩
    · have hp_pr := Nat.prime_of_mem_primeFactors hpd
      have hdd : p ∣ v ^ 2 - u ^ 2 := Nat.dvd_of_mem_primeFactors hpd
      have hd1 : p ∣ u ^ 2 * (v ^ 2 - u ^ 2) := dvd_mul_of_dvd_right hdd _
      exact Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_of_dvd_left hd1 _, hM_pos.ne'⟩
  have hrad_v : v.primeFactors.prod id = v := Nat.prod_primeFactors_of_squarefree hsf_v
  have hrad_d : (v ^ 2 - u ^ 2).primeFactors.prod id = v ^ 2 - u ^ 2 :=
    Nat.prod_primeFactors_of_squarefree hsf_diff
  have hv2_le_rad : v ^ 2 ≤ M.primeFactors.prod id := by
    calc
      v ^ 2 ≤ v * (v ^ 2 - u ^ 2) := hv2_le_prod
      _ = v.primeFactors.prod id * (v ^ 2 - u ^ 2).primeFactors.prod id :=
        congrArg₂ (· * ·) hrad_v.symm hrad_d.symm
      _ = (v.primeFactors ∪ (v ^ 2 - u ^ 2).primeFactors).prod id := (Finset.prod_union hdisj).symm
      _ ≤ M.primeFactors.prod id :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub_pf (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).pos)
  have hv2_pos : (0 : ℝ) < ((v ^ 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < v ^ 2 by positivity)
  have hrad_ge_1 : (1 : ℝ) ≤ ((M.primeFactors.prod id : ℕ) : ℝ) := by
    exact_mod_cast (le_trans (show 1 ≤ v ^ 2 by nlinarith) hv2_le_rad)
  have hlog_rad_nonneg : 0 ≤ Real.log ((M.primeFactors.prod id : ℕ) : ℝ) :=
    Real.log_nonneg hrad_ge_1
  have hlog_le : Real.log ((v ^ 2 : ℕ) : ℝ) ≤ Real.log ((M.primeFactors.prod id : ℕ) : ℝ) :=
    Real.log_le_log hv2_pos (by exact_mod_cast hv2_le_rad)
  nlinarith
