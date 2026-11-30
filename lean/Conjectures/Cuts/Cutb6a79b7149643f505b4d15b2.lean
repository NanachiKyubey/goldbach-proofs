import Mathlib

-- child 1 zh: 中央反射窗口内互素双素数对的计数除以局部筛体积，沿偶数趋于 (e^γ / 3)^2。
-- child 1 en: The count of coprime prime pairs in the central reflected window divided by the local sieve volume tends to (exp(gamma) / 3)^2 along even targets.
-- child 2 zh: 中央反射窗口内一侧素数且另一侧为立方根粗糙合数的互素反射对计数除以局部筛体积，沿偶数趋于 (e^γ / 3)^2 * log 2。
-- child 2 en: The count of coprime reflected pairs with u prime and n - u a cube-root-rough composite divided by the local sieve volume tends to (exp(gamma) / 3)^2 * log 2 along even targets.
-- child 3 zh: 中央反射窗口内双侧均为立方根粗糙合数的互素反射对计数除以局部筛体积，沿偶数趋于 (e^γ / 3)^2 * (log 2)^2。
-- child 3 en: The count of coprime reflected pairs with both u and n - u cube-root-rough composites divided by the local sieve volume tends to (exp(gamma) / 3)^2 * (log 2)^2 along even targets.

theorem Conjectures.Cuts.Cutb6a79b7149643f505b4d15b2
    (h₁ : (by
      classical
      exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let S₁₁ := fun n : ℕ => ((I n).filter (fun u => u.Coprime n ∧ u.Prime ∧ (n-u).Prime)).card; let c : ℝ := Real.exp Real.eulerMascheroniConstant / 3; ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ n ≥ T, Even n → |(S₁₁ n : ℝ) / V n (Z₁ n) - c ^ 2| ≤ ε))
    (h₂ : (by
      classical
      exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let S₁₂ := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ u.Prime ∧ ¬ (n-u).Prime ∧ z < (n-u).minFac)).card; let c : ℝ := Real.exp Real.eulerMascheroniConstant / 3; ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ n ≥ T, Even n → |(S₁₂ n (Z₁ n) : ℝ) / V n (Z₁ n) - c ^ 2 * Real.log 2| ≤ ε))
    (h₃ : (by
      classical
      exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let S₂₂ := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ ¬ u.Prime ∧ ¬ (n-u).Prime ∧ z < (u*(n-u)).minFac)).card; let c : ℝ := Real.exp Real.eulerMascheroniConstant / 3; ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ n ≥ T, Even n → |(S₂₂ n (Z₁ n) : ℝ) / V n (Z₁ n) - c ^ 2 * (Real.log 2) ^ 2| ≤ ε)) : (by
  classical
  exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let K : ℝ := (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/3)^2; ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ n ≥ T, Even n → |(S n (Z₁ n):ℝ)/V n (Z₁ n)-K| ≤ ε) := by
  classical
  dsimp only at h₁ h₂ h₃ ⊢
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨T₁, hT₁⟩ := h₁ (ε / 4) hε4
  obtain ⟨T₂, hT₂⟩ := h₂ (ε / 4) hε4
  obtain ⟨T₃, hT₃⟩ := h₃ (ε / 4) hε4
  refine ⟨max 27 (max T₁ (max T₂ T₃)), fun n hn hEven => ?_⟩
  have hn27 : 27 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : T₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : T₂ ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hn
  have hn3 : T₃ ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hn
  set I := Finset.Icc ((n + 2) / 3) ((2 * n) / 3)
  set z := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  have hz_lt : z < (n + 2) / 3 := by
    have h1 : (n : ℝ) ^ (1 / 3 : ℝ) < ((n + 2) / 3 : ℕ) := by
      have hnat_le : (n : ℝ) / 3 ≤ ((n + 2) / 3 : ℕ) := by
        have hdiv : n ≤ 3 * ((n + 2) / 3) := by omega
        have hdivR : (n : ℝ) ≤ 3 * (((n + 2) / 3 : ℕ) : ℝ) := by exact_mod_cast hdiv
        linarith
      have hlt : (n : ℝ) ^ (1 / 3 : ℝ) < (n : ℝ) / 3 := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
        have hn3 : (0 : ℝ) < (n : ℝ) / 3 := by
          have : (27 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn27
          linarith
        have hcube : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) < ((n : ℝ) / 3) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
          norm_num
          have hn27R : (27 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn27
          have hsq : (27 : ℝ) < (n : ℝ) * (n : ℝ) := by nlinarith
          have h3 : ((n : ℝ) / 3) ^ (3 : ℕ) = (n : ℝ) * ((n : ℝ) * (n : ℝ)) / 27 := by ring
          rw [h3]
          nlinarith
        by_contra hge
        push Not at hge
        have hpow : ((n : ℝ) / 3) ^ (3 : ℕ) ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (le_of_lt hn3) hge 3
        linarith
      exact lt_of_lt_of_le hlt hnat_le
    exact (Nat.floor_lt (by positivity)).2 h1
  have hminFac_mul : ∀ {a b : ℕ}, a ≠ 1 → b ≠ 1 → (a * b).minFac = min a.minFac b.minFac := by
    intro a b ha hb
    by_cases ha0 : a = 0
    · subst ha0
      simp [Nat.minFac_zero]
      have hb_ge : 2 ≤ b.minFac := (Nat.minFac_prime hb).two_le
      omega
    by_cases hb0 : b = 0
    · subst hb0
      simp [Nat.minFac_zero]
      have ha_ge : 2 ≤ a.minFac := (Nat.minFac_prime ha).two_le
      omega
    have hab1 : a * b ≠ 1 := by
      intro h
      exact ha (Nat.eq_one_of_mul_eq_one_right h)
    have hp_ab : (a * b).minFac.Prime := Nat.minFac_prime hab1
    have hp_a : a.minFac.Prime := Nat.minFac_prime ha
    have hp_b : b.minFac.Prime := Nat.minFac_prime hb
    apply le_antisymm
    · apply le_min
      · exact Nat.minFac_le_of_dvd hp_a.two_le (dvd_mul_of_dvd_left (Nat.minFac_dvd a) b)
      · exact Nat.minFac_le_of_dvd hp_b.two_le (dvd_mul_of_dvd_right (Nat.minFac_dvd b) a)
    · have hdvd : (a * b).minFac ∣ a * b := Nat.minFac_dvd (a * b)
      rcases hp_ab.dvd_mul.mp hdvd with hda | hdb
      · exact le_trans (min_le_left _ _) (Nat.minFac_le_of_dvd hp_ab.two_le hda)
      · exact le_trans (min_le_right _ _) (Nat.minFac_le_of_dvd hp_ab.two_le hdb)
  have href_mem : ∀ {u : ℕ}, u ∈ I → n - u ∈ I := by
    intro u hu
    simp only [I, Finset.mem_Icc] at hu ⊢
    omega
  have href_cop : ∀ {u : ℕ}, u ≤ n → ((n - u).Coprime n ↔ u.Coprime n) := by
    intro u hu
    have hsub : (n - u) + u = n := Nat.sub_add_cancel hu
    have hgcd : Nat.gcd (n - u) n = Nat.gcd u n := by
      have ha : Nat.gcd (n - u) ((n - u) + u) = Nat.gcd (n - u) u := Nat.gcd_self_add_right (n - u) u
      have hb : Nat.gcd u ((n - u) + u) = Nat.gcd u (n - u) := Nat.gcd_add_self_right u (n - u)
      rw [hsub] at ha hb
      rw [ha, hb, Nat.gcd_comm]
    simp [Nat.Coprime, hgcd]
  set A := I.filter (fun u => u.Coprime n ∧ z < (u * (n - u)).minFac)
  set A₁₁ := I.filter (fun u => u.Coprime n ∧ u.Prime ∧ (n - u).Prime)
  set A₁₂ := I.filter (fun u => u.Coprime n ∧ u.Prime ∧ ¬ (n - u).Prime ∧ z < (n - u).minFac)
  set A₂₁ := I.filter (fun u => u.Coprime n ∧ ¬ u.Prime ∧ (n - u).Prime ∧ z < u.minFac)
  set A₂₂ := I.filter (fun u => u.Coprime n ∧ ¬ u.Prime ∧ ¬ (n - u).Prime ∧ z < (u * (n - u)).minFac)
  have hcard_sym : A₂₁.card = A₁₂.card := by
    refine Finset.card_bij (fun u _ => n - u) ?_ ?_ ?_
    · intro u hu
      simp only [A₂₁, A₁₂, Finset.mem_filter] at hu ⊢
      rcases hu with ⟨huI, hcop, hnp, hp, hmf⟩
      have hule : u ≤ n := by
        simp only [I, Finset.mem_Icc] at huI
        omega
      refine ⟨href_mem huI, (href_cop hule).2 hcop, hp, ?_, ?_⟩
      · simpa [Nat.sub_sub_self hule] using hnp
      · simpa [Nat.sub_sub_self hule] using hmf
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [A₂₁, I, Finset.mem_filter, Finset.mem_Icc] at hu₁ hu₂
      omega
    · intro v hv
      simp only [A₁₂, A₂₁, Finset.mem_filter] at hv ⊢
      rcases hv with ⟨hvI, hcop, hp, hnp, hmf⟩
      have hvle : v ≤ n := by
        simp only [I, Finset.mem_Icc] at hvI
        omega
      refine ⟨n - v, ⟨href_mem hvI, (href_cop hvle).2 hcop, hnp, ?_, ?_⟩, Nat.sub_sub_self hvle⟩
      · simpa [Nat.sub_sub_self hvle] using hp
      · simpa [Nat.sub_sub_self hvle] using hmf
  have hpart : A.card = A₁₁.card + A₁₂.card + A₂₁.card + A₂₂.card := by
    have hdisj12 : Disjoint A₁₁ A₁₂ := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [A₁₁, A₁₂, Finset.mem_filter] at hu1 hu2
      exact hu2.2.2.2.1 hu1.2.2.2
    have hdisj12_21 : Disjoint (A₁₁ ∪ A₁₂) A₂₁ := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [A₁₁, A₁₂, A₂₁, Finset.mem_union, Finset.mem_filter] at hu1 hu2
      rcases hu1 with h | h
      · exact hu2.2.2.1 h.2.2.1
      · exact hu2.2.2.1 h.2.2.1
    have hdisj_all : Disjoint (A₁₁ ∪ A₁₂ ∪ A₂₁) A₂₂ := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [A₁₁, A₁₂, A₂₁, A₂₂, Finset.mem_union, Finset.mem_filter] at hu1 hu2
      rcases hu1 with (h | h) | h
      · exact hu2.2.2.1 h.2.2.1
      · exact hu2.2.2.1 h.2.2.1
      · exact hu2.2.2.2.1 h.2.2.2.1
    have hunion : A = A₁₁ ∪ A₁₂ ∪ A₂₁ ∪ A₂₂ := by
      ext u
      simp only [A, A₁₁, A₁₂, A₂₁, A₂₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨huI, hcop, hmf⟩
        have hule : (n + 2) / 3 ≤ u ∧ u ≤ (2 * n) / 3 := Finset.mem_Icc.mp huI
        have hu1 : u ≠ 1 := by omega
        have hnu1 : n - u ≠ 1 := by omega
        rw [hminFac_mul hu1 hnu1, lt_min_iff] at hmf
        by_cases hp1 : u.Prime
        · by_cases hp2 : (n - u).Prime
          · exact Or.inl (Or.inl (Or.inl ⟨huI, hcop, hp1, hp2⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨huI, hcop, hp1, hp2, hmf.2⟩))
        · by_cases hp2 : (n - u).Prime
          · exact Or.inl (Or.inr ⟨huI, hcop, hp1, hp2, hmf.1⟩)
          · rw [← lt_min_iff, ← hminFac_mul hu1 hnu1] at hmf
            exact Or.inr ⟨huI, hcop, hp1, hp2, hmf⟩
      · rintro (((⟨huI, hcop, hp1, hp2⟩ | ⟨huI, hcop, hp1, _, hmf2⟩) | ⟨huI, hcop, _, hp2, hmf1⟩) | ⟨huI, hcop, _, _, hmf⟩)
        · have hule : (n + 2) / 3 ≤ u ∧ u ≤ (2 * n) / 3 := Finset.mem_Icc.mp huI
          have hu1 : u ≠ 1 := by omega
          have hnu1 : n - u ≠ 1 := by omega
          have hnu_ge : (n + 2) / 3 ≤ n - u := by omega
          refine ⟨huI, hcop, ?_⟩
          rw [hminFac_mul hu1 hnu1, lt_min_iff, hp1.minFac_eq, hp2.minFac_eq]
          exact ⟨lt_of_lt_of_le hz_lt hule.1, lt_of_lt_of_le hz_lt hnu_ge⟩
        · have hule : (n + 2) / 3 ≤ u ∧ u ≤ (2 * n) / 3 := Finset.mem_Icc.mp huI
          have hu1 : u ≠ 1 := by omega
          have hnu1 : n - u ≠ 1 := by omega
          refine ⟨huI, hcop, ?_⟩
          rw [hminFac_mul hu1 hnu1, lt_min_iff, hp1.minFac_eq]
          exact ⟨lt_of_lt_of_le hz_lt hule.1, hmf2⟩
        · have hule : (n + 2) / 3 ≤ u ∧ u ≤ (2 * n) / 3 := Finset.mem_Icc.mp huI
          have hu1 : u ≠ 1 := by omega
          have hnu1 : n - u ≠ 1 := by omega
          have hnu_ge : (n + 2) / 3 ≤ n - u := by omega
          refine ⟨huI, hcop, ?_⟩
          rw [hminFac_mul hu1 hnu1, lt_min_iff, hp2.minFac_eq]
          exact ⟨hmf1, lt_of_lt_of_le hz_lt hnu_ge⟩
        · exact ⟨huI, hcop, hmf⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj_all,
      Finset.card_union_of_disjoint hdisj12_21,
      Finset.card_union_of_disjoint hdisj12]
  have hcardR : (A.card : ℝ) = (A₁₁.card : ℝ) + 2 * (A₁₂.card : ℝ) + (A₂₂.card : ℝ) := by
    rw [hpart, hcard_sym]
    push_cast
    ring
  set Vn : ℝ := (I.card : ℝ) * (n.totient : ℝ) / (n : ℝ) *
    ∏ p ∈ ((Finset.Icc 2 z).filter Nat.Prime).filter (fun p => ¬ p ∣ n), (1 - 2 / (p : ℝ))
  set c : ℝ := Real.exp Real.eulerMascheroniConstant / 3
  have h1 := hT₁ n hn1 hEven
  have h2 := hT₂ n hn2 hEven
  have h3 := hT₃ n hn3 hEven
  have hdecomp :
      (A.card : ℝ) / Vn - (Real.exp Real.eulerMascheroniConstant * (1 + Real.log 2) / 3) ^ 2 =
      ((A₁₁.card : ℝ) / Vn - c ^ 2) +
      2 * ((A₁₂.card : ℝ) / Vn - c ^ 2 * Real.log 2) +
      ((A₂₂.card : ℝ) / Vn - c ^ 2 * (Real.log 2) ^ 2) := by
    rw [hcardR]
    simp only [c]
    ring
  have hgoal :
      |(A.card : ℝ) / Vn - (Real.exp Real.eulerMascheroniConstant * (1 + Real.log 2) / 3) ^ 2| ≤ ε := by
    rw [hdecomp]
    calc
      |((A₁₁.card : ℝ) / Vn - c ^ 2) +
        2 * ((A₁₂.card : ℝ) / Vn - c ^ 2 * Real.log 2) +
        ((A₂₂.card : ℝ) / Vn - c ^ 2 * (Real.log 2) ^ 2)|
        ≤ |((A₁₁.card : ℝ) / Vn - c ^ 2) +
            2 * ((A₁₂.card : ℝ) / Vn - c ^ 2 * Real.log 2)| +
          |(A₂₂.card : ℝ) / Vn - c ^ 2 * (Real.log 2) ^ 2| := abs_add_le _ _
      _ ≤ |(A₁₁.card : ℝ) / Vn - c ^ 2| +
          |2 * ((A₁₂.card : ℝ) / Vn - c ^ 2 * Real.log 2)| +
          |(A₂₂.card : ℝ) / Vn - c ^ 2 * (Real.log 2) ^ 2| := by
            gcongr
            exact abs_add_le _ _
      _ = |(A₁₁.card : ℝ) / Vn - c ^ 2| +
          2 * |(A₁₂.card : ℝ) / Vn - c ^ 2 * Real.log 2| +
          |(A₂₂.card : ℝ) / Vn - c ^ 2 * (Real.log 2) ^ 2| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ ε / 4 + 2 * (ε / 4) + ε / 4 := by linarith
      _ = ε := by ring
  simpa [A, Vn, I, z] using hgoal
