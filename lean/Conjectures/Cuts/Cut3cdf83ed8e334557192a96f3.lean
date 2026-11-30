import Mathlib

-- child 1 zh: 在 D* 上，每个 n 或有普通哥德巴赫表示，或有两个素数加数 p 不同的高段表示 n=p+rv，其中 r<v 为素数、r 不整除 n 且 r³>n。
-- child 1 en: Every target in D* has a Goldbach pair or two representations n=p+rv with distinct prime summands p, primes r<v, r not dividing n, and r³>n.
-- child 2 zh: 在表示 n=p+rv 中，若 p、r、v 均为素数、r<v、r 不整除 n，则所有整除 n 的加数 p 都相等。
-- child 2 en: Among representations n=p+rv with primes p,r,v, r<v, and r not dividing n, at most one prime summand p divides n.

theorem Conjectures.Cuts.Cut3cdf83ed8e334557192a96f3
    (coverage : ∀ n : ℕ, 4000000000000000000 < n → 30 ∣ n →
      (n : ℝ) < Real.exp (Real.exp (19/5)) →
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ∨
      ∃ p r v p' r' v' : ℕ, p ≠ p' ∧
        (p.Prime ∧ r.Prime ∧ v.Prime ∧ r < v ∧ ¬ r ∣ n ∧ n < r^3 ∧ n = p + r*v) ∧
        (p'.Prime ∧ r'.Prime ∧ v'.Prime ∧ r' < v' ∧ ¬ r' ∣ n ∧ n < r'^3 ∧ n = p' + r'*v'))
    (uniqueBad : ∀ n p r v p' r' v' : ℕ,
      p.Prime → r.Prime → v.Prime → r < v → ¬ r ∣ n → n = p+r*v → p ∣ n →
      p'.Prime → r'.Prime → v'.Prime → r' < v' → ¬ r' ∣ n → n = p'+r'*v' → p' ∣ n →
      p = p') :
    (let W := fun (z y s : ℕ) => let P := (Finset.Ico z y).filter Nat.Prime; (2:ℤ)-((P.filter (fun p => p∣s)).card:ℤ)-((P.filter (fun p => p^2∣s)).card:ℤ); let A := fun (n z : ℕ) => (Finset.range (n+1)).filter (fun p => p.Prime ∧ ¬ (p ∣ n) ∧ ((Finset.Ico 2 z).filter (fun q => Nat.Prime q ∧ q ∣ (n-p))) = ∅); ∀ n : ℕ, 4000000000000000000<n → 30 ∣ n → (n:ℝ)<Real.exp (Real.exp (19/5)) → ∃ z y : ℕ, 2<z ∧ z<y ∧ n≤y^3 ∧ n≤z*y^2 ∧ 0<(∑ p ∈ Finset.filter (fun p => 2≤n-p) (A n z), W z y (n-p))) := by
  classical
  intro W A
  have adjacent (n z p : ℕ) (_hz : 2 < z) (hcut : n ≤ z^3)
      (hp : p ∈ (A n z).filter (fun p => 2 ≤ n-p)) (hgood : ¬ z^2 ∣ (n-p)) :
      z < z+1 ∧ n ≤ (z+1)^3 ∧ n ≤ z*(z+1)^2 ∧
        0 < ∑ p ∈ (A n z).filter (fun p => 2 ≤ n-p), W z (z+1) (n-p) := by
    refine ⟨by omega, by nlinarith, by nlinarith, Finset.sum_pos' ?_ ⟨p, hp, ?_⟩⟩
    · intro r _
      by_cases hprime : z.Prime <;> by_cases hdvd : z ∣ n-r <;>
        by_cases hsquare : z^2 ∣ n-r <;> simp [W, Nat.Ico_succ_singleton, Finset.filter_singleton, hprime, hdvd, hsquare]
    · by_cases hprime : z.Prime <;> by_cases hdvd : z ∣ n-p <;>
        simp [W, Nat.Ico_succ_singleton, Finset.filter_singleton, hprime, hdvd, hgood]
  have goldbachWitness (n : ℕ) (hn : 4000000000000000000 < n)
      (hd : 30 ∣ n) (h : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) :
      ∃ p z : ℕ, 2 < z ∧ n ≤ z^3 ∧ p.Prime ∧ ¬p ∣ n ∧ 2 ≤ n-p ∧
        (∀ q, q.Prime → q ∣ n-p → z ≤ q) ∧ ¬z^2 ∣ n-p := by
    obtain ⟨p, z, hp, hz, hsum, hle⟩ :
        ∃ p z : ℕ, p.Prime ∧ z.Prime ∧ p + z = n ∧ p ≤ z := by
      obtain ⟨p, q, hp, hq, hsum⟩ := h
      rcases le_total p q with hpq | hqp
      · exact ⟨p, q, hp, hq, hsum, hpq⟩
      · exact ⟨q, p, hq, hp, by omega, hqp⟩
    have hpz : p ≠ z := by
      intro heq
      have h3 : 3 ∣ p := by omega
      have hp3 : p = 3 := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp h3
      omega
    have hsub : n - p = z := by omega
    have hz2 : 2 < z := by omega
    have hsq : 2 * z ≤ z^2 := by
      simpa [pow_two] using Nat.mul_le_mul_right z hz.two_le
    refine ⟨p, z, hz2, ?_, hp, ?_, ?_, ?_, ?_⟩
    · calc
        n ≤ 2 * z := by omega
        _ ≤ z^2 := hsq
        _ ≤ z^3 := Nat.pow_le_pow_right hz.pos (by decide : 2 ≤ 3)
    · intro hdiv
      have hdiv' : p ∣ z := by
        rw [← hsum] at hdiv
        exact Nat.dvd_add_self_left.mp hdiv
      exact hpz ((hz.dvd_iff_eq hp.ne_one).mp hdiv').symm
    · simpa [hsub] using hz.two_le
    · intro q hq hdiv
      rw [hsub] at hdiv
      exact ((hz.dvd_iff_eq hq.ne_one).mp hdiv).le
    · rw [hsub]
      intro hdiv
      have := Nat.le_of_dvd hz.pos hdiv
      omega

  intro n hn h30 hupper
  have high {p r v : ℕ} (hp : p.Prime) (hr : r.Prime) (hv : v.Prime)
      (hrv : r < v) (hcut : n < r^3) (hsum : n = p+r*v) (hgood : ¬ p ∣ n) :
      ∃ p z : ℕ, 2 < z ∧ n ≤ z^3 ∧ p.Prime ∧ ¬p ∣ n ∧ 2 ≤ n-p ∧
        (∀ q, q.Prime → q ∣ n-p → z ≤ q) ∧ ¬z^2 ∣ n-p := by
    have hsub : n - p = r*v := by omega
    have hr2 : 2 < r := by
      by_contra! h
      have hle : r^3 ≤ 2^3 := Nat.pow_le_pow_left h _
      omega
    refine ⟨p, r, hr2, hcut.le, hp, hgood, ?_, ?_, ?_⟩
    · rw [hsub]
      exact hr.two_le.trans (Nat.le_mul_of_pos_right _ hv.pos)
    · intro q hq hd
      rw [hsub] at hd
      rcases hq.dvd_mul.mp hd with h | h
      · exact ((Nat.prime_dvd_prime_iff_eq hq hr).mp h).ge
      · exact hrv.le.trans ((Nat.prime_dvd_prime_iff_eq hq hv).mp h).ge
    · rw [hsub, pow_two]
      intro hd
      have h := Nat.dvd_of_mul_dvd_mul_left hr.pos hd
      exact hrv.ne ((Nat.prime_dvd_prime_iff_eq hr hv).mp h)
  obtain ⟨p, z, hz, hcube, hp, hpnd, hrem, hrough, hsq⟩ :
      ∃ p z : ℕ, 2 < z ∧ n ≤ z^3 ∧ p.Prime ∧ ¬p ∣ n ∧ 2 ≤ n-p ∧
        (∀ q, q.Prime → q ∣ n-p → z ≤ q) ∧ ¬z^2 ∣ n-p := by
    rcases coverage n hn h30 hupper with hg | ⟨p,r,v,p',r',v',hne,h₁,h₂⟩
    · exact goldbachWitness n hn h30 hg
    obtain ⟨hp,hr,hv,hrv,hrnd,hcube,hsum⟩ := h₁
    obtain ⟨hp',hr',hv',hrv',hrnd',hcube',hsum'⟩ := h₂
    by_cases hd : p ∣ n
    · apply high hp' hr' hv' hrv' hcube' hsum'
      intro hd'
      exact hne (uniqueBad n p r v p' r' v' hp hr hv hrv hrnd hsum hd
        hp' hr' hv' hrv' hrnd' hsum' hd')
    · exact high hp hr hv hrv hcube hsum hd
  have hmem : p ∈ (A n z).filter (fun p => 2 ≤ n-p) := by
    refine Finset.mem_filter.mpr ⟨?_, hrem⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hpnd, ?_⟩
    apply Finset.filter_eq_empty_iff.mpr
    intro q hq hd
    exact (Nat.not_le_of_gt (Finset.mem_Ico.mp hq).2) (hrough q hd.1 hd.2)
  exact ⟨z, z+1, hz, adjacent n z p hz hcube hmem hsq⟩
