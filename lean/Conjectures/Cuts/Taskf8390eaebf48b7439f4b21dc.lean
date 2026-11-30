import Mathlib

private theorem findAvoidingPrime (k B m : ℕ) (hB : 0 < B) (hm : 0 < m) (hmB : m ≤ B^k) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≤ 2^(k+1)*B ∧ ¬ p ∣ m := by
  induction k generalizing B m with
  | zero =>
    obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul B hB.ne'
    have he : m = 1 := by simp only [pow_zero] at hmB; omega
    exact ⟨p,hp,h₁,by simpa using h₂,he ▸ hp.not_dvd_one⟩
  | succ k ih =>
    obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul B hB.ne'
    by_cases hdiv : p ∣ m
    · obtain ⟨u,hu⟩ := hdiv
      have huPos : 0 < u := by
        by_contra! hu0
        have uz : u=0 := by omega
        rw [uz,mul_zero] at hu
        omega
      have huB : u ≤ B^k := by
        apply Nat.le_of_mul_le_mul_left (c := B) _ hB
        calc
          B*u ≤ p*u := Nat.mul_le_mul_right _ h₁.le
          _ = m := hu.symm
          _ ≤ B*B^k := by simpa only [pow_succ,Nat.mul_comm (B^k) B] using hmB
      have hBig : u ≤ (2*B)^k := huB.trans (Nat.pow_le_pow_left (by omega) _)
      obtain ⟨q,hq,q0,q1,qn⟩ := ih (2*B) u (by omega) huPos hBig
      refine ⟨q,hq,by omega,?_,?_⟩
      · calc
          q ≤ 2^(k+1)*(2*B) := q1
          _ = 2^(k+1+1)*B := by rw [pow_succ (2:ℕ) (k+1)]; ring
      · rw [hu]
        intro h
        rcases hq.dvd_mul.mp h with h | h
        · have := Nat.le_of_dvd hp.pos h; omega
        · exact qn h
    · refine ⟨p,hp,h₁,?_,hdiv⟩
      have hpow : 2 ≤ 2^(k+1+1) := Nat.le_self_pow (by omega : k+1+1 ≠ 0) 2
      exact h₂.trans (Nat.mul_le_mul_right B hpow)

theorem Conjectures.Cuts.Taskf8390eaebf48b7439f4b21dc : (have x1 : ℕ → ℕ → ℕ → Prop := fun (x1 x2 x3 : ℕ) => Nat.Prime x2 ∧ Nat.Prime x3 ∧ (3 : ℕ) < x2 ∧ (3 : ℕ) < x3 ∧ x2.Coprime x3 ∧ (x2 * x3).Coprime ((x1 + (2 : ℕ)) * (x1 + (4 : ℕ))) ∧ (3 : ℕ) * x2 ^ (5 : ℕ) ≤ x1 + (4 : ℕ) ∧ x1 + (4 : ℕ) ≤ x2 ^ (6 : ℕ) ∧ (3 : ℕ) * x3 ^ (5 : ℕ) ≤ x1 + (4 : ℕ) ∧ x1 + (4 : ℕ) ≤ x3 ^ (6 : ℕ); ∃ (x2 : ℕ), ∀ x3 ≥ x2, ∃ (x5 : ℕ) (x6 : ℕ), x1 x3 x5 x6) := by
  let K : ℕ := 2^26
  let D : ℕ := 3*(2*K)^5
  refine ⟨D^6,?_⟩
  intro n hn
  let t := n+4
  let r := Nat.nthRoot 6 t
  let B := r+1
  let m := (n+2)*(n+4)
  have hr : D ≤ r := (Nat.le_nthRoot_iff (by decide : (6:ℕ) ≠ 0)).mpr
    (by change D^6 ≤ n+4; omega)
  have hr3 : 3 ≤ r := (by decide : 3 ≤ 3*(2*(2^26))^5).trans hr
  have hB : 0 < B := by dsimp [B]; omega
  have hrlo : r^6 ≤ t := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide : (6:ℕ) ≠ 0))
  have hrhi : t < B^6 := Nat.lt_pow_nthRoot_add_one (by decide : (6:ℕ) ≠ 0) t
  have hw : 3*(K*B)^5 ≤ t := calc
    3*(K*B)^5 ≤ 3*(K*(2*r))^5 := by gcongr; dsimp [B]; omega
    _ = D*r^5 := by dsimp [D]; ring
    _ ≤ r*r^5 := Nat.mul_le_mul_right _ hr
    _ = r^6 := by ring
    _ ≤ t := hrlo
  have hm : 0 < m := by dsimp [m]; positivity
  have hmt : m ≤ t*t := Nat.mul_le_mul_right _ (by dsimp [t]; omega)
  have hmB : m ≤ B^12 := calc
    m ≤ t*t := hmt
    _ ≤ (B^6)*(B^6) := Nat.mul_le_mul hrhi.le hrhi.le
    _ = B^12 := by ring
  obtain ⟨a,ha,haB,haU,haM⟩ := findAvoidingPrime 12 B m hB hm hmB
  let S := 2^13*B
  have hBS : B ≤ S := by
    change B ≤ (2:ℕ)^13*B
    exact Nat.le_mul_of_pos_left _ (by decide)
  obtain ⟨c,hc,hcS,hcU,hcM⟩ := findAvoidingPrime 12 S m (lt_of_lt_of_le hB hBS) hm
    (hmB.trans (Nat.pow_le_pow_left hBS _))
  have hcap : 2^(12+1)*S = K*B := by dsimp [S,K]; ring
  rw [hcap] at hcU
  have hac : a < c := lt_of_le_of_lt haU hcS
  have hB3 : 3 ≤ B := by dsimp [B]; omega
  have hcB := lt_of_le_of_lt hBS hcS
  have hbounded (v : ℕ) (hv : B < v) (vu : v ≤ K*B) : 3*v^5 ≤ t ∧ t ≤ v^6 := by
    exact ⟨(Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left vu _)).trans hw,
      hrhi.le.trans (Nat.pow_le_pow_left hv.le _)⟩
  obtain ⟨aw₁,aw₂⟩ := hbounded a haB (hac.le.trans hcU)
  obtain ⟨cw₁,cw₂⟩ := hbounded c hcB hcU
  have cop : a.Coprime c := (Nat.coprime_primes ha hc).mpr (Nat.ne_of_lt hac)
  exact ⟨a,c,ha,hc,by omega,by omega,cop,
    (ha.coprime_iff_not_dvd.mpr haM).mul_left (hc.coprime_iff_not_dvd.mpr hcM),
    aw₁,aw₂,cw₁,cw₂⟩
