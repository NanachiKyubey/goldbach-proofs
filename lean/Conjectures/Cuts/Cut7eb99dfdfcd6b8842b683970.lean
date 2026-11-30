import Mathlib

-- child 1 zh: 存在 a>0，对所有充分大的 k，区间 [2^k/3,2^k/2] 中的素数个数乘以 k 至少为 a·2^k。
-- child 1 en: For some a>0 and all large k, k times the number of primes in the interval from 2^k/3 to 2^k/2 is at least a times 2^k.
-- child 2 zh: 存在 b>0，对所有充分大的 k，上述区间内至少 b 比例的素数 p 有某个 k/4<e≤k/2 使 2^k−2^e−p 为素数。每个 p 只计一次。
-- child 2 en: For some b>0 and every large k, at least a fraction b of primes p in the interval from 2^k/3 to 2^k/2 have a prime complement 2^k−2^e−p for some integer k/4<e≤k/2. Count each p once.

theorem Conjectures.Cuts.Cut7eb99dfdfcd6b8842b683970
    (supply : ∃ a : ℝ, 0 < a ∧ ∃ K : ℕ, ∀ k ≥ K,
      let n : ℕ := 2^k
      let P := (Finset.range (n+1)).filter (fun p => n ≤ 3*p ∧ 2*p ≤ n ∧ p.Prime)
      a * (n:ℝ) ≤ (k:ℝ) * P.card)
    (coverage : ∃ b : ℝ, 0 < b ∧ ∃ K : ℕ, ∀ k ≥ K,
      let n : ℕ := 2^k
      let P := (Finset.range (n+1)).filter (fun p => n ≤ 3*p ∧ 2*p ≤ n ∧ p.Prime)
      let I := Finset.Icc (k/4+1) (k/2)
      let H := P.filter (fun p => (I.filter (fun e => (n-2^e-p).Prime)).Nonempty)
      b * (P.card:ℝ) ≤ H.card) :
    (let w := fun p : ℕ => if Nat.Prime p then Real.log (p:ℝ) else 0; let R := fun m : ℕ => ∑ p ∈ (Finset.range (m+1)).filter (fun p => m ≤ 3*p ∧ 3*p ≤ 2*m), w p*w (m-p); ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k ≥ K, let I := Finset.Icc (k/4+1) (k/2); c*(I.card:ℝ)*((2:ℝ)^k) ≤ ∑ e ∈ I, R (2^k-2^e)) := by
  classical
  obtain ⟨a, ha, A, hA⟩ := supply
  obtain ⟨b, hb, D, hD⟩ := coverage
  let g : ℝ := Real.log 2 / 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg : 0 < g := half_pos hl
  refine ⟨a*b*g^2, by positivity, max 4 (max A D), ?_⟩
  intro k hk
  have hk4 : 4 ≤ k := by omega
  let n : ℕ := 2^k
  let I := Finset.Icc (k/4+1) (k/2)
  let P := (Finset.range (n+1)).filter (fun p => n ≤ 3*p ∧ 2*p ≤ n ∧ p.Prime)
  let m := fun e : ℕ => n-2^e
  let H := P.filter (fun p => (I.filter (fun e => (m e-p).Prime)).Nonempty)
  let C := fun t : ℕ => (Finset.range (t+1)).filter (fun p => t ≤ 3*p ∧ 3*p ≤ 2*t)
  let w := fun p : ℕ => if p.Prime then Real.log (p:ℝ) else 0
  change a*b*g^2 * (I.card:ℝ) * (2:ℝ)^k ≤ ∑ e ∈ I, ∑ p ∈ C (m e), w p * w (m e-p)
  have hs : a*(n:ℝ) ≤ (k:ℝ)*P.card := hA k (by omega)
  have hc : b*(P.card:ℝ) ≤ H.card := hD k (by omega)
  have hexp : 4 * 2^(k-2) = n := by
    dsimp [n]
    conv_rhs => rw [show k = (k-2)+2 by omega, pow_add]
    ring
  have hshift (e : ℕ) (he : e ∈ I) : 2^e ≤ 2^(k-2) := by
    have := (Finset.mem_Icc.mp he).2
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos (p : ℕ) : 0 ≤ w p := by
    dsimp [w]
    split_ifs with h
    · exact Real.log_nonneg (by exact_mod_cast h.one_le)
    · exact le_rfl
  let B : ℝ := ((k-2 : ℕ):ℝ) * Real.log 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hlog (x : ℕ) (hx : 2^(k-2) ≤ x) : B ≤ Real.log (x:ℝ) := by
    have hp : (2:ℝ)^(k-2) ≤ (x:ℝ) := by exact_mod_cast hx
    simpa [B, Real.log_pow] using Real.log_le_log (by positivity) hp
  have geom (p : ℕ) (hp : p ∈ P) (e : ℕ) (he : e ∈ I) :
      p ∈ C (m e) ∧ 2^(k-2) ≤ p ∧ 2^(k-2) ≤ m e-p := by
    obtain ⟨hlow, hhigh, _⟩ := (Finset.mem_filter.mp hp).2
    have bounds (t x r u : ℕ) (ht : 4*x=t) (hr : r≤x)
        (hu : t≤3*u) (hv : 2*u≤t) :
        (u<t-r+1 ∧ t-r≤3*u ∧ 3*u≤2*(t-r)) ∧ x≤u ∧ x≤t-r-u := by omega
    simpa only [C, m, Finset.mem_filter, Finset.mem_range] using
      bounds n (2^(k-2)) (2^e) p hexp (hshift e he) hlow hhigh
  have hsub : H ⊆ P := Finset.filter_subset _ _
  have row (p : ℕ) (hp : p ∈ H) : B^2 ≤ ∑ e ∈ I, w p * w (m e-p) := by
    obtain ⟨e, he⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨heI, hq⟩ := Finset.mem_filter.mp he
    have hpP := hsub hp
    obtain ⟨_, hpL, hqL⟩ := geom p hpP e heI
    have hprime := (Finset.mem_filter.mp hpP).2.2.2
    calc
      B^2 ≤ w p * w (m e-p) := by
        rw [pow_two]
        apply mul_le_mul _ _ hB (hpos p)
        · simpa [w, hprime] using hlog p hpL
        · simpa [w, hq] using hlog (m e-p) hqL
      _ ≤ _ := Finset.single_le_sum (fun i _ => mul_nonneg (hpos p) (hpos (m i-p))) heI
  have mass : (H.card:ℝ)*B^2 ≤ ∑ e ∈ I, ∑ p ∈ C (m e), w p*w (m e-p) := by
    calc
      (H.card:ℝ)*B^2 = ∑ p ∈ H, B^2 := by simp
      _ ≤ ∑ p ∈ H, ∑ e ∈ I, w p*w (m e-p) := Finset.sum_le_sum row
      _ = ∑ e ∈ I, ∑ p ∈ H, w p*w (m e-p) := Finset.sum_comm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro e he
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => (geom p (hsub hp) e he).1)
          (fun p _ _ => mul_nonneg (hpos p) (hpos (m e-p)))
  have hi : (I.card:ℝ) ≤ k := by
    exact_mod_cast (show I.card ≤ k by dsimp [I]; rw [Nat.card_Icc]; omega)
  have hscale : (k:ℝ)*g ≤ B := by
    have hh : 2 ≤ k := by omega
    dsimp [g, B]
    rw [Nat.cast_sub hh]
    have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk4
    nlinarith [mul_nonneg (sub_nonneg.mpr hk') hl.le]
  have hkg : 0 ≤ (k:ℝ)*g := by positivity
  have hn : (2:ℝ)^k = (n:ℝ) := by simp [n]
  rw [hn]
  calc
    a*b*g^2 * (I.card:ℝ) * (n:ℝ) ≤ a*b*g^2 * (k:ℝ) * (n:ℝ) := by gcongr
    _ = (b * (k:ℝ) * g^2) * (a * (n:ℝ)) := by ring
    _ ≤ (b * (k:ℝ) * g^2) * ((k:ℝ)*P.card) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (b*(P.card:ℝ))*((k:ℝ)*g)^2 := by ring
    _ ≤ (H.card:ℝ)*((k:ℝ)*g)^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ ≤ (H.card:ℝ)*B^2 := by gcongr
    _ ≤ _ := mass
