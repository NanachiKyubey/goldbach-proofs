import Mathlib

/-!
Refutation of the cut L-goldbach-cut-f1ee303fedbb9cb35b0f0294.

The recorded statement asks, for every positive model constant x2, for a constant x4 and a
threshold such that the number of even x10 in [x6, 2*x6) admitting a binary shift x11 with
r(x10 - 2^x11) < x2 * x6 / (log x6)^2 is at most x4 * x6^(3/4), where r counts Goldbach
representations.

For x2 = 400 the shift x11 = 1 already puts every even x10 in [x6, 2*x6) with
r(x10 - 2) < 400 * x6 / (log x6)^2 into the counted set, and there are about x6/2 of those:
the total number of representations below 2*x6 is at most the number of pairs of primes
below 2*x6, which Chebyshev bounds by 25 * x6^2 / (log x6)^2, so Markov leaves at most
x6/16 of the even x10 outside.  Hence the counted set has at least 7*x6/16 elements, which
beats x4 * x6^(3/4) for x6 large, whatever x4 is.
-/

namespace RefuteF1ee

def r (n : ℕ) : ℕ := {p ∈ Finset.Icc (2 : ℕ) n | Nat.Prime p ∧ Nat.Prime (n - p)}.card

def R (n : ℕ) : Finset ℕ :=
  {p ∈ Finset.Icc (2 : ℕ) (n - 2) | Nat.Prime p ∧ Nat.Prime (n - 2 - p)}

lemma card_R (n : ℕ) : (R n).card = r (n - 2) := rfl

def Pm (m : ℕ) : Finset ℕ := (Finset.range (m + 1)).filter Nat.Prime

lemma card_Pm (m : ℕ) : (Pm m).card = Nat.primeCounting m := by
  rw [Pm, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

noncomputable def A (N : ℕ) : Finset ℕ :=
  {n ∈ Finset.Ico N (2 * N) | Even n ∧ ∃ j ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) N / 2),
    (r (n - 2 ^ j) : ℝ) < 400 * (N : ℝ) / Real.log (N : ℝ) ^ (2 : ℕ)}

private lemma nat_eventually_helper {Q : ℝ → Prop} (h : ∀ᶠ t : ℝ in Filter.atTop, Q t) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Q (n:ℝ) := by
  obtain ⟨R0, hR0⟩ := Filter.eventually_atTop.mp h
  refine ⟨⌈R0⌉₊ + 1, fun n hn => hR0 (n:ℝ) ?_⟩
  have h1 : R0 ≤ ((⌈R0⌉₊ : ℕ) : ℝ) := Nat.le_ceil R0
  have h2 : ((⌈R0⌉₊ : ℕ) : ℝ) ≤ (n:ℝ) := by
    exact_mod_cast (le_trans (Nat.le_succ ⌈R0⌉₊) hn)
  linarith

private lemma primeCounting_bound :
    ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
      ((Nat.primeCounting x : ℕ) : ℝ) ≤ (Real.log 4 + 1) * (x:ℝ) / Real.log (x:ℝ) := by
  have h := Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)
  obtain ⟨X, hX⟩ := nat_eventually_helper h
  refine ⟨max X 4, fun x hx => ?_⟩
  have h1 := hX x (le_trans (le_max_left _ _) hx)
  rw [Nat.floor_natCast] at h1
  exact h1

lemma sigma_le (N : ℕ) (U : Finset ℕ) (hU : ∀ n ∈ U, n < 2 * N) :
    (U.sigma R).card ≤ Nat.primeCounting (2 * N) ^ 2 := by
  have hmap : ∀ x ∈ U.sigma R, (x.2, x.1 - 2 - x.2) ∈ Pm (2 * N) ×ˢ Pm (2 * N) := by
    rintro ⟨n, p⟩ hx
    have hnU : n ∈ U := by simpa using (Finset.mem_sigma.mp hx).1
    have hpR : p ∈ R n := by simpa using (Finset.mem_sigma.mp hx).2
    have hp := Finset.mem_filter.mp hpR
    have hIcc := Finset.mem_Icc.mp hp.1
    have hpn : p ≤ n - 2 := hIcc.2
    have hnlt : n < 2 * N := hU n hnU
    have hpP : p ∈ Pm (2 * N) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp.2.1⟩
    have hqP : n - 2 - p ∈ Pm (2 * N) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp.2.2⟩
    exact Finset.mem_product.mpr ⟨hpP, hqP⟩
  have hinj : ∀ x ∈ U.sigma R, ∀ y ∈ U.sigma R,
      (x.2, x.1 - 2 - x.2) = (y.2, y.1 - 2 - y.2) → x = y := by
    rintro ⟨n, p⟩ hx ⟨n', p'⟩ hy hxy
    have hxn : p ∈ R n := by simpa using (Finset.mem_sigma.mp hx).2
    have hyn : p' ∈ R n' := by simpa using (Finset.mem_sigma.mp hy).2
    have hpn2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hxn).1).1
    have hpn : p ≤ n - 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hxn).1).2
    have hpn2' : 2 ≤ p' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hyn).1).1
    have hpn' : p' ≤ n' - 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hyn).1).2
    have h1 : p = p' := congrArg Prod.fst hxy
    have h2 : n - 2 - p = n' - 2 - p' := congrArg Prod.snd hxy
    have h3 : n = n' := by omega
    subst h3
    subst h1
    rfl
  calc (U.sigma R).card ≤ (Pm (2 * N) ×ˢ Pm (2 * N)).card :=
        Finset.card_le_card_of_injOn (fun x : Σ n, ℕ => (x.2, x.1 - 2 - x.2)) hmap hinj
    _ = (Pm (2 * N)).card * (Pm (2 * N)).card := Finset.card_product _ _
    _ = Nat.primeCounting (2 * N) ^ 2 := by rw [card_Pm, sq]

lemma main_count (N : ℕ) (hN4 : 4 ≤ N) (hNev : Even N)
    (hπ : ((Nat.primeCounting (2 * N) : ℕ) : ℝ) ≤ 5 * (N : ℝ) / Real.log (N : ℝ)) :
    (7 / 16 : ℝ) * (N : ℝ) ≤ ((A N).card : ℝ) := by
  have hNmod : N % 2 = 0 := Nat.even_iff.mp hNev
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL2 : Real.log (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hlogN)
  set T : ℝ := 400 * (N : ℝ) / Real.log (N : ℝ) ^ (2 : ℕ) with hTdef
  have hT : 0 < T := by rw [hTdef]; positivity
  let E : Finset ℕ := (Finset.Ico N (2 * N)).filter Even
  let Good : Finset ℕ := E.filter (fun n => (r (n - 2) : ℝ) < T)
  let Bad : Finset ℕ := E.filter (fun n => ¬ ((r (n - 2) : ℝ) < T))
  have hpart : Good.card + Bad.card = E.card :=
    Finset.card_filter_add_card_filter_not (s := E) (p := fun n => (r (n - 2) : ℝ) < T)
  have hE : N / 2 ≤ E.card := by
    have hmem : ∀ k ∈ Finset.Ico (0 : ℕ) (N / 2), N + 2 * k ∈ E := by
      intro k hk
      have hk' := Finset.mem_Ico.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      exact ⟨N / 2 + k, by omega⟩
    have hcard : (Finset.Ico (0 : ℕ) (N / 2)).card = N / 2 := by rw [Nat.card_Ico]; omega
    rw [← hcard]
    exact Finset.card_le_card_of_injOn (fun k => N + 2 * k) hmem (fun a _ b _ h => by dsimp only at h; omega)
  have hBadU : ∀ n ∈ Bad, n < 2 * N := by
    intro n hn
    have h1 := Finset.mem_filter.mp hn
    have h2 := Finset.mem_filter.mp h1.1
    exact (Finset.mem_Ico.mp h2.1).2
  have hsigma : (Bad.sigma R).card ≤ Nat.primeCounting (2 * N) ^ 2 := sigma_le N Bad hBadU
  have hsum1 : (∑ n ∈ Bad, T) = ((Bad.card : ℕ) : ℝ) * T := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsum2 : (∑ n ∈ Bad, T) ≤ ∑ n ∈ Bad, ((R n).card : ℝ) := by
    refine Finset.sum_le_sum (fun n hn => ?_)
    have hn' := Finset.mem_filter.mp hn
    have hge : T ≤ (r (n - 2) : ℝ) := le_of_not_gt hn'.2
    exact hge
  have hlow : ((Bad.card : ℕ) : ℝ) * T ≤ ((Bad.sigma R).card : ℝ) := by
    calc ((Bad.card : ℕ) : ℝ) * T = ∑ n ∈ Bad, T := hsum1.symm
      _ ≤ ∑ n ∈ Bad, ((R n).card : ℝ) := hsum2
      _ = ((Bad.sigma R).card : ℝ) := by rw [Finset.card_sigma, Nat.cast_sum]
  have hπsq : ((Nat.primeCounting (2 * N) : ℕ) : ℝ) ^ 2 ≤
      25 * (N : ℝ) ^ 2 / Real.log (N : ℝ) ^ 2 := by
    have h1 : ((Nat.primeCounting (2 * N) : ℕ) : ℝ) ^ 2 ≤ (5 * (N : ℝ) / Real.log (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hπ 2
    calc ((Nat.primeCounting (2 * N) : ℕ) : ℝ) ^ 2
        ≤ (5 * (N : ℝ) / Real.log (N : ℝ)) ^ 2 := h1
      _ = 25 * (N : ℝ) ^ 2 / Real.log (N : ℝ) ^ 2 := by ring
  have hmul : ((Bad.card : ℕ) : ℝ) * T ≤ 25 * (N : ℝ) ^ 2 / Real.log (N : ℝ) ^ 2 := by
    calc ((Bad.card : ℕ) : ℝ) * T ≤ ((Bad.sigma R).card : ℝ) := hlow
      _ ≤ ((Nat.primeCounting (2 * N) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hsigma
      _ = ((Nat.primeCounting (2 * N) : ℕ) : ℝ) ^ 2 := by push_cast; ring
      _ ≤ 25 * (N : ℝ) ^ 2 / Real.log (N : ℝ) ^ 2 := hπsq
  have hrew : 25 * (N : ℝ) ^ 2 / Real.log (N : ℝ) ^ 2 = (N : ℝ) / 16 * T := by
    rw [hTdef]
    field_simp [hL2]
    ring
  have hBadcard : ((Bad.card : ℕ) : ℝ) ≤ (N : ℝ) / 16 := by
    have h1 : ((Bad.card : ℕ) : ℝ) * T ≤ (N : ℝ) / 16 * T := by linarith
    exact le_of_mul_le_mul_right h1 hT
  have hEcard : (N : ℝ) / 2 ≤ ((E.card : ℕ) : ℝ) := by
    have hNhalf : ((N / 2 : ℕ) : ℝ) = (N : ℝ) / 2 := by
      have h2 : (2 * (N / 2) : ℕ) = N := by omega
      calc ((N / 2 : ℕ) : ℝ) = ((2 * (N / 2) : ℕ) : ℝ) / 2 := by push_cast; ring
        _ = (N : ℝ) / 2 := by rw [h2]
    rw [← hNhalf]
    exact_mod_cast hE
  have hGood : (7 / 16 : ℝ) * (N : ℝ) ≤ ((Good.card : ℕ) : ℝ) := by
    have hpart' : ((Good.card : ℕ) : ℝ) + ((Bad.card : ℕ) : ℝ) = ((E.card : ℕ) : ℝ) := by
      exact_mod_cast hpart
    linarith
  have hsub : Good ⊆ A N := by
    intro n hn
    have h1 := Finset.mem_filter.mp hn
    have h2 := Finset.mem_filter.mp h1.1
    refine Finset.mem_filter.mpr ⟨h2.1, h2.2, ?_⟩
    refine ⟨1, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have hl : 2 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by omega) (by omega)
      omega
    · have h3 : (r (n - 2 ^ (1 : ℕ)) : ℝ) < T := by
        rw [pow_one]
        exact h1.2
      rw [hTdef] at h3
      exact h3
  calc (7 / 16 : ℝ) * (N : ℝ) ≤ ((Good.card : ℕ) : ℝ) := hGood
    _ ≤ ((A N).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub

end RefuteF1ee

theorem refutation_main : ¬ (let x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (2 : ℕ) x1 | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℝ),       (0 : ℝ) < x4 ∧         ∃ (x5 : ℕ),           ∀ x6 ≥ x5,             Even x6 →               let x9 : ℕ := Nat.log (2 : ℕ) x6 / (2 : ℕ);               have x10 : Finset ℕ := {x10 ∈ Finset.Ico x6 ((2 : ℕ) * x6) | Even x10 ∧ ∃ x11 ∈ Finset.Icc (1 : ℕ) x9, (↑(x1 (x10 - (2 : ℕ) ^ x11)) : ℝ) < x2 * (↑x6 : ℝ) / Real.log (↑x6 : ℝ) ^ (2 : ℕ)};               (↑x10.card : ℝ) ≤ x4 * (↑x6 : ℝ) ^ (3 / 4 : ℝ)) := by
  intro h
  dsimp only at h
  have h1 := h 400 (by norm_num)
  obtain ⟨C, hC, x5, h⟩ := h1
  obtain ⟨X0, hX0⟩ := RefuteF1ee.primeCounting_bound
  set B : ℝ := ((16 / 7 : ℝ) * C) ^ ((4 : ℕ) : ℝ) with hBdef
  obtain ⟨n, hn⟩ := exists_nat_gt (max B ((max (max x5 4) X0 : ℕ) : ℝ))
  have hnB : B < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hnD : ((max (max x5 4) X0 : ℕ) : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hDle : max (max x5 4) X0 ≤ n := by exact_mod_cast (le_of_lt hnD)
  set N : ℕ := 2 * n with hNdef
  have hN4 : 4 ≤ N := by have : 4 ≤ max (max x5 4) X0 := le_trans (le_max_right _ _) (le_max_left _ _); omega
  have hNx5 : x5 ≤ N := by have : x5 ≤ max (max x5 4) X0 := le_trans (le_max_left _ _) (le_max_left _ _); omega
  have hNX0 : X0 ≤ N := by have : X0 ≤ max (max x5 4) X0 := le_max_right _ _; omega
  have hNev : Even N := ⟨n, by omega⟩
  have hNB : B < (N : ℝ) := by
    have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * n)
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hπ : ((Nat.primeCounting (2 * N) : ℕ) : ℝ) ≤ 5 * (N : ℝ) / Real.log (N : ℝ) := by
    have hcheb := hX0 (2 * N) (by omega)
    have h2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    rw [h2N] at hcheb
    have hlog2N : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log hNpos (by linarith)
    have hlog4 : Real.log 4 ≤ 3 / 2 := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      linarith [Real.log_two_lt_d9]
    calc ((Nat.primeCounting (2 * N) : ℕ) : ℝ)
        ≤ (Real.log 4 + 1) * (2 * (N : ℝ)) / Real.log (2 * (N : ℝ)) := hcheb
      _ ≤ (Real.log 4 + 1) * (2 * (N : ℝ)) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogN hlog2N
      _ = (2 * (Real.log 4 + 1)) * (N : ℝ) / Real.log (N : ℝ) := by ring
      _ ≤ 5 * (N : ℝ) / Real.log (N : ℝ) := by
          have hk : 2 * (Real.log 4 + 1) ≤ 5 := by linarith
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk hNpos.le) hlogN.le
  have hmain : (7 / 16 : ℝ) * (N : ℝ) ≤ ((RefuteF1ee.A N).card : ℝ) :=
    RefuteF1ee.main_count N hN4 hNev hπ
  have hup := h N hNx5 hNev
  change ((RefuteF1ee.A N).card : ℝ) ≤ C * (N : ℝ) ^ (3 / 4 : ℝ) at hup
  have hle : (7 / 16 : ℝ) * (N : ℝ) ≤ C * (N : ℝ) ^ (3 / 4 : ℝ) := le_trans hmain hup
  have h34 : (0 : ℝ) < (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hsplit : (N : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hNpos, show (3 / 4 : ℝ) + (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hq : ((7 / 16 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (3 / 4 : ℝ) ≤
      C * (N : ℝ) ^ (3 / 4 : ℝ) := by
    calc ((7 / 16 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (3 / 4 : ℝ)
        = (7 / 16 : ℝ) * ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = (7 / 16 : ℝ) * (N : ℝ) := by rw [← hsplit]
      _ ≤ C * (N : ℝ) ^ (3 / 4 : ℝ) := hle
  have h2 : (7 / 16 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ C := le_of_mul_le_mul_right hq h34
  have h3 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (16 / 7 : ℝ) * C := by linarith
  have h4 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ ((4 : ℕ) : ℝ) ≤ ((16 / 7 : ℝ) * C) ^ ((4 : ℕ) : ℝ) :=
    Real.rpow_le_rpow (by positivity) h3 (by norm_num)
  have h5 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ ((4 : ℕ) : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_mul hNpos.le, show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have h6 : (N : ℝ) ≤ B := by rw [hBdef, ← h5]; exact h4
  linarith

open RefuteF1ee in
theorem Conjectures.Cuts.Refuteebde865ef739d9ff926c88ed : ¬ (let x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (2 : ℕ) x1 | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℝ),       (0 : ℝ) < x4 ∧         ∃ (x5 : ℕ),           ∀ x6 ≥ x5,             Even x6 →               let x9 : ℕ := Nat.log (2 : ℕ) x6 / (2 : ℕ);               have x10 : Finset ℕ := {x10 ∈ Finset.Ico x6 ((2 : ℕ) * x6) | Even x10 ∧ ∃ x11 ∈ Finset.Icc (1 : ℕ) x9, (↑(x1 (x10 - (2 : ℕ) ^ x11)) : ℝ) < x2 * (↑x6 : ℝ) / Real.log (↑x6 : ℝ) ^ (2 : ℕ)};               (↑x10.card : ℝ) ≤ x4 * (↑x6 : ℝ) ^ (3 / 4 : ℝ)) := by
  first
  | exact refutation_main
