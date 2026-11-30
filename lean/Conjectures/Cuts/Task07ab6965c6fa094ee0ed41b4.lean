import Mathlib
import Conjectures.Cuts.Task6868986e1a80d3206e249a8f

theorem nonprime_mangoldt_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    ∑ n ∈ Finset.range N with ¬ Nat.Prime n, ArithmeticFunction.vonMangoldt n ≤ C * Real.sqrt N := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max C 0, le_max_right _ _, fun N => ?_⟩
  have h1 := hC (N : ℝ)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h1
  have hsub : (Finset.range N).filter (fun n => ¬ Nat.Prime n) ⊆
      insert 0 ((Finset.Ioc 0 N).filter (fun n => ¬ Nat.Prime n)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · simp [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc, h, hn.2, hn.1.le]
  calc ∑ n ∈ Finset.range N with ¬ Nat.Prime n, ArithmeticFunction.vonMangoldt n
      ≤ ∑ n ∈ insert 0 ((Finset.Ioc 0 N).filter (fun n => ¬ Nat.Prime n)),
          ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = ∑ n ∈ Finset.Ioc 0 N with ¬ Nat.Prime n, ArithmeticFunction.vonMangoldt n := by
        rw [Finset.sum_insert (by simp)]
        simp
    _ ≤ C * Real.sqrt N := h1
    _ ≤ max C 0 * Real.sqrt N := by gcongr; exact le_max_left _ _

theorem Conjectures.Cuts.Task07ab6965c6fa094ee0ed41b4 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → (Even x4) → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) ≤ ↑x4 ^ (5 / 12 : ℝ) → (2 : ℝ) * ‖∑ x15 ∈ Finset.range x4 with Nat.Prime x15, ↑(ArithmeticFunction.vonMangoldt x15) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x15 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|)) := by
  intro ε hε
  obtain ⟨X1, hX1⟩ := Conjectures.Cuts.Task6868986e1a80d3206e249a8f (ε / 2) (by linarith)
  obtain ⟨C, hC0, hC⟩ := nonprime_mangoldt_le
  -- eventually N^(ε/2) ≥ 4 and N^(7/24) ≥ C
  have ev1 : ∀ᶠ N : ℕ in Filter.atTop, (4 : ℝ) ≤ (N : ℝ) ^ (ε / 2) :=
    ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  have ev2 : ∀ᶠ N : ℕ in Filter.atTop, C ≤ (N : ℝ) ^ (7 / 24 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.mp (ev1.and ev2)
  refine ⟨max X1 X2, ?_⟩
  intro N q hN h2 _hev a β hq hqN hcop hβ hB
  have hN1 : X1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : X2 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨ht4, hC7⟩ := hX2 N hN2
  have hall := hX1 N q hN1 h2 a β hq hqN hcop hβ hB
  set B : ℝ := Max.max (↑q) (↑q * ↑N * |β - ↑a / ↑q|) with hBdef
  set f : ℕ → ℂ := fun x15 => ↑(ArithmeticFunction.vonMangoldt x15) *
    Complex.exp (↑((2 : ℝ) * Real.pi * ↑x15 * β) * Complex.I) with hf
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNnn : (0 : ℝ) ≤ N := hNpos.le
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le (by exact_mod_cast hq) (le_max_left _ _)
  -- split the full sum
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n => Nat.Prime n) f
  have hnorm_np : ‖∑ x ∈ Finset.range N with ¬ Nat.Prime x, f x‖ ≤
      ∑ x ∈ Finset.range N with ¬ Nat.Prime x, ArithmeticFunction.vonMangoldt x := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
    simp only [hf, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hprime : ‖∑ x ∈ Finset.range N with Nat.Prime x, f x‖ ≤
      ‖∑ x ∈ Finset.range N, f x‖ + C * Real.sqrt N := by
    have heq : ∑ x ∈ Finset.range N with Nat.Prime x, f x =
        ∑ x ∈ Finset.range N, f x - ∑ x ∈ Finset.range N with ¬ Nat.Prime x, f x := by
      rw [← hsplit]; ring
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hnorm_np.trans (hC N)))
  -- M := N / √B ≥ N^(19/24)
  have hsqrtB : Real.sqrt B ≤ (N : ℝ) ^ (5 / 24 : ℝ) := by
    have : Real.sqrt ((N : ℝ) ^ (5 / 12 : ℝ)) = (N : ℝ) ^ (5 / 24 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNnn]; norm_num
    rw [← this]; exact Real.sqrt_le_sqrt hB
  have hsqrtBpos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
  have hM : (N : ℝ) ^ (19 / 24 : ℝ) ≤ (N : ℝ) / Real.sqrt B := by
    rw [le_div_iff₀ hsqrtBpos]
    calc (N : ℝ) ^ (19 / 24 : ℝ) * Real.sqrt B ≤ (N : ℝ) ^ (19 / 24 : ℝ) * (N : ℝ) ^ (5 / 24 : ℝ) := by
          gcongr
      _ = (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hsqrtN : Real.sqrt N = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hR : C * Real.sqrt N ≤ (N : ℝ) ^ (19 / 24 : ℝ) := by
    rw [hsqrtN]
    calc C * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (7 / 24 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          gcongr
      _ = (N : ℝ) ^ (19 / 24 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hpow : (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  set t := (N : ℝ) ^ (ε / 2) with ht
  set M := (N : ℝ) / Real.sqrt B with hMdef
  have hall' : ‖∑ x ∈ Finset.range N, f x‖ ≤ t * M := by
    rw [hMdef, mul_div_assoc] at *; exact hall
  have hMnn : 0 ≤ M := by positivity
  have goal : (2 : ℝ) * ‖∑ x ∈ Finset.range N with Nat.Prime x, f x‖ ≤ t * t * M := by
    have hk : 0 ≤ (t * t - 2 * t - 2) * M := by
      apply mul_nonneg _ hMnn
      nlinarith
    have hRM : C * Real.sqrt N ≤ M := hR.trans hM
    nlinarith [hprime, hall', hRM, hk]
  calc (2 : ℝ) * ‖∑ x ∈ Finset.range N with Nat.Prime x, f x‖ ≤ t * t * M := goal
    _ = (N : ℝ) ^ ε * (N : ℝ) / Real.sqrt B := by rw [hpow, hMdef]; ring
