import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Data.Int.CardIntervalMod

/-
Prime side of the W = 30 model chain for L-goldbach-beaumont-three-target-window.

Group the central window by residues mod 30. The target weight [gcd(n + 2j - 2 - x, 30) = 1] is
constant on each class. Classes not coprime to 30 contain no primes above 30 and carry no density
weight. On each of the eight reduced classes the prime log mass of the window is n/24 + o(n) by the
prime number theorem in progressions (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop), and the
density weight 15/4 times the class count is n/24 + O(1) (Nat.Ioc_filter_modEq_card).
-/

namespace Task511Aux

open Filter Finset

theorem totient30 : Nat.totient 30 = 8 := by decide

theorem pnt_class (r : ℕ) (hr : r.Coprime 30) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ y : ℕ in atTop, |(∑ p ∈ Ioc 0 y with p.Prime ∧ p ≡ r [MOD 30], Real.log p) - (y : ℝ) / 8|
      ≤ η * y := by
  have h := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (q := 30) hr
  rw [totient30] at h
  have h2 := h.comp tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop] at h2
  obtain ⟨Y, hY⟩ := h2 η hη
  filter_upwards [eventually_ge_atTop (max Y 1)] with y hy
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast le_trans (le_max_right _ _) hy
  have hypos : (0 : ℝ) < y := by linarith
  have := hY y (le_trans (le_max_left _ _) hy)
  simp only [Function.comp, Nat.floor_natCast, Real.dist_eq] at this
  rw [abs_lt] at this
  obtain ⟨h1, h2⟩ := this
  have e1 : (∑ p ∈ Ioc 0 y with p.Prime ∧ p ≡ r [MOD 30], Real.log p) / y - ((8 : ℕ) : ℝ)⁻¹ =
      ((∑ p ∈ Ioc 0 y with p.Prime ∧ p ≡ r [MOD 30], Real.log p) - y / 8) / y := by
    field_simp
    push_cast
    ring
  rw [e1] at h1 h2
  rw [abs_le]
  constructor
  · have := (lt_div_iff₀ hypos).mp h1
    linarith
  · have := (div_lt_iff₀ hypos).mp h2
    linarith

theorem count_class (a b r : ℕ) (hab : a ≤ b) :
    |((#{x ∈ Ioc a b | x ≡ r [MOD 30]} : ℕ) : ℝ) - ((b : ℝ) - a) / 30| ≤ 1 := by
  have hc := Nat.Ioc_filter_modEq_card a b (by norm_num : 0 < 30) r
  set c := #{x ∈ Ioc a b | x ≡ r [MOD 30]} with hcdef
  set u : ℚ := ((b : ℚ) - r) / ((30 : ℕ) : ℚ) with hu
  set v : ℚ := ((a : ℚ) - r) / ((30 : ℕ) : ℚ) with hv
  have huv : u - v = ((b : ℚ) - a) / 30 := by rw [hu, hv]; push_cast; ring
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  have h3 := Int.floor_le v
  have h4 := Int.lt_floor_add_one v
  have hF0 : 0 ≤ ⌊u⌋ - ⌊v⌋ := by
    have : (⌊v⌋ : ℚ) < ⌊u⌋ + 1 := by linarith
    have : ⌊v⌋ < ⌊u⌋ + 1 := by exact_mod_cast this
    omega
  rw [max_eq_left hF0] at hc
  have hcq : (c : ℚ) = ((⌊u⌋ - ⌊v⌋ : ℤ) : ℚ) := by exact_mod_cast hc
  have hup : (c : ℚ) ≤ ((b : ℚ) - a) / 30 + 1 := by push_cast at hcq; linarith
  have hlo : ((b : ℚ) - a) / 30 - 1 ≤ (c : ℚ) := by push_cast at hcq; linarith
  have hup' : (c : ℝ) ≤ ((b : ℝ) - a) / 30 + 1 := by
    have := (Rat.cast_le (K := ℝ)).mpr hup
    push_cast at this
    linarith
  have hlo' : ((b : ℝ) - a) / 30 - 1 ≤ (c : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hlo
    push_cast at this
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- prime log mass of a residue class up to y -/
theorem fiber_th (a b r : ℕ) (hab : a ≤ b) (hr30 : r < 30) :
    (∑ x ∈ Ioc a b with x % 30 = r, (if Nat.Prime x then Real.log x else 0)) =
      (∑ p ∈ Ioc 0 b with p.Prime ∧ p ≡ r [MOD 30], Real.log p) -
        (∑ p ∈ Ioc 0 a with p.Prime ∧ p ≡ r [MOD 30], Real.log p) := by
  have hcons := Finset.sum_Ioc_consecutive
    (fun p => if p.Prime ∧ p ≡ r [MOD 30] then Real.log p else 0) (Nat.zero_le a) hab
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← hcons]
  ring_nf
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : x.Prime <;> by_cases hx : x % 30 = r <;> simp [hp, hx, Nat.ModEq] <;> omega

theorem fiber_c (a b r : ℕ) (hr : r.Coprime 30) (hr30 : r < 30) :
    (∑ x ∈ Ioc a b with x % 30 = r, (if x.Coprime 30 then (15 / 4 : ℝ) else 0)) =
      (15 / 4 : ℝ) * (#{x ∈ Ioc a b | x ≡ r [MOD 30]} : ℕ) := by
  have hset : ({x ∈ Ioc a b | x % 30 = r} : Finset ℕ) = {x ∈ Ioc a b | x ≡ r [MOD 30]} := by
    apply Finset.filter_congr
    intro x _
    simp only [Nat.ModEq, Nat.mod_eq_of_lt hr30]
  rw [hset, Finset.sum_congr rfl (g := fun _ => (15 / 4 : ℝ))]
  · rw [Finset.sum_const, nsmul_eq_mul]; ring
  · intro x hx
    have hxr : x ≡ r [MOD 30] := (Finset.mem_filter.mp hx).2
    have : x.Coprime 30 := by
      unfold Nat.Coprime
      rw [hxr.gcd_eq]
      exact hr
    simp [this]

theorem fiber_D (a b r : ℕ) (hab : a ≤ b) (hr : r.Coprime 30) (hr30 : r < 30) (η : ℝ)
    (ha : |(∑ p ∈ Ioc 0 a with p.Prime ∧ p ≡ r [MOD 30], Real.log p) - (a : ℝ) / 8| ≤ η * a)
    (hb : |(∑ p ∈ Ioc 0 b with p.Prime ∧ p ≡ r [MOD 30], Real.log p) - (b : ℝ) / 8| ≤ η * b) :
    |∑ x ∈ Ioc a b with x % 30 = r,
        ((if Nat.Prime x then Real.log x else 0) - (if x.Coprime 30 then (15 / 4 : ℝ) else 0))|
      ≤ η * (a + b) + 4 := by
  rw [Finset.sum_sub_distrib, fiber_th a b r hab hr30, fiber_c a b r hr hr30]
  have hc := count_class a b r hab
  rw [abs_le] at ha hb hc ⊢
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]

theorem fiber_D0 (a b r : ℕ) (ha30 : 30 ≤ a) (hr : ¬ r.Coprime 30) :
    (∑ x ∈ Ioc a b with x % 30 = r,
        ((if Nat.Prime x then Real.log x else 0) - (if x.Coprime 30 then (15 / 4 : ℝ) else 0))) = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨hxI, hxr⟩ := Finset.mem_filter.mp hx
  have hxa : a < x := (Finset.mem_Ioc.mp hxI).1
  have hnc : ¬ x.Coprime 30 := by
    intro h
    apply hr
    unfold Nat.Coprime at h ⊢
    have e1 : Nat.gcd x 30 = Nat.gcd (x % 30) 30 := by
      rw [Nat.gcd_comm, Nat.gcd_rec]
    rw [e1, hxr] at h
    exact h
  have hnp : ¬ x.Prime := by
    intro hp
    apply hnc
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  simp [hnp, hnc]

theorem const_weight (a b r m : ℕ) (hbm : b ≤ m) (g : ℕ → ℝ) :
    |∑ x ∈ Ioc a b with x % 30 = r, g x * (if (m - x).Coprime 30 then (15 / 4 : ℝ) else 0)|
      ≤ (15 / 4) * |∑ x ∈ Ioc a b with x % 30 = r, g x| := by
  have hcopmod : ∀ k : ℕ, k.Coprime 30 ↔ (k % 30).Coprime 30 := by
    intro k
    unfold Nat.Coprime
    rw [Nat.gcd_comm k, Nat.gcd_rec]
  by_cases h : ∃ x ∈ ({x ∈ Ioc a b | x % 30 = r} : Finset ℕ), (m - x).Coprime 30
  · obtain ⟨x0, hx0, hc0⟩ := h
    obtain ⟨hx0I, hx0r⟩ := Finset.mem_filter.mp hx0
    have hx0b := (Finset.mem_Ioc.mp hx0I).2
    rw [Finset.sum_congr rfl (g := fun x => g x * (15 / 4 : ℝ))]
    · rw [← Finset.sum_mul, abs_mul]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4)]
      ring_nf
      exact le_refl _
    · intro x hx
      obtain ⟨hxI, hxr⟩ := Finset.mem_filter.mp hx
      have hxb := (Finset.mem_Ioc.mp hxI).2
      have hmod : (m - x) % 30 = (m - x0) % 30 := by omega
      have : (m - x).Coprime 30 := by
        rw [hcopmod, hmod, ← hcopmod]
        exact hc0
      simp [this]
  · simp only [not_exists, not_and] at h
    rw [Finset.sum_eq_zero]
    · simp only [abs_zero]
      positivity
    · intro x hx
      simp [h x hx]

theorem main_bound (η : ℝ) (hη : 0 ≤ η) (Y : ℕ)
    (hY : ∀ y ≥ Y, ∀ r ∈ (Finset.range 30).filter (fun r => r.Coprime 30),
      |(∑ p ∈ Ioc 0 y with p.Prime ∧ p ≡ r [MOD 30], Real.log p) - (y : ℝ) / 8| ≤ η * y)
    (n : ℕ) (hn : 3 * Y + 100 ≤ n) :
    (∑ x ∈ Ioc ((n - 1) / 3) (2 * n / 3), ∑ j ∈ Finset.range 3,
        (if Nat.Prime x then Real.log x else 0) *
          (if (n + 2 * j - 2 - x).Coprime 30 then (15 / 4 : ℝ) else 0)) ≤
      (∑ x ∈ Ioc ((n - 1) / 3) (2 * n / 3), ∑ j ∈ Finset.range 3,
        (if x.Coprime 30 then (15 / 4 : ℝ) else 0) *
          (if (n + 2 * j - 2 - x).Coprime 30 then (15 / 4 : ℝ) else 0)) +
        3 * (30 * ((15 / 4) * (η * n + 4))) := by
  set a := (n - 1) / 3 with ha
  set b := 2 * n / 3 with hb
  have hab : a ≤ b := by omega
  have ha30 : 30 ≤ a := by omega
  have haY : Y ≤ a := by omega
  have hbY : Y ≤ b := by omega
  have habn : (a : ℝ) + b ≤ n := by
    have : a + b ≤ n := by omega
    exact_mod_cast this
  rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
  rw [Finset.sum_comm]
  have hj : ∀ j ∈ Finset.range 3, (∑ x ∈ Ioc a b,
      ((if Nat.Prime x then Real.log x else 0) - (if x.Coprime 30 then (15 / 4 : ℝ) else 0)) *
        (if (n + 2 * j - 2 - x).Coprime 30 then (15 / 4 : ℝ) else 0)) ≤
      30 * ((15 / 4) * (η * n + 4)) := by
    intro j _
    have hbm : b ≤ n + 2 * j - 2 := by omega
    rw [← Finset.sum_fiberwise_of_maps_to (s := Ioc a b) (t := Finset.range 30)
      (g := fun x => x % 30) (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))]
    refine le_trans (le_abs_self _) (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_)
    have hr : ∀ r ∈ Finset.range 30, |∑ x ∈ Ioc a b with x % 30 = r,
        ((if Nat.Prime x then Real.log x else 0) - (if x.Coprime 30 then (15 / 4 : ℝ) else 0)) *
          (if (n + 2 * j - 2 - x).Coprime 30 then (15 / 4 : ℝ) else 0)| ≤
        (15 / 4) * (η * n + 4) := by
      intro r hr
      have hr30 : r < 30 := Finset.mem_range.mp hr
      refine le_trans (const_weight a b r (n + 2 * j - 2) hbm _) ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      by_cases hcop : r.Coprime 30
      · have hrR : r ∈ (Finset.range 30).filter (fun r => r.Coprime 30) :=
          Finset.mem_filter.mpr ⟨hr, hcop⟩
        have := fiber_D a b r hab hcop hr30 η (hY a haY r hrR) (hY b hbY r hrR)
        nlinarith
      · rw [fiber_D0 a b r ha30 hcop, abs_zero]
        positivity
    refine le_trans (Finset.sum_le_sum hr) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  refine le_trans (Finset.sum_le_sum hj) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  norm_num

end Task511Aux

theorem Conjectures.Cuts.Task511a26b8cdd40967360fcfd3 : (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);             have x8 : Finset ℕ := {x8 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x8 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x8};             (∑ x9 ∈ x8, ∑ x10 ∈ Finset.range (3 : ℕ), x7 x9 * if (x4 + (2 : ℕ) * x10 - (2 : ℕ) - x9).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ (∑ x9 ∈ x8, ∑ x10 ∈ Finset.range (3 : ℕ), (if x9.Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) * if (x4 + (2 : ℕ) * x10 - (2 : ℕ) - x9).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) + x1 * ↑x4) := by
  intro ε hε
  set η : ℝ := ε / 2000 with hηdef
  have hη : 0 < η := by positivity
  have hev := (Filter.eventually_all_finset ((Finset.range 30).filter (fun r => r.Coprime 30))).mpr
    (fun r hr => Task511Aux.pnt_class r (Finset.mem_filter.mp hr).2 η hη)
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hev
  refine ⟨3 * Y + 100 + Nat.ceil (3000 / ε), ?_⟩
  intro n hn _
  have hI : ({x ∈ Finset.range (n + 1) | 3 * x ≤ 2 * n ∧ 2 * n ≤ 6 * x} : Finset ℕ) =
      Finset.Ioc ((n - 1) / 3) (2 * n / 3) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    omega
  dsimp only
  rw [hI]
  have hmb := Task511Aux.main_bound η hη.le Y (fun y hy r hr => hY y hy r hr) n (by omega)
  have hceil : (3000 / ε) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (3000 / ε) ≤ n := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hεn : 3000 ≤ ε * n := by
    have := mul_le_mul_of_nonneg_left hceil hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  nlinarith
