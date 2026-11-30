import Mathlib

open Finset Filter
open scoped BigOperators Topology

noncomputable section
namespace DyadicModSixLinear

def ap (r : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ (Icc 0 ⌊x⌋₊).filter (fun m => m % 6 = r), ArithmeticFunction.vonMangoldt m

def central (n : ℕ) := (range (n+1)).filter (fun m => n ≤ 3*m ∧ 3*m ≤ 2*n)

def slice (n r : ℕ) := (central n).filter (fun m => m % 6 = r)

theorem ap_limit (r : ℕ) (hr : r < 6) (hc : r.Coprime 6) :
    Tendsto (fun x : ℝ => ap r x/x) atTop (𝓝 (1/2:ℝ)) := by
  have h := ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop (q:=6) hc
  have hp : Nat.totient 6 = 2 := by decide
  simpa only [ap, Nat.ModEq, Nat.mod_eq_of_lt hr, hp, Nat.cast_ofNat, one_div] using h

theorem ap_bounds (r : ℕ) (hr : r < 6) (hc : r.Coprime 6) :
    ∀ᶠ x : ℝ in atTop, (499/1000:ℝ)*x ≤ ap r x ∧ ap r x ≤ (501/1000:ℝ)*x := by
  have h := ap_limit r hr hc
  have hl := (tendsto_order.mp h).1 (499/1000:ℝ) (by norm_num)
  have hu := (tendsto_order.mp h).2 (501/1000:ℝ) (by norm_num)
  filter_upwards [hl, hu, eventually_gt_atTop (0:ℝ)] with x hl hu hx
  exact ⟨((lt_div_iff₀ hx).mp hl).le, ((div_lt_iff₀ hx).mp hu).le⟩

theorem mem_slice {n r m : ℕ} :
    m ∈ slice n r ↔ m ≤ n ∧ n ≤ 3*m ∧ 3*m ≤ 2*n ∧ m % 6 = r := by
  simp only [slice, central, mem_filter, mem_range]
  omega

theorem slice_card (n r : ℕ) : 18*(slice n r).card ≤ n+36 := by
  classical
  have hm : Set.MapsTo (fun m : ℕ => m/6) (slice n r) (Icc (n/18) (n/9)) := by
    intro m hm
    change m/6 ∈ Icc (n/18) (n/9)
    have hh := mem_slice.mp hm
    apply mem_Icc.mpr
    constructor <;> omega
  have hi : Set.InjOn (fun m : ℕ => m/6) (slice n r) := by
    intro a ha b hb he
    change a/6=b/6 at he
    have ha' := (mem_slice.mp ha).2.2.2
    have hb' := (mem_slice.mp hb).2.2.2
    omega
  have hc := Finset.card_le_card_of_injOn _ hm hi
  rw [Nat.card_Icc] at hc
  omega

theorem slice_sum_ge_ap_difference (n r : ℕ) :
    ap r ((2*(n:ℝ))/3)-ap r ((n:ℝ)/3) ≤
      ∑ m ∈ slice n r, ArithmeticFunction.vonMangoldt m := by
  classical
  let U := (Icc 0 ⌊(2*(n:ℝ))/3⌋₊).filter (fun m => m % 6 = r)
  let L := (Icc 0 ⌊(n:ℝ)/3⌋₊).filter (fun m => m % 6 = r)
  have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have hxy : (n:ℝ)/3 ≤ 2*(n:ℝ)/3 := by linarith only [hn0]
  have hLU : L ⊆ U := filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono hxy))
  have hsub : U \ L ⊆ slice n r := by
    intro m hm
    obtain ⟨hmU, hmL⟩ := mem_sdiff.mp hm
    obtain ⟨hmUi, hmr⟩ := mem_filter.mp hmU
    have hmUp := (mem_Icc.mp hmUi).2
    have hmLo : ⌊(n:ℝ)/3⌋₊ < m := by
      by_contra! hh
      exact hmL (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hh⟩, hmr⟩)
    have hup : (m:ℝ) ≤ 2*(n:ℝ)/3 :=
      (show (m:ℝ) ≤ (⌊2*(n:ℝ)/3⌋₊:ℝ) by exact_mod_cast hmUp).trans (Nat.floor_le (by positivity))
    have hlo : (n:ℝ)/3 < m := by
      have h1 := Nat.lt_floor_add_one ((n:ℝ)/3)
      have h2 : (⌊(n:ℝ)/3⌋₊:ℝ)+1 ≤ m := by exact_mod_cast hmLo
      linarith
    apply mem_slice.mpr
    refine ⟨?_, ?_, ?_, hmr⟩
    · have hmn : (m:ℝ) ≤ (n:ℝ) := by linarith only [hup, hn0]
      exact_mod_cast hmn
    · exact_mod_cast (show (n:ℝ) ≤ (3:ℝ)*(m:ℝ) by linarith)
    · exact_mod_cast (show (3:ℝ)*(m:ℝ) ≤ (2:ℝ)*(n:ℝ) by linarith)
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun m _ _ => ArithmeticFunction.vonMangoldt_nonneg (n:=m))
  have he := Finset.sum_sdiff (f:=fun m : ℕ => (ArithmeticFunction.vonMangoldt m:ℝ)) hLU
  change (∑ m ∈ U, ArithmeticFunction.vonMangoldt m) -
    (∑ m ∈ L, ArithmeticFunction.vonMangoldt m) ≤ _
  linarith

theorem reflected_mem {n r m : ℕ}
    (hr : (n % 6=2 ∧ r=1) ∨ (n % 6=4 ∧ r=5)) (hm : m ∈ slice n r) :
    n-m ∈ slice n r := by
  have hh := mem_slice.mp hm
  apply mem_slice.mpr
  rcases hr with ⟨hn, rfl⟩ | ⟨hn, rfl⟩ <;> omega

theorem reflected_sum (n r : ℕ)
    (hr : (n % 6=2 ∧ r=1) ∨ (n % 6=4 ∧ r=5)) :
    (∑ m ∈ slice n r, ArithmeticFunction.vonMangoldt (n-m)) =
      ∑ m ∈ slice n r, ArithmeticFunction.vonMangoldt m := by
  classical
  apply Finset.sum_bij (fun m _ => n-m)
  · intro m hm
    exact reflected_mem hr hm
  · intro a ha b hb he
    have ha' := (mem_slice.mp ha).1
    have hb' := (mem_slice.mp hb).1
    omega
  · intro b hb
    exact ⟨n-b, reflected_mem hr hb, Nat.sub_sub_self (mem_slice.mp hb).1⟩
  · intro m hm
    rfl

theorem deviation_identity (n r : ℕ)
    (hr : (n % 6=2 ∧ r=1) ∨ (n % 6=4 ∧ r=5)) :
    (∑ m ∈ slice n r, ((ArithmeticFunction.vonMangoldt m : ℝ)+ArithmeticFunction.vonMangoldt (n-m)-6)) =
      2*(∑ m ∈ slice n r, ArithmeticFunction.vonMangoldt m)-6*(slice n r).card := by
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, reflected_sum n r hr]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

end DyadicModSixLinear


namespace DyadicModSixLinear

theorem eventual_window_lower (r : ℕ) (hr : r < 6) (hc : r.Coprime 6) :
    ∀ᶠ n : ℕ in atTop, (497/3000:ℝ)*(n:ℝ) ≤
      ∑ m ∈ slice n r, ArithmeticFunction.vonMangoldt m := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (ap_bounds r hr hc)
  let N := ⌈max (3*T) 0⌉₊
  have hTN : 3*T ≤ (N:ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have hl := (hT (2*(n:ℝ)/3) (by linarith)).1
  have hu := (hT ((n:ℝ)/3) (by linarith)).2
  have hs := slice_sum_ge_ap_difference n r
  linarith only [hl, hu, hs]

theorem eventual_deviation (r : ℕ) (hr : r < 6) (hc : r.Coprime 6) :
    ∀ᶠ n : ℕ in atTop, ((n % 6=2 ∧ r=1) ∨ (n % 6=4 ∧ r=5)) →
      -(n:ℝ)/60 ≤ ∑ m ∈ slice n r,
        ((ArithmeticFunction.vonMangoldt m:ℝ)+ArithmeticFunction.vonMangoldt (n-m)-6) := by
  filter_upwards [eventual_window_lower r hr hc, eventually_ge_atTop (1000:ℕ)] with n hm hn
  intro hres
  rw [deviation_identity n r hres]
  have hcard : (18:ℝ)*((slice n r).card:ℝ) ≤ (n:ℝ)+36 := by exact_mod_cast slice_card n r
  have hnR : (1000:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  linarith only [hm, hcard, hnR]

theorem power_two_mod_six (k : ℕ) : (2^(k+1)) % 6=2 ∨ (2^(k+1)) % 6=4 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    change (2^(k+1)*2) % 6=2 ∨ (2^(k+1)*2) % 6=4
    rw [Nat.mul_mod]
    rcases ih with h | h <;> norm_num [h]

theorem dyadic_bound : ∃ K : ℕ, ∀ k ≥ K,
    let n : ℕ := 2^k;
    -(n:ℝ)/60 ≤ ∑ m ∈ slice n (if n % 6=2 then 1 else 5),
      ((ArithmeticFunction.vonMangoldt m:ℝ)+ArithmeticFunction.vonMangoldt (n-m)-6) := by
  obtain ⟨N1, h1⟩ := eventually_atTop.mp (eventual_deviation 1 (by norm_num) (by decide))
  obtain ⟨N5, h5⟩ := eventually_atTop.mp (eventual_deviation 5 (by norm_num) (by decide))
  refine ⟨max (max N1 N5) 1, ?_⟩
  intro k hk
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have hn1 : N1 ≤ 2^k := (le_max_left N1 N5).trans
    ((le_max_left (max N1 N5) 1).trans (hk.trans k.lt_two_pow_self.le))
  have hn5 : N5 ≤ 2^k := (le_max_right N1 N5).trans
    ((le_max_left (max N1 N5) 1).trans (hk.trans k.lt_two_pow_self.le))
  have hmod : (2^k) % 6=2 ∨ (2^k) % 6=4 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    exact power_two_mod_six j
  dsimp only
  by_cases htwo : (2^k) % 6=2
  · simpa only [htwo, ite_true] using h1 (2^k) hn1 (Or.inl ⟨htwo, rfl⟩)
  · have hfour := hmod.resolve_left htwo
    simpa only [htwo, ite_false] using h5 (2^k) hn5 (Or.inr ⟨hfour, rfl⟩)

end DyadicModSixLinear


theorem Conjectures.Cuts.Taskc063c00dea9f3630866a109e : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | x1 ≤ (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 ≤ (2 : ℕ) * x1}; have x2 : ℕ → ℕ → Finset ℕ := fun (x2 x3 : ℕ) => {x4 ∈ x1 x2 | x4 % (6 : ℕ) = x3}; have x3 : ℕ → ℕ := fun (x3 : ℕ) => if x3 % (6 : ℕ) = (2 : ℕ) then (1 : ℕ) else (5 : ℕ); have x4 : ℕ → ℝ := fun (x4 : ℕ) => ArithmeticFunction.vonMangoldt x4; have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x4 x6 + x4 (x5 - x6) - (6 : ℝ); ∃ (x6 : ℕ),   ∀ x7 ≥ x6,     have x9 : ℕ := (2 : ℕ) ^ x7;     -↑x9 / (60 : ℝ) ≤ ∑ x10 ∈ x2 x9 (x3 x9), x5 x9 x10) := by
  exact DyadicModSixLinear.dyadic_bound
