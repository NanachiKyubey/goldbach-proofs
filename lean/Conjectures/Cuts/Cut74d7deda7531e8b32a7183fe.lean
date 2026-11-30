import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- child 1 en: Reuse the certified ten-decimal lower bound on the Meissel-Mertens constant.
-- child 1 zh: 复用已有的 Meissel-Mertens 常数十位小数下界。
-- child 2 en: Bound the terminal reciprocal sieve table at each square-grid endpoint using its harmonic initial values and prime updates.
-- child 2 zh: 从调和和初值及逐素数递推，认证每格右端点的终态上界。

open Finset in
theorem Conjectures.Cuts.Cut74d7deda7531e8b32a7183fe
    (hM : (0.2614972128 : ℝ) ≤ Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)))
    (hGrid : ∀ T : ℕ → ℕ → ℝ,
      (∀ n, T 0 n = ∑ i ∈ Icc 2 n, 1/(i:ℝ)) →
      (∀ p n : ℕ, T (p+1) n = if p.Prime ∧ p*p ≤ n then
        T p n - (T p (n/p) - T p (p-1))/(p:ℝ) else T p n) →
      ∀ k : ℕ, let a := max (Real.exp 10) (((k:ℝ)/64)^2)
               let b := min ((10:ℝ)^12) ((((k:ℝ)+1)/64)^2)
               let n := ⌈b⌉₊-1
               a ≤ b → T (n.sqrt+1) n ≤ Real.log (Real.log a) + 0.2614972128 +
                 2 / (Real.sqrt b * Real.log b)) : (∀ (x1 : ℕ),   have x2 : ℝ := Max.max (Real.exp (10 : ℝ)) (((↑x1 : ℝ) / (64 : ℝ)) ^ (2 : ℕ));   have x3 : ℝ := Min.min ((10 : ℝ) ^ (12 : ℕ)) ((((↑x1 : ℝ) + (1 : ℝ)) / (64 : ℝ)) ^ (2 : ℕ));   x2 ≤ x3 → ∑ x5 ∈ Finset.range ⌈x3⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + (Real.eulerMascheroniConstant + ∑' (x5 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x5 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x5 : ℕ) : ℝ))) + (2 : ℝ) / (√x3 * Real.log x3)) := by
  let survivors (p n : ℕ) : Finset ℕ := (Icc 2 n).filter (fun m => m.Prime ∨ p ≤ m.minFac)
  let V (p n : ℕ) : ℝ := ∑ m ∈ survivors p n, 1/(m:ℝ)

  have shrink (p n : ℕ) : survivors (p+1) n ⊆ survivors p n := by
    intro i hi
    obtain ⟨h, hp | hf⟩ := mem_filter.mp hi
    · exact mem_filter.mpr ⟨h,Or.inl hp⟩
    · exact mem_filter.mpr ⟨h,Or.inr (by omega)⟩

  have removed {p n : ℕ} (hp : p.Prime) :
      survivors p n \ survivors (p+1) n =
        ((Icc p (n/p)).filter (fun m => p ≤ m.minFac)).image (fun m => p*m) := by
    ext t
    constructor
    · intro ht
      obtain ⟨ho,hn⟩ := mem_sdiff.mp ht
      obtain ⟨hI,hOld⟩ := mem_filter.mp ho
      have hI' := mem_Icc.mp hI
      have hnp : ¬t.Prime := fun h => hn (mem_filter.mpr ⟨hI,Or.inl h⟩)
      have he : t.minFac = p := by
        have h1 := hOld.resolve_left hnp
        have h2 : ¬ p+1 ≤ t.minFac := fun h => hn (mem_filter.mpr ⟨hI,Or.inr h⟩)
        omega
      have hd : p ∣ t := he ▸ Nat.minFac_dvd t
      obtain ⟨m, hm⟩ := hd
      have hm2 : 2 ≤ m := by
        by_contra! hc
        interval_cases m <;> simp_all
      have hfac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : m≠1)).two_le
        (show m.minFac ∣ t from hm ▸ dvd_trans (Nat.minFac_dvd _) (dvd_mul_left _ _))
      have hpm : p ≤ m.minFac := he ▸ hfac
      have hmN : m ≤ n/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [Nat.mul_comm,hm] using hI'.2)
      exact mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨hpm.trans (Nat.minFac_le (by omega)),hmN⟩,hpm⟩,hm.symm⟩
    · intro ht
      obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
      obtain ⟨hr,hf⟩ := mem_filter.mp hm
      obtain ⟨hpm,hmn⟩ := mem_Icc.mp hr
      have hm2 := hp.two_le.trans hpm
      have hI : p*m ∈ Icc 2 n := mem_Icc.mpr ⟨by nlinarith [hp.two_le],by
        simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hmn⟩
      have hnp := Nat.not_prime_mul hp.ne_one (by omega : m ≠ 1)
      have he : (p*m).minFac = p := by
        apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m))
        refine (Nat.le_minFac.mpr ?_).resolve_left (by have := (mem_Icc.mp hI).1; omega)
        intro q hq hqd
        rcases hq.dvd_mul.mp hqd with h | h
        · have heq := (hp.eq_one_or_self_of_dvd _ h).resolve_left hq.ne_one
          omega
        · exact hf.trans (Nat.minFac_le_of_dvd hq.two_le h)
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hI,Or.inr he.ge⟩,?_⟩
      intro hu
      have := (mem_filter.mp hu).2.resolve_left hnp
      omega

  have cofactor_band {p n : ℕ} (hp : p.Prime) :
      (Icc p (n/p)).filter (fun m => p ≤ m.minFac) =
        survivors p (n/p) \ survivors p (p-1) := by
    ext m
    simp only [survivors, mem_filter, mem_sdiff, mem_Icc]
    have hp2 := hp.two_le
    constructor
    · rintro ⟨⟨h1,h2⟩,hf⟩
      exact ⟨⟨⟨by omega,h2⟩,Or.inr hf⟩,fun h => by omega⟩
    · rintro ⟨⟨⟨h2,ht⟩,hs⟩,hnot⟩
      have hpm : p ≤ m := by
        by_contra! h
        exact hnot ⟨⟨h2,by omega⟩,hs⟩
      refine ⟨⟨hpm,ht⟩,?_⟩
      rcases hs with hp'|hf
      · simpa [hp'.minFac_eq] using hpm
      · exact hf

  have step (p n : ℕ) :
      V (p+1) n = if p.Prime ∧ p*p ≤ n then
        V p n - (V p (n/p) - V p (p-1))/(p:ℝ) else V p n := by
    split_ifs with h
    · obtain ⟨hp,hn⟩ := h
      have hsub : survivors p (p-1) ⊆ survivors p (n/p) := by
        intro t ht
        obtain ⟨hI,hf⟩ := mem_filter.mp ht
        have hpn := (Nat.le_div_iff_mul_le hp.pos).mpr hn
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hI).1,by have := (mem_Icc.mp hI).2; omega⟩,hf⟩
      let val := fun m : ℕ => 1/(m:ℝ)
      have removed_sum := sum_sdiff (f := val) (shrink p n)
      have cof_sum := sum_sdiff (f := val) hsub
      rw [removed hp, sum_image] at removed_sum
      · simp only [val, Nat.cast_mul, one_div, mul_inv_rev] at removed_sum
        rw [← sum_mul, cofactor_band (n:=n) hp] at removed_sum
        change _ + V p (p-1) = V p (n/p) at cof_sum
        have hsum : (∑ m ∈ survivors p (n/p) \ survivors p (p-1), val m) * (p:ℝ)⁻¹ + V (p+1) n = V p n := by
          simpa only [V,val,one_div] using removed_sum
        rw [← eq_sub_of_add_eq cof_sum, div_eq_mul_inv]
        linarith
      · intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hp.pos hab
    · suffices hs : survivors (p+1) n = survivors p n by simp only [V,hs]
      refine Subset.antisymm (shrink p n) ?_
      intro t ht
      obtain ⟨hI,hr⟩ := mem_filter.mp ht
      by_cases htP : t.Prime
      · exact mem_filter.mpr ⟨hI,Or.inl htP⟩
      · obtain ⟨h2,hu⟩ := mem_Icc.mp hI
        have hle := hr.resolve_left htP
        have hsq := Nat.minFac_sq_le_self (by omega : t>0) htP
        refine mem_filter.mpr ⟨hI,Or.inr ?_⟩
        by_contra! hle'
        have he : p = t.minFac := by omega
        apply h
        rw [he]
        exact ⟨Nat.minFac_prime (by omega),by simpa [pow_two] using hsq.trans hu⟩

  have terminal (n : ℕ) : V (n.sqrt+1) n =
      ∑ p ∈ (Icc 2 n).filter Nat.Prime, 1/(p:ℝ) := by
    simp only [V]
    congr 1
    apply filter_congr
    intro t ht
    obtain ⟨h2,hu⟩ := mem_Icc.mp ht
    constructor
    · rintro (h|h)
      · exact h
      · by_contra hnp
        have hs := (Nat.minFac_sq_le_self (by omega : 0<t) hnp).trans hu
        have : t.minFac ≤ n.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using hs)
        omega
    · exact Or.inl

  intro k a b hab
  have base (n : ℕ) : V 0 n = ∑ i ∈ Icc 2 n, 1/(i:ℝ) := by
    simp [V, survivors]
  have h := hGrid V base step k hab
  let n := ⌈b⌉₊-1
  change V (n.sqrt+1) n ≤ Real.log (Real.log a) + 0.2614972128 + 2/(Real.sqrt b * Real.log b) at h
  rw [terminal] at h
  have hs : (Icc 2 n).filter Nat.Prime = (range ⌈b⌉₊).filter Nat.Prime := by
    ext p
    simp only [mem_filter,mem_Icc,mem_range]
    dsimp [n]
    constructor <;> intro hp
    · exact ⟨by omega,hp.2⟩
    · exact ⟨⟨hp.2.two_le,by omega⟩,hp.2⟩
  rw [hs] at h
  linarith only [h,hM]
