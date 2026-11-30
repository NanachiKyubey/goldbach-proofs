import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
namespace MirrorBand

def arcs (Q : ℕ) (radius : ℕ → ℝ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a:ℝ)/q| ≤ radius q}

private theorem reflect_mem {Q r t} (ht : t ∈ arcs Q r) : 1-t ∈ arcs Q r := by
  obtain ⟨q,a,hq,hQ,ha,hc,hr⟩ := ht
  refine ⟨q,q-a,hq,hQ,Nat.sub_le _ _,(Nat.coprime_self_sub_left ha).2 hc,?_⟩
  rw [Nat.cast_sub ha]
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [show 1-t-((q:ℝ)-a)/q = -(t-(a:ℝ)/q) by field_simp; ring, abs_neg]
  exact hr

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
noncomputable def exponentialSum (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n+1), (u k:ℂ)*phase ((k:ℝ)*t)

private theorem phase_reflect (k : ℤ) (t : ℝ) :
    phase ((k:ℝ)*(1-t)) = conj (phase ((k:ℝ)*t)) := by
  unfold phase
  rw [← Complex.exp_conj]
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
  rw [show (2*(Real.pi:ℂ)*((k:ℂ)*(1-(t:ℂ))))*Complex.I =
    (k:ℂ)*(2*Real.pi*Complex.I) + 2*Real.pi*((k:ℂ)*t)*(-Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

private theorem sum_reflect (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    exponentialSum n u (1-t) = conj (exponentialSum n u t) := by
  unfold exponentialSum
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  simpa using congrArg (fun z : ℂ => (u k:ℂ)*z) (phase_reflect (k:ℤ) t)

private theorem arcsMeasurable (Q : ℕ) (r : ℕ → ℝ) : MeasurableSet (arcs Q r) := by
  unfold arcs
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro a
  by_cases h : 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q
  · have hs : {x : ℝ | 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |x-(a:ℝ)/q| ≤ r q} =
          {x : ℝ | |x-(a:ℝ)/q| ≤ r q} := by
        ext x
        exact ⟨fun hx => hx.2.2.2.2,fun hx => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,hx⟩⟩
    rw [hs]
    exact measurableSet_le (by fun_prop) measurable_const
  · have hzero : {x : ℝ | 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |x-(a:ℝ)/q| ≤ r q} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hh => h ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1⟩
    rw [hzero]
    exact MeasurableSet.empty

private theorem evenIntegral (F : ℝ → ℝ) (h : ∀ t, F (1-t) = F t) :
    (∫ t in (0:ℝ)..1, F t) = 2*(∫ t in (0:ℝ)..(1/2), F t) := by
  have hcomp : (fun t => F (1-t)) = F := funext h
  by_cases hL : IntervalIntegrable F volume 0 (1/2)
  · have hR := (hL.comp_sub_left 1).symm
    rw [hcomp] at hR
    norm_num at hR
    have he : (∫ t in (1/2:ℝ)..1, F t) = ∫ t in (0:ℝ)..(1/2), F t := by
      calc
        _ = ∫ t in (0:ℝ)..(1/2), F (1-t) := by rw [intervalIntegral.integral_comp_sub_left]; norm_num
        _ = _ := by simp_rw [h]
    rw [← intervalIntegral.integral_add_adjacent_intervals hL hR, he]
    ring
  · have hAll : ¬ IntervalIntegrable F volume 0 1 := by
      intro hAll
      apply hL
      apply hAll.mono_set
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2), Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc le_rfl (by norm_num)
    rw [intervalIntegral.integral_undef hAll, intervalIntegral.integral_undef hL, mul_zero]

private theorem negphase (x : ℝ) : phase (-x) = conj (phase x) := by
  unfold phase
  rw [← Complex.exp_conj]
  push_cast
  simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]

noncomputable def modelTerm (n q a : ℕ) (r : ℝ) (x : ℝ) : ℂ :=
  {t : ℝ | |t-(a:ℝ)/q| ≤ r}.indicator (fun t =>
    (((ArithmeticFunction.moebius q : ℤ):ℂ)/(q.totient:ℂ)) *
    ∑ k ∈ range (n+1), phase ((k:ℝ)*(t-(a:ℝ)/q))) x

private theorem reflectTerm (n q a : ℕ) (hq : 0 < q) (ha : a ≤ q) (r t : ℝ) :
    modelTerm n q a r (1-t) = conj (modelTerm n q (q-a) r t) := by
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hd : 1-t-(a:ℝ)/q = -(t-((q-a:ℕ):ℝ)/q) := by
    rw [Nat.cast_sub ha]; field_simp; ring
  unfold modelTerm
  by_cases h : |t-((q-a:ℕ):ℝ)/q| ≤ r
  · simp only [Set.indicator_of_mem (show 1-t ∈ {x : ℝ | |x-(a:ℝ)/q| ≤ r} from by simpa only [Set.mem_setOf_eq, hd, abs_neg] using h),
      Set.indicator_of_mem (show t ∈ {x : ℝ | |x-((q-a:ℕ):ℝ)/q| ≤ r} from h),
      hd, mul_neg, negphase, map_mul, map_div₀, map_intCast, map_natCast, map_sum]
  · simp only [Set.indicator_of_notMem (show 1-t ∉ {x : ℝ | |x-(a:ℝ)/q| ≤ r} from by simpa only [Set.mem_setOf_eq, hd, abs_neg] using h),
      Set.indicator_of_notMem (show t ∉ {x : ℝ | |x-((q-a:ℕ):ℝ)/q| ≤ r} from h), map_zero]

private theorem modelRefl (n Q : ℕ) (r : ℕ → ℝ) (t : ℝ) :
    (∑ q ∈ Icc 1 Q, ∑ a ∈ (range (q+1)).filter (·.Coprime q), modelTerm n q a (r q) (1-t)) =
    conj (∑ q ∈ Icc 1 Q, ∑ a ∈ (range (q+1)).filter (·.Coprime q), modelTerm n q a (r q) t) := by
  rw [map_sum]
  apply sum_congr rfl
  intro q hq
  rw [map_sum]
  let A := (range (q+1)).filter (·.Coprime q)
  have hmem {a : ℕ} : a ∈ A ↔ a ≤ q ∧ a.Coprime q := by simp [A]
  have hm {a : ℕ} (ha : a ∈ A) : q-a ∈ A := by
    obtain ⟨hal,hac⟩ := hmem.mp ha
    exact hmem.mpr ⟨Nat.sub_le _ _,(Nat.coprime_self_sub_left hal).2 hac⟩
  refine sum_bij' (fun a _ => q-a) (fun a _ => q-a) (fun _ ha => hm ha) (fun _ ha => hm ha) ?_ ?_ ?_
  · intro a ha; have := (hmem.mp ha).1; omega
  · intro a ha; have := (hmem.mp ha).1; omega
  · intro a ha
    exact reflectTerm n q a (mem_Icc.mp hq).1 (hmem.mp ha).1 _ _

end MirrorBand

theorem Conjectures.Cuts.Task00462c65c659a034faa74291 : (∀ (x1 : ℕ),   have x2 : ℕ := Nat.log (2 : ℕ) (x1 + (2 : ℕ));   have x3 : ℕ := ⌊√(↑x1 : ℝ) / (↑x2 : ℝ) ^ (4 : ℕ)⌋₊;   have x4 : ℕ → ℕ → ℕ → Set ℝ := fun (x4 x5 x6 : ℕ) => {x7 : ℝ | |x7 - (↑x6 : ℝ) / (↑x5 : ℝ)| ≤ (↑((256 : ℕ) * x4 * x2 ^ (2 : ℕ)) : ℝ) / ((↑x5 : ℝ) * (↑x1 : ℝ))};   have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ x6 ∈ x4 x5 x7 x8};   have x6 : ℝ → ℂ := fun (x6 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x6) : ℂ) * Complex.I);   have x7 : ℝ → ℂ := fun (x7 : ℝ) => ∑ x8 ∈ Finset.Icc (1 : ℕ) x3, ∑ x9 ∈ Finset.range (x8 + (1 : ℕ)) with x9.Coprime x8, (x4 x3 x8 x9).indicator (fun (x10 : ℝ) => (↑((ArithmeticFunction.moebius : ℕ → ℤ) x8) : ℂ) / (↑x8.totient : ℂ) * ∑ x11 ∈ Finset.range (x1 + (1 : ℕ)), x6 ((↑x11 : ℝ) * (x10 - (↑x9 : ℝ) / (↑x8 : ℝ)))) x7;   have x8 : ℝ → ℂ := fun (x8 : ℝ) => ∑ x9 ∈ Finset.range (x1 + (1 : ℕ)), (↑(if Nat.Prime x9 then Real.log (↑x9 : ℝ) else (0 : ℝ)) : ℂ) * x6 ((↑x9 : ℝ) * x8);   ∫ (x9 : ℝ) in Set.Ioc (0 : ℝ) (1 : ℝ) ∩ (x5 x3 \ x5 ⌊(↑x1 : ℝ) ^ (1 / 3 : ℝ)⌋₊), ‖x8 x9 - x7 x9‖ ^ (2 : ℕ) = (2 : ℝ) * ∫ (x9 : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), (x5 x3 \ x5 ⌊(↑x1 : ℝ) ^ (1 / 3 : ℝ)⌋₊).indicator (fun (x10 : ℝ) => ‖x8 x10 - x7 x10‖ ^ (2 : ℕ)) x9) := by
  classical
  intro n L Q window arc E M S
  let r := fun (K q : ℕ) => ((256*K*L^2 : ℕ):ℝ)/((q:ℝ)*n)
  let B := arc Q \ arc ⌊(n:ℝ)^(1/3:ℝ)⌋₊
  let f := fun t => ‖S t-M t‖^2
  have hmar (K : ℕ) : MeasurableSet (arc K) := MirrorBand.arcsMeasurable K (r K)
  have hB : MeasurableSet B := (hmar _).diff (hmar _)
  have ha (K : ℕ) (t : ℝ) : 1-t ∈ arc K ↔ t ∈ arc K := by
    change 1-t ∈ MirrorBand.arcs K (r K) ↔ t ∈ MirrorBand.arcs K (r K)
    exact ⟨fun h => by simpa using MirrorBand.reflect_mem h, MirrorBand.reflect_mem⟩
  have hM (t : ℝ) : M (1-t) = conj (M t) := MirrorBand.modelRefl n Q (r Q) t
  have hS (t : ℝ) : S (1-t) = conj (S t) := MirrorBand.sum_reflect n _ t
  change (∫ t in Set.Ioc (0:ℝ) 1 ∩ B, f t) = 2*∫ t in (0:ℝ)..(1/2), B.indicator f t
  rw [← setIntegral_indicator hB, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  apply MirrorBand.evenIntegral
  intro t
  have hmt : 1-t ∈ B ↔ t ∈ B := by simp only [B,Set.mem_sdiff,ha]
  by_cases ht : t ∈ B
  · simp [Set.indicator_of_mem ht,Set.indicator_of_mem (hmt.mpr ht), f, hM, hS, ← map_sub]
  · simp [Set.indicator_of_notMem ht,Set.indicator_of_notMem (mt hmt.mp ht)]
