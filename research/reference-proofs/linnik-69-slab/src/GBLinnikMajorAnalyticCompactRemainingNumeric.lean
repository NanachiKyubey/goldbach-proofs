import GBLinnikMajorAnalyticCompactRemainingLag
import GBLinnikMajorAnalyticCompactMersenneValues
import GBLinnikMajorAnalyticCompactCertifiedEndpoints

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactPhi GBLinnikMajorAnalyticCompactPhiCumulative
open GBLinnikMajorAnalyticCompactEndpointCaps

noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

def rsPrefix1 (B : ℕ) : ℚ :=
  (∑ p∈sqOdds B, (rsPrec/p.totient : ℕ))/(rsPrec:ℚ)

lemma rsPrefix1_le (B : ℕ) : (rsPrefix1 B:ℝ)≤phiPref B := by
  unfold rsPrefix1 phiPref
  push_cast
  have hP : 0<(rsPrec:ℝ) := by norm_num [rsPrec]
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  have hPp : 0<(p.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (sqOdds_mem.mp hp).1
  have hh : ((rsPrec/p.totient:ℕ):ℝ) * (p.totient:ℝ) ≤ (rsPrec:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self rsPrec p.totient
  rw [invPhi_apply]
  apply (div_le_iff₀ hP).2
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hPp).2 hh

def diagPrefRat (B : ℕ) : ℚ := if B=255 then 3616333569/10^9 else 3949539123/10^9

theorem diagPref_le {B : ℕ} (hB : B=255 ∨ B=500) : (diagPrefRat B:ℝ)≤phiPref B := by
  have h : diagPrefRat B≤rsPrefix1 B := by
    rcases hB with rfl|rfl <;> decide +kernel
  exact ((Rat.cast_le (K:=ℝ)).mpr h).trans (rsPrefix1_le B)

def lagAt (s : ℕ) : LagItem := lagItems[s-1]?.getD (0,[],0,0)

lemma keys_lagAt {s : ℕ} (hs : 0<s) (hS : s≤138) : (lagAt s).1=s ∧ lagAt s∈lagItems := by
  have hs0 : s-1<138 := (Nat.sub_lt hs (by decide : 0<(1:ℕ))).trans_le hS
  have hLn : lagItems.length=138 := by decide
  have hh : s-1<lagItems.length := by rw [hLn]; exact hs0
  have hm : lagItems[s-1]? = some (lagItems[s-1]'hh) := List.getElem?_eq_getElem hh
  have he := congrArg (Option.map (Prod.fst : LagItem→ℕ)) hm
  rw [←List.getElem?_map,lagItem_keys, List.getElem?_map, List.getElem?_range hs0] at he
  simp only [Option.map_some,Option.some.injEq] at he
  unfold lagAt
  rw [hm]
  simp only [Option.getD_some]
  exact ⟨by rw [←he]; exact Nat.sub_add_cancel (Nat.succ_le_of_lt hs),List.getElem_mem _⟩

def lagCapRat (B s : ℕ) : ℚ :=
  if B=255 then ((lagAt s).2.2.1:ℚ)/10^9 else ((lagAt s).2.2.2:ℚ)/10^9

lemma lagCapRat_le {B s : ℕ} (hB : B=255 ∨ B=500) (hs : 0<s) (hS : s≤138)
    (hP : ∀ i∈lagItems, 0 < i.1 →
      absLagCap 255 i.1 ≤ (i.2.2.1:ℝ)/10^9 ∧ absLagCap 500 i.1 ≤ (i.2.2.2:ℝ)/10^9) : absLagCap B s ≤ (lagCapRat B s:ℝ) := by
  obtain ⟨he,hi⟩ := keys_lagAt hs hS
  have h0 : 0 < (lagAt s).1 := he.symm ▸ hs
  have hh := hP (lagAt s) hi h0
  rw [he] at hh
  rcases hB with rfl|rfl 
  · simpa [lagCapRat] using hh.1
  · simpa [lagCapRat] using hh.2

def cutFor (K : ℕ) : ℕ := if K<96 then 500 else 255

def remainRat (K B qlog : ℕ) : ℚ :=
  (1.298*(1+(1/2)*logCeil qlog)-diagPrefRat B)/((K-2:ℕ):ℚ) +
    ∑ s∈Ico 1 K, (2*(K-s:ℕ)/(((K-2:ℕ):ℚ)^2))*lagCapRat B s

theorem remainRat_sound {N K d B Q qlog : ℕ} (hN : 2<N) (hK : 4≤K) (hKh : K≤139)
    (hd : d≤10) (hB : B≤Q) (hB' : B=255 ∨ B=500)
    (hQ : Q≤2^qlog) (hq : 0<Q)
    (hP : ∀ i∈lagItems, 0 < i.1 →
      absLagCap 255 i.1 ≤ (i.2.2.1:ℝ)/10^9 ∧ absLagCap 500 i.1 ≤ (i.2.2.2:ℝ)/10^9) :
    remainingAngular N K d B Q ≤ (remainRat K B qlog:ℝ) := by
  refine (remaining_upper hN hK hKh hd hB).trans ?_
  have hc := GBLinnikMajorAnalyticCompactFirstCharge.log_bound_pow_two
    (show (0:ℝ)<Q by exact_mod_cast hq) qlog (by exact_mod_cast hQ)
  have hLog : Real.log (Q:ℝ)≤(logCeil qlog:ℝ) := by rw [cast_logCeil]; exact hc
  have hD : phiTail B Q ≤ 1.298*(1+(1/2)*(logCeil qlog:ℝ)) - (diagPrefRat B:ℝ) := by
    apply (phiTail_le hq hB).trans
    linarith only [hLog,diagPref_le hB']
  unfold remainRat
  push_cast
  apply _root_.add_le_add
  · exact div_le_div_of_nonneg_right hD (by positivity)
  · apply Finset.sum_le_sum
    intro s hs
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hs
    exact mul_le_mul_of_nonneg_left
      (lagCapRat_le hB' (by omega) (by omega) hP) (by positivity)

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.remainRat_sound
