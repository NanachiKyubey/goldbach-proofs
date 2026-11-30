import GBLinnikMajorAnalyticCompactMersenneReplay
import GBLinnikMajorAnalyticCompactMersenneGcd

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactPhi GBLinnikMajorAnalyticCompactPhiCumulative
open GBLinnikMajorAnalyticCompactSquaredEuler

noncomputable section

def rsPhi (p : ℕ) : ℚ := 1/(p.totient:ℚ)
def rsFactor (p : ℕ) : ℚ := 1+1/((p:ℚ)-1)
def rsPrec : ℕ := 10^12

def rsPrefix2 (B : ℕ) : ℚ :=
  (∑ p∈sqOdds B, (rsPrec/p.totient^2 : ℕ))/(rsPrec:ℚ)

lemma rsPrefix2_le (B : ℕ) : (rsPrefix2 B:ℝ)≤sqPhiPref B := by
  unfold rsPrefix2 sqPhiPref
  push_cast
  have hP : 0<(rsPrec:ℝ) := by norm_num [rsPrec]
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  have hPp : 0<(p.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (sqOdds_mem.mp hp).1
  have hh : ((rsPrec/p.totient^2:ℕ):ℝ) * (p.totient:ℝ)^2 ≤ (rsPrec:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self rsPrec (p.totient^2)
  change _ ≤ (invPhi p)^2
  rw [invPhi_apply,inv_pow]
  apply (div_le_iff₀ hP).2
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ (by positivity : 0<(p.totient:ℝ)^2)).2 hh

def rsSubtract (B s : ℕ) : ℚ :=
  ∑ d∈(sqOdds B).filter (fun d => d∣2^s-1), rsPhi d*rsPrefix2 (B/d)

def replayCap (B s : ℕ) (pr : List ℕ) : ℚ :=
  1.416*(pr.map rsFactor).prod*(1+1/(2047:ℚ))^(s/11)-rsSubtract B s

lemma certified_product_small_primes {l : List ℕ} {s Pnat : ℕ} (hs : 0<s) (hn : l.Nodup)
    (hp : ∀ p∈l,p.Prime) (hP : (∏ p∈Nat.primesLE 2048,p)=Pnat) (hG : l.prod=Nat.gcd (2^s-1) Pnat) :
    l.toFinset=smallPrimes 2048 (2^s-1) := by
  have hh : l.prod=smallRad 2048 (2^s-1) := by
    rw [hG,←hP,smallRad_gcd (mersenne_pos hs)]
  have hP (p : ℕ) (he : p∈l.toFinset) : p.Prime := hp p (List.mem_toFinset.mp he)
  have he : (∏ p∈l.toFinset,p)=l.prod := by
    simpa using (List.prod_toFinset id (l:=l) hn)
  rw [←smallRad_primeFactors,←hh,←he,Nat.primeFactors_prod hP]

theorem replayCap_sound {l : List ℕ} {B s Pnat : ℕ}
    (hB : B≤2048) (hs : 0<s) (hn : l.Nodup)
    (hp : ∀ p∈l,p.Prime) (hP : (∏ p∈Nat.primesLE 2048,p)=Pnat) (hG : l.prod=Nat.gcd (2^s-1) Pnat) :
    absLagCap B s≤(replayCap B s l:ℝ) := by
  rw [absLagCap_small_replay hB hs]
  unfold replayCap rsSubtract
  push_cast
  have hList : ((l.map rsFactor).prod:ℝ) =
      ∏ p∈smallPrimes 2048 (2^s-1),(1+invPhi p) := by
    rw [←certified_product_small_primes hs hn hp hP hG]
    have he : (l.map rsFactor).prod=∏ p∈l.toFinset,rsFactor p := by
      exact (List.prod_toFinset rsFactor hn).symm
    rw [he]
    push_cast
    apply prod_congr rfl
    intro p hp'
    rw [primeInvPhi (hp p (List.mem_toFinset.mp hp'))]
    unfold rsFactor
    push_cast
    ring
  push_cast at hList
  rw [hList]
  apply sub_le_sub_left
  apply sum_le_sum
  intro d hd
  have hφ : (rsPhi d:ℝ)=invPhi d := by unfold rsPhi; push_cast; rw [invPhi_apply,one_div]
  rw [hφ]
  exact mul_le_mul_of_nonneg_left (rsPrefix2_le _) (invPhi_nonneg _)

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.replayCap_sound
