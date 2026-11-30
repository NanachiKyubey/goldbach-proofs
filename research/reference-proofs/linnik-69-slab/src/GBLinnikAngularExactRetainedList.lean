import GBLinnikAngularExactRetainedBlocks
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii GBLinnikAngularSharedGrid GBLinnikAngularRotationFixed

def pairXY (tab : Array (ℤ×ℤ)) (q a : ℕ) (L : List (ℕ×ℕ)) : ℤ × ℤ :=
  ((L.map fun e => (e.2:ℤ)*(tab[a*e.1%q]!).1).sum,
   (L.map fun e => (e.2:ℤ)*(tab[a*e.1%q]!).2).sum)

theorem pairXY_eq (tab : Array (ℤ×ℤ)) (K q a : ℕ) (L : List (ℕ×ℕ))
    (hL : L.Nodup) (hB : L.toFinset.image Prod.fst = support K q)
    (hI : Set.InjOn Prod.fst (L.toFinset : Set (ℕ×ℕ)))
    (hW : ∀ e∈L, e.2=coeff K q e.1) :
    pairXY tab q a L = xyWith tab K q a := by
  let F := fun sel : (ℤ×ℤ) → ℤ =>
    fun e : ℕ×ℕ => (e.2:ℤ)*sel (tab[a*e.1%q]!)
  have hS (sel : (ℤ×ℤ)→ℤ) :
      (L.map (F sel)).sum = ∑ b∈support K q, (coeff K q b:ℤ)*sel (tab[a*b%q]!) := by
    rw [← List.sum_toFinset (F sel) hL,← hB,sum_image hI]
    apply sum_congr rfl
    intro e he
    unfold F
    rw [hW e (List.mem_toFinset.mp he)]
  unfold pairXY xyWith
  rw [exact_grouped tab K q a Prod.fst, exact_grouped tab K q a Prod.snd]
  exact Prod.ext (hS Prod.fst) (hS Prod.snd)

def pairRange (tab : Array (ℤ×ℤ)) (K d q : ℕ) (L : List (ℕ×ℕ)) (lo len : ℕ) : ℕ :=
  ((List.range' lo len).map fun a =>
    if q.Coprime a then rawEnv (pairXY tab q a L) K d q else 0).sum

theorem pairRange_eq (tab : Array (ℤ×ℤ)) (K d q : ℕ) (L : List (ℕ×ℕ))
    (hL : L.Nodup) (hB : L.toFinset.image Prod.fst = support K q)
    (hI : Set.InjOn Prod.fst (L.toFinset : Set (ℕ×ℕ))) (hW : ∀ e∈L, e.2=coeff K q e.1)
    (lo len : ℕ) :
    pairRange tab K d q L lo len =
      ∑ a∈(Ico lo (lo+len)).filter (fun a => q.Coprime a), rawEnv (xyWith tab K q a) K d q := by
  unfold pairRange
  rw [Finset.sum_filter]
  rw [← List.sum_toFinset _ (List.nodup_range' (s:=lo) (n:=len))]
  have hEq : (List.range' lo len).toFinset = Ico lo (lo+len) := by
    ext a
    simp only [List.mem_toFinset,List.mem_range',mem_Ico]
    constructor
    · rintro ⟨i,hi,rfl⟩; omega
    · intro h
      exact ⟨a-lo,by omega,by omega⟩
  rw [hEq]
  apply sum_congr rfl
  intro a _
  rw [pairXY_eq tab K q a L hL hB hI hW]

theorem list_charge_cap {K d q : ℕ} {w : ℤ×ℤ} {tab : Array (ℤ×ℤ)}
    (hw : approx q = w) (ht : rotationWith q w = tab)
    (L : List (ℕ×ℕ)) (hK : 4≤K) (hd : d≤12) (hq : 0<q)
    (hL : L.Nodup) (hB : L.toFinset.image Prod.fst = support K q)
    (hI : Set.InjOn Prod.fst (L.toFinset : Set (ℕ×ℕ))) (hW : ∀ e∈L, e.2=coeff K q e.1)
    (cap : ℕ) (hc : pairRange tab K d q L 0 q * 10^12 ≤ cap*chargeDen K q) :
    qCharge K d q ≤ (cap:ℚ)/10^12 := by
  rw [qCharge_cached hw,ht,chargeWith_as_raw _ _ _ _ hK hd]
  have hden : (0:ℚ)<(chargeDen K q:ℚ) := by
    apply Nat.cast_pos.mpr
    have h4 : 0<K-2 := by omega
    have hp : 0<q.totient := Nat.totient_pos.mpr hq
    unfold chargeDen denA denR denom
    have hs : 0<scale := by decide
    positivity
  rw [← show (chargeDen K q:ℚ) = 1000000*(denA K:ℚ)^12*(q.totient:ℚ)^2 by unfold chargeDen; push_cast; rfl]
  rw [div_le_div_iff₀ hden (by positivity)]
  rw [pairRange_eq tab K d q L hL hB hI hW 0 q] at hc
  simp only [zero_add,Nat.Ico_zero_eq_range] at hc
  change numerWith tab K d q * 10^12 ≤ cap * chargeDen K q at hc
  exact_mod_cast hc

end GBLinnikAngularExactRetained
