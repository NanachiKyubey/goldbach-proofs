import GBLinnikAngularExactRetainedCoreQ31
import GBLinnikAngularExactRetainedCorePure
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii GBLinnikAngularSharedGrid GBLinnikAngularRotationFixed

local notation "Pcoeff" => GBLinnikAngularExactRetainedCorePure.coeff
local notation "Pres" => GBLinnikAngularExactRetainedCorePure.res
local notation "Pcheck" => GBLinnikAngularExactRetainedCorePure.coeffOk
local notation "Ptab" => GBLinnikAngularExactRetainedCorePure.okAll
local notation "PokAt" => GBLinnikAngularExactRetainedCorePure.okAt
local notation "Prad" => GBLinnikAngularExactRetainedCorePure.radOk
local notation "Pnum" => GBLinnikAngularExactRetainedCorePure.num
local notation "Pden" => GBLinnikAngularExactRetainedCorePure.den
local notation "Pxy" => GBLinnikAngularExactRetainedCorePure.xy
local notation "Praw" => GBLinnikAngularExactRetainedCorePure.raw

private theorem pure_coeff_eq (K q b : ℕ) : Pcoeff K q b=coeff K q b := by
  unfold GBLinnikAngularExactRetainedCorePure.coeff coeff
  rw [sum_filter,←List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  rfl

private theorem fst_inj_of_map_nodup {L : List (ℕ×ℕ)} (h : (L.map Prod.fst).Nodup) :
    ∀ x∈L, ∀ y∈L, x.1=y.1 → x=y := by
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [List.map_cons,List.nodup_cons] at h
    intro x hx y hy he
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · rfl
    · exact False.elim (h.1 (he ▸ List.mem_map.mpr ⟨y,hy,rfl⟩))
    · exact False.elim (h.1 (he ▸ List.mem_map.mpr ⟨x,hx,rfl⟩))
    · exact ih h.2 x hx y hy he

private theorem pure_coeff_helpers (K q : ℕ) (L : List (ℕ×ℕ)) (h : Pcheck K q L = true) :
    L.Nodup ∧ L.toFinset.image Prod.fst=support K q ∧
    Set.InjOn Prod.fst (L.toFinset : Set (ℕ×ℕ)) ∧ (∀ e∈L, e.2=coeff K q e.1) := by
  unfold GBLinnikAngularExactRetainedCorePure.coeffOk at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at h
  obtain ⟨⟨hN,hA⟩,hB⟩ := h
  refine ⟨hN.of_map, ?_, ?_, ?_⟩
  · ext b
    unfold support
    rw [←List.toFinset_range]
    simp only [mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨e,he,hab⟩
      have ht := (hB e he).1
      rw [hab] at ht
      exact List.mem_map.mp ht
    · rintro ⟨i,hi,hb⟩
      have ht := hA i hi
      rw [show Pres q i=residue q i from rfl,hb] at ht
      exact List.mem_map.mp ht
  · intro x hx y hy hxy
    exact fst_inj_of_map_nodup hN x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) hxy
  · intro e he
    exact (hB e he).2.trans (pure_coeff_eq K q e.1)

private theorem pure_num_eq (tab : Array (ℤ×ℤ)) (K d q : ℕ) (L P : List (ℕ×ℕ))
    (hP : Ptab tab K q L P=true) :
    pairRange tab K d q L 0 P.length = Pnum K d q P := by
  unfold pairRange GBLinnikAngularExactRetainedCorePure.num
  rw [←List.zipIdx_map_snd 0 P,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  change (if q.Coprime e.2 then rawEnv (pairXY tab q e.2 L) K d q else 0) =
    if q.Coprime e.2 then Praw K d q e.1 else 0
  by_cases h : q.Coprime e.2
  · simp only [if_pos h]
    have hh : PokAt tab K q L e.2 e.1=true := List.all_eq_true.mp hP e he
    unfold GBLinnikAngularExactRetainedCorePure.okAt at hh
    rw [if_pos (show Nat.gcd q e.2=1 from h)] at hh
    simp only [Bool.and_eq_true] at hh
    obtain ⟨hr,hz⟩ := hh
    exact rawGiven_eq _ _ _ _ _ _ (of_decide_eq_true hr) (of_decide_eq_true hz)
  · simp only [if_neg h]

theorem charge_from_pure_cert {K d q f cap : ℕ} {w : ℤ×ℤ} {tab : Array (ℤ×ℤ)}
    (hw : approx q=w) (ht : rotationWith q w=tab) (hp : q.totient=f)
    (L P : List (ℕ×ℕ)) (hK : 4≤K) (hd : d≤12) (hq : 0<q)
    (h : GBLinnikAngularExactRetainedCorePure.cert K d q f cap tab L P) :
    qCharge K d q ≤ (cap:ℚ)/10^12 := by
  obtain ⟨hc,hlen,hok,hu⟩ := h
  obtain ⟨hL,hB,hI,hW⟩ := pure_coeff_helpers K q L hc
  apply list_charge_cap hw ht L hK hd hq hL hB hI hW
  have hEq := congrArg (pairRange tab K d q L 0) hlen
  rw [←hEq,pure_num_eq tab K d q L P hok]
  have hD : chargeDen K q=Pden K f := by
    unfold chargeDen GBLinnikAngularExactRetainedCorePure.den
    rw [hp]
    rfl
  rwa [hD]

end GBLinnikAngularExactRetained
#print axioms GBLinnikAngularExactRetained.charge_from_pure_cert
