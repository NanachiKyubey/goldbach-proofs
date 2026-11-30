import GBLinnikDir13Bridge

open MeasureTheory Set Finset
noncomputable section
namespace GBLinnikDir13
open GBLinnikTransfer GBLinnikGateFree
open GBLinnikDir14 (Grid coeffs coeffs_model phases)
open GBLinnikDir13Pure (pointWeight muDen lamDen startup count)
open GBLinnikPureDir7.Wide (natCmp)

structure PhaseRecipe where
  em1 : List ℕ
  em2 : List ℕ
  em3 : List ℕ
  body : List ℕ
  ep2 : List ℕ
  ep1 : List ℕ
  ep0 : List ℕ
  V : List ℕ
  muNum : ℕ
  lamNum : ℕ
  qFinal : ℕ
  beta : ℕ

def PhaseRecipe.pre (r : PhaseRecipe) : List (List ℕ) := [r.em1,r.em2,r.em3]
def PhaseRecipe.post (r : PhaseRecipe) : List (List ℕ) := [r.ep2,r.ep1,r.ep0]

def Fits (t : ℚ) (u : ℚ×ℚ) (W : List ℕ) : Prop :=
  ∀ j<count, pointWeight count t u.1 u.2 j≤W.getD j 0

structure PhaseOK (t : ℚ) (r : PhaseRecipe) : Prop where
  em1 : Fits t (1/3,-1/9) r.em1
  em2 : Fits t (2/3,-1/9) r.em2
  em3 : Fits t (1,-1/9) r.em3
  body : Fits t (1,0) r.body
  ep2 : Fits t (2/3,1/9) r.ep2
  ep1 : Fits t (1/3,1/9) r.ep1
  ep0 : Fits t (0,1/9) r.ep0
  len_pre : ∀ W∈r.pre,W.length=2048
  len_post : ∀ W∈r.post,W.length=2048
  len_body : r.body.length=2048
  len_V : r.V.length=2048
  start : natCmp muDen (r.muNum*scale^(startup+r.post.length))
      (listSchedule 10 (List.replicate startup r.body++r.post)) r.V=true
  eigen : natCmp lamDen (r.lamNum*scale) (listStep r.body r.V) r.V=true
  finalizer : (r.pre.foldr listStep r.V).sum≤r.qFinal*scale^r.pre.length*2048
  beta : r.muNum*r.qFinal≤muDen*r.beta

private theorem dominated_of_fits {t : ℚ} (ht : 0≤t) (ht' : t≤16) {u : ℚ×ℚ} {W : List ℕ}
    (h : 0≤u.1 ∧ u.1≤1 ∧ |u.2|≤1/9) (hW : Fits t u W) :
    GBLinnikSharedCW.OrbitDominated 10 (osc t u) (row (B:=10) W) := by
  apply osc_dominated (by decide) ht ht' h.1 h.2.1 h.2.2
  intro j
  rw [←pointWeight_eq]
  exact hW j.val j.isLt

theorem recipe_dominated {t : ℚ} (ht : 0≤t) (ht' : t≤16)
    {r : PhaseRecipe} (h : PhaseOK t r) (n : ℕ) :
    List.Forall₂ (GBLinnikSharedCW.OrbitDominated 10)
      ((phases n).map (osc t)) ((r.pre++List.replicate n r.body++r.post).map (row (B:=10))) := by
  have a := dominated_of_fits ht ht' (by norm_num) h.em1
  have b := dominated_of_fits ht ht' (by norm_num) h.em2
  have c := dominated_of_fits ht ht' (by norm_num) h.em3
  have d := dominated_of_fits ht ht' (by norm_num) h.body
  have e := dominated_of_fits ht ht' (by norm_num) h.ep2
  have f := dominated_of_fits ht ht' (by norm_num) h.ep1
  have g := dominated_of_fits ht ht' (by norm_num) h.ep0
  have inner (m : ℕ) :
    List.Forall₂ (GBLinnikSharedCW.OrbitDominated 10)
      ((List.replicate m ((1,0):ℚ×ℚ)++[(2/3,1/9),(1/3,1/9),(0,1/9)]).map (osc t))
      ((List.replicate m r.body++r.post).map (row (B:=10))) := by
    induction m with
    | zero => exact .cons e (.cons f (.cons g .nil))
    | succ m ih => exact .cons d ih
  exact .cons a (.cons b (.cons c (inner n)))

theorem moment_recipe {K : ℕ} (hK : 71≤K) (hK' : K≤139)
    {t : ℚ} (ht : 0≤t) (ht' : t≤16) {r : PhaseRecipe} (h : PhaseOK t r) :
    ∫ x in (0:ℝ)..1, orbitProduct (oscillators K t) x ≤
      ((r.lamNum:ℝ)/lamDen)^(K-41)*r.beta := by
  have n : K-41+startup=K-5 := by unfold startup; omega
  apply GBLinnikSharedCW.bounded_CW_of_nat (B:=10) (n:=K-41) (n0:=startup)
    _ r.pre r.post r.body r.V _ h.len_pre h.len_post h.len_body h.len_V
    r.muNum muDen r.lamNum lamDen r.qFinal r.beta (by decide) (by decide)
    h.start h.eigen h.finalizer h.beta
  rw [oscillators,coeffs_model hK hK',n]
  exact recipe_dominated ht ht' h _

#print axioms moment_recipe
end GBLinnikDir13
