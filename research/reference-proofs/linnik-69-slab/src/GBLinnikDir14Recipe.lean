import GBLinnikDir14CWLoad
open Finset
namespace GBLinnikDir14
open GBLinnikTransfer GBLinnikGateFree
open GBLinnikPureDir7.Wide (natCmp)

structure Recipe where
  em1 : List ℕ
  em2 : List ℕ
  em3 : List ℕ
  body : List ℕ
  ep2 : List ℕ
  ep1 : List ℕ
  ep0 : List ℕ
  V : List ℕ
  muN : ℕ
  muD : ℕ
  lamN : ℕ
  lamD : ℕ
  Q : ℕ
  beta : ℕ

def Recipe.pre (r : Recipe) : List (List ℕ) := [r.em1,r.em2,r.em3]
def Recipe.post (r : Recipe) : List (List ℕ) := [r.ep2,r.ep1,r.ep0]

structure RecipeOK (B : ℕ) (t : ℚ) (r : Recipe) : Prop where
  em1 : weightCert B t (1/3,-1/9) r.em1
  em2 : weightCert B t (2/3,-1/9) r.em2
  em3 : weightCert B t (1,-1/9) r.em3
  body : weightCert B t (1,0) r.body
  ep2 : weightCert B t (2/3,1/9) r.ep2
  ep1 : weightCert B t (1/3,1/9) r.ep1
  ep0 : weightCert B t (0,1/9) r.ep0
  lenV : r.V.length=2^(B+1)
  mu_pos : 0<r.muD
  lam_pos : 0<r.lamD
  start : natCmp r.muD (r.muN*scale^(24+3))
    (listSchedule B (List.replicate 24 r.body++r.post)) r.V=true
  eigen : natCmp r.lamD (r.lamN*scale) (listStep r.body r.V) r.V=true
  finalizer : (r.pre.foldr listStep r.V).sum≤r.Q*scale^3*2^(B+1)
  beta : r.muN*r.Q≤r.muD*r.beta

def phases (n : ℕ) : List (ℚ×ℚ) :=
  [(1/3,-1/9),(2/3,-1/9),(1,-1/9)] ++ List.replicate n (1,0) ++
    [(2/3,1/9),(1/3,1/9),(0,1/9)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coeffs_model {K : ℕ} (hK : 71≤K) (hK' : K≤139) :
    coeffs K = phases (K-5) := by
  have h : ∀ j : Fin 69, coeffs (71+j.val)=phases (71+j.val-5) := by decide +kernel
  have hl : 71+(K-71)=K := by omega
  have hh := h ⟨K-71,by omega⟩
  simpa only [hl] using hh

theorem recipe_bound {B K : ℕ} {t : ℚ} {r : Recipe}
    (hB : 2<2^(B+1)) (ht : 0≤t) (ht' : t≤16)
    (hK : 71≤K) (hK' : K≤139) (h : RecipeOK B t r) :
    ∫ x in (0:ℝ)..1, orbitProduct (oscillators K t) x ≤ ((r.lamN:ℝ)/r.lamD)^(K-29)*r.beta := by
  have hl : K-29+24=K-5 := by omega
  apply bounded_CW_of_nat (n0:=24) hB ht ht' r.pre r.post r.body r.V _ _ _ h.body.2.1 h.lenV
    _ _ _ _ _ _ h.mu_pos h.lam_pos _ h.eigen _ h.beta
  · rw [coeffs_model hK hK', hl]
    have hi (n : ℕ) : List.Forall₂ (weightCert B t)
       (List.replicate n (1,0) ++ [(2/3,1/9),(1/3,1/9),(0,1/9)])
       (List.replicate n r.body ++ r.post) := by
      induction n with
      | zero => exact .cons h.ep2 (.cons h.ep1 (.cons h.ep0 .nil))
      | succ n ih => exact .cons h.body ih
    exact .cons h.em1 (.cons h.em2 (.cons h.em3 (hi (K-5))))
  · intro w hw
    simp only [Recipe.pre,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact h.em1.2.1
    · exact h.em2.2.1
    · exact h.em3.2.1
  · intro w hw
    simp only [Recipe.post,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact h.ep2.2.1
    · exact h.ep1.2.1
    · exact h.ep0.2.1
  · exact h.start
  · exact h.finalizer

theorem cap_of_pow {l d beta U n : ℕ} (hd : 0<d) (h : beta*l^n≤U*d^n) :
    ((l:ℝ)/d)^n*beta ≤ U := by
  rw [div_pow,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  have h' : (((beta*l^n:ℕ):ℝ)) ≤ (((U*d^n:ℕ):ℝ)) := by exact_mod_cast h
  push_cast at h'
  simpa only [mul_comm] using h'

end GBLinnikDir14
#print axioms GBLinnikDir14.recipe_bound
