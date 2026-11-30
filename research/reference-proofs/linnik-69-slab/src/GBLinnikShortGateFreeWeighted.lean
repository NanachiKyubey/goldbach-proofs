import GBLinnikShortGateFreeCommon

namespace GBLinnikShortDirection
open GBLinnikPureDir7 GBLinnikWeilExpCertificate

theorem weighted_coefficient_of_rational (m a e s W : ℕ) (ε z x : ℚ)
    (hε : 0≤ε) (he : (e:ℚ)/10^45 ≤ ε*rateQ^s)
    (hz : x+(7/20:ℚ)*(s:ℚ)≤z)
    (hx : 0≤x) (hA : (a:ℚ)/10^8 ≤ qSum (x/128) 24)
    (hm : (m*1411)*((10^8:ℕ)^128)*(10^45:ℕ) ≤ a^128*e*W) :
    (m:ℝ)*Real.exp (-(z:ℝ)) ≤ (ε:ℝ)*((W:ℝ)/1411) := by
  have hE : ((e*W:ℕ):ℚ)/10^45 ≤ (ε*(W:ℚ))*rateQ^s := by
    push_cast
    convert mul_le_mul_of_nonneg_right he (by positivity : (0:ℚ)≤W) using 1 <;> ring
  have h := coefficient_of_rational m a (e*W) s (ε*W) z x (by positivity) hE hz hx hA
    (by simpa only [mul_assoc] using hm)
  push_cast at h
  refine h.trans_eq ?_
  ring

end GBLinnikShortDirection

open Set MeasureTheory GBLinnikPolygon.Batch GBLinnikSlabs GBLinnikGateFree GBLinnikTransfer
open GBLinnikWeilExpCertificate GBLinnikPureDir7
namespace GBLinnikShortDirection
abbrev packetBoundsWeighted (W : ℕ) (U : ℕ → ℕ) (p : Fin 40 → ScalarPacket) (i : Fin 40) : Prop :=
  0 ≤ (p i).x ∧ ((p i).a:ℚ)/10^8 ≤ qSum ((p i).x/128) 24 ∧
    (U (shortL i-71)*1411)*(10^8:ℕ)^128*10^45 ≤ (p i).a^128*(p i).e*W


theorem coefficientW {W : ℕ} {dir : Fin 28} {t : ℚ} {p : Fin 40 → ScalarPacket} {U : ℕ → ℕ}
    (hprob : probabilityWeight dir = ((W:ℝ)/1411))
    (i : Fin 40) (j : Fin 24) (hrows : packetRows dir t p i)
    (hnum : packetBoundsWeighted W U p i) :
    (U (shortL i-71):ℝ)*Real.exp (-((t:ℝ)*((shortL i-2:ℕ):ℝ)*((shortLayer i j.val).hs dir).real.c)) ≤
      (shortEps i j.val:ℝ)*probabilityWeight dir := by
  rw [hprob]
  obtain ⟨he0,he,hz⟩ := hrows j
  obtain ⟨hx,ha,hm⟩ := hnum
  have h := weighted_coefficient_of_rational (U (shortL i-71)) (p i).a (p i).e (j.val+4) W _ _ (p i).x he0 he hz hx ha hm
  push_cast at h
  exact h

theorem actual_short_weighted {W : ℕ} {dir : Fin 28} {t u v : ℚ} {U : ℕ → ℕ} {p : Fin 40 → ScalarPacket}
    (hp : 0<t) (hprob : probabilityWeight dir = ((W:ℝ)/1411))
    (hPhase : ∀ k : Fin 15, coeffs t (67+k.val) =
      List.ofFn (fun j : Fin (71+k.val) => t*wfQ (71+k.val) (j.val+1)))
    (hm : ∀ k : Fin 15, GBLinnikGateFree.moment u v t (67+k.val) ≤ (U k.val:ℝ))
    (hr : ∀ i : Fin 40, packetRows dir t p i) (hc : ∀ i : Fin 40, packetBoundsWeighted W U p i)
    (ha : ∀ r : Layer, (r.hs dir).real.a = (u:ℝ))
    (hb : ∀ r : Layer, (r.hs dir).real.b = (v:ℝ))
    (N : ℕ) (i : Fin 40) (hN : slab N = shortL i) (j : Fin 24) (A : ℝ) (M : Set ℝ) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (shortLayer i j.val) dir)).toReal ≤
      (shortEps i j.val:ℝ)*probabilityWeight dir := by
  obtain ⟨hlo,hhi,_⟩ := shortGeometry i
  let k : Fin 15 := ⟨shortL i-71,by omega⟩
  have hL : 71+k.val = shortL i := by dsimp [k]; omega
  have h4 : 4 ≤ shortL i := by omega
  have htp : (0:ℝ)< (t:ℝ)*((shortL i-2:ℕ):ℝ) := by
    exact mul_pos (by exact_mod_cast hp) (by exact_mod_cast (show 0<shortL i-2 by omega))
  apply direction_probability_of_moment _ _ _ _ _ _ _ _ htp
  · have hh := actual_minor_moment u v t dir (hPhase k) N (hN.trans hL.symm) (by omega)
      (shortLayer i j.val) A M (ha _) (hb _) (hm k)
    simpa only [hL] using hh
  · simpa only [neg_mul] using coefficientW hprob i j (hr i) (hc i)

end GBLinnikShortDirection
