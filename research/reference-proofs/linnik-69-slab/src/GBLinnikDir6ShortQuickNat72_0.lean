import GBLinnikDir6ShortQuickData
import GBLinnikDir6ShortNatData72_0
import GBLinnikDir6ScalarNatLink

namespace GBLinnikDir6ShortCore
open GBLinnikPolygon.Batch GBLinnikShortDirection
open GBLinnikDir6.ScalarNat
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def npick72_0 : Array (Fin 4) := #[2,2,2,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private theorem align72_0 : ∀ k : Fin 24,
    let s := Case72_0.rows[k.val]!
    s.U = momentCap 72 (npick72_0[k.val]!) ∧
    (128:ℚ)*s.x/s.y = tiltOf (npick72_0[k.val]!)*((72-2:ℕ):ℚ)*(certified72_0.layers[k.val]!.hs dir).c ∧
    (s.e:ℚ)/s.f = certified72_0.eps[k.val]! ∧ 0 < s.U := by decide +kernel

theorem quickNat72_0 (j : Fin 24) :
    FastScalarOK certified72_0 72 j.val (npick72_0[j.val]!) (momentCap 72 (npick72_0[j.val]!)) ∧
      0 < momentCap 72 (npick72_0[j.val]!) := by
  let s := Case72_0.rows[j.val]!
  have h : s.checked=true :=
    List.all_eq_true.mp Case72_0.checked j.val (List.mem_range.mpr j.isLt)
  have h0 : check s.U s.A s.x s.y s.e s.f=true := h
  obtain ⟨hU,hx,he,hu⟩ := align72_0 j
  change s.U=_ at hU
  change (128:ℚ)*s.x/s.y=_ at hx
  change (s.e:ℚ)/s.f=_ at he
  change 0<s.U at hu
  have hs := sound h0
  rw [hU,hx,he] at hs
  exact ⟨⟨s.A,he ▸ (by positivity : (0:ℚ)≤(s.e:ℚ)/s.f),hs⟩,hU ▸ hu⟩

end GBLinnikDir6ShortCore
