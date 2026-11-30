import GBLinnikDir6ShortQuickData
import GBLinnikDir6ShortNatData79_0
import GBLinnikDir6ScalarNatLink

namespace GBLinnikDir6ShortCore
open GBLinnikPolygon.Batch GBLinnikShortDirection
open GBLinnikDir6.ScalarNat
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def npick79_0 : Array (Fin 4) := #[3,2,2,2,2,2,2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
private theorem align79_0 : ∀ k : Fin 24,
    let s := Case79_0.rows[k.val]!
    s.U = momentCap 79 (npick79_0[k.val]!) ∧
    (128:ℚ)*s.x/s.y = tiltOf (npick79_0[k.val]!)*((79-2:ℕ):ℚ)*(certified79_0.layers[k.val]!.hs dir).c ∧
    (s.e:ℚ)/s.f = certified79_0.eps[k.val]! ∧ 0 < s.U := by decide +kernel

theorem quickNat79_0 (j : Fin 24) :
    FastScalarOK certified79_0 79 j.val (npick79_0[j.val]!) (momentCap 79 (npick79_0[j.val]!)) ∧
      0 < momentCap 79 (npick79_0[j.val]!) := by
  let s := Case79_0.rows[j.val]!
  have h : s.checked=true :=
    List.all_eq_true.mp Case79_0.checked j.val (List.mem_range.mpr j.isLt)
  have h0 : check s.U s.A s.x s.y s.e s.f=true := h
  obtain ⟨hU,hx,he,hu⟩ := align79_0 j
  change s.U=_ at hU
  change (128:ℚ)*s.x/s.y=_ at hx
  change (s.e:ℚ)/s.f=_ at he
  change 0<s.U at hu
  have hs := sound h0
  rw [hU,hx,he] at hs
  exact ⟨⟨s.A,he ▸ (by positivity : (0:ℚ)≤(s.e:ℚ)/s.f),hs⟩,hU ▸ hu⟩

end GBLinnikDir6ShortCore
