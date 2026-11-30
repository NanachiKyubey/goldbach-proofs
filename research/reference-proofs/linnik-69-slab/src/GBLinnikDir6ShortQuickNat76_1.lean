import GBLinnikDir6ShortQuickData
import GBLinnikDir6ShortNatData76_1
import GBLinnikDir6ScalarNatLink

namespace GBLinnikDir6ShortCore
open GBLinnikPolygon.Batch GBLinnikShortDirection
open GBLinnikDir6.ScalarNat
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def npick76_1 : Array (Fin 4) := #[2,2,2,2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1]
private theorem align76_1 : ∀ k : Fin 24,
    let s := Case76_1.rows[k.val]!
    s.U = momentCap 76 (npick76_1[k.val]!) ∧
    (128:ℚ)*s.x/s.y = tiltOf (npick76_1[k.val]!)*((76-2:ℕ):ℚ)*(certified76_1.layers[k.val]!.hs dir).c ∧
    (s.e:ℚ)/s.f = certified76_1.eps[k.val]! ∧ 0 < s.U := by decide +kernel

theorem quickNat76_1 (j : Fin 24) :
    FastScalarOK certified76_1 76 j.val (npick76_1[j.val]!) (momentCap 76 (npick76_1[j.val]!)) ∧
      0 < momentCap 76 (npick76_1[j.val]!) := by
  let s := Case76_1.rows[j.val]!
  have h : s.checked=true :=
    List.all_eq_true.mp Case76_1.checked j.val (List.mem_range.mpr j.isLt)
  have h0 : check s.U s.A s.x s.y s.e s.f=true := h
  obtain ⟨hU,hx,he,hu⟩ := align76_1 j
  change s.U=_ at hU
  change (128:ℚ)*s.x/s.y=_ at hx
  change (s.e:ℚ)/s.f=_ at he
  change 0<s.U at hu
  have hs := sound h0
  rw [hU,hx,he] at hs
  exact ⟨⟨s.A,he ▸ (by positivity : (0:ℚ)≤(s.e:ℚ)/s.f),hs⟩,hU ▸ hu⟩

end GBLinnikDir6ShortCore
