import GBLinnikDir6ShortQuickData
import GBLinnikDir6ShortNatData73_0
import GBLinnikDir6ScalarNatLink

namespace GBLinnikDir6ShortCore
open GBLinnikPolygon.Batch GBLinnikShortDirection
open GBLinnikDir6.ScalarNat
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def npick73_0 : Array (Fin 4) := #[2,2,2,2,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1]
private theorem align73_0 : ∀ k : Fin 24,
    let s := Case73_0.rows[k.val]!
    s.U = momentCap 73 (npick73_0[k.val]!) ∧
    (128:ℚ)*s.x/s.y = tiltOf (npick73_0[k.val]!)*((73-2:ℕ):ℚ)*(certified73_0.layers[k.val]!.hs dir).c ∧
    (s.e:ℚ)/s.f = certified73_0.eps[k.val]! ∧ 0 < s.U := by decide +kernel

theorem quickNat73_0 (j : Fin 24) :
    FastScalarOK certified73_0 73 j.val (npick73_0[j.val]!) (momentCap 73 (npick73_0[j.val]!)) ∧
      0 < momentCap 73 (npick73_0[j.val]!) := by
  let s := Case73_0.rows[j.val]!
  have h : s.checked=true :=
    List.all_eq_true.mp Case73_0.checked j.val (List.mem_range.mpr j.isLt)
  have h0 : check s.U s.A s.x s.y s.e s.f=true := h
  obtain ⟨hU,hx,he,hu⟩ := align73_0 j
  change s.U=_ at hU
  change (128:ℚ)*s.x/s.y=_ at hx
  change (s.e:ℚ)/s.f=_ at he
  change 0<s.U at hu
  have hs := sound h0
  rw [hU,hx,he] at hs
  exact ⟨⟨s.A,he ▸ (by positivity : (0:ℚ)≤(s.e:ℚ)/s.f),hs⟩,hU ▸ hu⟩

end GBLinnikDir6ShortCore
