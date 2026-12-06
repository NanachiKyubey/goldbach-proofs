import Goldbach.DoubleSieve6Data225GeometryD6Part41BCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part41BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk202 : List (ChamberPacket 5) := [geometryD6Chunk202Packet]

theorem geometryD6Chunk202_checked : geometryD6Chunk202.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk202_misc
    geometryD6Chunk202_vertices_all geometryD6Chunk202_planes_all geometryD6Chunk202_pairs_all geometryD6Chunk202_rows_all, rfl⟩

end Goldbach.DS6.Finite
