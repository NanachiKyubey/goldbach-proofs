import Goldbach.DoubleSieve6Data225GeometryD6Part38ECuts
import Goldbach.DoubleSieve6Data225GeometryD6Part38EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk190 : List (ChamberPacket 5) := [geometryD6Chunk190Packet]

theorem geometryD6Chunk190_checked : geometryD6Chunk190.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk190_misc
    geometryD6Chunk190_vertices_all geometryD6Chunk190_planes_all geometryD6Chunk190_pairs_all geometryD6Chunk190_rows_all, rfl⟩

end Goldbach.DS6.Finite
