import Goldbach.DoubleSieve6Data225GeometryD7Part38ECuts
import Goldbach.DoubleSieve6Data225GeometryD7Part38EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk190 : List (ChamberPacket 6) := [geometryD7Chunk190Packet]

theorem geometryD7Chunk190_checked : geometryD7Chunk190.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk190_misc
    geometryD7Chunk190_vertices_all geometryD7Chunk190_planes_all geometryD7Chunk190_pairs_all geometryD7Chunk190_rows_all, rfl⟩

end Goldbach.DS6.Finite
