import Goldbach.DoubleSieve6Data225GeometryD7Part27CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part27CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk133 : List (ChamberPacket 6) := [geometryD7Chunk133Packet]

theorem geometryD7Chunk133_checked : geometryD7Chunk133.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk133_misc
    geometryD7Chunk133_vertices_all geometryD7Chunk133_planes_all geometryD7Chunk133_pairs_all geometryD7Chunk133_rows_all, rfl⟩

end Goldbach.DS6.Finite
