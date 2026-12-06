import Goldbach.DoubleSieve6Data225GeometryD7Part36CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part36CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk179 : List (ChamberPacket 6) := [geometryD7Chunk179Packet]

theorem geometryD7Chunk179_checked : geometryD7Chunk179.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk179_misc
    geometryD7Chunk179_vertices_all geometryD7Chunk179_planes_all geometryD7Chunk179_pairs_all geometryD7Chunk179_rows_all, rfl⟩

end Goldbach.DS6.Finite
