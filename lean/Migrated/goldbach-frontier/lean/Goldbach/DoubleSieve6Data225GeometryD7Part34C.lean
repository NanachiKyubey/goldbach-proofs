import Goldbach.DoubleSieve6Data225GeometryD7Part34CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part34CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk168 : List (ChamberPacket 6) := [geometryD7Chunk168Packet]

theorem geometryD7Chunk168_checked : geometryD7Chunk168.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk168_misc
    geometryD7Chunk168_vertices_all geometryD7Chunk168_planes_all geometryD7Chunk168_pairs_all geometryD7Chunk168_rows_all, rfl⟩

end Goldbach.DS6.Finite
