import Goldbach.DoubleSieve6Data225GeometryD7Part31DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part31DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk154 : List (ChamberPacket 6) := [geometryD7Chunk154Packet]

theorem geometryD7Chunk154_checked : geometryD7Chunk154.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk154_misc
    geometryD7Chunk154_vertices_all geometryD7Chunk154_planes_all geometryD7Chunk154_pairs_all geometryD7Chunk154_rows_all, rfl⟩

end Goldbach.DS6.Finite
