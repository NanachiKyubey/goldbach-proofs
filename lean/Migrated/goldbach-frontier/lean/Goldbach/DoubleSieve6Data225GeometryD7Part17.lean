import Goldbach.DoubleSieve6Data225GeometryD7Part17Cuts
import Goldbach.DoubleSieve6Data225GeometryD7Part17Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk081 : List (ChamberPacket 6) := [geometryD7Chunk081Packet]

theorem geometryD7Chunk081_checked : geometryD7Chunk081.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk081_misc
    geometryD7Chunk081_vertices_all geometryD7Chunk081_planes_all geometryD7Chunk081_pairs_all geometryD7Chunk081_rows_all, rfl⟩

end Goldbach.DS6.Finite
