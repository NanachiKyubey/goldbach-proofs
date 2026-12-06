import Goldbach.DoubleSieve6Data225GeometryD7Part26BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part26BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk127 : List (ChamberPacket 6) := [geometryD7Chunk127Packet]

theorem geometryD7Chunk127_checked : geometryD7Chunk127.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk127_misc
    geometryD7Chunk127_vertices_all geometryD7Chunk127_planes_all geometryD7Chunk127_pairs_all geometryD7Chunk127_rows_all, rfl⟩

end Goldbach.DS6.Finite
