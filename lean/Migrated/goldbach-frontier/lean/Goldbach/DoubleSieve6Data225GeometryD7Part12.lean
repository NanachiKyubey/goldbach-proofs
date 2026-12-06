import Goldbach.DoubleSieve6Data225GeometryD7Part12Cuts
import Goldbach.DoubleSieve6Data225GeometryD7Part12Volumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk056 : List (ChamberPacket 6) := [geometryD7Chunk056Packet]

theorem geometryD7Chunk056_checked : geometryD7Chunk056.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk056_misc
    geometryD7Chunk056_vertices_all geometryD7Chunk056_planes_all geometryD7Chunk056_pairs_all geometryD7Chunk056_rows_all, rfl⟩

end Goldbach.DS6.Finite
