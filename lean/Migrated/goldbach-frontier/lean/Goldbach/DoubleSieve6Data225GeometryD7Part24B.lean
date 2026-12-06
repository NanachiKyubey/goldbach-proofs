import Goldbach.DoubleSieve6Data225GeometryD7Part24BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part24BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk117 : List (ChamberPacket 6) := [geometryD7Chunk117Packet]

theorem geometryD7Chunk117_checked : geometryD7Chunk117.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk117_misc
    geometryD7Chunk117_vertices_all geometryD7Chunk117_planes_all geometryD7Chunk117_pairs_all geometryD7Chunk117_rows_all, rfl⟩

end Goldbach.DS6.Finite
