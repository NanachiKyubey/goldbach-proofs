import Goldbach.DoubleSieve6Data225GeometryD7Part32DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part32DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk159 : List (ChamberPacket 6) := [geometryD7Chunk159Packet]

theorem geometryD7Chunk159_checked : geometryD7Chunk159.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk159_misc
    geometryD7Chunk159_vertices_all geometryD7Chunk159_planes_all geometryD7Chunk159_pairs_all geometryD7Chunk159_rows_all, rfl⟩

end Goldbach.DS6.Finite
