import Goldbach.DoubleSieve6Data225GeometryD7Part40CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part40CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk200 : List (ChamberPacket 6) := [geometryD7Chunk200Packet]

theorem geometryD7Chunk200_checked : geometryD7Chunk200.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk200_misc
    geometryD7Chunk200_vertices_all geometryD7Chunk200_planes_all geometryD7Chunk200_pairs_all geometryD7Chunk200_rows_all, rfl⟩

end Goldbach.DS6.Finite
