import Goldbach.DoubleSieve6Data225GeometryD7Part05DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part05DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk024 : List (ChamberPacket 6) := [geometryD7Chunk024Packet]

theorem geometryD7Chunk024_checked : geometryD7Chunk024.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk024_misc
    geometryD7Chunk024_vertices_all geometryD7Chunk024_planes_all geometryD7Chunk024_pairs_all geometryD7Chunk024_rows_all, rfl⟩

end Goldbach.DS6.Finite
