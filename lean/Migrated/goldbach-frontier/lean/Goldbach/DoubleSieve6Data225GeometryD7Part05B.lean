import Goldbach.DoubleSieve6Data225GeometryD7Part05BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part05BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk022 : List (ChamberPacket 6) := [geometryD7Chunk022Packet]

theorem geometryD7Chunk022_checked : geometryD7Chunk022.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk022_misc
    geometryD7Chunk022_vertices_all geometryD7Chunk022_planes_all geometryD7Chunk022_pairs_all geometryD7Chunk022_rows_all, rfl⟩

end Goldbach.DS6.Finite
