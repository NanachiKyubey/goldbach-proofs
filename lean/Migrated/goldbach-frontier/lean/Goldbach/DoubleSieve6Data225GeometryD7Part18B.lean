import Goldbach.DoubleSieve6Data225GeometryD7Part18BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part18BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk087 : List (ChamberPacket 6) := [geometryD7Chunk087Packet]

theorem geometryD7Chunk087_checked : geometryD7Chunk087.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk087_misc
    geometryD7Chunk087_vertices_all geometryD7Chunk087_planes_all geometryD7Chunk087_pairs_all geometryD7Chunk087_rows_all, rfl⟩

end Goldbach.DS6.Finite
