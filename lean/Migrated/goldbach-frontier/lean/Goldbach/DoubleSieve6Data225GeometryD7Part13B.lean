import Goldbach.DoubleSieve6Data225GeometryD7Part13BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part13BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk063 : List (ChamberPacket 6) := [geometryD7Chunk063Packet]

theorem geometryD7Chunk063_checked : geometryD7Chunk063.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk063_misc
    geometryD7Chunk063_vertices_all geometryD7Chunk063_planes_all geometryD7Chunk063_pairs_all geometryD7Chunk063_rows_all, rfl⟩

end Goldbach.DS6.Finite
