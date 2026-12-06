import Goldbach.DoubleSieve6Data225GeometryD7Part08BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part08BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk037 : List (ChamberPacket 6) := [geometryD7Chunk037Packet]

theorem geometryD7Chunk037_checked : geometryD7Chunk037.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk037_misc
    geometryD7Chunk037_vertices_all geometryD7Chunk037_planes_all geometryD7Chunk037_pairs_all geometryD7Chunk037_rows_all, rfl⟩

end Goldbach.DS6.Finite
