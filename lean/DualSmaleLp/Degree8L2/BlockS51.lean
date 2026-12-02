/-
  DualSmaleLp/Degree8L2/BlockS51.lean
  Assembler combining PSD proof and Gram shards for block `s51` (dim 63).
-/

import DualSmaleLp.Degree8L2.BlockS51DD
import DualSmaleLp.Degree8L2.BlockS51G0
import DualSmaleLp.Degree8L2.BlockS51G1

namespace DualSmaleLp
namespace Deg8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
private theorem sum_gshards_s51 :
    n8TreeIsZero (n8TreeAddList (n8NegList expected_s51) (n8TreeAddList gshard_s51_1 (n8TreeAddList gshard_s51_0 n8SeedTree))) = true := rfl

theorem block_s51_eval (w : Fin 7 → ℂ) :
    n8EvalGramRe w basis_s51 G_s51 = n8EvalListRe w expected_s51 := by
  have hfull : basis_s51.zip G_s51 = ((basis_s51.zip G_s51).drop 0).take 63 := by
    rw [List.drop_zero, ← zipLen_s51, List.take_length]
  have hsplit : (((basis_s51.zip G_s51).drop 0).take 63) = (((basis_s51.zip G_s51).drop 0).take 32) ++ (((basis_s51.zip G_s51).drop 32).take 31) := by
    symm
    rw [n8List_drop_take_append _ 0 32 63 (by omega) (by omega)]
  have hsum := n8EvalTreeRe_eq_evalListRe w _ expected_s51 sum_gshards_s51
  simp only [n8EvalTreeRe_addList, n8EvalTreeRe_eq_zero_of_isZero w n8SeedTree n8SeedTree_isZero, zero_add] at hsum
  change n8EvalListRe w gshard_s51_0 + n8EvalListRe w gshard_s51_1 = n8EvalListRe w expected_s51 at hsum
  unfold n8EvalGramRe
  rw [hfull, hsplit]
  simp only [n8EvalGramRowsRe_append]
  rw [block_s51_g0_eval w]
  rw [block_s51_g1_eval w]
  linarith

end Deg8
end DualSmaleLp
