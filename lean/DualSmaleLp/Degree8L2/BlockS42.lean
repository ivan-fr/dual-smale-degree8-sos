/-
  DualSmaleLp/Degree8L2/BlockS42.lean
  Assembler combining PSD proof and Gram shards for block `s42` (dim 97).
-/

import DualSmaleLp.Degree8L2.BlockS42DD
import DualSmaleLp.Degree8L2.BlockS42G0
import DualSmaleLp.Degree8L2.BlockS42G1
import DualSmaleLp.Degree8L2.BlockS42G2
import DualSmaleLp.Degree8L2.BlockS42G3

namespace DualSmaleLp
namespace Deg8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
private theorem sum_gshards_s42 :
    n8TreeIsZero (n8TreeAddList (n8NegList expected_s42) (n8TreeAddList gshard_s42_3 (n8TreeAddList gshard_s42_2 (n8TreeAddList gshard_s42_1 (n8TreeAddList gshard_s42_0 n8SeedTree))))) = true := rfl

theorem block_s42_eval (w : Fin 7 → ℂ) :
    n8EvalGramRe w basis_s42 G_s42 = n8EvalListRe w expected_s42 := by
  have hfull : basis_s42.zip G_s42 = ((basis_s42.zip G_s42).drop 0).take 97 := by
    rw [List.drop_zero, ← zipLen_s42, List.take_length]
  have hsplit : (((basis_s42.zip G_s42).drop 0).take 97) = (((basis_s42.zip G_s42).drop 0).take 25) ++ (((basis_s42.zip G_s42).drop 25).take 25) ++ (((basis_s42.zip G_s42).drop 50).take 25) ++ (((basis_s42.zip G_s42).drop 75).take 22) := by
    symm
    rw [n8List_drop_take_append _ 0 25 50 (by omega) (by omega), n8List_drop_take_append _ 0 50 75 (by omega) (by omega), n8List_drop_take_append _ 0 75 97 (by omega) (by omega)]
  have hsum := n8EvalTreeRe_eq_evalListRe w _ expected_s42 sum_gshards_s42
  simp only [n8EvalTreeRe_addList, n8EvalTreeRe_eq_zero_of_isZero w n8SeedTree n8SeedTree_isZero, zero_add] at hsum
  change n8EvalListRe w gshard_s42_0 + n8EvalListRe w gshard_s42_1 + n8EvalListRe w gshard_s42_2 + n8EvalListRe w gshard_s42_3 = n8EvalListRe w expected_s42 at hsum
  unfold n8EvalGramRe
  rw [hfull, hsplit]
  simp only [n8EvalGramRowsRe_append]
  rw [block_s42_g0_eval w]
  rw [block_s42_g1_eval w]
  rw [block_s42_g2_eval w]
  rw [block_s42_g3_eval w]
  linarith

end Deg8
end DualSmaleLp
