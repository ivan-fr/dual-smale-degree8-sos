/-
  DualSmaleLp/Degree8L2/BlockS33e.lean
  Assembler combining PSD proof and Gram shards for block `s33e` (dim 63).
-/

import DualSmaleLp.Degree8L2.BlockS33eDD
import DualSmaleLp.Degree8L2.BlockS33eG0
import DualSmaleLp.Degree8L2.BlockS33eG1
import DualSmaleLp.Degree8L2.BlockS33eG2

namespace DualSmaleLp
namespace Deg8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
private theorem sum_gshards_s33e :
    n8TreeIsZero (n8TreeAddList (n8NegList expected_s33e) (n8TreeAddList gshard_s33e_2 (n8TreeAddList gshard_s33e_1 (n8TreeAddList gshard_s33e_0 n8SeedTree)))) = true := rfl

theorem block_s33e_eval (w : Fin 7 → ℂ) :
    n8EvalGramRe w basis_s33e G_s33e = n8EvalListRe w expected_s33e := by
  have hfull : basis_s33e.zip G_s33e = ((basis_s33e.zip G_s33e).drop 0).take 63 := by
    rw [List.drop_zero, ← zipLen_s33e, List.take_length]
  have hsplit : (((basis_s33e.zip G_s33e).drop 0).take 63) = (((basis_s33e.zip G_s33e).drop 0).take 21) ++ (((basis_s33e.zip G_s33e).drop 21).take 21) ++ (((basis_s33e.zip G_s33e).drop 42).take 21) := by
    symm
    rw [n8List_drop_take_append _ 0 21 42 (by omega) (by omega), n8List_drop_take_append _ 0 42 63 (by omega) (by omega)]
  have hsum := n8EvalTreeRe_eq_evalListRe w _ expected_s33e sum_gshards_s33e
  simp only [n8EvalTreeRe_addList, n8EvalTreeRe_eq_zero_of_isZero w n8SeedTree n8SeedTree_isZero, zero_add] at hsum
  change n8EvalListRe w gshard_s33e_0 + n8EvalListRe w gshard_s33e_1 + n8EvalListRe w gshard_s33e_2 = n8EvalListRe w expected_s33e at hsum
  unfold n8EvalGramRe
  rw [hfull, hsplit]
  simp only [n8EvalGramRowsRe_append]
  rw [block_s33e_g0_eval w]
  rw [block_s33e_g1_eval w]
  rw [block_s33e_g2_eval w]
  linarith

end Deg8
end DualSmaleLp
