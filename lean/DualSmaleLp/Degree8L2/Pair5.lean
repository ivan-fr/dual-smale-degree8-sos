/-
  DualSmaleLp/Degree8L2/Pair5.lean
  Assembler combining outer-slice shards for distinct-pair square #5 (`sym_42`).
-/

import DualSmaleLp.Degree8L2.Pair5C0
import DualSmaleLp.Degree8L2.Pair5C1
import DualSmaleLp.Degree8L2.Pair5C2
import DualSmaleLp.Degree8L2.Pair5C3

namespace DualSmaleLp
namespace Deg8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
private theorem sum_pshards_5 :
    n8TreeIsZero (n8TreeAddList (n8NegList expected_pair_5) (n8TreeAddList pshard_5_3 (n8TreeAddList pshard_5_2 (n8TreeAddList pshard_5_1 (n8TreeAddList pshard_5_0 n8SeedTree))))) = true := rfl

theorem pair_5_eval (w : Fin 7 → ℂ) :
    n8EvalPairSqR w pairTerms_5 = n8EvalListRe w expected_pair_5 := by
  have hfull : pairTerms_5 = (pairTerms_5.drop 0).take 291 := by
    rw [List.drop_zero, ← len_pair_5, List.take_length]
  have hsplit : ((pairTerms_5.drop 0).take 291) = ((pairTerms_5.drop 0).take 73) ++ ((pairTerms_5.drop 73).take 73) ++ ((pairTerms_5.drop 146).take 73) ++ ((pairTerms_5.drop 219).take 72) := by
    symm
    rw [n8List_drop_take_append _ 0 73 146 (by omega) (by omega), n8List_drop_take_append _ 0 146 219 (by omega) (by omega), n8List_drop_take_append _ 0 219 291 (by omega) (by omega)]
  have hsum := n8EvalTreeRe_eq_evalListRe w _ expected_pair_5 sum_pshards_5
  simp only [n8EvalTreeRe_addList, n8EvalTreeRe_eq_zero_of_isZero w n8SeedTree n8SeedTree_isZero, zero_add] at hsum
  change n8EvalListRe w pshard_5_0 + n8EvalListRe w pshard_5_1 + n8EvalListRe w pshard_5_2 + n8EvalListRe w pshard_5_3 = n8EvalListRe w expected_pair_5 at hsum
  have hL := congrArg (fun ts => n8EvalPairCrossRe w ts pairTerms_5) (hfull.trans hsplit)
  rw [← n8EvalPairCrossRe_self, hL]
  simp only [n8EvalPairCrossRe_append_left]
  rw [pair_5_c0_eval w]
  rw [pair_5_c1_eval w]
  rw [pair_5_c2_eval w]
  rw [pair_5_c3_eval w]
  linarith

end Deg8
end DualSmaleLp
