/-
  DualSmaleLp/Degree8L2/Pair1.lean
  Assembler combining outer-slice shards for distinct-pair square #1 (`sym_42`).
-/

import DualSmaleLp.Degree8L2.Pair1C0
import DualSmaleLp.Degree8L2.Pair1C1
import DualSmaleLp.Degree8L2.Pair1C2
import DualSmaleLp.Degree8L2.Pair1C3

namespace DualSmaleLp
namespace Deg8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
private theorem sum_pshards_1 :
    n8TreeIsZero (n8TreeAddList (n8NegList expected_pair_1) (n8TreeAddList pshard_1_3 (n8TreeAddList pshard_1_2 (n8TreeAddList pshard_1_1 (n8TreeAddList pshard_1_0 n8SeedTree))))) = true := rfl

theorem pair_1_eval (w : Fin 7 → ℂ) :
    n8EvalPairSqR w pairTerms_1 = n8EvalListRe w expected_pair_1 := by
  have hfull : pairTerms_1 = (pairTerms_1.drop 0).take 276 := by
    rw [List.drop_zero, ← len_pair_1, List.take_length]
  have hsplit : ((pairTerms_1.drop 0).take 276) = ((pairTerms_1.drop 0).take 69) ++ ((pairTerms_1.drop 69).take 69) ++ ((pairTerms_1.drop 138).take 69) ++ ((pairTerms_1.drop 207).take 69) := by
    symm
    rw [n8List_drop_take_append _ 0 69 138 (by omega) (by omega), n8List_drop_take_append _ 0 138 207 (by omega) (by omega), n8List_drop_take_append _ 0 207 276 (by omega) (by omega)]
  have hsum := n8EvalTreeRe_eq_evalListRe w _ expected_pair_1 sum_pshards_1
  simp only [n8EvalTreeRe_addList, n8EvalTreeRe_eq_zero_of_isZero w n8SeedTree n8SeedTree_isZero, zero_add] at hsum
  change n8EvalListRe w pshard_1_0 + n8EvalListRe w pshard_1_1 + n8EvalListRe w pshard_1_2 + n8EvalListRe w pshard_1_3 = n8EvalListRe w expected_pair_1 at hsum
  have hL := congrArg (fun ts => n8EvalPairCrossRe w ts pairTerms_1) (hfull.trans hsplit)
  rw [← n8EvalPairCrossRe_self, hL]
  simp only [n8EvalPairCrossRe_append_left]
  rw [pair_1_c0_eval w]
  rw [pair_1_c1_eval w]
  rw [pair_1_c2_eval w]
  rw [pair_1_c3_eval w]
  linarith

end Deg8
end DualSmaleLp
