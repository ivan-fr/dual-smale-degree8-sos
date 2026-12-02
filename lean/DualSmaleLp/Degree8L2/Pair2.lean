/-
  DualSmaleLp/Degree8L2/Pair2.lean
  Assembler combining outer-slice shards for distinct-pair square #2 (`sym_42`).
-/

import DualSmaleLp.Degree8L2.Pair2C0
import DualSmaleLp.Degree8L2.Pair2C1
import DualSmaleLp.Degree8L2.Pair2C2
import DualSmaleLp.Degree8L2.Pair2C3

namespace DualSmaleLp
namespace Deg8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
private theorem sum_pshards_2 :
    n8TreeIsZero (n8TreeAddList (n8NegList expected_pair_2) (n8TreeAddList pshard_2_3 (n8TreeAddList pshard_2_2 (n8TreeAddList pshard_2_1 (n8TreeAddList pshard_2_0 n8SeedTree))))) = true := rfl

theorem pair_2_eval (w : Fin 7 → ℂ) :
    n8EvalPairSqR w pairTerms_2 = n8EvalListRe w expected_pair_2 := by
  have hfull : pairTerms_2 = (pairTerms_2.drop 0).take 288 := by
    rw [List.drop_zero, ← len_pair_2, List.take_length]
  have hsplit : ((pairTerms_2.drop 0).take 288) = ((pairTerms_2.drop 0).take 72) ++ ((pairTerms_2.drop 72).take 72) ++ ((pairTerms_2.drop 144).take 72) ++ ((pairTerms_2.drop 216).take 72) := by
    symm
    rw [n8List_drop_take_append _ 0 72 144 (by omega) (by omega), n8List_drop_take_append _ 0 144 216 (by omega) (by omega), n8List_drop_take_append _ 0 216 288 (by omega) (by omega)]
  have hsum := n8EvalTreeRe_eq_evalListRe w _ expected_pair_2 sum_pshards_2
  simp only [n8EvalTreeRe_addList, n8EvalTreeRe_eq_zero_of_isZero w n8SeedTree n8SeedTree_isZero, zero_add] at hsum
  change n8EvalListRe w pshard_2_0 + n8EvalListRe w pshard_2_1 + n8EvalListRe w pshard_2_2 + n8EvalListRe w pshard_2_3 = n8EvalListRe w expected_pair_2 at hsum
  have hL := congrArg (fun ts => n8EvalPairCrossRe w ts pairTerms_2) (hfull.trans hsplit)
  rw [← n8EvalPairCrossRe_self, hL]
  simp only [n8EvalPairCrossRe_append_left]
  rw [pair_2_c0_eval w]
  rw [pair_2_c1_eval w]
  rw [pair_2_c2_eval w]
  rw [pair_2_c3_eval w]
  linarith

end Deg8
end DualSmaleLp
