/-
  DualSmaleLp/Degree8L2/Pair3.lean
  Assembler combining outer-slice shards for distinct-pair square #3 (`anti_33`).
-/

import DualSmaleLp.Degree8L2.Pair3C0
import DualSmaleLp.Degree8L2.Pair3C1
import DualSmaleLp.Degree8L2.Pair3C2
import DualSmaleLp.Degree8L2.Pair3C3

namespace DualSmaleLp
namespace Deg8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
private theorem sum_pshards_3 :
    n8TreeIsZero (n8TreeAddList (n8NegList expected_pair_3) (n8TreeAddList pshard_3_3 (n8TreeAddList pshard_3_2 (n8TreeAddList pshard_3_1 (n8TreeAddList pshard_3_0 n8SeedTree))))) = true := rfl

theorem pair_3_eval (w : Fin 7 → ℂ) :
    n8EvalPairSqR w pairTerms_3 = n8EvalListRe w expected_pair_3 := by
  have hfull : pairTerms_3 = (pairTerms_3.drop 0).take 252 := by
    rw [List.drop_zero, ← len_pair_3, List.take_length]
  have hsplit : ((pairTerms_3.drop 0).take 252) = ((pairTerms_3.drop 0).take 63) ++ ((pairTerms_3.drop 63).take 63) ++ ((pairTerms_3.drop 126).take 63) ++ ((pairTerms_3.drop 189).take 63) := by
    symm
    rw [n8List_drop_take_append _ 0 63 126 (by omega) (by omega), n8List_drop_take_append _ 0 126 189 (by omega) (by omega), n8List_drop_take_append _ 0 189 252 (by omega) (by omega)]
  have hsum := n8EvalTreeRe_eq_evalListRe w _ expected_pair_3 sum_pshards_3
  simp only [n8EvalTreeRe_addList, n8EvalTreeRe_eq_zero_of_isZero w n8SeedTree n8SeedTree_isZero, zero_add] at hsum
  change n8EvalListRe w pshard_3_0 + n8EvalListRe w pshard_3_1 + n8EvalListRe w pshard_3_2 + n8EvalListRe w pshard_3_3 = n8EvalListRe w expected_pair_3 at hsum
  have hL := congrArg (fun ts => n8EvalPairCrossRe w ts pairTerms_3) (hfull.trans hsplit)
  rw [← n8EvalPairCrossRe_self, hL]
  simp only [n8EvalPairCrossRe_append_left]
  rw [pair_3_c0_eval w]
  rw [pair_3_c1_eval w]
  rw [pair_3_c2_eval w]
  rw [pair_3_c3_eval w]
  linarith

end Deg8
end DualSmaleLp
