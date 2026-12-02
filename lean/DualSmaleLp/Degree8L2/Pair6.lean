/-
  DualSmaleLp/Degree8L2/Pair6.lean
  Assembler combining outer-slice shards for distinct-pair square #6 (`anti_33`).
-/

import DualSmaleLp.Degree8L2.Pair6C0
import DualSmaleLp.Degree8L2.Pair6C1
import DualSmaleLp.Degree8L2.Pair6C2
import DualSmaleLp.Degree8L2.Pair6C3

namespace DualSmaleLp
namespace Deg8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
private theorem sum_pshards_6 :
    n8TreeIsZero (n8TreeAddList (n8NegList expected_pair_6) (n8TreeAddList pshard_6_3 (n8TreeAddList pshard_6_2 (n8TreeAddList pshard_6_1 (n8TreeAddList pshard_6_0 n8SeedTree))))) = true := rfl

theorem pair_6_eval (w : Fin 7 → ℂ) :
    n8EvalPairSqR w pairTerms_6 = n8EvalListRe w expected_pair_6 := by
  have hfull : pairTerms_6 = (pairTerms_6.drop 0).take 248 := by
    rw [List.drop_zero, ← len_pair_6, List.take_length]
  have hsplit : ((pairTerms_6.drop 0).take 248) = ((pairTerms_6.drop 0).take 62) ++ ((pairTerms_6.drop 62).take 62) ++ ((pairTerms_6.drop 124).take 62) ++ ((pairTerms_6.drop 186).take 62) := by
    symm
    rw [n8List_drop_take_append _ 0 62 124 (by omega) (by omega), n8List_drop_take_append _ 0 124 186 (by omega) (by omega), n8List_drop_take_append _ 0 186 248 (by omega) (by omega)]
  have hsum := n8EvalTreeRe_eq_evalListRe w _ expected_pair_6 sum_pshards_6
  simp only [n8EvalTreeRe_addList, n8EvalTreeRe_eq_zero_of_isZero w n8SeedTree n8SeedTree_isZero, zero_add] at hsum
  change n8EvalListRe w pshard_6_0 + n8EvalListRe w pshard_6_1 + n8EvalListRe w pshard_6_2 + n8EvalListRe w pshard_6_3 = n8EvalListRe w expected_pair_6 at hsum
  have hL := congrArg (fun ts => n8EvalPairCrossRe w ts pairTerms_6) (hfull.trans hsplit)
  rw [← n8EvalPairCrossRe_self, hL]
  simp only [n8EvalPairCrossRe_append_left]
  rw [pair_6_c0_eval w]
  rw [pair_6_c1_eval w]
  rw [pair_6_c2_eval w]
  rw [pair_6_c3_eval w]
  linarith

end Deg8
end DualSmaleLp
