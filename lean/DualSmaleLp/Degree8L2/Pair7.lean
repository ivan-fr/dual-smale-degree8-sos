/-
  DualSmaleLp/Degree8L2/Pair7.lean
  Assembler combining outer-slice shards for distinct-pair square #7 (`sym_51`).
-/

import DualSmaleLp.Degree8L2.Pair7C0
import DualSmaleLp.Degree8L2.Pair7C1
import DualSmaleLp.Degree8L2.Pair7C2
import DualSmaleLp.Degree8L2.Pair7C3

namespace DualSmaleLp
namespace Deg8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
private theorem sum_pshards_7 :
    n8TreeIsZero (n8TreeAddList (n8NegList expected_pair_7) (n8TreeAddList pshard_7_3 (n8TreeAddList pshard_7_2 (n8TreeAddList pshard_7_1 (n8TreeAddList pshard_7_0 n8SeedTree))))) = true := rfl

theorem pair_7_eval (w : Fin 7 → ℂ) :
    n8EvalPairSqR w pairTerms_7 = n8EvalListRe w expected_pair_7 := by
  have hfull : pairTerms_7 = (pairTerms_7.drop 0).take 179 := by
    rw [List.drop_zero, ← len_pair_7, List.take_length]
  have hsplit : ((pairTerms_7.drop 0).take 179) = ((pairTerms_7.drop 0).take 45) ++ ((pairTerms_7.drop 45).take 45) ++ ((pairTerms_7.drop 90).take 45) ++ ((pairTerms_7.drop 135).take 44) := by
    symm
    rw [n8List_drop_take_append _ 0 45 90 (by omega) (by omega), n8List_drop_take_append _ 0 90 135 (by omega) (by omega), n8List_drop_take_append _ 0 135 179 (by omega) (by omega)]
  have hsum := n8EvalTreeRe_eq_evalListRe w _ expected_pair_7 sum_pshards_7
  simp only [n8EvalTreeRe_addList, n8EvalTreeRe_eq_zero_of_isZero w n8SeedTree n8SeedTree_isZero, zero_add] at hsum
  change n8EvalListRe w pshard_7_0 + n8EvalListRe w pshard_7_1 + n8EvalListRe w pshard_7_2 + n8EvalListRe w pshard_7_3 = n8EvalListRe w expected_pair_7 at hsum
  have hL := congrArg (fun ts => n8EvalPairCrossRe w ts pairTerms_7) (hfull.trans hsplit)
  rw [← n8EvalPairCrossRe_self, hL]
  simp only [n8EvalPairCrossRe_append_left]
  rw [pair_7_c0_eval w]
  rw [pair_7_c1_eval w]
  rw [pair_7_c2_eval w]
  rw [pair_7_c3_eval w]
  linarith

end Deg8
end DualSmaleLp
