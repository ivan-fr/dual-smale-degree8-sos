/-
  DualSmaleLp/Degree8L2/Pair0.lean
  Assembler combining outer-slice shards for distinct-pair square #0 (`sym_33`).
-/

import DualSmaleLp.Degree8L2.Pair0C0
import DualSmaleLp.Degree8L2.Pair0C1
import DualSmaleLp.Degree8L2.Pair0C2
import DualSmaleLp.Degree8L2.Pair0C3

namespace DualSmaleLp
namespace Deg8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
private theorem sum_pshards_0 :
    n8TreeIsZero (n8TreeAddList (n8NegList expected_pair_0) (n8TreeAddList pshard_0_3 (n8TreeAddList pshard_0_2 (n8TreeAddList pshard_0_1 (n8TreeAddList pshard_0_0 n8SeedTree))))) = true := rfl

theorem pair_0_eval (w : Fin 7 → ℂ) :
    n8EvalPairSqR w pairTerms_0 = n8EvalListRe w expected_pair_0 := by
  have hfull : pairTerms_0 = (pairTerms_0.drop 0).take 320 := by
    rw [List.drop_zero, ← len_pair_0, List.take_length]
  have hsplit : ((pairTerms_0.drop 0).take 320) = ((pairTerms_0.drop 0).take 80) ++ ((pairTerms_0.drop 80).take 80) ++ ((pairTerms_0.drop 160).take 80) ++ ((pairTerms_0.drop 240).take 80) := by
    symm
    rw [n8List_drop_take_append _ 0 80 160 (by omega) (by omega), n8List_drop_take_append _ 0 160 240 (by omega) (by omega), n8List_drop_take_append _ 0 240 320 (by omega) (by omega)]
  have hsum := n8EvalTreeRe_eq_evalListRe w _ expected_pair_0 sum_pshards_0
  simp only [n8EvalTreeRe_addList, n8EvalTreeRe_eq_zero_of_isZero w n8SeedTree n8SeedTree_isZero, zero_add] at hsum
  change n8EvalListRe w pshard_0_0 + n8EvalListRe w pshard_0_1 + n8EvalListRe w pshard_0_2 + n8EvalListRe w pshard_0_3 = n8EvalListRe w expected_pair_0 at hsum
  have hL := congrArg (fun ts => n8EvalPairCrossRe w ts pairTerms_0) (hfull.trans hsplit)
  rw [← n8EvalPairCrossRe_self, hL]
  simp only [n8EvalPairCrossRe_append_left]
  rw [pair_0_c0_eval w]
  rw [pair_0_c1_eval w]
  rw [pair_0_c2_eval w]
  rw [pair_0_c3_eval w]
  linarith

end Deg8
end DualSmaleLp
