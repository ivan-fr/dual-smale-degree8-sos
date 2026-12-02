/-
  DualSmaleLp/Degree8L2/Pair4.lean
  Assembler combining outer-slice shards for distinct-pair square #4 (`sym_33`).
-/

import DualSmaleLp.Degree8L2.Pair4C0
import DualSmaleLp.Degree8L2.Pair4C1
import DualSmaleLp.Degree8L2.Pair4C2
import DualSmaleLp.Degree8L2.Pair4C3

namespace DualSmaleLp
namespace Deg8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
private theorem sum_pshards_4 :
    n8TreeIsZero (n8TreeAddList (n8NegList expected_pair_4) (n8TreeAddList pshard_4_3 (n8TreeAddList pshard_4_2 (n8TreeAddList pshard_4_1 (n8TreeAddList pshard_4_0 n8SeedTree))))) = true := rfl

theorem pair_4_eval (w : Fin 7 → ℂ) :
    n8EvalPairSqR w pairTerms_4 = n8EvalListRe w expected_pair_4 := by
  have hfull : pairTerms_4 = (pairTerms_4.drop 0).take 321 := by
    rw [List.drop_zero, ← len_pair_4, List.take_length]
  have hsplit : ((pairTerms_4.drop 0).take 321) = ((pairTerms_4.drop 0).take 81) ++ ((pairTerms_4.drop 81).take 81) ++ ((pairTerms_4.drop 162).take 81) ++ ((pairTerms_4.drop 243).take 78) := by
    symm
    rw [n8List_drop_take_append _ 0 81 162 (by omega) (by omega), n8List_drop_take_append _ 0 162 243 (by omega) (by omega), n8List_drop_take_append _ 0 243 321 (by omega) (by omega)]
  have hsum := n8EvalTreeRe_eq_evalListRe w _ expected_pair_4 sum_pshards_4
  simp only [n8EvalTreeRe_addList, n8EvalTreeRe_eq_zero_of_isZero w n8SeedTree n8SeedTree_isZero, zero_add] at hsum
  change n8EvalListRe w pshard_4_0 + n8EvalListRe w pshard_4_1 + n8EvalListRe w pshard_4_2 + n8EvalListRe w pshard_4_3 = n8EvalListRe w expected_pair_4 at hsum
  have hL := congrArg (fun ts => n8EvalPairCrossRe w ts pairTerms_4) (hfull.trans hsplit)
  rw [← n8EvalPairCrossRe_self, hL]
  simp only [n8EvalPairCrossRe_append_left]
  rw [pair_4_c0_eval w]
  rw [pair_4_c1_eval w]
  rw [pair_4_c2_eval w]
  rw [pair_4_c3_eval w]
  linarith

end Deg8
end DualSmaleLp
