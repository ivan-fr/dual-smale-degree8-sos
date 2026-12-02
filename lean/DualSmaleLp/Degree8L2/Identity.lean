/-
  DualSmaleLp/Degree8L2/Identity.lean

  Master exact 565-orbit integer polynomial identity combining all 5 single-index
  PSD blocks, all 8 integer distinct-pair squares, the uniqueness square `n8UniqTerms`,
  and the cleared octic polynomial `n8H8Terms`, verified purely by kernel `rfl`.
-/

import DualSmaleLp.Degree8L2.BlockS60
import DualSmaleLp.Degree8L2.BlockS33o
import DualSmaleLp.Degree8L2.BlockS51
import DualSmaleLp.Degree8L2.BlockS33e
import DualSmaleLp.Degree8L2.BlockS42
import DualSmaleLp.Degree8L2.Pair0
import DualSmaleLp.Degree8L2.Pair1
import DualSmaleLp.Degree8L2.Pair2
import DualSmaleLp.Degree8L2.Pair3
import DualSmaleLp.Degree8L2.Pair4
import DualSmaleLp.Degree8L2.Pair5
import DualSmaleLp.Degree8L2.Pair6
import DualSmaleLp.Degree8L2.Pair7

namespace DualSmaleLp
namespace Deg8

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

private theorem n8Valid_h8 : n8ValidSqTerms n8H8Terms = true := rfl
private theorem n8Valid_uniq : n8ValidPairTerms n8UniqTerms = true := rfl

private def n8MasterTree : N8MTree := (n8TreeAdd (n8MonKey [47]) [47] (25401600 * n8LConst) (n8AddSingleSq (-n8LConst) n8H8Terms (n8AddPairSq n8WUniq n8UniqTerms (n8TreeAddList (n8ScaleList pairWt_7 expected_pair_7) (n8TreeAddList (n8ScaleList pairWt_6 expected_pair_6) (n8TreeAddList (n8ScaleList pairWt_5 expected_pair_5) (n8TreeAddList (n8ScaleList pairWt_4 expected_pair_4) (n8TreeAddList (n8ScaleList pairWt_3 expected_pair_3) (n8TreeAddList (n8ScaleList pairWt_2 expected_pair_2) (n8TreeAddList (n8ScaleList pairWt_1 expected_pair_1) (n8TreeAddList (n8ScaleList pairWt_0 expected_pair_0) (n8TreeAddList expected_s42 (n8TreeAddList expected_s33e (n8TreeAddList expected_s51 (n8TreeAddList expected_s33o (n8TreeAddList expected_s60 n8SeedTree))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2500000 in
private theorem n8MasterTree_isZero : n8TreeIsZero n8MasterTree = true := rfl

/-- The nonnegative SOS remainder (5 strictly PD single-index blocks + 8 integer distinct-pair squares). -/
noncomputable def deg8GlobalSosRest (w : Fin 7 → ℂ) : ℝ :=
  (7 / (n8LConst : ℝ)) * (
    n8EvalGramRe w basis_s60 G_s60 +
    n8EvalGramRe w basis_s33o G_s33o +
    n8EvalGramRe w basis_s51 G_s51 +
    n8EvalGramRe w basis_s33e G_s33e +
    n8EvalGramRe w basis_s42 G_s42 +
    (pairWt_0 : ℝ) * n8EvalPairSqR w pairTerms_0 +
    (pairWt_1 : ℝ) * n8EvalPairSqR w pairTerms_1 +
    (pairWt_2 : ℝ) * n8EvalPairSqR w pairTerms_2 +
    (pairWt_3 : ℝ) * n8EvalPairSqR w pairTerms_3 +
    (pairWt_4 : ℝ) * n8EvalPairSqR w pairTerms_4 +
    (pairWt_5 : ℝ) * n8EvalPairSqR w pairTerms_5 +
    (pairWt_6 : ℝ) * n8EvalPairSqR w pairTerms_6 +
    (pairWt_7 : ℝ) * n8EvalPairSqR w pairTerms_7)

/-- The explicit uniqueness distinct-pair square. -/
noncomputable def deg8GlobalUniqSq (w : Fin 7 → ℂ) : ℝ :=
  ((7 * n8WUniq : ℝ) / (n8LConst : ℝ)) *
    ∑ j : Fin 7, ∑ l ∈ Finset.univ.erase j, ‖(w l - w j) * w j * qsum7 w 1 1 ^ 2‖ ^ 2

lemma deg8GlobalSosRest_nonneg (w : Fin 7 → ℂ) : 0 ≤ deg8GlobalSosRest w := by
  unfold deg8GlobalSosRest
  have hL : (0 : ℝ) < (n8LConst : ℝ) := by norm_num [n8LConst]
  apply mul_nonneg (by positivity)
  have hb0 := block_s60_nonneg w
  have hb1 := block_s33o_nonneg w
  have hb2 := block_s51_nonneg w
  have hb3 := block_s33e_nonneg w
  have hb4 := block_s42_nonneg w
  have hp0 : 0 ≤ (pairWt_0 : ℝ) * n8EvalPairSqR w pairTerms_0 := mul_nonneg (by norm_num [pairWt_0]) (n8EvalPairSqR_nonneg w _)
  have hp1 : 0 ≤ (pairWt_1 : ℝ) * n8EvalPairSqR w pairTerms_1 := mul_nonneg (by norm_num [pairWt_1]) (n8EvalPairSqR_nonneg w _)
  have hp2 : 0 ≤ (pairWt_2 : ℝ) * n8EvalPairSqR w pairTerms_2 := mul_nonneg (by norm_num [pairWt_2]) (n8EvalPairSqR_nonneg w _)
  have hp3 : 0 ≤ (pairWt_3 : ℝ) * n8EvalPairSqR w pairTerms_3 := mul_nonneg (by norm_num [pairWt_3]) (n8EvalPairSqR_nonneg w _)
  have hp4 : 0 ≤ (pairWt_4 : ℝ) * n8EvalPairSqR w pairTerms_4 := mul_nonneg (by norm_num [pairWt_4]) (n8EvalPairSqR_nonneg w _)
  have hp5 : 0 ≤ (pairWt_5 : ℝ) * n8EvalPairSqR w pairTerms_5 := mul_nonneg (by norm_num [pairWt_5]) (n8EvalPairSqR_nonneg w _)
  have hp6 : 0 ≤ (pairWt_6 : ℝ) * n8EvalPairSqR w pairTerms_6 := mul_nonneg (by norm_num [pairWt_6]) (n8EvalPairSqR_nonneg w _)
  have hp7 : 0 ≤ (pairWt_7 : ℝ) * n8EvalPairSqR w pairTerms_7 := mul_nonneg (by norm_num [pairWt_7]) (n8EvalPairSqR_nonneg w _)
  linarith

lemma deg8GlobalUniqSq_nonneg (w : Fin 7 → ℂ) : 0 ≤ deg8GlobalUniqSq w := by
  unfold deg8GlobalUniqSq
  have hL : (0 : ℝ) < (n8LConst : ℝ) := by norm_num [n8LConst]
  have hW : (0 : ℝ) ≤ (n8WUniq : ℝ) := by norm_num [n8WUniq]
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma n8EvalSingleSqR_h8Terms (w : Fin 7 → ℂ) :
    7 * n8EvalSingleSqR w n8H8Terms = ∑ j : Fin 7, ‖P8 w j‖ ^ 2 := by
  unfold n8EvalSingleSqR
  have h7 : (7 : ℝ) * ((1 / 7 : ℝ) * ∑ j : Fin 7, ‖n8EvalBasisElem w n8H8Terms j‖ ^ 2) =
      ∑ j : Fin 7, ‖n8EvalBasisElem w n8H8Terms j‖ ^ 2 := by ring
  rw [h7]
  apply Finset.sum_congr rfl; intro j _
  have hinner : n8EvalBasisElem w n8H8Terms j = P8 w j := by
    obtain ⟨he1, he2, he3, he4, he5, he6⟩ := elemSym7_newton w
    unfold P8 n8EvalBasisElem n8H8Terms n8EvalSqTerm
    rw [he1, he2, he3, he4, he5, he6]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, n8EvalMon, n8QVar,
      Int.cast_ofNat, Int.cast_neg, pow_zero, pow_one, mul_one, add_zero]
    norm_num
    ring
  rw [hinner]

private lemma n8EvalPairSqR_uniqTerms (w : Fin 7 → ℂ) :
    ((7 * n8WUniq : ℝ) / (n8LConst : ℝ)) * n8EvalPairSqR w n8UniqTerms = deg8GlobalUniqSq w := by
  unfold n8EvalPairSqR deg8GlobalUniqSq
  apply congrArg (((7 * n8WUniq : ℝ) / (n8LConst : ℝ)) * ·)
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro l _
  have hinner : (n8UniqTerms.map fun s => n8EvalPairTerm w s j l).sum =
      (w l - w j) * w j * qsum7 w 1 1 ^ 2 := by
    unfold n8UniqTerms n8EvalPairTerm
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, n8EvalMon, n8QVar,
      Int.cast_one, Int.cast_neg, pow_zero, pow_one]
    norm_num
    ring
  rw [hinner]

/-- **MASTER EXACT SUM-OF-SQUARES IDENTITY FOR DEGREE 8 (`H_8`)**:
    `∑ j : Fin 7, ‖P8 w j‖^2 - 25401600 * ∑ j : Fin 7, ‖w j‖^12 = deg8GlobalSosRest w + deg8GlobalUniqSq w`. -/
theorem H8_exact_sos (w : Fin 7 → ℂ) :
    ∑ j : Fin 7, ‖P8 w j‖ ^ 2 - 25401600 * ∑ j : Fin 7, ‖w j‖ ^ 12 =
      deg8GlobalSosRest w + deg8GlobalUniqSq w := by
  have hzero : n8EvalTreeRe w n8MasterTree = 0 :=
    n8EvalTreeRe_eq_zero_of_isZero w n8MasterTree n8MasterTree_isZero
  unfold n8MasterTree at hzero
  rw [n8EvalTreeRe_treeAdd, n8EvalTreeRe_addSingleSq w (-n8LConst) n8H8Terms _ n8Valid_h8,
    n8EvalTreeRe_addPairSq w n8WUniq n8UniqTerms _ n8Valid_uniq] at hzero
  simp only [n8EvalTreeRe_addList, n8EvalTreeRe_eq_zero_of_isZero w n8SeedTree n8SeedTree_isZero,
    zero_add] at hzero
  change n8EvalListRe w expected_s60 +
    n8EvalListRe w expected_s33o +
    n8EvalListRe w expected_s51 +
    n8EvalListRe w expected_s33e +
    n8EvalListRe w expected_s42 +
    n8EvalListRe w (n8ScaleList pairWt_0 expected_pair_0) +
    n8EvalListRe w (n8ScaleList pairWt_1 expected_pair_1) +
    n8EvalListRe w (n8ScaleList pairWt_2 expected_pair_2) +
    n8EvalListRe w (n8ScaleList pairWt_3 expected_pair_3) +
    n8EvalListRe w (n8ScaleList pairWt_4 expected_pair_4) +
    n8EvalListRe w (n8ScaleList pairWt_5 expected_pair_5) +
    n8EvalListRe w (n8ScaleList pairWt_6 expected_pair_6) +
    n8EvalListRe w (n8ScaleList pairWt_7 expected_pair_7) +
    (n8WUniq : ℝ) * n8EvalPairSqR w n8UniqTerms +
    ((-n8LConst : ℤ) : ℝ) * n8EvalSingleSqR w n8H8Terms +
    ((25401600 * n8LConst : ℤ) : ℝ) * (n8EvalMon w [47]).re = 0 at hzero
  simp only [n8EvalListRe_scale] at hzero
  rw [← block_s60_eval w, ← block_s33o_eval w, ← block_s51_eval w, ← block_s33e_eval w,
    ← block_s42_eval w, ← pair_0_eval w, ← pair_1_eval w, ← pair_2_eval w, ← pair_3_eval w,
    ← pair_4_eval w, ← pair_5_eval w, ← pair_6_eval w, ← pair_7_eval w] at hzero
  have h47 : (n8EvalMon w [47]).re = (1 / 7 : ℝ) * ∑ j : Fin 7, ‖w j‖ ^ 12 := by
    have hm : n8EvalMon w [47] = qsum7 w 6 6 := by
      simp only [n8EvalMon, n8QVar, mul_one]
    rw [hm]
    have hq := qsum7_six_six_eq_sum_norm_pow_twelve w
    have hq' : qsum7 w 6 6 = (((1 / 7 : ℝ) * ∑ j : Fin 7, ‖w j‖ ^ 12 : ℝ) : ℂ) := by
      push_cast at hq ⊢; linear_combination hq / 7
    rw [hq', Complex.ofReal_re]
  rw [h47] at hzero
  have hH8' : n8EvalSingleSqR w n8H8Terms = (1 / 7 : ℝ) * ∑ j : Fin 7, ‖P8 w j‖ ^ 2 := by
    linarith [n8EvalSingleSqR_h8Terms w]
  rw [hH8'] at hzero
  have hU8 := n8EvalPairSqR_uniqTerms w
  have hLne : (n8LConst : ℝ) ≠ 0 := by norm_num [n8LConst]
  unfold deg8GlobalSosRest
  rw [← hU8]
  push_cast at hzero
  have hmul : (n8LConst : ℝ) * (∑ j : Fin 7, ‖P8 w j‖ ^ 2 - 25401600 * ∑ j : Fin 7, ‖w j‖ ^ 12) =
      (n8LConst : ℝ) * (
        (7 / (n8LConst : ℝ)) * (
          n8EvalGramRe w basis_s60 G_s60 +
          n8EvalGramRe w basis_s33o G_s33o +
          n8EvalGramRe w basis_s51 G_s51 +
          n8EvalGramRe w basis_s33e G_s33e +
          n8EvalGramRe w basis_s42 G_s42 +
          (pairWt_0 : ℝ) * n8EvalPairSqR w pairTerms_0 +
          (pairWt_1 : ℝ) * n8EvalPairSqR w pairTerms_1 +
          (pairWt_2 : ℝ) * n8EvalPairSqR w pairTerms_2 +
          (pairWt_3 : ℝ) * n8EvalPairSqR w pairTerms_3 +
          (pairWt_4 : ℝ) * n8EvalPairSqR w pairTerms_4 +
          (pairWt_5 : ℝ) * n8EvalPairSqR w pairTerms_5 +
          (pairWt_6 : ℝ) * n8EvalPairSqR w pairTerms_6 +
          (pairWt_7 : ℝ) * n8EvalPairSqR w pairTerms_7) +
        (7 * (n8WUniq : ℝ) / (n8LConst : ℝ)) * n8EvalPairSqR w n8UniqTerms) := by
    field_simp [hLne]
    linear_combination -7 * hzero
  exact mul_left_cancel₀ hLne hmul

end Deg8
end DualSmaleLp
