/-
  DualSmaleLp/Degree8L2/BlockS51DD.lean
  Cholesky + strict diagonal-dominance PSD proof for block `s51` (dim 63).
-/

import DualSmaleLp.Degree8L2.BlockS51Data

namespace DualSmaleLp
namespace Deg8

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

set_option maxHeartbeats 4000000 in
private theorem sym_s51 : n8IsSymMat 63 G_s51 = true := rfl

set_option maxHeartbeats 4000000 in
private theorem dd_s51_0 : n8CheckCholDDRows 63 G_s51 n8WtL L_s51 [0, 1, 2, 3, 4, 5, 6, 7] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s51_1 : n8CheckCholDDRows 63 G_s51 n8WtL L_s51 [8, 9, 10, 11, 12, 13, 14, 15] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s51_2 : n8CheckCholDDRows 63 G_s51 n8WtL L_s51 [16, 17, 18, 19, 20, 21, 22, 23] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s51_3 : n8CheckCholDDRows 63 G_s51 n8WtL L_s51 [24, 25, 26, 27, 28, 29, 30, 31] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s51_4 : n8CheckCholDDRows 63 G_s51 n8WtL L_s51 [32, 33, 34, 35, 36, 37, 38, 39] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s51_5 : n8CheckCholDDRows 63 G_s51 n8WtL L_s51 [40, 41, 42, 43, 44, 45, 46, 47] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s51_6 : n8CheckCholDDRows 63 G_s51 n8WtL L_s51 [48, 49, 50, 51, 52, 53, 54, 55] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s51_7 : n8CheckCholDDRows 63 G_s51 n8WtL L_s51 [56, 57, 58, 59, 60, 61, 62] = true := rfl

private theorem dd_s51_all : ∀ i : Fin 63, n8CheckCholDDRow 63 G_s51 n8WtL L_s51 i.val = true := by
  have hfull : (List.range 63).all (n8CheckCholDDRow 63 G_s51 n8WtL L_s51) = true := by
    have hr : List.range 63 = [0, 1, 2, 3, 4, 5, 6, 7] ++ [8, 9, 10, 11, 12, 13, 14, 15] ++ [16, 17, 18, 19, 20, 21, 22, 23] ++ [24, 25, 26, 27, 28, 29, 30, 31] ++ [32, 33, 34, 35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44, 45, 46, 47] ++ [48, 49, 50, 51, 52, 53, 54, 55] ++ [56, 57, 58, 59, 60, 61, 62] := rfl
    rw [hr]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨dd_s51_0, dd_s51_1⟩, dd_s51_2⟩, dd_s51_3⟩, dd_s51_4⟩, dd_s51_5⟩, dd_s51_6⟩, dd_s51_7⟩
  intro i; exact List.all_eq_true.mp hfull i.val (List.mem_range.mpr i.isLt)

theorem block_s51_nonneg (w : Fin 7 → ℂ) : 0 ≤ n8EvalGramRe w basis_s51 G_s51 :=
  n8EvalGramRe_nonneg_of_cholDD w 63 basis_s51 G_s51 n8WtL L_s51 rfl (by decide) sym_s51 Llen_s51 dd_s51_all

end Deg8
end DualSmaleLp
