/-
  DualSmaleLp/Degree8L2/BlockS42DD.lean
  Cholesky + strict diagonal-dominance PSD proof for block `s42` (dim 97).
-/

import DualSmaleLp.Degree8L2.BlockS42Data

namespace DualSmaleLp
namespace Deg8

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

set_option maxHeartbeats 4000000 in
private theorem sym_s42 : n8IsSymMat 97 G_s42 = true := rfl

set_option maxHeartbeats 4000000 in
private theorem dd_s42_0 : n8CheckCholDDRows 97 G_s42 n8WtL L_s42 [0, 1, 2, 3, 4, 5] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s42_1 : n8CheckCholDDRows 97 G_s42 n8WtL L_s42 [6, 7, 8, 9, 10, 11] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s42_2 : n8CheckCholDDRows 97 G_s42 n8WtL L_s42 [12, 13, 14, 15, 16, 17] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s42_3 : n8CheckCholDDRows 97 G_s42 n8WtL L_s42 [18, 19, 20, 21, 22, 23] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s42_4 : n8CheckCholDDRows 97 G_s42 n8WtL L_s42 [24, 25, 26, 27, 28, 29] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s42_5 : n8CheckCholDDRows 97 G_s42 n8WtL L_s42 [30, 31, 32, 33, 34, 35] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s42_6 : n8CheckCholDDRows 97 G_s42 n8WtL L_s42 [36, 37, 38, 39, 40, 41] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s42_7 : n8CheckCholDDRows 97 G_s42 n8WtL L_s42 [42, 43, 44, 45, 46, 47] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s42_8 : n8CheckCholDDRows 97 G_s42 n8WtL L_s42 [48, 49, 50, 51, 52, 53] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s42_9 : n8CheckCholDDRows 97 G_s42 n8WtL L_s42 [54, 55, 56, 57, 58, 59] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s42_10 : n8CheckCholDDRows 97 G_s42 n8WtL L_s42 [60, 61, 62, 63, 64, 65] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s42_11 : n8CheckCholDDRows 97 G_s42 n8WtL L_s42 [66, 67, 68, 69, 70, 71] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s42_12 : n8CheckCholDDRows 97 G_s42 n8WtL L_s42 [72, 73, 74, 75, 76, 77] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s42_13 : n8CheckCholDDRows 97 G_s42 n8WtL L_s42 [78, 79, 80, 81, 82, 83] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s42_14 : n8CheckCholDDRows 97 G_s42 n8WtL L_s42 [84, 85, 86, 87, 88, 89] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s42_15 : n8CheckCholDDRows 97 G_s42 n8WtL L_s42 [90, 91, 92, 93, 94, 95] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s42_16 : n8CheckCholDDRows 97 G_s42 n8WtL L_s42 [96] = true := rfl

private theorem dd_s42_all : ∀ i : Fin 97, n8CheckCholDDRow 97 G_s42 n8WtL L_s42 i.val = true := by
  have hfull : (List.range 97).all (n8CheckCholDDRow 97 G_s42 n8WtL L_s42) = true := by
    have hr : List.range 97 = [0, 1, 2, 3, 4, 5] ++ [6, 7, 8, 9, 10, 11] ++ [12, 13, 14, 15, 16, 17] ++ [18, 19, 20, 21, 22, 23] ++ [24, 25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34, 35] ++ [36, 37, 38, 39, 40, 41] ++ [42, 43, 44, 45, 46, 47] ++ [48, 49, 50, 51, 52, 53] ++ [54, 55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64, 65] ++ [66, 67, 68, 69, 70, 71] ++ [72, 73, 74, 75, 76, 77] ++ [78, 79, 80, 81, 82, 83] ++ [84, 85, 86, 87, 88, 89] ++ [90, 91, 92, 93, 94, 95] ++ [96] := rfl
    rw [hr]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨dd_s42_0, dd_s42_1⟩, dd_s42_2⟩, dd_s42_3⟩, dd_s42_4⟩, dd_s42_5⟩, dd_s42_6⟩, dd_s42_7⟩, dd_s42_8⟩, dd_s42_9⟩, dd_s42_10⟩, dd_s42_11⟩, dd_s42_12⟩, dd_s42_13⟩, dd_s42_14⟩, dd_s42_15⟩, dd_s42_16⟩
  intro i; exact List.all_eq_true.mp hfull i.val (List.mem_range.mpr i.isLt)

theorem block_s42_nonneg (w : Fin 7 → ℂ) : 0 ≤ n8EvalGramRe w basis_s42 G_s42 :=
  n8EvalGramRe_nonneg_of_cholDD w 97 basis_s42 G_s42 n8WtL L_s42 rfl (by decide) sym_s42 Llen_s42 dd_s42_all

end Deg8
end DualSmaleLp
