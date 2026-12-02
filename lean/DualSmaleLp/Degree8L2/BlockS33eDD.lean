/-
  DualSmaleLp/Degree8L2/BlockS33eDD.lean
  Cholesky + strict diagonal-dominance PSD proof for block `s33e` (dim 63).
-/

import DualSmaleLp.Degree8L2.BlockS33eData

namespace DualSmaleLp
namespace Deg8

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

set_option maxHeartbeats 4000000 in
private theorem sym_s33e : n8IsSymMat 63 G_s33e = true := rfl

set_option maxHeartbeats 4000000 in
private theorem dd_s33e_0 : n8CheckCholDDRows 63 G_s33e n8WtL L_s33e [0, 1, 2, 3, 4, 5, 6, 7] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s33e_1 : n8CheckCholDDRows 63 G_s33e n8WtL L_s33e [8, 9, 10, 11, 12, 13, 14, 15] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s33e_2 : n8CheckCholDDRows 63 G_s33e n8WtL L_s33e [16, 17, 18, 19, 20, 21, 22, 23] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s33e_3 : n8CheckCholDDRows 63 G_s33e n8WtL L_s33e [24, 25, 26, 27, 28, 29, 30, 31] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s33e_4 : n8CheckCholDDRows 63 G_s33e n8WtL L_s33e [32, 33, 34, 35, 36, 37, 38, 39] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s33e_5 : n8CheckCholDDRows 63 G_s33e n8WtL L_s33e [40, 41, 42, 43, 44, 45, 46, 47] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s33e_6 : n8CheckCholDDRows 63 G_s33e n8WtL L_s33e [48, 49, 50, 51, 52, 53, 54, 55] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem dd_s33e_7 : n8CheckCholDDRows 63 G_s33e n8WtL L_s33e [56, 57, 58, 59, 60, 61, 62] = true := rfl

private theorem dd_s33e_all : ∀ i : Fin 63, n8CheckCholDDRow 63 G_s33e n8WtL L_s33e i.val = true := by
  have hfull : (List.range 63).all (n8CheckCholDDRow 63 G_s33e n8WtL L_s33e) = true := by
    have hr : List.range 63 = [0, 1, 2, 3, 4, 5, 6, 7] ++ [8, 9, 10, 11, 12, 13, 14, 15] ++ [16, 17, 18, 19, 20, 21, 22, 23] ++ [24, 25, 26, 27, 28, 29, 30, 31] ++ [32, 33, 34, 35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44, 45, 46, 47] ++ [48, 49, 50, 51, 52, 53, 54, 55] ++ [56, 57, 58, 59, 60, 61, 62] := rfl
    rw [hr]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨dd_s33e_0, dd_s33e_1⟩, dd_s33e_2⟩, dd_s33e_3⟩, dd_s33e_4⟩, dd_s33e_5⟩, dd_s33e_6⟩, dd_s33e_7⟩
  intro i; exact List.all_eq_true.mp hfull i.val (List.mem_range.mpr i.isLt)

theorem block_s33e_nonneg (w : Fin 7 → ℂ) : 0 ≤ n8EvalGramRe w basis_s33e G_s33e :=
  n8EvalGramRe_nonneg_of_cholDD w 63 basis_s33e G_s33e n8WtL L_s33e rfl (by decide) sym_s33e Llen_s33e dd_s33e_all

end Deg8
end DualSmaleLp
