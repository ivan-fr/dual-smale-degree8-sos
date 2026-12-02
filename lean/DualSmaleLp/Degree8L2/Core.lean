/-
  DualSmaleLp/Degree8L2/Core.lean

  Pure-kernel integer reflection engine, 565-orbit canonical balanced-tree evaluator,
  Cholesky + diagonal-dominance PSD verifier, and cleared octic polynomial identities
  for the unconditional global degree-8 weighted L^2 Dual Smale inequality (F_8 ≥ 0)
  and classical Dual Smale Mean Value Conjecture in degree n = 8.

  All kernel reductions are verified purely by `rfl` inside Lean's kernel, relying
  strictly on the standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

import DualSmaleLp.Defs

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleLp
namespace Deg8

/-! ### Part 1: Normalized Power Sums `qsum7`, Cleared Octic `P8`, and Newton Identities -/

/-- Normalized multisymmetric power sum `q_{a,b}(w) = (1 / 7) * ∑ j : Fin 7, w j ^ a * conj(w j) ^ b`. -/
noncomputable def qsum7 (w : Fin 7 → ℂ) (a b : ℕ) : ℂ :=
  (1 / 7 : ℂ) * ∑ j : Fin 7, w j ^ a * (starRingEnd ℂ (w j)) ^ b

lemma qsum7_zero_zero (w : Fin 7 → ℂ) : qsum7 w 0 0 = 1 := by
  unfold qsum7
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

lemma qsum7_conj (w : Fin 7 → ℂ) (a b : ℕ) :
    starRingEnd ℂ (qsum7 w a b) = qsum7 w b a := by
  unfold qsum7
  rw [map_mul, map_div₀, map_one, map_ofNat, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul, map_pow, starRingEnd_self_apply]
  ring

lemma ofReal_norm_pow_two_eq_mul_conj (z : ℂ) :
    ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := by
  rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma qsum7_one_one_eq_sum_norm_sq (w : Fin 7 → ℂ) :
    qsum7 w 1 1 = ((1 / 7 : ℝ) * ∑ j : Fin 7, ‖w j‖ ^ 2 : ℝ) := by
  unfold qsum7
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_one, pow_one, ofReal_norm_pow_two_eq_mul_conj]

lemma qsum7_six_six_eq_sum_norm_pow_twelve (w : Fin 7 → ℂ) :
    7 * qsum7 w 6 6 = ((∑ j : Fin 7, ‖w j‖ ^ 12 : ℝ) : ℂ) := by
  unfold qsum7
  have h7 : (7 : ℂ) * ((1 / 7 : ℂ) * ∑ j : Fin 7, w j ^ 6 * starRingEnd ℂ (w j) ^ 6) =
      ∑ j : Fin 7, w j ^ 6 * starRingEnd ℂ (w j) ^ 6 := by ring
  rw [h7]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  have h12 : ((‖w j‖ : ℂ) ^ 12) = ((‖w j‖ : ℂ) ^ 2) ^ 6 := by ring
  rw [h12, ofReal_norm_pow_two_eq_mul_conj]
  ring

/-- Cleared homogeneous degree-6 octic numerator `P8 w j = 5040 * w j ^ 6 * (8 * Q_j(w))`. -/
noncomputable def P8 (w : Fin 7 → ℂ) (j : Fin 7) : ℂ :=
  35280 * w j ^ 6 - 15120 * elemSym 7 w 1 * w j ^ 5 + 8400 * elemSym 7 w 2 * w j ^ 4 -
    5040 * elemSym 7 w 3 * w j ^ 3 + 3024 * elemSym 7 w 4 * w j ^ 2 -
    1680 * elemSym 7 w 5 * w j + 720 * elemSym 7 w 6

/-- Exact cleared identity `5040 * w j ^ 6 * (8 * Q_j(w)) = P8 w j` for all `j : Fin 7` with `w j ≠ 0`. -/
theorem cleared_oct_quotient (w : Fin 7 → ℂ) (j : Fin 7) (hwj : w j ≠ 0) :
    5040 * w j ^ 6 * ((8 : ℂ) * dualSmaleQuotient 8 w j) = P8 w j := by
  have hprod0 : (∏ k : Fin 7, (1 - w k * (w j)⁻¹)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [mul_inv_cancel₀ hwj, sub_self]
  have hsum0 := prod_one_sub_eq_sum_elemSym 7 w (w j)⁻¹
  rw [hprod0] at hsum0
  have hvanish :
      1 - elemSym 7 w 1 * (w j)⁻¹ + elemSym 7 w 2 * (w j)⁻¹ ^ 2 -
      elemSym 7 w 3 * (w j)⁻¹ ^ 3 + elemSym 7 w 4 * (w j)⁻¹ ^ 4 -
      elemSym 7 w 5 * (w j)⁻¹ ^ 5 + elemSym 7 w 6 * (w j)⁻¹ ^ 6 -
      elemSym 7 w 7 * (w j)⁻¹ ^ 7 = 0 := by
    have h := hsum0.symm
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, elemSym_zero_right] at h
    linear_combination h
  have hq : dualSmaleQuotient 8 w j =
      1 - (1 / 2 : ℂ) * elemSym 7 w 1 * (w j)⁻¹ + (1 / 3 : ℂ) * elemSym 7 w 2 * (w j)⁻¹ ^ 2 -
      (1 / 4 : ℂ) * elemSym 7 w 3 * (w j)⁻¹ ^ 3 + (1 / 5 : ℂ) * elemSym 7 w 4 * (w j)⁻¹ ^ 4 -
      (1 / 6 : ℂ) * elemSym 7 w 5 * (w j)⁻¹ ^ 5 + (1 / 7 : ℂ) * elemSym 7 w 6 * (w j)⁻¹ ^ 6 -
      (1 / 8 : ℂ) * elemSym 7 w 7 * (w j)⁻¹ ^ 7 := by
    unfold dualSmaleQuotient
    have hfun : (fun k : Fin 7 => w k / w j) = (fun k : Fin 7 => w k * (w j)⁻¹) := by
      ext k; exact div_eq_mul_inv _ _
    simp only [hfun, elemSym_mul_scale, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      elemSym_zero_right]
    ring
  rw [hq]
  unfold P8
  have hcomb : 5040 * w j ^ 6 * ((8 : ℂ) *
      (1 - (1 / 2 : ℂ) * elemSym 7 w 1 * (w j)⁻¹ + (1 / 3 : ℂ) * elemSym 7 w 2 * (w j)⁻¹ ^ 2 -
      (1 / 4 : ℂ) * elemSym 7 w 3 * (w j)⁻¹ ^ 3 + (1 / 5 : ℂ) * elemSym 7 w 4 * (w j)⁻¹ ^ 4 -
      (1 / 6 : ℂ) * elemSym 7 w 5 * (w j)⁻¹ ^ 5 + (1 / 7 : ℂ) * elemSym 7 w 6 * (w j)⁻¹ ^ 6 -
      (1 / 8 : ℂ) * elemSym 7 w 7 * (w j)⁻¹ ^ 7)) -
      (35280 * w j ^ 6 - 15120 * elemSym 7 w 1 * w j ^ 5 + 8400 * elemSym 7 w 2 * w j ^ 4 -
      5040 * elemSym 7 w 3 * w j ^ 3 + 3024 * elemSym 7 w 4 * w j ^ 2 -
      1680 * elemSym 7 w 5 * w j + 720 * elemSym 7 w 6) =
      5040 * w j ^ 6 *
      (1 - elemSym 7 w 1 * (w j)⁻¹ + elemSym 7 w 2 * (w j)⁻¹ ^ 2 -
      elemSym 7 w 3 * (w j)⁻¹ ^ 3 + elemSym 7 w 4 * (w j)⁻¹ ^ 4 -
      elemSym 7 w 5 * (w j)⁻¹ ^ 5 + elemSym 7 w 6 * (w j)⁻¹ ^ 6 -
      elemSym 7 w 7 * (w j)⁻¹ ^ 7) := by
    field_simp [hwj]
    ring
  linear_combination hcomb + 5040 * w j ^ 6 * hvanish

/-! #### Fast Polynomial-Level Newton Identities for `m = 7` -/

private lemma newton_identity_gen : ∀ (m : ℕ) (w : Fin m → ℂ) (k : ℕ),
    (k + 1 : ℂ) * elemSym m w (k + 1) =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ i * elemSym m w (k - i) * (∑ j : Fin m, w j ^ (i + 1))
  | 0, w, k => by
    simp [elemSym]
  | m + 1, w, k => by
    let u : Fin m → ℂ := fun i => w i.castSucc
    let a : ℂ := w (Fin.last m)
    have he_succ : ∀ r : ℕ, elemSym (m + 1) w (r + 1) = elemSym m u (r + 1) + a * elemSym m u r :=
      fun _ => rfl
    have hp_succ : ∀ r : ℕ, (∑ j : Fin (m + 1), w j ^ r) = (∑ j : Fin m, u j ^ r) + a ^ r :=
      fun _ => Fin.sum_univ_castSucc _
    rw [he_succ k]
    have hIHk := newton_identity_gen m u k
    -- Split the RHS sum over i ∈ range (k+1) using hp_succ and elemSym step
    have hrhs_split :
        (∑ i ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ i * elemSym (m + 1) w (k - i) * (∑ j : Fin (m + 1), w j ^ (i + 1))) =
        (∑ i ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ i * elemSym m u (k - i) * (∑ j : Fin m, u j ^ (i + 1))) +
        a * (∑ i ∈ Finset.range k,
          (-1 : ℂ) ^ i * elemSym m u (k - 1 - i) * (∑ j : Fin m, u j ^ (i + 1))) +
        (∑ i ∈ Finset.range (k + 1), (-1 : ℂ) ^ i * elemSym m u (k - i) * a ^ (i + 1)) +
        (∑ i ∈ Finset.range k, (-1 : ℂ) ^ i * (a * elemSym m u (k - 1 - i)) * a ^ (i + 1)) := by
      -- Split range (k+1) into range k + last term i = k (where k - k = 0)
      rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun i => (-1 : ℂ) ^ i * elemSym m u (k - i) * (∑ j : Fin m, u j ^ (i + 1))),
        Finset.sum_range_succ (f := fun i => (-1 : ℂ) ^ i * elemSym m u (k - i) * a ^ (i + 1))]
      simp only [Nat.sub_self, elemSym_zero_right, hp_succ]
      have hbody :
          (∑ i ∈ Finset.range k,
            (-1 : ℂ) ^ i * elemSym (m + 1) w (k - i) * ((∑ j : Fin m, u j ^ (i + 1)) + a ^ (i + 1))) =
          (∑ i ∈ Finset.range k, (-1 : ℂ) ^ i * elemSym m u (k - i) * (∑ j : Fin m, u j ^ (i + 1))) +
          a * (∑ i ∈ Finset.range k, (-1 : ℂ) ^ i * elemSym m u (k - 1 - i) * (∑ j : Fin m, u j ^ (i + 1))) +
          (∑ i ∈ Finset.range k, (-1 : ℂ) ^ i * elemSym m u (k - i) * a ^ (i + 1)) +
          (∑ i ∈ Finset.range k, (-1 : ℂ) ^ i * (a * elemSym m u (k - 1 - i)) * a ^ (i + 1)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hlt : i < k := Finset.mem_range.mp hi
        have hsub : k - i = (k - 1 - i) + 1 := by omega
        rw [hsub, he_succ (k - 1 - i)]
        ring
      rw [hbody]
      ring
    rw [hrhs_split, ← hIHk]
    -- The two `a^(i+1)` sums telescope to `a * elemSym m u k`!
    have htele :
        (∑ i ∈ Finset.range (k + 1), (-1 : ℂ) ^ i * elemSym m u (k - i) * a ^ (i + 1)) +
        (∑ i ∈ Finset.range k, (-1 : ℂ) ^ i * (a * elemSym m u (k - 1 - i)) * a ^ (i + 1)) =
        a * elemSym m u k := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, zero_add, pow_one]
      have hsubeq : ∀ i ∈ Finset.range k,
          (-1 : ℂ) ^ (i + 1) * elemSym m u (k - (i + 1)) * a ^ (i + 1 + 1) =
          (-1 : ℂ) ^ (i + 1) * elemSym m u (k - 1 - i) * a ^ (i + 1 + 1) := by
        intro i _; rw [show k - (i + 1) = k - 1 - i by omega]
      rw [Finset.sum_congr rfl hsubeq]
      have hcancel :
          (∑ i ∈ Finset.range k, (-1 : ℂ) ^ (i + 1) * elemSym m u (k - 1 - i) * a ^ (i + 1 + 1)) +
          (∑ i ∈ Finset.range k, (-1 : ℂ) ^ i * (a * elemSym m u (k - 1 - i)) * a ^ (i + 1)) = 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro i _
        rw [pow_succ (-1 : ℂ) i, pow_succ a (i + 1)]
        ring
      linear_combination hcancel
    cases k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at htele ⊢
      linear_combination -htele
    | succ k' =>
      have hIHk' := newton_identity_gen m u k'
      simp only [Nat.add_sub_cancel] at hIHk' ⊢
      have hsub1 : ∀ i, k' + 1 - 1 - i = k' - i := fun i => by omega
      simp only [hsub1] at htele ⊢
      rw [← hIHk']
      push_cast
      linear_combination -htele

lemma elemSym7_newton (w : Fin 7 → ℂ) :
    elemSym 7 w 1 = 7 * qsum7 w 1 0 ∧
    elemSym 7 w 2 = (49 / 2 : ℂ) * qsum7 w 1 0 ^ 2 - (7 / 2 : ℂ) * qsum7 w 2 0 ∧
    elemSym 7 w 3 = (343 / 6 : ℂ) * qsum7 w 1 0 ^ 3 - (49 / 2 : ℂ) * qsum7 w 1 0 * qsum7 w 2 0 +
      (7 / 3 : ℂ) * qsum7 w 3 0 ∧
    elemSym 7 w 4 = (2401 / 24 : ℂ) * qsum7 w 1 0 ^ 4 - (343 / 4 : ℂ) * qsum7 w 1 0 ^ 2 * qsum7 w 2 0 +
      (49 / 8 : ℂ) * qsum7 w 2 0 ^ 2 + (49 / 3 : ℂ) * qsum7 w 1 0 * qsum7 w 3 0 -
      (7 / 4 : ℂ) * qsum7 w 4 0 ∧
    elemSym 7 w 5 = (16807 / 120 : ℂ) * qsum7 w 1 0 ^ 5 - (2401 / 12 : ℂ) * qsum7 w 1 0 ^ 3 * qsum7 w 2 0 +
      (343 / 8 : ℂ) * qsum7 w 1 0 * qsum7 w 2 0 ^ 2 + (343 / 6 : ℂ) * qsum7 w 1 0 ^ 2 * qsum7 w 3 0 -
      (49 / 6 : ℂ) * qsum7 w 2 0 * qsum7 w 3 0 - (49 / 4 : ℂ) * qsum7 w 1 0 * qsum7 w 4 0 +
      (7 / 5 : ℂ) * qsum7 w 5 0 ∧
    elemSym 7 w 6 = (117649 / 720 : ℂ) * qsum7 w 1 0 ^ 6 - (16807 / 48 : ℂ) * qsum7 w 1 0 ^ 4 * qsum7 w 2 0 +
      (2401 / 16 : ℂ) * qsum7 w 1 0 ^ 2 * qsum7 w 2 0 ^ 2 - (343 / 48 : ℂ) * qsum7 w 2 0 ^ 3 +
      (2401 / 18 : ℂ) * qsum7 w 1 0 ^ 3 * qsum7 w 3 0 - (343 / 6 : ℂ) * qsum7 w 1 0 * qsum7 w 2 0 * qsum7 w 3 0 +
      (49 / 18 : ℂ) * qsum7 w 3 0 ^ 2 - (343 / 8 : ℂ) * qsum7 w 1 0 ^ 2 * qsum7 w 4 0 +
      (49 / 8 : ℂ) * qsum7 w 2 0 * qsum7 w 4 0 + (49 / 5 : ℂ) * qsum7 w 1 0 * qsum7 w 5 0 -
      (7 / 6 : ℂ) * qsum7 w 6 0 := by
  have hp : ∀ k : ℕ, ∑ j : Fin 7, w j ^ k = 7 * qsum7 w k 0 := by
    intro k; unfold qsum7; simp
  have hN := newton_identity_gen 7 w
  have h1 : elemSym 7 w 1 = 7 * qsum7 w 1 0 := by
    have h := hN 0; simp [elemSym_zero_right, hp] at h; exact h
  have h2 : elemSym 7 w 2 = (49 / 2 : ℂ) * qsum7 w 1 0 ^ 2 - (7 / 2 : ℂ) * qsum7 w 2 0 := by
    have h := hN 1; simp [Finset.sum_range_succ, elemSym_zero_right, hp, h1] at h; linear_combination h / 2
  have h3 : elemSym 7 w 3 = (343 / 6 : ℂ) * qsum7 w 1 0 ^ 3 - (49 / 2 : ℂ) * qsum7 w 1 0 * qsum7 w 2 0 +
      (7 / 3 : ℂ) * qsum7 w 3 0 := by
    have h := hN 2; simp [Finset.sum_range_succ, elemSym_zero_right, hp, h1, h2] at h; linear_combination h / 3
  have h4 : elemSym 7 w 4 = (2401 / 24 : ℂ) * qsum7 w 1 0 ^ 4 - (343 / 4 : ℂ) * qsum7 w 1 0 ^ 2 * qsum7 w 2 0 +
      (49 / 8 : ℂ) * qsum7 w 2 0 ^ 2 + (49 / 3 : ℂ) * qsum7 w 1 0 * qsum7 w 3 0 -
      (7 / 4 : ℂ) * qsum7 w 4 0 := by
    have h := hN 3; simp [Finset.sum_range_succ, elemSym_zero_right, hp, h1, h2, h3] at h; linear_combination h / 4
  have h5 : elemSym 7 w 5 = (16807 / 120 : ℂ) * qsum7 w 1 0 ^ 5 - (2401 / 12 : ℂ) * qsum7 w 1 0 ^ 3 * qsum7 w 2 0 +
      (343 / 8 : ℂ) * qsum7 w 1 0 * qsum7 w 2 0 ^ 2 + (343 / 6 : ℂ) * qsum7 w 1 0 ^ 2 * qsum7 w 3 0 -
      (49 / 6 : ℂ) * qsum7 w 2 0 * qsum7 w 3 0 - (49 / 4 : ℂ) * qsum7 w 1 0 * qsum7 w 4 0 +
      (7 / 5 : ℂ) * qsum7 w 5 0 := by
    have h := hN 4; simp [Finset.sum_range_succ, elemSym_zero_right, hp, h1, h2, h3, h4] at h; linear_combination h / 5
  have h6 : elemSym 7 w 6 = (117649 / 720 : ℂ) * qsum7 w 1 0 ^ 6 - (16807 / 48 : ℂ) * qsum7 w 1 0 ^ 4 * qsum7 w 2 0 +
      (2401 / 16 : ℂ) * qsum7 w 1 0 ^ 2 * qsum7 w 2 0 ^ 2 - (343 / 48 : ℂ) * qsum7 w 2 0 ^ 3 +
      (2401 / 18 : ℂ) * qsum7 w 1 0 ^ 3 * qsum7 w 3 0 - (343 / 6 : ℂ) * qsum7 w 1 0 * qsum7 w 2 0 * qsum7 w 3 0 +
      (49 / 18 : ℂ) * qsum7 w 3 0 ^ 2 - (343 / 8 : ℂ) * qsum7 w 1 0 ^ 2 * qsum7 w 4 0 +
      (49 / 8 : ℂ) * qsum7 w 2 0 * qsum7 w 4 0 + (49 / 5 : ℂ) * qsum7 w 1 0 * qsum7 w 5 0 -
      (7 / 6 : ℂ) * qsum7 w 6 0 := by
    have h := hN 5; simp [Finset.sum_range_succ, elemSym_zero_right, hp, h1, h2, h3, h4, h5] at h; linear_combination h / 6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### Part 2: 565-Orbit Canonical Real-Part Reflection Engine (`N8MTree`) -/

def n8AbToIdx (a b : ℕ) : Option ℕ :=
  if a == 0 && b == 0 then none else some (a * 7 + b - 1)

def n8ConjIdx (i : ℕ) : ℕ :=
  let n := i + 1
  (n % 7) * 7 + (n / 7) - 1

def n8InsertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: n8InsertNat x ys

def n8MulMon (m1 m2 : List ℕ) : List ℕ := m1.foldr n8InsertNat m2

def n8ConjMon (m : List ℕ) : List ℕ :=
  m.foldr (fun x acc => n8InsertNat (n8ConjIdx x) acc) []

def n8MonKey (m : List ℕ) : ℕ :=
  m.foldl (fun acc x => acc * 49 + (x + 1)) 0

def n8CanonMon (m : List ℕ) : List ℕ :=
  let cm := n8ConjMon m
  if n8MonKey m ≤ n8MonKey cm then m else cm

inductive N8MTree
  | leaf
  | node (k : ℕ) (m : List ℕ) (c : ℤ) (l r : N8MTree)

def n8TreeAdd (k : ℕ) (mon : List ℕ) (val : ℤ) : N8MTree → N8MTree
  | .leaf => .node k mon val .leaf .leaf
  | .node nk nm c l r =>
    if k < nk then .node nk nm c (n8TreeAdd k mon val l) r
    else if nk < k then .node nk nm c l (n8TreeAdd k mon val r)
    else if mon == nm then .node nk nm (c + val) l r
    else .node nk nm c (n8TreeAdd k mon val l) r

def n8TreeAddCanon (mon : List ℕ) (val : ℤ) (t : N8MTree) : N8MTree :=
  let cm := n8CanonMon mon
  n8TreeAdd (n8MonKey cm) cm val t

def n8TreeIsZero : N8MTree → Bool
  | .leaf => true
  | .node _ _ c l r => c == 0 && n8TreeIsZero l && n8TreeIsZero r

def n8TreeFoldAdd (src : N8MTree) (dst : N8MTree) : N8MTree :=
  match src with
  | .leaf => dst
  | .node k m c l r =>
    let d1 := if c == 0 then dst else n8TreeAdd k m c dst
    let d2 := n8TreeFoldAdd l d1
    n8TreeFoldAdd r d2

def n8TreeScale (s : ℤ) : N8MTree → N8MTree
  | .leaf => .leaf
  | .node k m c l r => .node k m (s * c) (n8TreeScale s l) (n8TreeScale s r)

def n8TreeAddList (xs : List (List ℕ × ℤ)) (t : N8MTree) : N8MTree :=
  xs.foldl (fun acc (m, c) => n8TreeAdd (n8MonKey m) m c acc) t

structure N8SqTerm where
  a : ℕ
  b : ℕ
  pm : List ℕ
  c : ℤ

structure N8PairTerm where
  a1 : ℕ
  b1 : ℕ
  a2 : ℕ
  b2 : ℕ
  pm : List ℕ
  c : ℤ

/-- Add a single-index inner product `g * Re((1/7) ∑_j b1_j * conj(b2_j))` to an orbit tree. -/
def n8AddBasisInner (g : ℤ) (b1 b2 : List N8SqTerm) (t : N8MTree) : N8MTree :=
  if g == 0 then t
  else
    let cb2 := b2.map fun s => (s.a, s.b, n8ConjMon s.pm, s.c)
    b1.foldl (fun acc t1 =>
      cb2.foldl (fun acc2 (a2, b2', cm2, c2) =>
        let base := n8MulMon t1.pm cm2
        let mon := match n8AbToIdx (t1.a + b2') (t1.b + a2) with
          | none => base
          | some idx => n8InsertNat idx base
        n8TreeAddCanon mon (g * t1.c * c2) acc2) acc) t

/-- Add selected `(b1, row)` rows of a Gram matrix `G` into an orbit tree. -/
def n8AddGramRows (bs : List (List N8SqTerm)) (rowsWithBase : List (List N8SqTerm × List ℤ))
    (t : N8MTree) : N8MTree :=
  rowsWithBase.foldl (fun acc (b1, row) =>
    (bs.zip row).foldl (fun acc2 (b2, g) =>
      n8AddBasisInner g b1 b2 acc2) acc) t

def n8AddGram (bs : List (List N8SqTerm)) (rows : List (List ℤ)) (t : N8MTree) : N8MTree :=
  n8AddGramRows bs (bs.zip rows) t

def n8AddSingleSq (wt : ℤ) (ts : List N8SqTerm) (t : N8MTree) : N8MTree :=
  n8AddBasisInner wt ts ts t

/-- Add outer-sliced pair square terms `wt * ∑_{t1 ∈ ts1, t2 ∈ ts2} ...` to an orbit tree. -/
def n8AddPairCross (wt : ℤ) (ts1 ts2 : List N8PairTerm) (t : N8MTree) : N8MTree :=
  let cts2 := ts2.map fun s => (s.a1, s.b1, s.a2, s.b2, n8ConjMon s.pm, s.c)
  ts1.foldl (fun acc t1 =>
    cts2.foldl (fun acc2 (a1', b1', a2', b2', cm2, c2) =>
      let base := n8MulMon t1.pm cm2
      let pa := t1.a1 + b1'; let pb := t1.b1 + a1'
      let qa := t1.a2 + b2'; let qb := t1.b2 + a2'
      let mProd := match n8AbToIdx pa pb with
        | none => base | some idx => n8InsertNat idx base
      let mProd := match n8AbToIdx qa qb with
        | none => mProd | some idx => n8InsertNat idx mProd
      let mDiag := match n8AbToIdx (pa + qa) (pb + qb) with
        | none => base | some idx => n8InsertNat idx base
      let acc3 := n8TreeAddCanon mProd (wt * 49 * t1.c * c2) acc2
      n8TreeAddCanon mDiag (-(wt * 7 * t1.c * c2)) acc3) acc) t

def n8AddPairSq (wt : ℤ) (ts : List N8PairTerm) (t : N8MTree) : N8MTree :=
  n8AddPairCross wt ts ts t

/-! #### Evaluators and Soundness Lemmas (Real Part on Canonical Orbits) -/

noncomputable def n8QVar (w : Fin 7 → ℂ) (i : ℕ) : ℂ :=
  qsum7 w ((i + 1) / 7) ((i + 1) % 7)

lemma n8QVar_abToIdx (w : Fin 7 → ℂ) (a b : ℕ) (ha : a < 7) (hb : b < 7) :
    (match n8AbToIdx a b with
      | none => (1 : ℂ)
      | some idx => n8QVar w idx) = qsum7 w a b := by
  unfold n8AbToIdx
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · subst ha0; subst hb0; simp [qsum7_zero_zero]
    · have hcond : (a == 0 && b == 0) = false := by simp [ha0, hb0]
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, n8QVar]
      have h1 : (a * 7 + b - 1 + 1) / 7 = a := by omega
      have h2 : (a * 7 + b - 1 + 1) % 7 = b := by omega
      rw [h1, h2]
  · have hcond : (a == 0 && b == 0) = false := by simp [ha0]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, n8QVar]
    have h1 : (a * 7 + b - 1 + 1) / 7 = a := by omega
    have h2 : (a * 7 + b - 1 + 1) % 7 = b := by omega
    rw [h1, h2]

lemma n8QVar_conjIdx (w : Fin 7 → ℂ) (i : ℕ) (hi : i < 48) :
    starRingEnd ℂ (n8QVar w i) = n8QVar w (n8ConjIdx i) := by
  unfold n8QVar n8ConjIdx
  rw [qsum7_conj]
  have h1 : (((i + 1) % 7 * 7 + (i + 1) / 7 - 1) + 1) / 7 = (i + 1) % 7 := by omega
  have h2 : (((i + 1) % 7 * 7 + (i + 1) / 7 - 1) + 1) % 7 = (i + 1) / 7 := by omega
  rw [h1, h2]

noncomputable def n8EvalMon (w : Fin 7 → ℂ) : List ℕ → ℂ
  | [] => 1
  | i :: is => n8QVar w i * n8EvalMon w is

lemma n8EvalMon_insertNat (w : Fin 7 → ℂ) (x : ℕ) (m : List ℕ) :
    n8EvalMon w (n8InsertNat x m) = n8QVar w x * n8EvalMon w m := by
  induction m with
  | nil => simp [n8InsertNat, n8EvalMon]
  | cons y ys ih =>
    unfold n8InsertNat
    split_ifs
    · rfl
    · simp only [n8EvalMon, ih]; ring

lemma n8EvalMon_mulMon (w : Fin 7 → ℂ) (m1 m2 : List ℕ) :
    n8EvalMon w (n8MulMon m1 m2) = n8EvalMon w m1 * n8EvalMon w m2 := by
  induction m1 with
  | nil => simp [n8MulMon, n8EvalMon]
  | cons x xs ih =>
    simp only [n8MulMon, List.foldr_cons] at ih ⊢
    rw [n8EvalMon_insertNat, ih, n8EvalMon]
    ring

lemma n8InsertNat_all_lt (x : ℕ) (hx : x < 48) (m : List ℕ) (hm : m.all (· < 48) = true) :
    (n8InsertNat x m).all (· < 48) = true := by
  induction m with
  | nil => simp [n8InsertNat, hx]
  | cons y ys ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hm
    unfold n8InsertNat
    split_ifs
    · simp [List.all_cons, hx, hm.1, hm.2]
    · simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hm.1, ih hm.2⟩

lemma n8MulMon_all_lt (m1 m2 : List ℕ) (h1 : m1.all (· < 48) = true) (h2 : m2.all (· < 48) = true) :
    (n8MulMon m1 m2).all (· < 48) = true := by
  induction m1 with
  | nil => simpa [n8MulMon] using h2
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h1
    simp only [n8MulMon, List.foldr_cons]
    exact n8InsertNat_all_lt x h1.1 _ (ih h1.2)

lemma n8ConjMon_all_lt (m : List ℕ) (hm : m.all (· < 48) = true) :
    (n8ConjMon m).all (· < 48) = true := by
  induction m with
  | nil => simp [n8ConjMon]
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hm
    simp only [n8ConjMon, List.foldr_cons]
    have hcx : n8ConjIdx x < 48 := by unfold n8ConjIdx; dsimp only; have := hm.1; omega
    exact n8InsertNat_all_lt _ hcx _ (ih hm.2)

lemma n8EvalMon_conjMon (w : Fin 7 → ℂ) (m : List ℕ) (hm : m.all (· < 48) = true) :
    n8EvalMon w (n8ConjMon m) = starRingEnd ℂ (n8EvalMon w m) := by
  induction m with
  | nil => simp [n8ConjMon, n8EvalMon]
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hm
    simp only [n8ConjMon, List.foldr_cons] at ih ⊢
    rw [n8EvalMon_insertNat, ih hm.2, n8EvalMon, map_mul, n8QVar_conjIdx w x hm.1]

lemma n8EvalMon_canonMon_re (w : Fin 7 → ℂ) (m : List ℕ) (hm : m.all (· < 48) = true) :
    (n8EvalMon w (n8CanonMon m)).re = (n8EvalMon w m).re := by
  unfold n8CanonMon
  dsimp only
  split_ifs
  · rfl
  · rw [n8EvalMon_conjMon w m hm, Complex.conj_re]

noncomputable def n8EvalTreeRe (w : Fin 7 → ℂ) : N8MTree → ℝ
  | .leaf => 0
  | .node _ m c l r => (c : ℝ) * (n8EvalMon w m).re + n8EvalTreeRe w l + n8EvalTreeRe w r

lemma n8EvalTreeRe_treeAdd (w : Fin 7 → ℂ) (k : ℕ) (mon : List ℕ) (val : ℤ) (t : N8MTree) :
    n8EvalTreeRe w (n8TreeAdd k mon val t) = n8EvalTreeRe w t + (val : ℝ) * (n8EvalMon w mon).re := by
  induction t with
  | leaf => simp [n8TreeAdd, n8EvalTreeRe]
  | node nk nm c l r ihl ihr =>
    unfold n8TreeAdd
    split_ifs with h1 h2 h3
    · simp only [n8EvalTreeRe, ihl]; ring
    · simp only [n8EvalTreeRe, ihr]; ring
    · have heq : mon = nm := beq_iff_eq.mp h3
      subst heq
      simp only [n8EvalTreeRe, Int.cast_add]; ring
    · simp only [n8EvalTreeRe, ihl]; ring

lemma n8EvalTreeRe_treeAddCanon (w : Fin 7 → ℂ) (mon : List ℕ) (val : ℤ) (t : N8MTree)
    (hm : mon.all (· < 48) = true) :
    n8EvalTreeRe w (n8TreeAddCanon mon val t) = n8EvalTreeRe w t + (val : ℝ) * (n8EvalMon w mon).re := by
  unfold n8TreeAddCanon
  rw [n8EvalTreeRe_treeAdd, n8EvalMon_canonMon_re w mon hm]

lemma n8EvalTreeRe_eq_zero_of_isZero (w : Fin 7 → ℂ) (t : N8MTree)
    (h : n8TreeIsZero t = true) : n8EvalTreeRe w t = 0 := by
  induction t with
  | leaf => rfl
  | node nk nm c l r ihl ihr =>
    simp only [n8TreeIsZero, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hc, hl⟩, hr⟩
    simp [n8EvalTreeRe, hc, ihl hl, ihr hr]

lemma n8EvalTreeRe_foldAdd (w : Fin 7 → ℂ) (src : N8MTree) :
    ∀ dst, n8EvalTreeRe w (n8TreeFoldAdd src dst) = n8EvalTreeRe w dst + n8EvalTreeRe w src := by
  induction src with
  | leaf => intro dst; simp [n8TreeFoldAdd, n8EvalTreeRe]
  | node k m c l r ihl ihr =>
    intro dst
    simp only [n8TreeFoldAdd, ihr, ihl, n8EvalTreeRe]
    split_ifs with hc
    · have hc0 : c = 0 := beq_iff_eq.mp hc
      subst hc0; simp; ring
    · rw [n8EvalTreeRe_treeAdd]; ring

lemma n8EvalTreeRe_scale (w : Fin 7 → ℂ) (s : ℤ) (t : N8MTree) :
    n8EvalTreeRe w (n8TreeScale s t) = (s : ℝ) * n8EvalTreeRe w t := by
  induction t with
  | leaf => simp [n8TreeScale, n8EvalTreeRe]
  | node k m c l r ihl ihr =>
    simp only [n8TreeScale, n8EvalTreeRe, Int.cast_mul, ihl, ihr]
    ring

lemma n8EvalTreeRe_foldl_add {α : Type*} (w : Fin 7 → ℂ)
    (step : N8MTree → α → N8MTree) (val : α → ℝ) (xs : List α)
    (hstep : ∀ t x, x ∈ xs → n8EvalTreeRe w (step t x) = n8EvalTreeRe w t + val x) :
    ∀ t, n8EvalTreeRe w (xs.foldl step t) = n8EvalTreeRe w t + (xs.map val).sum := by
  induction xs with
  | nil => intro t; simp
  | cons x xs ih =>
    intro t
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (fun t' y hy => hstep t' y (List.mem_cons_of_mem x hy))]
    rw [hstep t x List.mem_cons_self]
    ring

lemma n8EvalTreeRe_addList (w : Fin 7 → ℂ) (xs : List (List ℕ × ℤ)) (t : N8MTree) :
    n8EvalTreeRe w (n8TreeAddList xs t) =
      n8EvalTreeRe w t + (xs.map fun (m, c) => (c : ℝ) * (n8EvalMon w m).re).sum := by
  unfold n8TreeAddList
  apply n8EvalTreeRe_foldl_add
  intro acc p _
  rcases p with ⟨m, c⟩
  exact n8EvalTreeRe_treeAdd w (n8MonKey m) m c acc

/-! #### Algebraic Helper Lemmas -/

lemma n8List_mul_sum (c : ℂ) (xs : List ℂ) :
    c * xs.sum = (xs.map (c * ·)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

lemma n8List_sum_mul (xs : List ℂ) (c : ℂ) :
    xs.sum * c = (xs.map (· * c)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [add_mul, ih]

lemma n8Re_list_sum (xs : List ℂ) :
    xs.sum.re = (xs.map Complex.re).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Complex.add_re, ih]

lemma n8Sum_fin_list_sum {α : Type*} (xs : List α) (f : α → Fin 7 → ℂ) :
    ∑ j : Fin 7, (xs.map fun x => f x j).sum = (xs.map fun x => ∑ j : Fin 7, f x j).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Finset.sum_add_distrib, ih]

lemma n8Norm_list_sum_sq (xs : List ℂ) :
    ((‖xs.sum‖ : ℂ) ^ 2) =
      (xs.map fun x => (xs.map fun y => x * starRingEnd ℂ y).sum).sum := by
  rw [ofReal_norm_pow_two_eq_mul_conj, n8List_sum_mul, map_list_sum]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [n8List_mul_sum, List.map_map]
  rfl

/-! #### Basis & Gram Evaluation and Soundness -/

noncomputable def n8EvalSqTerm (w : Fin 7 → ℂ) (s : N8SqTerm) (j : Fin 7) : ℂ :=
  (s.c : ℂ) * w j ^ s.a * starRingEnd ℂ (w j) ^ s.b * n8EvalMon w s.pm

noncomputable def n8EvalBasisElem (w : Fin 7 → ℂ) (b : List N8SqTerm) (j : Fin 7) : ℂ :=
  (b.map fun s => n8EvalSqTerm w s j).sum

noncomputable def n8InnerBasis (w : Fin 7 → ℂ) (b1 b2 : List N8SqTerm) : ℂ :=
  (1 / 7 : ℂ) * ∑ j : Fin 7, n8EvalBasisElem w b1 j * starRingEnd ℂ (n8EvalBasisElem w b2 j)

def n8ValidSqList (maxA maxB : ℕ) (b : List N8SqTerm) : Bool :=
  b.all fun s => s.a ≤ maxA && s.b ≤ maxB && s.pm.all (· < 48)

def n8ValidBlock (maxA maxB : ℕ) (bs : List (List N8SqTerm)) : Bool :=
  maxA + maxB < 7 && bs.all (n8ValidSqList maxA maxB)

lemma n8EvalTreeRe_addBasisInner (w : Fin 7 → ℂ) (g : ℤ) (b1 b2 : List N8SqTerm) (t : N8MTree)
    (h1 : b1.all (fun s => s.pm.all (· < 48)) = true)
    (h2 : b2.all (fun s => s.pm.all (· < 48)) = true)
    (hab : ∀ t1 ∈ b1, ∀ t2 ∈ b2, t1.a + t2.b < 7 ∧ t1.b + t2.a < 7) :
    n8EvalTreeRe w (n8AddBasisInner g b1 b2 t) =
      n8EvalTreeRe w t + (g : ℝ) * (n8InnerBasis w b1 b2).re := by
  unfold n8AddBasisInner
  split_ifs with hg0
  · have hg : g = 0 := beq_iff_eq.mp hg0
    subst hg; simp
  · have hinner : (g : ℝ) * (n8InnerBasis w b1 b2).re =
        (b1.map fun t1 =>
          (b2.map fun t2 =>
            ((g * t1.c * t2.c : ℤ) : ℝ) *
              (n8EvalMon w (match n8AbToIdx (t1.a + t2.b) (t1.b + t2.a) with
                | none => n8MulMon t1.pm (n8ConjMon t2.pm)
                | some idx => n8InsertNat idx (n8MulMon t1.pm (n8ConjMon t2.pm)))).re).sum).sum := by
      have hc : ((g : ℂ) * n8InnerBasis w b1 b2) =
          (b1.map fun t1 =>
            (b2.map fun t2 =>
              ((g * t1.c * t2.c : ℤ) : ℂ) *
                n8EvalMon w (match n8AbToIdx (t1.a + t2.b) (t1.b + t2.a) with
                  | none => n8MulMon t1.pm (n8ConjMon t2.pm)
                  | some idx => n8InsertNat idx (n8MulMon t1.pm (n8ConjMon t2.pm)))).sum).sum := by
        unfold n8InnerBasis n8EvalBasisElem
        have hsum : ∑ j : Fin 7,
            (b1.map fun s => n8EvalSqTerm w s j).sum *
            starRingEnd ℂ (b2.map fun s => n8EvalSqTerm w s j).sum =
            (b1.map fun t1 =>
              (b2.map fun t2 =>
                ∑ j : Fin 7, n8EvalSqTerm w t1 j * starRingEnd ℂ (n8EvalSqTerm w t2 j)).sum).sum := by
          have hpt : ∀ j : Fin 7,
              (b1.map fun s => n8EvalSqTerm w s j).sum *
              starRingEnd ℂ (b2.map fun s => n8EvalSqTerm w s j).sum =
              (b1.map fun t1 =>
                (b2.map fun t2 => n8EvalSqTerm w t1 j * starRingEnd ℂ (n8EvalSqTerm w t2 j)).sum).sum := by
            intro j
            rw [n8List_sum_mul, List.map_map, map_list_sum]
            congr 1
            apply List.map_congr_left
            intro t1 _
            simp only [Function.comp_apply, n8List_mul_sum, List.map_map]
            rfl
          simp_rw [hpt]
          rw [n8Sum_fin_list_sum]
          congr 1; apply List.map_congr_left; intro t1 _
          rw [n8Sum_fin_list_sum]
        rw [hsum, ← mul_assoc, n8List_mul_sum, List.map_map]
        congr 1; apply List.map_congr_left; intro t1 ht1
        simp only [Function.comp_apply, n8List_mul_sum, List.map_map]
        congr 1; apply List.map_congr_left; intro t2 ht2
        simp only [Function.comp_apply]
        have hterm : ∑ j : Fin 7, n8EvalSqTerm w t1 j * starRingEnd ℂ (n8EvalSqTerm w t2 j) =
            (t1.c : ℂ) * (t2.c : ℂ) *
            (∑ j : Fin 7, w j ^ (t1.a + t2.b) * starRingEnd ℂ (w j) ^ (t1.b + t2.a)) *
            (n8EvalMon w t1.pm * starRingEnd ℂ (n8EvalMon w t2.pm)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _
          unfold n8EvalSqTerm
          simp only [map_mul, map_pow, map_intCast, starRingEnd_self_apply, pow_add]
          ring
        rw [hterm]
        have hq : (1 / 7 : ℂ) * ∑ j : Fin 7, w j ^ (t1.a + t2.b) * starRingEnd ℂ (w j) ^ (t1.b + t2.a) =
            qsum7 w (t1.a + t2.b) (t1.b + t2.a) := rfl
        have hab12 := hab t1 ht1 t2 ht2
        have hm2 : t2.pm.all (· < 48) = true := List.all_eq_true.mp h2 t2 ht2
        have hmon : qsum7 w (t1.a + t2.b) (t1.b + t2.a) *
            (n8EvalMon w t1.pm * starRingEnd ℂ (n8EvalMon w t2.pm)) =
            n8EvalMon w (match n8AbToIdx (t1.a + t2.b) (t1.b + t2.a) with
              | none => n8MulMon t1.pm (n8ConjMon t2.pm)
              | some idx => n8InsertNat idx (n8MulMon t1.pm (n8ConjMon t2.pm))) := by
          rw [← n8QVar_abToIdx w (t1.a + t2.b) (t1.b + t2.a) hab12.1 hab12.2]
          rw [← n8EvalMon_conjMon w t2.pm hm2, ← n8EvalMon_mulMon w t1.pm (n8ConjMon t2.pm)]
          cases n8AbToIdx (t1.a + t2.b) (t1.b + t2.a) with
          | none => simp
          | some idx => rw [n8EvalMon_insertNat]
        have hcalc : (g : ℂ) * (1 / 7 : ℂ) *
            ((t1.c : ℂ) * (t2.c : ℂ) *
              (∑ j : Fin 7, w j ^ (t1.a + t2.b) * starRingEnd ℂ (w j) ^ (t1.b + t2.a)) *
              (n8EvalMon w t1.pm * starRingEnd ℂ (n8EvalMon w t2.pm))) =
            ((g * t1.c * t2.c : ℤ) : ℂ) *
            (((1 / 7 : ℂ) * ∑ j : Fin 7, w j ^ (t1.a + t2.b) * starRingEnd ℂ (w j) ^ (t1.b + t2.a)) *
              (n8EvalMon w t1.pm * starRingEnd ℂ (n8EvalMon w t2.pm))) := by
          push_cast; ring
        rw [hcalc, hq, hmon]
      have hre := congrArg Complex.re hc
      rw [show ((g : ℂ) * n8InnerBasis w b1 b2).re = (g : ℝ) * (n8InnerBasis w b1 b2).re by
        rw [show (g : ℂ) = ((g : ℝ) : ℂ) from by norm_cast, Complex.re_ofReal_mul]] at hre
      rw [hre, n8Re_list_sum, List.map_map]
      congr 1; apply List.map_congr_left; intro t1 _
      simp only [Function.comp_apply, n8Re_list_sum, List.map_map]
      congr 1; apply List.map_congr_left; intro t2 _
      simp only [Function.comp_apply]
      rw [show ((g * t1.c * t2.c : ℤ) : ℂ) = (((g * t1.c * t2.c : ℤ) : ℝ) : ℂ) from by norm_cast,
        Complex.re_ofReal_mul]
    rw [hinner]
    apply n8EvalTreeRe_foldl_add
    intro acc1 t1 ht1
    rw [List.foldl_map]
    apply n8EvalTreeRe_foldl_add
    intro acc2 t2 ht2
    dsimp only
    have hm1 : t1.pm.all (· < 48) = true := List.all_eq_true.mp h1 t1 ht1
    have hm2 : t2.pm.all (· < 48) = true := List.all_eq_true.mp h2 t2 ht2
    have hab12 := hab t1 ht1 t2 ht2
    have hmon_lt : (match n8AbToIdx (t1.a + t2.b) (t1.b + t2.a) with
      | none => n8MulMon t1.pm (n8ConjMon t2.pm)
      | some idx => n8InsertNat idx (n8MulMon t1.pm (n8ConjMon t2.pm))).all (· < 48) = true := by
      have hbase := n8MulMon_all_lt t1.pm (n8ConjMon t2.pm) hm1 (n8ConjMon_all_lt t2.pm hm2)
      unfold n8AbToIdx
      split_ifs with h0
      · exact hbase
      · simp only [Bool.and_eq_true, beq_iff_eq] at h0
        have hidx : (t1.a + t2.b) * 7 + (t1.b + t2.a) - 1 < 48 := by omega
        exact n8InsertNat_all_lt _ hidx _ hbase
    rw [n8EvalTreeRe_treeAddCanon w _ _ acc2 hmon_lt]

noncomputable def n8EvalGramRowsRe (w : Fin 7 → ℂ) (bs : List (List N8SqTerm))
    (rowsWithBase : List (List N8SqTerm × List ℤ)) : ℝ :=
  (rowsWithBase.map fun (b1, row) =>
    ((bs.zip row).map fun (b2, g) =>
      (g : ℝ) * (n8InnerBasis w b1 b2).re).sum).sum

noncomputable def n8EvalGramRe (w : Fin 7 → ℂ) (bs : List (List N8SqTerm))
    (rows : List (List ℤ)) : ℝ :=
  n8EvalGramRowsRe w bs (bs.zip rows)

lemma n8EvalTreeRe_addGramRows (w : Fin 7 → ℂ) (maxA maxB : ℕ)
    (bs : List (List N8SqTerm)) (rowsWithBase : List (List N8SqTerm × List ℤ)) (t : N8MTree)
    (hvalid : n8ValidBlock maxA maxB bs = true)
    (hsub : ∀ p ∈ rowsWithBase, p.1 ∈ bs) :
    n8EvalTreeRe w (n8AddGramRows bs rowsWithBase t) =
      n8EvalTreeRe w t + n8EvalGramRowsRe w bs rowsWithBase := by
  simp only [n8ValidBlock, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
  rcases hvalid with ⟨hsum_max, hb_all⟩
  unfold n8AddGramRows n8EvalGramRowsRe
  apply n8EvalTreeRe_foldl_add
  intro t1 p1 hp1
  rcases p1 with ⟨b1, row⟩
  have hb1 : b1 ∈ bs := hsub (b1, row) hp1
  have hb1v := hb_all b1 hb1
  simp only [n8ValidSqList, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb1v
  dsimp only
  apply n8EvalTreeRe_foldl_add
  intro t2 p2 hp2
  rcases p2 with ⟨b2, g⟩
  have hb2 : b2 ∈ bs := (List.of_mem_zip hp2).1
  have hb2v := hb_all b2 hb2
  simp only [n8ValidSqList, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb2v
  dsimp only
  apply n8EvalTreeRe_addBasisInner
  · exact List.all_eq_true.mpr (fun s hs => List.all_eq_true.mpr (fun x hx => decide_eq_true ((hb1v s hs).2 x hx)))
  · exact List.all_eq_true.mpr (fun s hs => List.all_eq_true.mpr (fun x hx => decide_eq_true ((hb2v s hs).2 x hx)))
  · intro s1 hs1 s2 hs2
    have h1 := (hb1v s1 hs1).1
    have h2 := (hb2v s2 hs2).1
    omega

lemma n8EvalGramRowsRe_append (w : Fin 7 → ℂ) (bs : List (List N8SqTerm))
    (a b : List (List N8SqTerm × List ℤ)) :
    n8EvalGramRowsRe w bs (a ++ b) = n8EvalGramRowsRe w bs a + n8EvalGramRowsRe w bs b := by
  unfold n8EvalGramRowsRe; simp [List.map_append, List.sum_append]

private lemma n8List_take_add {α : Type*} : ∀ (m n : ℕ) (ys : List α),
    ys.take m ++ (ys.drop m).take n = ys.take (m + n)
  | 0, _, _ => by simp
  | m + 1, n, [] => by simp
  | m + 1, n, y :: ys => by
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, Nat.succ_add]
    exact congrArg (y :: ·) (n8List_take_add m n ys)

lemma n8List_drop_take_append {α : Type*} (xs : List α) (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
    ((xs.drop i).take (j - i)) ++ ((xs.drop j).take (k - j)) = (xs.drop i).take (k - i) := by
  have h2 : xs.drop j = (xs.drop i).drop (j - i) := by
    rw [List.drop_drop]; congr 1; omega
  rw [h2, n8List_take_add]
  congr 1; omega

lemma n8EvalTreeRe_addGram (w : Fin 7 → ℂ) (maxA maxB : ℕ)
    (bs : List (List N8SqTerm)) (rows : List (List ℤ)) (t : N8MTree)
    (hvalid : n8ValidBlock maxA maxB bs = true) :
    n8EvalTreeRe w (n8AddGram bs rows t) = n8EvalTreeRe w t + n8EvalGramRe w bs rows :=
  n8EvalTreeRe_addGramRows w maxA maxB bs (bs.zip rows) t hvalid (fun _ hp => (List.of_mem_zip hp).1)

/-! #### Single-Index Squares Soundness -/

noncomputable def n8EvalSingleSqR (w : Fin 7 → ℂ) (ts : List N8SqTerm) : ℝ :=
  (1 / 7 : ℝ) * ∑ j : Fin 7, ‖n8EvalBasisElem w ts j‖ ^ 2

lemma n8EvalSingleSqR_nonneg (w : Fin 7 → ℂ) (ts : List N8SqTerm) :
    0 ≤ n8EvalSingleSqR w ts :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def n8ValidSqTerms (ts : List N8SqTerm) : Bool :=
  ts.all fun t1 => t1.pm.all (· < 48) && ts.all fun t2 => t1.a + t2.b < 7 && t1.b + t2.a < 7

lemma n8InnerBasis_self_re (w : Fin 7 → ℂ) (ts : List N8SqTerm) :
    (n8InnerBasis w ts ts).re = n8EvalSingleSqR w ts := by
  unfold n8InnerBasis n8EvalSingleSqR
  have h : (1 / 7 : ℂ) * ∑ j : Fin 7, n8EvalBasisElem w ts j * starRingEnd ℂ (n8EvalBasisElem w ts j) =
      (((1 / 7 : ℝ) * ∑ j : Fin 7, ‖n8EvalBasisElem w ts j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    congr 1
    apply Finset.sum_congr rfl; intro j _
    exact (ofReal_norm_pow_two_eq_mul_conj _).symm
  rw [h, Complex.ofReal_re]

lemma n8EvalTreeRe_addSingleSq (w : Fin 7 → ℂ) (wt : ℤ) (ts : List N8SqTerm) (t : N8MTree)
    (hvalid : n8ValidSqTerms ts = true) :
    n8EvalTreeRe w (n8AddSingleSq wt ts t) = n8EvalTreeRe w t + (wt : ℝ) * n8EvalSingleSqR w ts := by
  simp only [n8ValidSqTerms, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  unfold n8AddSingleSq
  rw [n8EvalTreeRe_addBasisInner w wt ts ts t
    (List.all_eq_true.mpr fun s hs => List.all_eq_true.mpr fun x hx => decide_eq_true ((hvalid s hs).1 x hx))
    (List.all_eq_true.mpr fun s hs => List.all_eq_true.mpr fun x hx => decide_eq_true ((hvalid s hs).1 x hx))
    (fun s1 hs1 s2 hs2 => (hvalid s1 hs1).2 s2 hs2), n8InnerBasis_self_re]

/-! #### Distinct-Pair Squares Soundness (with Outer-Slice Sharding Support) -/

noncomputable def n8EvalPairTerm (w : Fin 7 → ℂ) (s : N8PairTerm) (j l : Fin 7) : ℂ :=
  (s.c : ℂ) * w j ^ s.a1 * starRingEnd ℂ (w j) ^ s.b1 *
    w l ^ s.a2 * starRingEnd ℂ (w l) ^ s.b2 * n8EvalMon w s.pm

noncomputable def n8EvalPairCrossRe (w : Fin 7 → ℂ) (ts1 ts2 : List N8PairTerm) : ℝ :=
  (∑ j : Fin 7, ∑ l ∈ Finset.univ.erase j,
    (ts1.map fun s => n8EvalPairTerm w s j l).sum *
    starRingEnd ℂ (ts2.map fun s => n8EvalPairTerm w s j l).sum).re

noncomputable def n8EvalPairSqR (w : Fin 7 → ℂ) (ts : List N8PairTerm) : ℝ :=
  ∑ j : Fin 7, ∑ l ∈ Finset.univ.erase j,
    ‖(ts.map fun s => n8EvalPairTerm w s j l).sum‖ ^ 2

lemma n8EvalPairSqR_nonneg (w : Fin 7 → ℂ) (ts : List N8PairTerm) :
    0 ≤ n8EvalPairSqR w ts :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma n8EvalPairCrossRe_self (w : Fin 7 → ℂ) (ts : List N8PairTerm) :
    n8EvalPairCrossRe w ts ts = n8EvalPairSqR w ts := by
  unfold n8EvalPairCrossRe n8EvalPairSqR
  have h : (∑ j : Fin 7, ∑ l ∈ Finset.univ.erase j,
      (ts.map fun s => n8EvalPairTerm w s j l).sum *
      starRingEnd ℂ (ts.map fun s => n8EvalPairTerm w s j l).sum) =
      ((∑ j : Fin 7, ∑ l ∈ Finset.univ.erase j,
        ‖(ts.map fun s => n8EvalPairTerm w s j l).sum‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro l _
    exact (ofReal_norm_pow_two_eq_mul_conj _).symm
  rw [h, Complex.ofReal_re]

lemma n8EvalPairCrossRe_append_left (w : Fin 7 → ℂ) (ts1a ts1b ts2 : List N8PairTerm) :
    n8EvalPairCrossRe w (ts1a ++ ts1b) ts2 =
      n8EvalPairCrossRe w ts1a ts2 + n8EvalPairCrossRe w ts1b ts2 := by
  unfold n8EvalPairCrossRe
  rw [← Complex.add_re]
  apply congrArg Complex.re
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro l _
  rw [List.map_append, List.sum_append, add_mul]

def n8ValidPairTerms (ts : List N8PairTerm) : Bool :=
  ts.all fun t1 => t1.pm.all (· < 48) &&
    ts.all fun t2 => t1.a1 + t2.b1 + (t1.a2 + t2.b2) < 7 && t1.b1 + t2.a1 + (t1.b2 + t2.a2) < 7

def n8ValidPairBlock (maxA maxB : ℕ) (ts : List N8PairTerm) : Bool :=
  maxA + maxB < 7 &&
    ts.all fun s => s.a1 + s.a2 ≤ maxA && s.b1 + s.b2 ≤ maxB && s.pm.all (· < 48)

private lemma n8Sum_erase_mul_eq (f g : Fin 7 → ℂ) :
    ∑ j : Fin 7, ∑ l ∈ Finset.univ.erase j, f j * g l =
      (∑ j : Fin 7, f j) * (∑ l : Fin 7, g l) - ∑ j : Fin 7, f j * g j := by
  have h1 : ∀ j : Fin 7, ∑ l ∈ Finset.univ.erase j, f j * g l =
      f j * (∑ l : Fin 7, g l) - f j * g j := by
    intro j
    rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ j), mul_sub]
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]

private lemma n8Pair_inner_eval (w : Fin 7 → ℂ) (t1 t2 : N8PairTerm)
    (hsa : t1.a1 + t2.b1 + (t1.a2 + t2.b2) < 7)
    (hsb : t1.b1 + t2.a1 + (t1.b2 + t2.a2) < 7)
    (hm2 : t2.pm.all (· < 48) = true) :
    (∑ j : Fin 7, ∑ l ∈ Finset.univ.erase j,
      n8EvalPairTerm w t1 j l * starRingEnd ℂ (n8EvalPairTerm w t2 j l)) =
    let base := n8MulMon t1.pm (n8ConjMon t2.pm)
    let pa := t1.a1 + t2.b1; let pb := t1.b1 + t2.a1
    let qa := t1.a2 + t2.b2; let qb := t1.b2 + t2.a2
    let mProd := match n8AbToIdx pa pb with
      | none => base | some idx => n8InsertNat idx base
    let mProd := match n8AbToIdx qa qb with
      | none => mProd | some idx => n8InsertNat idx mProd
    let mDiag := match n8AbToIdx (pa + qa) (pb + qb) with
      | none => base | some idx => n8InsertNat idx base
    (t1.c : ℂ) * (t2.c : ℂ) * ((49 : ℂ) * n8EvalMon w mProd - (7 : ℂ) * n8EvalMon w mDiag) := by
  set pa := t1.a1 + t2.b1
  set pb := t1.b1 + t2.a1
  set qa := t1.a2 + t2.b2
  set qb := t1.b2 + t2.a2
  set M := n8EvalMon w t1.pm * starRingEnd ℂ (n8EvalMon w t2.pm)
  have hM : M = n8EvalMon w (n8MulMon t1.pm (n8ConjMon t2.pm)) := by
    rw [n8EvalMon_mulMon, n8EvalMon_conjMon w t2.pm hm2]
  have hsum : (∑ j : Fin 7, ∑ l ∈ Finset.univ.erase j,
      n8EvalPairTerm w t1 j l * starRingEnd ℂ (n8EvalPairTerm w t2 j l)) =
      (t1.c : ℂ) * (t2.c : ℂ) *
      ((∑ j : Fin 7, ∑ l ∈ Finset.univ.erase j,
        (w j ^ pa * starRingEnd ℂ (w j) ^ pb) * (w l ^ qa * starRingEnd ℂ (w l) ^ qb)) * M) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    unfold n8EvalPairTerm
    simp only [map_mul, map_pow, map_intCast, starRingEnd_self_apply, pow_add, pa, pb, qa, qb, M]
    ring
  rw [hsum, n8Sum_erase_mul_eq]
  have hq1 : ∑ j : Fin 7, w j ^ pa * starRingEnd ℂ (w j) ^ pb = 7 * qsum7 w pa pb := by
    unfold qsum7; ring
  have hq2 : ∑ l : Fin 7, w l ^ qa * starRingEnd ℂ (w l) ^ qb = 7 * qsum7 w qa qb := by
    unfold qsum7; ring
  have hqd : ∑ j : Fin 7, (w j ^ pa * starRingEnd ℂ (w j) ^ pb) *
      (w j ^ qa * starRingEnd ℂ (w j) ^ qb) = 7 * qsum7 w (pa + qa) (pb + qb) := by
    unfold qsum7
    have h7 : (7 : ℂ) * ((1 / 7 : ℂ) * ∑ j : Fin 7, w j ^ (pa + qa) * starRingEnd ℂ (w j) ^ (pb + qb)) =
        ∑ j : Fin 7, w j ^ (pa + qa) * starRingEnd ℂ (w j) ^ (pb + qb) := by ring
    rw [h7]
    apply Finset.sum_congr rfl; intro j _
    simp only [pow_add]; ring
  rw [hq1, hq2, hqd, hM]
  have hpv := n8QVar_abToIdx w pa pb (by omega) (by omega)
  have hqv := n8QVar_abToIdx w qa qb (by omega) (by omega)
  have hdv := n8QVar_abToIdx w (pa + qa) (pb + qb) hsa hsb
  rw [← hpv, ← hqv, ← hdv]
  dsimp only
  cases n8AbToIdx pa pb <;> cases n8AbToIdx qa qb <;> cases n8AbToIdx (pa + qa) (pb + qb) <;>
    simp only [n8EvalMon_insertNat] <;> ring

lemma n8EvalTreeRe_addPairCross (w : Fin 7 → ℂ) (wt : ℤ) (ts1 ts2 : List N8PairTerm) (t : N8MTree)
    (h1 : ts1.all (fun s => s.pm.all (· < 48)) = true)
    (h2 : ts2.all (fun s => s.pm.all (· < 48)) = true)
    (hab : ∀ t1 ∈ ts1, ∀ t2 ∈ ts2,
      t1.a1 + t2.b1 + (t1.a2 + t2.b2) < 7 ∧ t1.b1 + t2.a1 + (t1.b2 + t2.a2) < 7) :
    n8EvalTreeRe w (n8AddPairCross wt ts1 ts2 t) =
      n8EvalTreeRe w t + (wt : ℝ) * n8EvalPairCrossRe w ts1 ts2 := by
  have hswap_s : ∀ (s : Finset (Fin 7)) (xs : List N8PairTerm) (f : N8PairTerm → Fin 7 → ℂ),
      ∑ l ∈ s, (xs.map fun x => f x l).sum = (xs.map fun x => ∑ l ∈ s, f x l).sum := by
    intro s xs f
    induction xs with
    | nil => simp
    | cons x xs ih => simp [Finset.sum_add_distrib, ih]
  set S : ℂ := ∑ j : Fin 7, ∑ l ∈ Finset.univ.erase j,
      (ts1.map fun s => n8EvalPairTerm w s j l).sum *
      starRingEnd ℂ (ts2.map fun s => n8EvalPairTerm w s j l).sum
  set pairTermC : N8PairTerm → N8PairTerm → ℂ := fun t1 t2 =>
    let base := n8MulMon t1.pm (n8ConjMon t2.pm)
    let pa := t1.a1 + t2.b1; let pb := t1.b1 + t2.a1
    let qa := t1.a2 + t2.b2; let qb := t1.b2 + t2.a2
    let mProd := match n8AbToIdx pa pb with
      | none => base | some idx => n8InsertNat idx base
    let mProd := match n8AbToIdx qa qb with
      | none => mProd | some idx => n8InsertNat idx mProd
    let mDiag := match n8AbToIdx (pa + qa) (pb + qb) with
      | none => base | some idx => n8InsertNat idx base
    ((wt * 49 * t1.c * t2.c : ℤ) : ℂ) * n8EvalMon w mProd +
      ((-(wt * 7 * t1.c * t2.c) : ℤ) : ℂ) * n8EvalMon w mDiag
  set pairTermR : N8PairTerm → N8PairTerm → ℝ := fun t1 t2 =>
    let base := n8MulMon t1.pm (n8ConjMon t2.pm)
    let pa := t1.a1 + t2.b1; let pb := t1.b1 + t2.a1
    let qa := t1.a2 + t2.b2; let qb := t1.b2 + t2.a2
    let mProd := match n8AbToIdx pa pb with
      | none => base | some idx => n8InsertNat idx base
    let mProd := match n8AbToIdx qa qb with
      | none => mProd | some idx => n8InsertNat idx mProd
    let mDiag := match n8AbToIdx (pa + qa) (pb + qb) with
      | none => base | some idx => n8InsertNat idx base
    ((wt * 49 * t1.c * t2.c : ℤ) : ℝ) * (n8EvalMon w mProd).re +
      ((-(wt * 7 * t1.c * t2.c) : ℤ) : ℝ) * (n8EvalMon w mDiag).re
  have hc : (wt : ℂ) * S = (ts1.map fun t1 => (ts2.map (pairTermC t1)).sum).sum := by
    have hpt : ∀ j l : Fin 7,
        (ts1.map fun s => n8EvalPairTerm w s j l).sum *
        starRingEnd ℂ (ts2.map fun s => n8EvalPairTerm w s j l).sum =
        (ts1.map fun t1 =>
          (ts2.map fun t2 => n8EvalPairTerm w t1 j l * starRingEnd ℂ (n8EvalPairTerm w t2 j l)).sum).sum := by
      intro j l
      rw [n8List_sum_mul, List.map_map, map_list_sum]
      congr 1; apply List.map_congr_left; intro t1 _
      simp only [Function.comp_apply, n8List_mul_sum, List.map_map]
      rfl
    have hS : S = (ts1.map fun t1 =>
        (ts2.map fun t2 =>
          ∑ j : Fin 7, ∑ l ∈ Finset.univ.erase j,
            n8EvalPairTerm w t1 j l * starRingEnd ℂ (n8EvalPairTerm w t2 j l)).sum).sum := by
      dsimp only [S]
      simp_rw [hpt]
      have hinner : ∀ j : Fin 7,
          ∑ l ∈ Finset.univ.erase j,
            (ts1.map fun t1 =>
              (ts2.map fun t2 => n8EvalPairTerm w t1 j l * starRingEnd ℂ (n8EvalPairTerm w t2 j l)).sum).sum =
          (ts1.map fun t1 =>
            (ts2.map fun t2 =>
              ∑ l ∈ Finset.univ.erase j, n8EvalPairTerm w t1 j l * starRingEnd ℂ (n8EvalPairTerm w t2 j l)).sum).sum := by
        intro j
        rw [hswap_s (Finset.univ.erase j) ts1]
        congr 1; apply List.map_congr_left; intro t1 _
        exact hswap_s (Finset.univ.erase j) ts2 _
      simp_rw [hinner]
      rw [n8Sum_fin_list_sum]
      congr 1; apply List.map_congr_left; intro t1 _
      exact n8Sum_fin_list_sum ts2 _
    rw [hS, n8List_mul_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left; intro t1 ht1
    simp only [Function.comp_apply, n8List_mul_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left; intro t2 ht2
    simp only [Function.comp_apply, pairTermC]
    have hab12 := hab t1 ht1 t2 ht2
    rw [n8Pair_inner_eval w t1 t2 hab12.1 hab12.2 (List.all_eq_true.mp h2 t2 ht2)]
    dsimp only
    push_cast; ring
  have hre : (wt : ℝ) * n8EvalPairCrossRe w ts1 ts2 =
      (ts1.map fun t1 => (ts2.map (pairTermR t1)).sum).sum := by
    have hre1 : ((wt : ℂ) * S).re = (wt : ℝ) * n8EvalPairCrossRe w ts1 ts2 := by
      unfold n8EvalPairCrossRe
      rw [show (wt : ℂ) = ((wt : ℝ) : ℂ) from by norm_cast, Complex.re_ofReal_mul]
    rw [← hre1, hc, n8Re_list_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left; intro t1 _
    simp only [Function.comp_apply, n8Re_list_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left; intro t2 _
    simp only [Function.comp_apply, pairTermC, pairTermR, Complex.add_re]
    rw [show ((wt * 49 * t1.c * t2.c : ℤ) : ℂ) = (((wt * 49 * t1.c * t2.c : ℤ) : ℝ) : ℂ) from by norm_cast,
      show ((-(wt * 7 * t1.c * t2.c) : ℤ) : ℂ) = (((-(wt * 7 * t1.c * t2.c) : ℤ) : ℝ) : ℂ) from by norm_cast,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rw [hre]
  unfold n8AddPairCross
  apply n8EvalTreeRe_foldl_add
  intro acc1 t1 ht1
  rw [List.foldl_map]
  apply n8EvalTreeRe_foldl_add
  intro acc2 t2 ht2
  dsimp only [pairTermR]
  have hm1 : t1.pm.all (· < 48) = true := List.all_eq_true.mp h1 t1 ht1
  have hm2 : t2.pm.all (· < 48) = true := List.all_eq_true.mp h2 t2 ht2
  have hab12 := hab t1 ht1 t2 ht2
  have hbase := n8MulMon_all_lt t1.pm (n8ConjMon t2.pm) hm1 (n8ConjMon_all_lt t2.pm hm2)
  have hidx_lt : ∀ a b, a < 7 → b < 7 → ∀ m, m.all (· < 48) = true →
      (match n8AbToIdx a b with | none => m | some idx => n8InsertNat idx m).all (· < 48) = true := by
    intro a b ha hb m hm
    unfold n8AbToIdx
    split_ifs with h0
    · exact hm
    · simp only [Bool.and_eq_true, beq_iff_eq] at h0
      exact n8InsertNat_all_lt _ (by omega) _ hm
  have hmProd := hidx_lt (t1.a2 + t2.b2) (t1.b2 + t2.a2) (by omega) (by omega) _
    (hidx_lt (t1.a1 + t2.b1) (t1.b1 + t2.a1) (by omega) (by omega) _ hbase)
  have hmDiag := hidx_lt (t1.a1 + t2.b1 + (t1.a2 + t2.b2)) (t1.b1 + t2.a1 + (t1.b2 + t2.a2))
    hab12.1 hab12.2 _ hbase
  rw [n8EvalTreeRe_treeAddCanon w _ _ _ hmDiag, n8EvalTreeRe_treeAddCanon w _ _ _ hmProd]
  ring

lemma n8EvalTreeRe_addPairSq (w : Fin 7 → ℂ) (wt : ℤ) (ts : List N8PairTerm) (t : N8MTree)
    (hvalid : n8ValidPairTerms ts = true) :
    n8EvalTreeRe w (n8AddPairSq wt ts t) = n8EvalTreeRe w t + (wt : ℝ) * n8EvalPairSqR w ts := by
  simp only [n8ValidPairTerms, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  unfold n8AddPairSq
  rw [n8EvalTreeRe_addPairCross w wt ts ts t
    (List.all_eq_true.mpr fun s hs => List.all_eq_true.mpr fun x hx => decide_eq_true ((hvalid s hs).1 x hx))
    (List.all_eq_true.mpr fun s hs => List.all_eq_true.mpr fun x hx => decide_eq_true ((hvalid s hs).1 x hx))
    (fun s1 hs1 s2 hs2 => (hvalid s1 hs1).2 s2 hs2), n8EvalPairCrossRe_self]

lemma n8EvalTreeRe_addPairCross_of_validBlock (w : Fin 7 → ℂ) (wt : ℤ) (maxA maxB : ℕ)
    (ts1 ts2 : List N8PairTerm) (t : N8MTree)
    (hvalid : n8ValidPairBlock maxA maxB ts2 = true)
    (hsub : ∀ s ∈ ts1, s ∈ ts2) :
    n8EvalTreeRe w (n8AddPairCross wt ts1 ts2 t) =
      n8EvalTreeRe w t + (wt : ℝ) * n8EvalPairCrossRe w ts1 ts2 := by
  simp only [n8ValidPairBlock, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
  rcases hvalid with ⟨hsum_max, hall⟩
  apply n8EvalTreeRe_addPairCross
  · exact List.all_eq_true.mpr fun s hs =>
      List.all_eq_true.mpr fun x hx => decide_eq_true ((hall s (hsub s hs)).2 x hx)
  · exact List.all_eq_true.mpr fun s hs =>
      List.all_eq_true.mpr fun x hx => decide_eq_true ((hall s hs).2 x hx)
  · intro t1 ht1 t2 ht2
    have h1 := (hall t1 (hsub t1 ht1)).1
    have h2 := (hall t2 ht2).1
    omega

/-! ### Part 3: Pure-Kernel Cholesky + Diagonal-Dominance PSD Certification Engine -/

def n8Dot : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + n8Dot as bs
  | _, _ => 0

/-- Check that `G` is a `d × d` symmetric integer matrix. -/
def n8IsSymMat (d : ℕ) (G : List (List ℤ)) : Bool :=
  G.length == d &&
  G.all (fun row => row.length == d) &&
  (List.range d).all fun i =>
    let rowI := G.getD i []
    (List.range d).all fun j =>
      rowI.getD j 0 == (G.getD j []).getD i 0

/-- Check diagonal dominance of `R = G - wtL * L * L^T` on a single row `i` (with `L` row-stored). -/
def n8CheckCholDDRow (d : ℕ) (G : List (List ℤ)) (wtL : ℤ) (L : List (List ℤ)) (i : ℕ) : Bool :=
  let rowI := G.getD i []
  let li := L.getD i []
  let rii := rowI.getD i 0 - wtL * n8Dot li li
  let off := (List.range d).foldl (fun (acc : ℤ) j =>
    if j == i then acc
    else
      let rij := rowI.getD j 0 - wtL * n8Dot li (L.getD j [])
      acc + (Int.natAbs rij : ℤ)) (0 : ℤ)
  decide (off ≤ rii)

def n8CheckCholDDRows (d : ℕ) (G : List (List ℤ)) (wtL : ℤ) (L : List (List ℤ))
    (idxs : List ℕ) : Bool :=
  idxs.all (n8CheckCholDDRow d G wtL L)

/-- Auxiliary lemma: `n8Dot xs ys` equals `∑ m : Fin d, xs.getD m 0 * ys.getD m 0` whenever both lengths ≤ `d`. -/
private lemma n8Dot_eq_sum_fin : ∀ (d : ℕ) (xs ys : List ℤ),
    xs.length ≤ d → ys.length ≤ d →
    (n8Dot xs ys : ℝ) = ∑ m : Fin d, ((xs.getD m.val 0 : ℤ) : ℝ) * ((ys.getD m.val 0 : ℤ) : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro xs ys hxs hys
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [n8Dot]
      | cons _ _ => simp at hys
    | cons _ _ => simp at hxs
  | succ d ih =>
    intro xs ys hxs hys
    rw [Fin.sum_univ_succ]
    cases xs with
    | nil =>
      cases ys with
      | nil =>
        simp only [n8Dot, Int.cast_zero, List.getD_nil, mul_zero, zero_add]
        have := ih [] [] (by simp) (by simp)
        simp only [n8Dot, Int.cast_zero, List.getD_nil, mul_zero] at this
        exact this
      | cons b bs =>
        simp only [n8Dot, Int.cast_zero, List.getD_nil, zero_mul, zero_add]
        have := ih [] bs (by simp) (by simp at hys; omega)
        simp only [n8Dot, Int.cast_zero, List.getD_nil, zero_mul] at this
        exact this
    | cons a as =>
      cases ys with
      | nil =>
        simp only [n8Dot, Int.cast_zero, List.getD_nil, mul_zero, zero_add]
        have := ih as [] (by simp at hxs; omega) (by simp)
        simp only [n8Dot, Int.cast_zero, List.getD_nil, mul_zero] at this
        exact this
      | cons b bs =>
        simp only [n8Dot, Int.cast_add, Int.cast_mul, Fin.val_zero, List.getD_cons_zero,
          Fin.val_succ, List.getD_cons_succ]
        rw [ih as bs (by simp at hxs; omega) (by simp at hys; omega)]

/-- Auxiliary lemma: foldl of off-diagonal absolute values equals `Finset.sum` over `univ.erase i`. -/
private lemma foldl_off_eq_sum (d : ℕ) (f : ℕ → ℤ) (i : Fin d) :
    ∀ (k : ℕ) (hk : k ≤ d),
      ((((List.range k).foldl (fun (acc : ℤ) j => if j == i.val then acc else acc + (Int.natAbs (f j) : ℤ)) (0 : ℤ)) : ℤ) : ℝ) =
      ∑ j ∈ (Finset.univ.filter (fun j : Fin d => j.val < k)).erase i, |(f j.val : ℝ)| := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsplit : (Finset.univ.filter (fun j : Fin d => j.val < k + 1)).erase i =
        if h : k = i.val then
          (Finset.univ.filter (fun j : Fin d => j.val < k)).erase i
        else
          insert ⟨k, hk⟩ ((Finset.univ.filter (fun j : Fin d => j.val < k)).erase i) := by
      ext j
      split_ifs with h
      · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hlt⟩
          refine ⟨hne, ?_⟩
          have : j.val ≠ i.val := fun heq => hne (Fin.ext heq)
          omega
        · rintro ⟨hne, hlt⟩; exact ⟨hne, by omega⟩
      · simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hlt⟩
          by_cases hjk : j.val = k
          · left; exact Fin.ext hjk
          · right; exact ⟨hne, by omega⟩
        · rintro (rfl | ⟨hne, hlt⟩)
          · exact ⟨fun heq => h (congrArg Fin.val heq), by dsimp; omega⟩
          · exact ⟨hne, by omega⟩
    rw [hsplit]
    by_cases hki : k = i.val
    · have hb : (k == i.val) = true := beq_iff_eq.mpr hki
      rw [hb]
      simp only [↓reduceIte, hki, ↓reduceDIte]
      simpa [hki] using ih (by omega)
    · have hb : (k == i.val) = false := beq_false_of_ne hki
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte, hki, ↓reduceDIte]
      have hnotmem : (⟨k, hk⟩ : Fin d) ∉ (Finset.univ.filter (fun j : Fin d => j.val < k)).erase i := by
        simp
      rw [Finset.sum_insert hnotmem, Int.cast_add, ih (by omega)]
      have habs : ((Int.natAbs (f k) : ℤ) : ℝ) = |(f k : ℝ)| := by
        rw [Int.natCast_natAbs, Int.cast_abs]
      rw [habs]; dsimp only; ring

/-- Core algebraic inequality: any symmetric diagonally-dominant real matrix `R` is PSD on `ℂ^d`. -/
lemma diagDom_hermitian_nonneg {d : ℕ} (R : Fin d → Fin d → ℝ)
    (hsym : ∀ i k, R i k = R k i)
    (hdd : ∀ i, ∑ k ∈ Finset.univ.erase i, |R i k| ≤ R i i)
    (z : Fin d → ℂ) :
    0 ≤ ∑ i : Fin d, ∑ k : Fin d, R i k * (z i * starRingEnd ℂ (z k)).re := by
  have hdiag : ∀ i : Fin d,
      ∑ k : Fin d, R i k * (z i * starRingEnd ℂ (z k)).re =
      R i i * ‖z i‖ ^ 2 + ∑ k ∈ Finset.univ.erase i, R i k * (z i * starRingEnd ℂ (z k)).re := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    have hmul : (z i * starRingEnd ℂ (z i)).re = ‖z i‖ ^ 2 := by
      rw [← ofReal_norm_pow_two_eq_mul_conj, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hmul]
  simp_rw [hdiag, Finset.sum_add_distrib]
  have hbound : ∀ i : Fin d, ∀ k ∈ Finset.univ.erase i,
      -(|R i k| / 2 * (‖z i‖ ^ 2 + ‖z k‖ ^ 2)) ≤ R i k * (z i * starRingEnd ℂ (z k)).re := by
    intro i k _
    have hre_abs : |(z i * starRingEnd ℂ (z k)).re| ≤ ‖z i‖ * ‖z k‖ := by
      calc |(z i * starRingEnd ℂ (z k)).re| ≤ ‖z i * starRingEnd ℂ (z k)‖ := Complex.abs_re_le_norm _
        _ = ‖z i‖ * ‖starRingEnd ℂ (z k)‖ := norm_mul _ _
        _ = ‖z i‖ * ‖z k‖ := by rw [Complex.norm_conj]
    have hprod : -(|R i k| * (‖z i‖ * ‖z k‖)) ≤ R i k * (z i * starRingEnd ℂ (z k)).re := by
      have h1 : |R i k * (z i * starRingEnd ℂ (z k)).re| ≤ |R i k| * (‖z i‖ * ‖z k‖) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hre_abs (abs_nonneg _)
      exact neg_le_of_abs_le h1
    have hamgm : ‖z i‖ * ‖z k‖ ≤ (‖z i‖ ^ 2 + ‖z k‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖z i‖ - ‖z k‖)]
    have h2 : |R i k| * (‖z i‖ * ‖z k‖) ≤ |R i k| / 2 * (‖z i‖ ^ 2 + ‖z k‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_left hamgm (abs_nonneg (R i k))
      linarith
    linarith
  have hsum_le : ∑ i : Fin d, ∑ k ∈ Finset.univ.erase i, -(|R i k| / 2 * (‖z i‖ ^ 2 + ‖z k‖ ^ 2)) ≤
      ∑ i : Fin d, ∑ k ∈ Finset.univ.erase i, R i k * (z i * starRingEnd ℂ (z k)).re :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k hk => hbound i k hk
  have hsym_sum :
      ∑ i : Fin d, ∑ k ∈ Finset.univ.erase i, (|R i k| / 2 * (‖z i‖ ^ 2 + ‖z k‖ ^ 2)) =
      ∑ i : Fin d, (∑ k ∈ Finset.univ.erase i, |R i k|) * ‖z i‖ ^ 2 := by
    have hsplit : ∀ i : Fin d,
        ∑ k ∈ Finset.univ.erase i, (|R i k| / 2 * (‖z i‖ ^ 2 + ‖z k‖ ^ 2)) =
        (∑ k ∈ Finset.univ.erase i, |R i k| / 2 * ‖z i‖ ^ 2) +
        (∑ k ∈ Finset.univ.erase i, |R i k| / 2 * ‖z k‖ ^ 2) := by
      intro i; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin d, ∑ k ∈ Finset.univ.erase i, |R i k| / 2 * ‖z k‖ ^ 2) =
        ∑ k : Fin d, ∑ i ∈ Finset.univ.erase k, |R k i| / 2 * ‖z k‖ ^ 2 := by
      have hite : ∀ i : Fin d,
          ∑ k ∈ Finset.univ.erase i, |R i k| / 2 * ‖z k‖ ^ 2 =
          ∑ k : Fin d, if k ≠ i then |R i k| / 2 * ‖z k‖ ^ 2 else 0 := by
        intro i; rw [← Finset.sum_filter]
        congr 1; ext k; simp
      simp_rw [hite]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      have hite2 : ∑ i : Fin d, (if k ≠ i then |R i k| / 2 * ‖z k‖ ^ 2 else 0) =
          ∑ i ∈ Finset.univ.erase k, |R k i| / 2 * ‖z k‖ ^ 2 := by
        rw [← Finset.sum_filter]
        have hfeq : Finset.univ.filter (fun i : Fin d => k ≠ i) = Finset.univ.erase k := by
          ext i; simp [ne_comm]
        rw [hfeq]
        apply Finset.sum_congr rfl; intro i _; rw [hsym i k]
      exact hite2
    rw [hswap, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _; ring
  have hneg_sum : ∑ i : Fin d, ∑ k ∈ Finset.univ.erase i, -(|R i k| / 2 * (‖z i‖ ^ 2 + ‖z k‖ ^ 2)) =
      -(∑ i : Fin d, (∑ k ∈ Finset.univ.erase i, |R i k|) * ‖z i‖ ^ 2) := by
    simp only [Finset.sum_neg_distrib, hsym_sum]
  rw [hneg_sum] at hsum_le
  have hfinal : 0 ≤ ∑ i : Fin d, (R i i - ∑ k ∈ Finset.univ.erase i, |R i k|) * ‖z i‖ ^ 2 := by
    apply Finset.sum_nonneg; intro i _
    exact mul_nonneg (sub_nonneg.mpr (hdd i)) (sq_nonneg _)
  have hsub : ∑ i : Fin d, (R i i - ∑ k ∈ Finset.univ.erase i, |R i k|) * ‖z i‖ ^ 2 =
      (∑ i : Fin d, R i i * ‖z i‖ ^ 2) - ∑ i : Fin d, (∑ k ∈ Finset.univ.erase i, |R i k|) * ‖z i‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  linarith

/-- Bridge: `((xs.zip ys).map f).sum` equals `∑ i : Fin d, f (xs.getD i default, ys.getD i default)`. -/
private lemma zip_sum_eq_fin_sum {α β : Type*} [Inhabited α] [Inhabited β]
    (d : ℕ) (xs : List α) (ys : List β) (hxs : xs.length = d) (hys : ys.length = d)
    (f : α → β → ℝ) :
    ((xs.zip ys).map fun (a, b) => f a b).sum =
      ∑ i : Fin d, f (xs.getD i.val default) (ys.getD i.val default) := by
  induction d generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp at hxs hys ⊢
  | succ d ih =>
    cases xs with
    | nil => simp at hxs
    | cons a as =>
      cases ys with
      | nil => simp at hys
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hxs hys
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ,
          Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
        rw [ih as bs hxs hys]

/-- **MASTER PSD CERTIFICATION THEOREM (Cholesky + Strict Diagonal Dominance)**:
    If `G` is a symmetric `d × d` integer matrix, `0 ≤ wtL`, every row of `L` has length ≤ `d`,
    and every row `i < d` passes `n8CheckCholDDRow d G wtL L i = true`, then
    `0 ≤ n8EvalGramRe w bs G` for EVERY `w : Fin 7 → ℂ`! -/
theorem n8EvalGramRe_nonneg_of_cholDD (w : Fin 7 → ℂ) (d : ℕ)
    (bs : List (List N8SqTerm)) (G : List (List ℤ)) (wtL : ℤ) (L : List (List ℤ))
    (hbs : bs.length = d)
    (hwt : 0 ≤ wtL)
    (hsym : n8IsSymMat d G = true)
    (hLlen : L.all (fun row => row.length ≤ d) = true)
    (hdd : ∀ i : Fin d, n8CheckCholDDRow d G wtL L i.val = true) :
    0 ≤ n8EvalGramRe w bs G := by
  simp only [n8IsSymMat, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsym
  rcases hsym with ⟨⟨hGlen, hGrows⟩, hGsym⟩
  have hGsym_fin : ∀ i k : Fin d, (G.getD i.val []).getD k.val 0 = (G.getD k.val []).getD i.val 0 := by
    intro i k
    exact hGsym i.val (List.mem_range.mpr i.isLt) k.val (List.mem_range.mpr k.isLt)
  have hGrow_len : ∀ i : Fin d, (G.getD i.val []).length = d := by
    intro i
    have hmem : G[i.val]'(by omega) ∈ G := List.getElem_mem _
    have hget : G.getD i.val [] = G[i.val]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.val < G.length)]
    rw [hget]
    exact hGrows _ hmem
  have hLrow_len : ∀ i : Fin d, (L.getD i.val []).length ≤ d := by
    intro i
    by_cases hi : i.val < L.length
    · have hget : L.getD i.val [] = L[i.val]'hi := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [hget]
      simp only [List.all_eq_true, decide_eq_true_eq] at hLlen
      exact hLlen _ (List.getElem_mem hi)
    · have hget : L.getD i.val [] = [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hi)]
      rw [hget]; simp
  -- Rewrite n8EvalGramRe as (1/7) ∑_j ∑_i ∑_k G[i][k] * Re(z_j(i) * conj(z_j(k)))
  unfold n8EvalGramRe n8EvalGramRowsRe
  rw [zip_sum_eq_fin_sum d bs G hbs hGlen (fun b1 row =>
    ((bs.zip row).map fun (b2, g) => (g : ℝ) * (n8InnerBasis w b1 b2).re).sum)]
  have hinner_eq : ∀ i : Fin d,
      ((bs.zip (G.getD i.val default)).map fun (b2, g) =>
        (g : ℝ) * (n8InnerBasis w (bs.getD i.val default) b2).re).sum =
      ∑ k : Fin d, (((G.getD i.val []).getD k.val 0 : ℤ) : ℝ) *
        (n8InnerBasis w (bs.getD i.val default) (bs.getD k.val default)).re := by
    intro i
    change ((bs.zip (G.getD i.val [])).map fun (b2, g) =>
      (g : ℝ) * (n8InnerBasis w (bs.getD i.val default) b2).re).sum = _
    exact zip_sum_eq_fin_sum d bs (G.getD i.val []) hbs (hGrow_len i)
      (fun b2 g => (g : ℝ) * (n8InnerBasis w (bs.getD i.val default) b2).re)
  simp_rw [hinner_eq]
  -- Pull out (1/7) * ∑ j : Fin 7
  have hpull : ∀ i k : Fin d,
      (n8InnerBasis w (bs.getD i.val default) (bs.getD k.val default)).re =
      (1 / 7 : ℝ) * ∑ j : Fin 7,
        (n8EvalBasisElem w (bs.getD i.val default) j *
          starRingEnd ℂ (n8EvalBasisElem w (bs.getD k.val default) j)).re := by
    intro i k
    unfold n8InnerBasis
    rw [show (1 / 7 : ℂ) = ((1 / 7 : ℝ) : ℂ) from by norm_num, Complex.re_ofReal_mul, Complex.re_sum]
  simp_rw [hpull, ← mul_assoc, Finset.mul_sum]
  have hcomm1 : (∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin 7,
      (((G.getD i.val []).getD k.val 0 : ℤ) : ℝ) * (1 / 7 : ℝ) *
        (n8EvalBasisElem w (bs.getD i.val default) j *
          starRingEnd ℂ (n8EvalBasisElem w (bs.getD k.val default) j)).re) =
      (1 / 7 : ℝ) * ∑ j : Fin 7, ∑ i : Fin d, ∑ k : Fin d,
        (((G.getD i.val []).getD k.val 0 : ℤ) : ℝ) *
          (n8EvalBasisElem w (bs.getD i.val default) j *
            starRingEnd ℂ (n8EvalBasisElem w (bs.getD k.val default) j)).re := by
    rw [Finset.mul_sum]
    conv_rhs =>
      arg 2; ext j
      rw [Finset.mul_sum]
      arg 2; ext i
      rw [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _
    ring
  rw [hcomm1]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro j _
  set z : Fin d → ℂ := fun i => n8EvalBasisElem w (bs.getD i.val default) j
  set R : Fin d → Fin d → ℝ := fun i k =>
    (((G.getD i.val []).getD k.val 0 : ℤ) : ℝ) -
      (wtL : ℝ) * (n8Dot (L.getD i.val []) (L.getD k.val []) : ℝ)
  have hdecomp : ∑ i : Fin d, ∑ k : Fin d,
      (((G.getD i.val []).getD k.val 0 : ℤ) : ℝ) * (z i * starRingEnd ℂ (z k)).re =
      (wtL : ℝ) * (∑ m : Fin d, ‖∑ i : Fin d, (((L.getD i.val []).getD m.val 0 : ℤ) : ℂ) * z i‖ ^ 2) +
      ∑ i : Fin d, ∑ k : Fin d, R i k * (z i * starRingEnd ℂ (z k)).re := by
    have hchol : (wtL : ℝ) * (∑ m : Fin d, ‖∑ i : Fin d, (((L.getD i.val []).getD m.val 0 : ℤ) : ℂ) * z i‖ ^ 2) =
        ∑ i : Fin d, ∑ k : Fin d,
          ((wtL : ℝ) * (n8Dot (L.getD i.val []) (L.getD k.val []) : ℝ)) *
            (z i * starRingEnd ℂ (z k)).re := by
      have hsq : ∀ m : Fin d,
          ‖∑ i : Fin d, (((L.getD i.val []).getD m.val 0 : ℤ) : ℂ) * z i‖ ^ 2 =
          ∑ i : Fin d, ∑ k : Fin d,
            (((L.getD i.val []).getD m.val 0 : ℤ) : ℝ) *
            (((L.getD k.val []).getD m.val 0 : ℤ) : ℝ) *
            (z i * starRingEnd ℂ (z k)).re := by
        intro m
        have hc : ((‖∑ i : Fin d, (((L.getD i.val []).getD m.val 0 : ℤ) : ℂ) * z i‖ : ℂ) ^ 2) =
            ∑ i : Fin d, ∑ k : Fin d,
              ((((L.getD i.val []).getD m.val 0 : ℤ) : ℝ) *
                (((L.getD k.val []).getD m.val 0 : ℤ) : ℝ) : ℝ) *
              (z i * starRingEnd ℂ (z k)) := by
          rw [ofReal_norm_pow_two_eq_mul_conj, map_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _
          simp only [map_mul, map_intCast, Complex.ofReal_mul, Complex.ofReal_intCast]
          ring
        have hre := congrArg Complex.re hc
        rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_sum] at hre
        rw [hre]
        apply Finset.sum_congr rfl; intro i _
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl; intro k _
        rw [Complex.re_ofReal_mul]
      simp_rw [hsq]
      rw [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext m
        rw [Finset.mul_sum]
        arg 2; ext i
        rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro k _
      rw [n8Dot_eq_sum_fin d _ _ (hLrow_len i) (hLrow_len k), Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro m _
      ring
    rw [hchol, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    simp only [R]; ring
  rw [hdecomp]
  have hterm1 : 0 ≤ (wtL : ℝ) * (∑ m : Fin d, ‖∑ i : Fin d, (((L.getD i.val []).getD m.val 0 : ℤ) : ℂ) * z i‖ ^ 2) :=
    mul_nonneg (by exact_mod_cast hwt) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hRsym : ∀ i k : Fin d, R i k = R k i := by
    intro i k
    simp only [R]
    rw [hGsym_fin i k, n8Dot_eq_sum_fin d _ _ (hLrow_len i) (hLrow_len k),
      n8Dot_eq_sum_fin d _ _ (hLrow_len k) (hLrow_len i)]
    congr 2
    apply Finset.sum_congr rfl; intro m _; ring
  have hRdd : ∀ i : Fin d, ∑ k ∈ Finset.univ.erase i, |R i k| ≤ R i i := by
    intro i
    have hci := hdd i
    simp only [n8CheckCholDDRow, decide_eq_true_eq] at hci
    have hciR : ((((List.range d).foldl (fun (acc : ℤ) j =>
        if j == i.val then acc
        else acc + (Int.natAbs ((G.getD i.val []).getD j 0 - wtL * n8Dot (L.getD i.val []) (L.getD j [])) : ℤ)) (0 : ℤ)) : ℤ) : ℝ) ≤
        (((G.getD i.val []).getD i.val 0 - wtL * n8Dot (L.getD i.val []) (L.getD i.val []) : ℤ) : ℝ) := by
      exact_mod_cast hci
    rw [foldl_off_eq_sum d (fun j => (G.getD i.val []).getD j 0 - wtL * n8Dot (L.getD i.val []) (L.getD j [])) i d (le_refl d)] at hciR
    have hfilt : Finset.univ.filter (fun j : Fin d => j.val < d) = Finset.univ := by
      ext j; simp
    rw [hfilt] at hciR
    simp only [Int.cast_sub, Int.cast_mul] at hciR
    exact hciR
  have hterm2 := diagDom_hermitian_nonneg R hRsym hRdd z
  linarith

end Deg8
end DualSmaleLp
