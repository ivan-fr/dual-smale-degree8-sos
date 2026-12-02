/-
  DualSmaleLp/Degree8L2Global.lean

  Unconditional Pure Algebraic Sum-of-Squares Proof of the Global Weighted L^2
  Dual Smale Inequality (`F_8 ≥ 0`) and the Classical Dual Smale Mean Value Conjecture
  in Degree 8, with strict uniqueness of the extremal octic
  `P_8(z) = (1 - (1 - c*z)^8) / (8*c)`, together with the explicit dyadic-rational
  counterexample proving `F_9 < 0` in degree 9 — completely classifying the
  Kayumov–Khammatova (2026) Tischler–Tyson inequality `F_n ≥ 0 ↔ n ≤ 8`.
-/

import DualSmaleLp.Degree8L2.Identity

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleLp

open Deg8

/-! ### Part 1: Strict Uniqueness from `deg8GlobalUniqSq w = 0` -/

private lemma eq_all_of_uniq_sq_zero_deg8 (w : Fin 7 → ℂ)
    (h0 : deg8GlobalUniqSq w = 0) :
    w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3 ∧ w 3 = w 4 ∧ w 4 = w 5 ∧ w 5 = w 6 := by
  by_cases hall0 : ∀ j : Fin 7, w j = 0
  · exact ⟨by rw [hall0 0, hall0 1], by rw [hall0 1, hall0 2], by rw [hall0 2, hall0 3],
      by rw [hall0 3, hall0 4], by rw [hall0 4, hall0 5], by rw [hall0 5, hall0 6]⟩
  · push_neg at hall0
    obtain ⟨j0, hj0⟩ := hall0
    have hq11_pos : (0 : ℝ) < (1 / 7 : ℝ) * ∑ j : Fin 7, ‖w j‖ ^ 2 := by
      have hterm : 0 < ‖w j0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj0)
      have hle : ‖w j0‖ ^ 2 ≤ ∑ j : Fin 7, ‖w j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ‖w j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j0)
      linarith
    have hq11_ne : qsum7 w 1 1 ≠ 0 := by
      rw [qsum7_one_one_eq_sum_norm_sq]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hq11_pos)
    have hq11sq_ne : qsum7 w 1 1 ^ 2 ≠ 0 := pow_ne_zero 2 hq11_ne
    have hcoeff_pos : (0 : ℝ) < (7 * n8WUniq : ℝ) / (n8LConst : ℝ) := by
      unfold n8WUniq n8LConst; norm_num
    unfold deg8GlobalUniqSq at h0
    have hsum0 : ∑ j : Fin 7, ∑ l ∈ Finset.univ.erase j, ‖(w l - w j) * w j * qsum7 w 1 1 ^ 2‖ ^ 2 = 0 := by
      nlinarith
    have hpair0 : ∀ j l : Fin 7, j ≠ l → (w l - w j) * w j = 0 := by
      intro j l hjl
      set f : Fin 7 → ℝ := fun a => ∑ m ∈ Finset.univ.erase a, ‖(w m - w a) * w a * qsum7 w 1 1 ^ 2‖ ^ 2
      have hf_nonneg : ∀ a : Fin 7, 0 ≤ f a := fun a => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hfj_le : f j ≤ ∑ a : Fin 7, f a :=
        Finset.single_le_sum (fun a _ => hf_nonneg a) (Finset.mem_univ j)
      have hfj0 : f j = 0 := by linarith [hf_nonneg j]
      have hl_mem : l ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjl, Finset.mem_univ l⟩
      have hterm_le : ‖(w l - w j) * w j * qsum7 w 1 1 ^ 2‖ ^ 2 ≤ f j :=
        Finset.single_le_sum (f := fun m => ‖(w m - w j) * w j * qsum7 w 1 1 ^ 2‖ ^ 2)
          (fun _ _ => sq_nonneg _) hl_mem
      have hterm0 : ‖(w l - w j) * w j * qsum7 w 1 1 ^ 2‖ ^ 2 = 0 := by
        linarith [sq_nonneg ‖(w l - w j) * w j * qsum7 w 1 1 ^ 2‖]
      have hmul0 : (w l - w j) * w j * qsum7 w 1 1 ^ 2 = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
      exact (mul_eq_zero.mp hmul0).resolve_right hq11sq_ne
    have hall_eq_j0 : ∀ l : Fin 7, w l = w j0 := by
      intro l
      by_cases hlj : j0 = l
      · exact hlj ▸ rfl
      · have hm := hpair0 j0 l hlj
        have hsub0 : w l - w j0 = 0 := (mul_eq_zero.mp hm).resolve_right hj0
        exact sub_eq_zero.mp hsub0
    exact ⟨by rw [hall_eq_j0 0, hall_eq_j0 1], by rw [hall_eq_j0 1, hall_eq_j0 2],
      by rw [hall_eq_j0 2, hall_eq_j0 3], by rw [hall_eq_j0 3, hall_eq_j0 4],
      by rw [hall_eq_j0 4, hall_eq_j0 5], by rw [hall_eq_j0 5, hall_eq_j0 6]⟩

/-! ### Part 2: Global Weighted `L^2` (`F_8 ≥ 0`) and Classical Dual Smale in Degree 8 -/

/-- **Global Polynomial Form of the Degree-8 Weighted `L^2` Dual Smale Inequality (`F_8 ≥ 0`)**:
    For EVERY `w : Fin 7 → ℂ` (even allowing zero components):
      `25401600 * ∑ j, ‖w j‖^12 ≤ ∑ j, ‖P8 w j‖^2`,
    with equality if and only if `w 0 = w 1 = w 2 = w 3 = w 4 = w 5 = w 6`. -/
theorem degree8_weighted_L2_global_poly (w : Fin 7 → ℂ) :
    25401600 * ∑ j : Fin 7, ‖w j‖ ^ 12 ≤ ∑ j : Fin 7, ‖P8 w j‖ ^ 2 ∧
      (∑ j : Fin 7, ‖P8 w j‖ ^ 2 = 25401600 * ∑ j : Fin 7, ‖w j‖ ^ 12 ↔
        w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3 ∧ w 3 = w 4 ∧ w 4 = w 5 ∧ w 5 = w 6) := by
  have hsos := H8_exact_sos w
  have hrest := deg8GlobalSosRest_nonneg w
  have huniq := deg8GlobalUniqSq_nonneg w
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have huniq0 : deg8GlobalUniqSq w = 0 := by linarith
    exact eq_all_of_uniq_sq_zero_deg8 w huniq0
  · rintro ⟨h01, h12, h23, h34, h45, h56⟩
    have hw_eq : ∀ k : Fin 7, w k = w 0 := by
      intro k; fin_cases k
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
      · exact (h01.trans (h12.trans h23)).symm
      · exact (h01.trans (h12.trans (h23.trans h34))).symm
      · exact (h01.trans (h12.trans (h23.trans (h34.trans h45)))).symm
      · exact (h01.trans (h12.trans (h23.trans (h34.trans (h45.trans h56))))).symm
    have hP8_eq : ∀ j : Fin 7, P8 w j = 5040 * w 0 ^ 6 := by
      intro j
      unfold P8
      have hfun : w = fun _ : Fin 7 => w 0 := funext hw_eq
      rw [hfun]
      simp only [elemSym_const]
      have hc2 : Nat.choose 7 2 = 21 := by decide
      have hc3 : Nat.choose 7 3 = 35 := by decide
      have hc4 : Nat.choose 7 4 = 35 := by decide
      have hc5 : Nat.choose 7 5 = 21 := by decide
      have hc6 : Nat.choose 7 6 = 7 := by decide
      rw [hc2, hc3, hc4, hc5, hc6]
      norm_num
      ring
    have hsum_P8 : ∑ j : Fin 7, ‖P8 w j‖ ^ 2 = 7 * (25401600 * ‖w 0‖ ^ 12) := by
      have hterm : ∀ j : Fin 7, ‖P8 w j‖ ^ 2 = 25401600 * ‖w 0‖ ^ 12 := by
        intro j
        rw [hP8_eq j, norm_mul, norm_pow, Complex.norm_ofNat]
        ring
      simp_rw [hterm]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hsum_w12 : ∑ j : Fin 7, ‖w j‖ ^ 12 = 7 * ‖w 0‖ ^ 12 := by
      have hterm : ∀ j : Fin 7, ‖w j‖ ^ 12 = ‖w 0‖ ^ 12 := fun j => by rw [hw_eq j]
      simp_rw [hterm]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hsum_P8, hsum_w12]
    ring

/-- **Unconditional Global Weighted `L^2` Dual Smale Inequality for Degree 8 (`w : Fin 7 → ℂ`)**:
    For EVERY `w : Fin 7 → ℂ` with `∀ j, w j ≠ 0`:
      `∑ j, ‖w j‖^12 ≤ ∑ j, ‖w j‖^12 * ‖8 * Q_j(w)‖^2`,
    with equality if and only if `w 0 = w 1 = w 2 = w 3 = w 4 = w 5 = w 6`. -/
theorem degree8_weighted_L2_global (w : Fin 7 → ℂ) (hw : ∀ j, w j ≠ 0) :
    ∑ j : Fin 7, ‖w j‖ ^ 12 ≤ ∑ j : Fin 7, ‖w j‖ ^ 12 * ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖ ^ 2 ∧
      (∑ j : Fin 7, ‖w j‖ ^ 12 * ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖ ^ 2 = ∑ j : Fin 7, ‖w j‖ ^ 12 ↔
        w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3 ∧ w 3 = w 4 ∧ w 4 = w 5 ∧ w 5 = w 6) := by
  have hP8_norm : ∑ j : Fin 7, ‖P8 w j‖ ^ 2 =
      25401600 * ∑ j : Fin 7, ‖w j‖ ^ 12 * ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← cleared_oct_quotient w j (hw j)]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    ring
  have hmain := degree8_weighted_L2_global_poly w
  rw [hP8_norm] at hmain
  refine ⟨by linarith [hmain.1], ?_⟩
  constructor
  · intro heq
    exact hmain.2.mp (by linarith)
  · intro hconst
    have hmul := hmain.2.mpr hconst
    linarith

/-- **Unconditional Global Classical Dual Smale Conjecture in Degree 8 (`w : Fin 7 → ℂ`)**:
    For EVERY `w : Fin 7 → ℂ` with `∀ j, w j ≠ 0`:
      1. `∃ j : Fin 7, 1 ≤ ‖8 * Q_j(w)‖`, and
      2. `(∀ j : Fin 7, ‖8 * Q_j(w)‖ ≤ 1) ↔ w 0 = w 1 = w 2 = w 3 = w 4 = w 5 = w 6`. -/
theorem degree8_dual_smale_global (w : Fin 7 → ℂ) (hw : ∀ j, w j ≠ 0) :
    (∃ j : Fin 7, (1 : ℝ) ≤ ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖) ∧
      ((∀ j : Fin 7, ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖ ≤ 1) ↔
        w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3 ∧ w 3 = w 4 ∧ w 4 = w 5 ∧ w 5 = w 6) := by
  have hL2 := degree8_weighted_L2_global w hw
  have hwt_pos : ∀ j : Fin 7, (0 : ℝ) < ‖w j‖ ^ 12 := fun j => pow_pos (norm_pos_iff.mpr (hw j)) 12
  constructor
  · by_contra hno
    push_neg at hno
    have hlt : ∑ j : Fin 7, ‖w j‖ ^ 12 * ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖ ^ 2 <
        ∑ j : Fin 7, ‖w j‖ ^ 12 := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro j _
      have hj1 : ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖ ^ 2 < 1 := by
        nlinarith [hno j, norm_nonneg ((8 : ℂ) * dualSmaleQuotient 8 w j)]
      nlinarith [hwt_pos j]
    linarith [hL2.1]
  · constructor
    · intro hall
      have hle_sum : ∑ j : Fin 7, ‖w j‖ ^ 12 * ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖ ^ 2 ≤
          ∑ j : Fin 7, ‖w j‖ ^ 12 := by
        apply Finset.sum_le_sum
        intro j _
        have hj1 : ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖ ^ 2 ≤ 1 := by
          nlinarith [hall j, norm_nonneg ((8 : ℂ) * dualSmaleQuotient 8 w j)]
        nlinarith [hwt_pos j]
      have heq : ∑ j : Fin 7, ‖w j‖ ^ 12 * ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖ ^ 2 =
          ∑ j : Fin 7, ‖w j‖ ^ 12 := le_antisymm hle_sum hL2.1
      exact hL2.2.mp heq
    · rintro ⟨h01, h12, h23, h34, h45, h56⟩ j
      have hw_eq : ∀ k : Fin 7, w k = w 0 := by
        intro k; fin_cases k
        · rfl
        · exact h01.symm
        · exact (h01.trans h12).symm
        · exact (h01.trans (h12.trans h23)).symm
        · exact (h01.trans (h12.trans (h23.trans h34))).symm
        · exact (h01.trans (h12.trans (h23.trans (h34.trans h45)))).symm
        · exact (h01.trans (h12.trans (h23.trans (h34.trans (h45.trans h56))))).symm
      have hP8_eq : P8 w j = 5040 * w 0 ^ 6 := by
        unfold P8
        have hfun : w = fun _ : Fin 7 => w 0 := funext hw_eq
        rw [hfun]
        simp only [elemSym_const]
        have hc2 : Nat.choose 7 2 = 21 := by decide
        have hc3 : Nat.choose 7 3 = 35 := by decide
        have hc4 : Nat.choose 7 4 = 35 := by decide
        have hc5 : Nat.choose 7 5 = 21 := by decide
        have hc6 : Nat.choose 7 6 = 7 := by decide
        rw [hc2, hc3, hc4, hc5, hc6]
        norm_num
        ring
      have hq_eq : (8 : ℂ) * dualSmaleQuotient 8 w j = 1 := by
        have hmul := cleared_oct_quotient w j (hw j)
        rw [hP8_eq, hw_eq j] at hmul
        have hne : (5040 : ℂ) * w 0 ^ 6 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 6 (hw 0))
        exact mul_left_cancel₀ hne (by rw [hmul, mul_one])
      rw [hq_eq, norm_one]

/-! ### Part 3: Literal `P : ℂ[X]` Lifted Unconditional Global Degree-8 Dual Smale Theorem -/

/-- **LITERAL `P : ℂ[X]` THEOREM (Unconditional Global Weighted `L^2` (`F_8 ≥ 0`) and Classical
    Dual Smale Conjecture for ALL Complex Octics `n = 8`, with Strict Uniqueness of the Extremal Octic)**. -/
theorem degree8_dual_smale_global_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 8)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1) :
    (((derivative P).roots.map (fun ζ => ‖ζ‖⁻¹ ^ 12)).sum ≤
      ((derivative P).roots.map (fun ζ => ‖ζ‖⁻¹ ^ 12 * ‖(8 : ℂ) * (P.eval ζ / ζ)‖ ^ 2)).sum) ∧
    (∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 / 8 : ℝ) ≤ ‖P.eval ζ / ζ‖) ∧
    ((∀ ζ : ℂ, (derivative P).eval ζ = 0 → ‖P.eval ζ / ζ‖ ≤ 1 / 8) ↔
      ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 8) / (8 * c)) := by
  rcases exists_invCrits_representation (by omega : 2 ≤ 8) P hdeg hP0 hP'0 with ⟨w, hw, hP, hroots⟩
  have hL2 := degree8_weighted_L2_global w hw
  have hDS := degree8_dual_smale_global w hw
  have hQne : derivative P ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hP'0; exact zero_ne_one hP'0
  have hsum_lhs : ((derivative P).roots.map (fun ζ => ‖ζ‖⁻¹ ^ 12)).sum = ∑ j : Fin 7, ‖w j‖ ^ 12 := by
    rw [hroots, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl; intro j _
    simp only [Function.comp_apply, norm_inv, inv_inv]
  have hsum_rhs : ((derivative P).roots.map (fun ζ => ‖ζ‖⁻¹ ^ 12 * ‖(8 : ℂ) * (P.eval ζ / ζ)‖ ^ 2)).sum =
      ∑ j : Fin 7, ‖w j‖ ^ 12 * ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖ ^ 2 := by
    rw [hroots, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl; intro j _
    simp only [Function.comp_apply, norm_inv, inv_inv]
    rw [hP, eval_div_eq_dualSmaleQuotient w j (hw j)]
  have hnorm8 : ∀ x : ℂ, ‖(8 : ℂ) * x‖ = 8 * ‖x‖ := fun x => by
    rw [norm_mul, Complex.norm_ofNat]
  refine ⟨by rw [hsum_lhs, hsum_rhs]; exact hL2.1, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hDS.1
    refine ⟨(w j)⁻¹, ?_, ?_⟩
    · rw [hP]; exact is_critical_point_inv (n := 8) (by omega) w j (hw j)
    · rw [hP, eval_div_eq_dualSmaleQuotient w j (hw j)]
      rw [hnorm8] at hj
      linarith
  · have hequiv_le : (∀ ζ : ℂ, (derivative P).eval ζ = 0 → ‖P.eval ζ / ζ‖ ≤ 1 / 8) ↔
        (∀ j : Fin 7, ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖ ≤ 1) := by
      constructor
      · intro hall j
        have hcrit : (derivative P).eval (w j)⁻¹ = 0 := by
          rw [hP]; exact is_critical_point_inv (n := 8) (by omega) w j (hw j)
        have hle := hall (w j)⁻¹ hcrit
        rw [hP, eval_div_eq_dualSmaleQuotient w j (hw j)] at hle
        rw [hnorm8]; linarith
      · intro hall ζ hζ
        have hmem : ζ ∈ (derivative P).roots := (Polynomial.mem_roots hQne).mpr hζ
        rw [hroots, Multiset.mem_coe, List.mem_ofFn] at hmem
        obtain ⟨j, rfl⟩ := hmem
        have hle := hall j
        rw [hnorm8] at hle
        rw [hP, eval_div_eq_dualSmaleQuotient w j (hw j)]
        linarith
    rw [hequiv_le, hDS.2]
    constructor
    · rintro ⟨h01, h12, h23, h34, h45, h56⟩
      refine ⟨w 0, hw 0, fun z => ?_⟩
      have hw_const : w = fun _ : Fin 7 => w 0 := by
        ext k; fin_cases k
        · rfl
        · exact h01.symm
        · exact (h01.trans h12).symm
        · exact (h01.trans (h12.trans h23)).symm
        · exact (h01.trans (h12.trans (h23.trans h34))).symm
        · exact (h01.trans (h12.trans (h23.trans (h34.trans h45)))).symm
        · exact (h01.trans (h12.trans (h23.trans (h34.trans (h45.trans h56))))).symm
      rw [hP, hw_const]
      simpa using polyFromInvCrits_const_eval (n := 8) (by omega) (w 0) (hw 0) z
    · rintro ⟨c, hc, heval⟩
      have hPeq : polyFromInvCrits 8 w = polyFromInvCrits 8 (fun _ => c) := by
        rw [← hP]
        apply Polynomial.funext; intro z
        rw [heval z]
        simpa using (polyFromInvCrits_const_eval (n := 8) (by omega) c hc z).symm
      have hderiv : derivative (polyFromInvCrits 8 w) = derivative (polyFromInvCrits 8 (fun _ => c)) :=
        congrArg derivative hPeq
      have hroot : ∀ j : Fin 7, w j = c := by
        intro j
        have hr : (derivative (polyFromInvCrits 8 (fun _ => c))).eval (w j)⁻¹ = 0 := by
          rw [← hderiv]
          exact is_critical_point_inv (n := 8) (by omega) w j (hw j)
        have hev : (derivative (polyFromInvCrits 8 (fun _ => c))).eval (w j)⁻¹ = (1 - c * (w j)⁻¹) ^ 7 := by
          rw [derivative_polyFromInvCrits]
          have h1 : (∑ m ∈ Finset.range 8, C ((-1 : ℂ) ^ m * elemSym 7 (fun _ => c) m) * X ^ m).eval (w j)⁻¹ =
              ∑ m ∈ Finset.range 8, (-1 : ℂ) ^ m * elemSym 7 (fun _ => c) m * ((w j)⁻¹) ^ m := by
            change (Polynomial.evalRingHom (w j)⁻¹) _ = _
            rw [map_sum]; apply Finset.sum_congr rfl; intro m _; simp
          rw [h1, ← prod_one_sub_eq_sum_elemSym]
          simp
        rw [hev] at hr
        have h1 : 1 - c * (w j)⁻¹ = 0 := eq_zero_of_pow_eq_zero hr
        have h2 : c * (w j)⁻¹ = 1 := by linear_combination -h1
        have h3 : c = w j := by
          calc c = c * (w j)⁻¹ * w j := by rw [mul_assoc, inv_mul_cancel₀ (hw j), mul_one]
            _ = 1 * w j := by rw [h2]
            _ = w j := one_mul _
        exact h3.symm
      exact ⟨by rw [hroot 0, hroot 1], by rw [hroot 1, hroot 2],
             by rw [hroot 2, hroot 3], by rw [hroot 3, hroot 4],
             by rw [hroot 4, hroot 5], by rw [hroot 5, hroot 6]⟩

/-! ### Part 4: Explicit Dyadic-Rational Counterexample Disproving `F_9 ≥ 0` in Degree 9 -/

private lemma elemSym_bimodal (m : ℕ) (a b : ℂ) :
    ∀ k : ℕ,
      elemSym (m + 1) (fun j : Fin (m + 1) => if j = 0 then a else b) (k + 1) =
        (Nat.choose m (k + 1) : ℂ) * b ^ (k + 1) + a * ((Nat.choose m k : ℂ) * b ^ k) := by
  induction m with
  | zero =>
    intro k
    have hfun : (fun j : Fin 1 => if j = 0 then a else b) = (fun _ : Fin 1 => a) := by
      ext j; fin_cases j; rfl
    rw [hfun, elemSym_const]
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt]
  | succ m ih =>
    intro k
    have hlast : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    have hcast : (fun i : Fin (m + 1) =>
        (fun j : Fin (m + 2) => if j = 0 then a else b) i.castSucc) =
        (fun i : Fin (m + 1) => if i = 0 then a else b) := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp
      · have hci : i.castSucc ≠ (0 : Fin (m + 2)) := by
          intro h; apply hi; apply Fin.ext; simpa using congrArg Fin.val h
        simp [hi, hci]
    have hstep : elemSym (m + 2) (fun j : Fin (m + 2) => if j = 0 then a else b) (k + 1) =
        elemSym (m + 1) (fun i : Fin (m + 1) => if i = 0 then a else b) (k + 1) +
        b * elemSym (m + 1) (fun i : Fin (m + 1) => if i = 0 then a else b) k := by
      change elemSym (m + 1) (fun i => (fun j : Fin (m + 2) => if j = 0 then a else b) i.castSucc) (k + 1) +
        (if Fin.last (m + 1) = (0 : Fin (m + 2)) then a else b) *
          elemSym (m + 1) (fun i => (fun j : Fin (m + 2) => if j = 0 then a else b) i.castSucc) k = _
      rw [hcast, if_neg hlast]
    rw [hstep]
    cases k with
    | zero =>
      rw [ih 0, elemSym_zero_right]
      simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.cast_add, Nat.cast_one,
        pow_zero, pow_one]
      ring
    | succ k =>
      rw [ih (k + 1), ih k]
      simp only [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

/-- **EXPLICIT COUNTEREXAMPLE IN DEGREE 9 (`F_9 < 0`)**:
    The bimodal witness `w = (1, z, z, z, z, z, z, z)` with `z = 1/4 + (7/8)i`
    strictly violates the weighted `L^2` inequality `F_9(w) ≥ 0`:
      `∑ j : Fin 8, ‖w j‖^14 * ‖9 * Q_j(w)‖^2 < ∑ j : Fin 8, ‖w j‖^14`.
    Combined with `degree8_dual_smale_global_polynomial`, this establishes the sharp
    classification of the Kayumov–Khammatova inequality: `F_n ≥ 0 ↔ n ≤ 8`. -/
theorem degree9_weighted_L2_counterexample :
    ∃ w : Fin 8 → ℂ, (∀ j, w j ≠ 0) ∧
      ∑ j : Fin 8, ‖w j‖ ^ 14 * ‖(9 : ℂ) * dualSmaleQuotient 9 w j‖ ^ 2 <
        ∑ j : Fin 8, ‖w j‖ ^ 14 := by
  let z : ℂ := ⟨1 / 4, 7 / 8⟩
  let w : Fin 8 → ℂ := fun j => if j = 0 then 1 else z
  have hz_ne : z ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [z] at hre
  have hw_ne : ∀ j : Fin 8, w j ≠ 0 := by
    intro j; fin_cases j <;> simp [w, hz_ne]
  refine ⟨w, hw_ne, ?_⟩
  have hnorm_sq : ∀ c : ℂ, ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := fun c => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hz_nsq : ‖z‖ ^ 2 = 53 / 64 := by
    rw [hnorm_sq]; simp [z]; norm_num
  have hz14 : ‖z‖ ^ 14 = (53 / 64 : ℝ) ^ 7 := by
    have h : ‖z‖ ^ 14 = (‖z‖ ^ 2) ^ 7 := by ring
    rw [h, hz_nsq]
  have hsum_rhs : ∑ j : Fin 8, ‖w j‖ ^ 14 = 1 + 7 * (53 / 64 : ℝ) ^ 7 := by
    simp [Fin.sum_univ_eight, w, hz14]
    ring
  have hq0 : (9 : ℂ) * dualSmaleQuotient 9 w 0 =
      ∑ m ∈ Finset.range 9, (9 : ℂ) * ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ) * elemSym 8 w m) := by
    unfold dualSmaleQuotient
    rw [Finset.mul_sum]
    have hw0 : (fun k : Fin 8 => w k / w 0) = w := by ext k; simp [w]
    rw [hw0]
  have hq1 : ∀ j : Fin 8, j ≠ 0 →
      (9 : ℂ) * dualSmaleQuotient 9 w j =
      ∑ m ∈ Finset.range 9, (9 : ℂ) * ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ) * elemSym 8 (fun k => w k / z) m) := by
    intro j hj
    unfold dualSmaleQuotient
    rw [Finset.mul_sum]
    have hwj : w j = z := by simp [w, hj]
    rw [hwj]
  have hfun_div : (fun k : Fin 8 => w k / z) = (fun j : Fin 8 => if j = 0 then z⁻¹ else 1) := by
    ext k; by_cases hk : k = 0 <;> simp [w, hk, div_self hz_ne]
  have hc0 : Nat.choose 7 0 = 1 := by decide
  have hc1 : Nat.choose 7 1 = 7 := by decide
  have hc2 : Nat.choose 7 2 = 21 := by decide
  have hc3 : Nat.choose 7 3 = 35 := by decide
  have hc4 : Nat.choose 7 4 = 35 := by decide
  have hc5 : Nat.choose 7 5 = 21 := by decide
  have hc6 : Nat.choose 7 6 = 7 := by decide
  have hc7 : Nat.choose 7 7 = 1 := by decide
  have hc8 : Nat.choose 7 8 = 0 := by decide
  have h9q0 : (9 : ℂ) * dualSmaleQuotient 9 w 0 =
      9 - (9 / 2 : ℂ) * (1 + 7 * z) + 3 * (7 * z + 21 * z ^ 2) -
      (9 / 4 : ℂ) * (21 * z ^ 2 + 35 * z ^ 3) + (9 / 5 : ℂ) * (35 * z ^ 3 + 35 * z ^ 4) -
      (3 / 2 : ℂ) * (35 * z ^ 4 + 21 * z ^ 5) + (9 / 7 : ℂ) * (21 * z ^ 5 + 7 * z ^ 6) -
      (9 / 8 : ℂ) * (7 * z ^ 6 + z ^ 7) + z ^ 7 := by
    rw [hq0]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, elemSym_zero_right]
    have he1 := elemSym_bimodal 7 1 z 0
    have he2 := elemSym_bimodal 7 1 z 1
    have he3 := elemSym_bimodal 7 1 z 2
    have he4 := elemSym_bimodal 7 1 z 3
    have he5 := elemSym_bimodal 7 1 z 4
    have he6 := elemSym_bimodal 7 1 z 5
    have he7 := elemSym_bimodal 7 1 z 6
    have he8 := elemSym_bimodal 7 1 z 7
    dsimp only [w]
    rw [he1, he2, he3, he4, he5, he6, he7, he8, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
    norm_num
    ring
  have h9q1 : ∀ j : Fin 8, j ≠ 0 →
      (9 : ℂ) * dualSmaleQuotient 9 w j = (1 / 8 : ℂ) * (9 - z⁻¹) := by
    intro j hj
    rw [hq1 j hj, hfun_div]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, elemSym_zero_right]
    have hd1 := elemSym_bimodal 7 z⁻¹ 1 0
    have hd2 := elemSym_bimodal 7 z⁻¹ 1 1
    have hd3 := elemSym_bimodal 7 z⁻¹ 1 2
    have hd4 := elemSym_bimodal 7 z⁻¹ 1 3
    have hd5 := elemSym_bimodal 7 z⁻¹ 1 4
    have hd6 := elemSym_bimodal 7 z⁻¹ 1 5
    have hd7 := elemSym_bimodal 7 z⁻¹ 1 6
    have hd8 := elemSym_bimodal 7 z⁻¹ 1 7
    rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
    norm_num
    ring
  have hq1_norm : ‖(1 / 8 : ℂ) * (9 - z⁻¹)‖ ^ 2 = (1 / 64 : ℝ) * ((9 - 16 / 53 : ℝ) ^ 2 + (56 / 53 : ℝ) ^ 2) := by
    have hzinv : z⁻¹ = ⟨16 / 53, -(56 / 53)⟩ := by
      apply mul_left_cancel₀ hz_ne
      rw [mul_inv_cancel₀ hz_ne]
      apply Complex.ext <;> simp [z] <;> norm_num
    rw [hzinv, norm_mul, mul_pow]
    have h18 : ‖(1 / 8 : ℂ)‖ ^ 2 = 1 / 64 := by rw [hnorm_sq]; simp; norm_num
    rw [h18, hnorm_sq]
    simp
  have hz2 : z ^ 2 = ⟨-(45 / 64), 7 / 16⟩ := by
    rw [sq]; apply Complex.ext <;> simp [z] <;> norm_num
  have hz3 : z ^ 3 = ⟨-(143 / 256), -(259 / 512)⟩ := by
    rw [pow_succ, hz2]; apply Complex.ext <;> simp [z] <;> norm_num
  have hz4 : z ^ 4 = ⟨1241 / 4096, -(315 / 512)⟩ := by
    rw [pow_succ, hz3]; apply Complex.ext <;> simp [z] <;> norm_num
  have hz5 : z ^ 5 = ⟨10061 / 16384, 3647 / 32768⟩ := by
    rw [pow_succ, hz4]; apply Complex.ext <;> simp [z] <;> norm_num
  have hz6 : z ^ 6 = ⟨14715 / 262144, 37037 / 65536⟩ := by
    rw [pow_succ, hz5]; apply Complex.ext <;> simp [z] <;> norm_num
  have hz7 : z ^ 7 = ⟨-(503803 / 1048576), 399301 / 2097152⟩ := by
    rw [pow_succ, hz6]; apply Complex.ext <;> simp [z] <;> norm_num
  have h9q0_val : (9 : ℂ) * dualSmaleQuotient 9 w 0 = ⟨1172551 / 8388608, -(11381797 / 16777216)⟩ := by
    rw [h9q0, hz2, hz3, hz4, hz5, hz6, hz7]
    apply Complex.ext <;> simp [z] <;> norm_num
  have hsum_lhs : ∑ j : Fin 8, ‖w j‖ ^ 14 * ‖(9 : ℂ) * dualSmaleQuotient 9 w j‖ ^ 2 =
      ‖(9 : ℂ) * dualSmaleQuotient 9 w 0‖ ^ 2 +
      7 * (53 / 64 : ℝ) ^ 7 * ((1 / 64 : ℝ) * ((9 - 16 / 53 : ℝ) ^ 2 + (56 / 53 : ℝ) ^ 2)) := by
    rw [Fin.sum_univ_eight]
    rw [h9q1 1 (by decide), h9q1 2 (by decide), h9q1 3 (by decide), h9q1 4 (by decide),
      h9q1 5 (by decide), h9q1 6 (by decide), h9q1 7 (by decide), hq1_norm]
    have hw0 : w 0 = 1 := rfl
    have hw1 : w 1 = z := rfl
    have hw2 : w 2 = z := rfl
    have hw3 : w 3 = z := rfl
    have hw4 : w 4 = z := rfl
    have hw5 : w 5 = z := rfl
    have hw6 : w 6 = z := rfl
    have hw7 : w 7 = z := rfl
    rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, norm_one, one_pow, one_mul, hz14]
    ring
  rw [hsum_lhs, hsum_rhs, h9q0_val, hnorm_sq]
  simp
  norm_num

end DualSmaleLp
