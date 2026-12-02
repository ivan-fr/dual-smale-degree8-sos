/-
  DualSmaleLp.lean — Root library entry point for the pure-kernel Lean 4.36.0
  Sum-of-Squares verification of:
    1. F_8(P) ≥ 0 (global weighted L^2 Dual Smale inequality in degree 8),
    2. Classical Dual Smale Mean Value Conjecture in degree 8 with strict uniqueness,
    3. Explicit dyadic-rational counterexample proving F_9 < 0 in degree 9
       (completing the sharp dichotomy F_n ≥ 0 ↔ n ≤ 8).
-/

import DualSmaleLp.Defs
import DualSmaleLp.Degree8L2Global
