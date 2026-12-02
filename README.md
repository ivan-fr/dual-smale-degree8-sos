# Pure-Kernel Lean 4 Sum-of-Squares Proof of $F_8 \ge 0$, the Degree-8 Dual Smale Conjecture, and the Sharp Threshold $F_n \ge 0 \iff n \le 8$

This repository contains the **unconditional, pure-kernel Lean 4.36.0** formalization and accompanying preprint ([`paper/main.pdf`](paper/main.pdf) | [LaTeX source](paper/main.tex)) of:

1. **Global Weighted $L^2$ Dual Smale Inequality in Degree $n = 8$ ($F_8 \ge 0$)** (`DualSmaleLp.degree8_weighted_L2_global`):
   $$\sum_{j=1}^{7} |w_j|^{12} \le \sum_{j=1}^{7} |w_j|^{12} |8 Q_j(w)|^2 \qquad (\forall w \in (\mathbb{C}^\times)^7),$$
   resolving the sole remaining undecided degree of the Kayumov–Khammatova (2026) Tischler–Tyson inequality.
2. **Classical Dual Smale Mean Value Conjecture in Degree $n = 8$ with Strict Uniqueness** (`DualSmaleLp.degree8_dual_smale_global_polynomial`):
   For every normalized complex octic $P \in \mathbb{C}[z]$ ($\deg P = 8$, $P(0) = 0$, $P'(0) = 1$),
   - $\exists \zeta \in \mathbb{C}$ with $P'(\zeta) = 0$ and $\left|\frac{P(\zeta)}{\zeta}\right| \ge \frac{1}{8}$, and
   - $\max_{P'(\zeta) = 0} \left|\frac{P(\zeta)}{\zeta}\right| \le \frac{1}{8} \iff \exists c \in \mathbb{C}^\times,\ P(z) = \frac{1 - (1 - cz)^8}{8c}$.
3. **Explicit Dyadic-Rational Counterexample in Degree $n = 9$ ($F_9 < 0$)** (`DualSmaleLp.degree9_weighted_L2_counterexample`):
   The bimodal witness $w = (1, z, z, z, z, z, z, z)$ with $z = \frac{1}{4} + \frac{7}{8}i$ strictly violates $F_9 \ge 0$, completing the exact dichotomy **$F_n \ge 0 \iff n \le 8$**.

## Proof Architecture (Zero Interval Arithmetic, Pure Kernel `rfl`)

- **565-Orbit Canonical Reflection Engine** (`DualSmaleLp/Degree8L2/Core.lean`, `Seed.lean`):
  Evaluates multisymmetric power-sum identities in $\mathbb{C}^7$ over all 565 conjugate orbits of $(6, 6)$-monomials via a balanced binary search tree verified strictly by `rfl`.
- **5 Strictly Positive Definite $U(1) \times \mathbb{Z}_2$-Graded Single-Index Blocks**:
  `s60` (dim 29), `s33o` (dim 45), `s51` (dim 63), `s33e` (dim 63), `s42` (dim 97) — each certified strictly positive definite via exact integer lower-triangular Cholesky + strict diagonal dominance (`n8EvalGramRe_nonneg_of_cholDD`).
- **8 Explicit Integer Distinct-Pair Squares** (`Pair0`–`Pair7` across `sym_33`, `sym_42`, `anti_33`, `sym_51`) + explicit uniqueness distinct-pair square $W_{\mathrm{uniq},8}(w) = \sum_{j \ne l} |(w_l - w_j) w_j q_{1,1}^2|^2$.
- **Zero-Trust Verification**: Every reduction is checked inside Lean 4.36.0's kernel with **zero** `sorry`, **zero** `admit`, **zero** `native_decide`, and **zero** custom axioms — depending strictly on `[propext, Classical.choice, Quot.sound]`.

## Continuous Integration (Staged Parallel Shards)

GitHub Actions builds all 46 micro-shards in parallel across low-RAM single-threaded (`lake build -j 1`) runners and runs the strict axiom audit (`lean/check_axioms.lean`).

```bash
cd lean
lake exe cache get
lake build DualSmaleLp
lake env lean check_axioms.lean
```
