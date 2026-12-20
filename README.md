# Refuting the Quadratic Block-Length Conjecture for Permutation-Invariant Quantum Codes

[![DOI](https://zenodo.org/badge/github/1504392507.svg)](https://doi.org/10.5281/zenodo.25453149)
[![Verify Lean 4 Proof](https://github.com/tia0x546961/pi-deletion-code-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/tia0x546961/pi-deletion-code-lean4/actions/workflows/verify.yml)

**Author:** Tianyu He (Southern University of Science and Technology, SUSTC) — `12611201@mail.sustech.edu.cn`  
**Archival DOI:** [10.5281/zenodo.25453149](https://doi.org/10.5281/zenodo.25453149)

This repository contains the research paper, exact rational certificates, numerical verification scripts, and **complete first-principles Lean 4 formalization** refuting Conjecture 3.1 of Bond, Minář, Ozols, Safavi-Naini, and Visnevskyi (*"Permutation-invariant codes: a numerical study and qudit constructions"*, `arXiv:2603.10981`).

## Main Result

Conjecture 3.1 of `arXiv:2603.10981` conjectures that every qubit permutation-invariant (PI) quantum error-correcting code encoding 1 logical qubit into $n$ physical qubits with distance $d$ (correcting $t = d - 1$ deletions) satisfies $n(d) \ge (3d^2 + 1)/4$.

Using the **Wigner time-reversal (Kramers doublet) selection rule** on odd $n$ with mixed-parity Dicke support ($|1_L\rangle = \Theta|0_L\rangle$, $b_r = (-1)^r \overline{a_{n-r}}$), we prove that all even-rank spherical tensor Knill–Laflamme conditions vanish identically, reducing the $2(2m+1)^2$ equations for odd distance $d = 2m + 1$ to an equivalent reduced system of $3m^2 + 2m$ quadratic equations. Heuristic parameter counting (modulo the 3-dimensional continuous symmetry group $\mathbb{R}_{>0} \times \mathrm{SO}(2)^2$) then suggests a threshold at odd $n \ge (3d^2 - 2d + 7)/4$.

We exhibit and rigorously certify an exact **$((59, 2, 9))$** qubit PI code ($n = 59 < 61 = (3 \cdot 9^2 + 1)/4$)—our sole machine-verified counterexample in Lean 4—and additionally report uncertified high-precision **numerical candidates** at **$((87, 2, 11))$** ($87 < 91$, Dicke KL residual $4.3 \times 10^{-15}$) and **$((123, 2, 13))$** ($123 < 127$, residual $6.4 \times 10^{-15}$).

## Repository Layout

- `paper.tex` — Complete publication-grade LaTeX manuscript with full proofs, tables, certified witness, and verified bibliography.
- `lean/` — Self-contained Lean 4 (`v4.37.1`) formal verification project `PIDeletionCode` (6,704 lines, **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**):
  - `PIDeletionCode/Real.lean` — Cauchy-sequence construction of $\mathbb{R}$, ordered field, `sqrt`, completeness.
  - `PIDeletionCode/QuantumCode.lean` — $\mathbb{C}$, $(\mathbb{C}^2)^{\otimes n}$, $S_n$-invariance, arbitrary-position deletion Kraus operators `delKraus`, arbitrary $t$-qubit operators `applyOp`, downward Pascal induction, and exact Hilbert-space equivalence `pi_code_of_binom_kl`.
  - `PIDeletionCode/Kramers.lean` — General Wigner time-reversal reduction theorem `kramers_reduction` for all odd $n$ and even $t = 2m \le n$.
  - `PIDeletionCode/BanachQuadratic.lean` — Pure-algebraic Krawczyk/Banach fixed-point theorem `exists_exact_root_of_krawczyk`.
  - `PIDeletionCode/CertUtil.lean` — Dual-`Nat` signed accumulators and verified linear-time Pascal table `pascalRow`.
  - `PIDeletionCode/CertData59.lean`, `CertMatrixL59.lean`, `CertMatrixR59.lean` — Pure-kernel `rfl` certificate checks for the $((59, 2, 9))$ code.
  - `PIDeletionCode/Certificate59.lean` — Algebraic bridge to `exists_exact_kramers_59`.
  - `PIDeletionCode/Main.lean` — Flagship theorem `disproof_bond_et_al_conjecture_3_1`.
- `scripts/generate_cert59.py` — Reproduces the exact rational $((59, 2, 9))$ certificate and emits `CertData59.lean`, `CertMatrixL59.lean`, `CertMatrixR59.lean`, and `data/code_59_2_9.json`.
- `scripts/verify_higher_d.py` — Reproduces and audits real Kramers codes for $d = 3, 5, 7, 9, 11, 13$ directly on the raw Dicke-basis Knill–Laflamme matrices.
- `data/code_59_2_9.json`, `data/kramers_family_summary.json` — Exported exact witness data and verification summaries.

## Verifying the Lean 4 Proof

```bash
cd lean
lake build
lake env lean --stdin << 'EOF'
import PIDeletionCode
#print axioms PIDeletionCode.disproof_bond_et_al_conjecture_3_1
EOF
```

Expected axiom output:
```text
'PIDeletionCode.disproof_bond_et_al_conjecture_3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```
