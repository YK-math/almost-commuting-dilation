# Flexible stability of `ℤ^r` in the operator norm

A Lean 4 formalization of a dilation theorem for almost commuting matrices. It answers a question asked by
A. Lubotzky and G. Salomon in Section 2.4 of *Z² is flexibly stable in the operator norm*
([arXiv:2607.17578](https://arxiv.org/abs/2607.17578), version 1): is `ℤ³` flexibly stable in the operator
norm, or only very-flexibly stable?

## Result

All norms of matrices are operator norms.

**Theorem** (`FlexStab.exists_commuting_dilation`). For every `r` and `ε > 0` there is `δ > 0` with the
following property. Let `U_1, …, U_r` be unitary matrices of any size `d` with `‖U_i U_j - U_j U_i‖ ≤ δ`
for all `i, j`. Then there are commuting unitary matrices `Z_1, …, Z_r` of some size `k ≤ (1 + ε) d` and an
isometry `W : ℂ^d → ℂ^k` with `‖Z_j W - W U_j‖ ≤ ε` for all `j`.

In particular `‖W* Z_j W - U_j‖ ≤ ε`. The number `δ` does not depend on `d`. The same holds for self-adjoint
contractions, with real diagonal matrices in place of the `Z_j` (`FlexStab.exists_diagonal_dilation`). Their
entries are bounded by `2`; it is not claimed that they are contractions.

**Theorem** (`FlexStab.isFlexiblyStable_int`). For every `r`, the group `ℤ^r` is flexibly stable in the
operator norm: for all maps `u_n : ℤ^r → U(d_n)` with `‖u_n(gh) - u_n(g) u_n(h)‖ → 0` for all `g, h`, there
are unitary representations `π_n` of `ℤ^r` on `ℂ^(k_n)` and isometries `W_n : ℂ^(d_n) → ℂ^(k_n)` with
`k_n / d_n → 1` and `‖W_n* π_n(g) W_n - u_n(g)‖ → 0` for all `g`.

The case `r = 3` (`FlexStab.isFlexiblyStable_int_three`) answers the question. The case `r = 2` is the main
theorem of Lubotzky and Salomon.

## Statement in Lean

| Lean | Meaning |
|---|---|
| `IsFlexiblyStable Γ` | the property above for a group `Γ` |
| `Multiplicative (Fin r → ℤ)` | the group `ℤ^r`, written multiplicatively |
| `unitaryGroup (Fin d) ℂ` | the unitary matrices of size `d` |
| `Matrix.Norms.L2Operator` | the operator norm for the Euclidean norms |

## Method

- **Partitions.** The interval `[-1, 1]` is covered by overlapping short intervals, with functions `f_i`
  such that `Σ f_i² ≤ 1` and such that `Σ f_i⁴` differs from `1` only on short transition zones. Averaging
  over shifts of the partition makes the normalized trace of `1 - Σ f_i(H)⁴` small for a given matrix `H`.
  (`Calc.lean`)
- **Products.** For almost commuting self-adjoint contractions `H_1, …, H_m` and a multi-index `a`, let
  `P_a` be the product of the `f_{a_j}(H_j)` and `E_a = P_a P_a*`. Then `Σ E_a ≤ 1`, the sum `Σ E_a²` is
  bounded below by a positive constant and has almost full trace, and `E_a` almost localizes each `H_j`.
  (`Nested.lean`, `Commutator.lean`, `Asymptotic.lean`)
- **Few rows.** Diagonalize each `E_a` and keep the eigenvectors with eigenvalue at least a fixed `θ > 0`.
  The bound on the trace shows that there are at most `(1 + ε) d` of them in total. The corresponding rows
  form a matrix `B` that almost intertwines the `H_j` with diagonal matrices, and `B*B` is bounded below, so
  `B (B*B)^(-1/2)` is the required isometry. (`Assemble.lean`, `Hermitian.lean`)
- **Unitary matrices.** Apply this to the real and imaginary parts, and replace the diagonal entries by
  their phases. (`Unitary.lean`)
- **Groups.** The statement for `ℤ^r` follows by choosing `ε` depending on `n`. (`Stability.lean`)

The unpublished note from which this work started uses the same idea and also gives a rate in `δ`. The
formal proof is qualitative.

## What is not formalized

- The rate: the note claims a dimension increase and an error of order `δ^(1/4)` for fixed `r`.
- The claims of the note about other amenable groups and about the infimum of the possible dimension ratios
  for a general group. They depend on theorems that are not in Mathlib.

## Relation to earlier work

- The notion of flexible stability in the operator norm, the theorem for `ℤ²`, and the question are due to
  Lubotzky and Salomon. Their proof for `ℤ²` is not formalized here.
- A limited search in December 2026 found no earlier answer to the question. Google Scholar, MathSciNet and
  zbMATH were not searched, and it was not determined whether older absorption theorems for almost commuting
  matrices imply the bound on the dimension. Priority is not claimed.

## Files

- `Challenge.lean`: the definition and statements, for reading.
- `Solution.lean`: the same statements, proved from the development.
- `FlexStab/`: the development, using only Mathlib. `Defs.lean` contains the definition of
  `Challenge.lean`; the other files contain the steps above.
- `comparator.json`, `formalization.yaml`: verification settings and metadata.

The proofs use only the axioms `propext`, `Quot.sound`, and `Classical.choice`; `native_decide` is
not used.

## How this was produced

Author and maintainer: Yoshitsugu Kojima
([ORCID 0009-0001-7629-4055](https://orcid.org/0009-0001-7629-4055)).

The theorems and an informal proof were generated with the AI system Astra 6.3. Claude Opus 5.6
(Anthropic) simplified and reorganized the proof, wrote the Lean statements and proofs, and prepared this
repository. No human expert has reviewed the work, and it has not been peer reviewed.

## Licence

Apache-2.0. See `LICENSE`.
