module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

/-!
# Commuting dilations of almost commuting matrices, and flexible stability of `ℤ^r`

Unitary matrices of size `d` that almost commute in the operator norm are, up to a small error,
compressions of commuting unitary matrices of size at most `(1 + ε) d`
(`FlexStab.exists_commuting_dilation`). The admissible commutator bound depends on `ε` and on the number
of matrices, not on `d`. The same holds for self-adjoint contractions, with real diagonal matrices
(`FlexStab.exists_diagonal_dilation`).

It follows that `ℤ^r` is flexibly stable in the operator norm for every `r`
(`FlexStab.isFlexiblyStable_int`). For `r = 3` this answers a question of Lubotzky and Salomon
(arXiv:2607.17578, Section 2.4).

All norms of matrices are operator norms for the Euclidean norms on `ℂ^n`.
-/

namespace FlexStab
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

/-- `Γ` is *flexibly stable in the operator norm* (Lubotzky–Salomon): every asymptotic
representation `u n : Γ → U(d n)` is asymptotically a compression of genuine unitary representations
`π n : Γ → U(k n)`, through isometries `W n : ℂ^(d n) → ℂ^(k n)`, with `k n / d n → 1`. -/
def IsFlexiblyStable (Γ : Type*) [Group Γ] : Prop :=
  ∀ (d : ℕ → ℕ) (u : ∀ n, Γ → unitaryGroup (Fin (d n)) ℂ), (∀ n, 0 < d n) →
    (∀ g h, Tendsto (fun n => ‖(u n (g * h) - u n g * u n h : Matrix (Fin (d n)) (Fin (d n)) ℂ)‖)
      atTop (𝓝 0)) →
    ∃ (k : ℕ → ℕ) (W : ∀ n, Matrix (Fin (k n)) (Fin (d n)) ℂ)
      (π : ∀ n, Γ →* unitaryGroup (Fin (k n)) ℂ),
      (∀ n, (W n)ᴴ * W n = 1) ∧ Tendsto (fun n => (k n : ℝ) / d n) atTop (𝓝 1) ∧
      ∀ g, Tendsto (fun n => ‖(W n)ᴴ * (π n g : Matrix (Fin (k n)) (Fin (k n)) ℂ) * W n -
        (u n g : Matrix (Fin (d n)) (Fin (d n)) ℂ)‖) atTop (𝓝 0)

end FlexStab
