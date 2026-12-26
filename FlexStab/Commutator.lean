module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section

/-! Commutators with continuous functions of a self-adjoint matrix, uniformly in the size. -/

namespace FlexStab
open Matrix Polynomial
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

section ring
variable {R : Type*} [NormedRing R]

lemma comm_mul_le (X Y K : R) :
    ‖X * Y * K - K * (X * Y)‖ ≤ ‖X‖ * ‖Y * K - K * Y‖ + ‖X * K - K * X‖ * ‖Y‖ := by
  rw [show X * Y * K - K * (X * Y) = X * (Y * K - K * Y) + (X * K - K * X) * Y by noncomm_ring]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

end ring

lemma norm_one_le' {d : ℕ} : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp

lemma comm_aeval (p : ℝ[X]) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (H K : Matrix (Fin d) (Fin d) ℂ), ‖H‖ ≤ 1 →
    ‖aeval H p * K - K * aeval H p‖ ≤ C * ‖H * K - K * H‖ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C, hC, h⟩ := hp
    obtain ⟨D, hD, h'⟩ := hq
    refine ⟨C + D, by positivity, fun d H K hH => ?_⟩
    rw [map_add, show (aeval H p + aeval H q) * K - K * (aeval H p + aeval H q) =
      (aeval H p * K - K * aeval H p) + (aeval H q * K - K * aeval H q) by noncomm_ring, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h d H K hH) (h' d H K hH))
  | monomial k a =>
    have pw : ∀ (d : ℕ) (H K : Matrix (Fin d) (Fin d) ℂ), ‖H‖ ≤ 1 →
        ‖H ^ k * K - K * H ^ k‖ ≤ k * ‖H * K - K * H‖ := fun d H K hH => by
      have hp : ∀ j : ℕ, ‖H ^ j‖ ≤ 1 := fun j => by
        induction j with
        | zero => simpa using norm_one_le'
        | succ j ih =>
          rw [pow_succ]
          exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ih).trans hH)
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        refine (comm_mul_le _ _ _).trans ?_
        have a1 := mul_le_mul_of_nonneg_right (hp k) (norm_nonneg (H * K - K * H))
        have a2 := mul_le_mul_of_nonneg_left hH (norm_nonneg (H ^ k * K - K * H ^ k))
        push_cast; linarith
    refine ⟨|a| * k, by positivity, fun d H K hH => ?_⟩
    rw [aeval_monomial, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_smul,
      mul_assoc, Real.norm_eq_abs]
    gcongr
    exact pw d H K hH

lemma mem_Icc_of_mem_spectrum {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : ‖H‖ ≤ 1) {x : ℝ}
    (hx : x ∈ spectrum ℝ H) : x ∈ Set.Icc (-1 : ℝ) 1 := by
  have := (spectrum.norm_le_norm_of_mem hx).trans hH
  rwa [Real.norm_eq_abs, abs_le] at this

/-- If a self-adjoint contraction almost commutes with a contraction, so does a continuous function
of it. The bound does not depend on the size of the matrices. -/
theorem exists_comm_cfc {f : ℝ → ℝ} (hf : Continuous f) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (d : ℕ) (H K : Matrix (Fin d) (Fin d) ℂ), IsSelfAdjoint H → ‖H‖ ≤ 1 → ‖K‖ ≤ 1 →
      ‖H * K - K * H‖ ≤ δ → ‖cfc f H * K - K * cfc f H‖ ≤ η := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn (η / 4)
    (by positivity)
  obtain ⟨C, hC, h⟩ := comm_aeval p
  refine ⟨η / 2 / (C + 1), by positivity, fun d H K hs hH hK hδ => ?_⟩
  have e : ‖cfc f H - aeval H p‖ ≤ η / 4 := by
    rw [← cfc_polynomial p H, ← cfc_sub f p.eval H hf.continuousOn p.continuous.continuousOn]
    refine norm_cfc_le (by positivity) fun x hx => ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp x (mem_Icc_of_mem_spectrum hH hx)).le
  set D := cfc f H - aeval H p with hD
  rw [show cfc f H * K - K * cfc f H = D * K + (aeval H p * K - K * aeval H p) - K * D by
    rw [hD]; noncomm_ring]
  have h1 : ‖D * K‖ ≤ η / 4 := (norm_mul_le _ _).trans
    ((mul_le_mul e hK (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  have h2 : ‖K * D‖ ≤ η / 4 := (norm_mul_le _ _).trans
    ((mul_le_mul hK e (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have h3 : ‖aeval H p * K - K * aeval H p‖ ≤ η / 2 := by
    refine (h d H K hH).trans ?_
    calc _ ≤ (C + 1) * (η / 2 / (C + 1)) := by gcongr; linarith
      _ = η / 2 := by field_simp
  have := norm_sub_le (D * K + (aeval H p * K - K * aeval H p)) (K * D)
  have := norm_add_le (D * K) (aeval H p * K - K * aeval H p)
  linarith

end FlexStab
