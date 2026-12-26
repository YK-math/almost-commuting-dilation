module

public import FlexStab.Hermitian

@[expose] public section

/-! Almost commuting unitary matrices: the dilating matrices can be taken unitary. -/

namespace FlexStab
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

lemma norm_le_one_of_isometry {p : Type*} [Fintype p] [DecidableEq p] {d : ℕ}
    {W : Matrix p (Fin d) ℂ} (h : Wᴴ * W = 1) : ‖W‖ ≤ 1 :=
  norm_le_of_sq_le zero_le_one (by rw [h]; simp)

lemma norm_unitary_le {d : ℕ} (U : unitaryGroup (Fin d) ℂ) : ‖(U : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 :=
  norm_le_one_of_isometry (Unitary.coe_star_mul_self U)

section comm
variable {d : ℕ} {δ : ℝ} (U V : unitaryGroup (Fin d) ℂ)

lemma comm_star_right (h : ‖(U * V - V * U : Matrix (Fin d) (Fin d) ℂ)‖ ≤ δ) :
    ‖(U : Matrix (Fin d) (Fin d) ℂ) * (V : Matrix _ _ ℂ)ᴴ - (V : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)‖ ≤ δ := by
  have v1 : (V : Matrix (Fin d) (Fin d) ℂ)ᴴ * V = 1 := Unitary.coe_star_mul_self V
  have v2 : (V : Matrix (Fin d) (Fin d) ℂ) * (V : Matrix _ _ ℂ)ᴴ = 1 := Unitary.coe_mul_star_self V
  have e : (U : Matrix (Fin d) (Fin d) ℂ) * (V : Matrix _ _ ℂ)ᴴ - (V : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) =
      (V : Matrix _ _ ℂ)ᴴ * ((V * U - U * V : Matrix (Fin d) (Fin d) ℂ)) * (V : Matrix _ _ ℂ)ᴴ := by
    rw [mul_sub, sub_mul, ← mul_assoc, v1, one_mul, mul_assoc, mul_assoc, v2, mul_one]
  rw [e]
  have n : ‖(V : Matrix (Fin d) (Fin d) ℂ)ᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]; exact norm_unitary_le V
  rw [norm_sub_rev] at h
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) n).trans
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) n).trans h)))

lemma comm_comb (h : ‖(U * V - V * U : Matrix (Fin d) (Fin d) ℂ)‖ ≤ δ) {a b s t : ℂ}
    (ha : ‖a‖ = 1 / 2) (hb : ‖b‖ = 1 / 2) (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) :
    ‖(a • ((U : Matrix (Fin d) (Fin d) ℂ) + s • (U : Matrix _ _ ℂ)ᴴ)) *
        (b • ((V : Matrix (Fin d) (Fin d) ℂ) + t • (V : Matrix _ _ ℂ)ᴴ)) -
      (b • ((V : Matrix (Fin d) (Fin d) ℂ) + t • (V : Matrix _ _ ℂ)ᴴ)) *
        (a • ((U : Matrix (Fin d) (Fin d) ℂ) + s • (U : Matrix _ _ ℂ)ᴴ))‖ ≤ δ := by
  have h1 := comm_star_right U V h
  have h' : ‖(V * U - U * V : Matrix (Fin d) (Fin d) ℂ)‖ ≤ δ := by rwa [norm_sub_rev]
  have h2 := comm_star_right V U h'
  have h3 : ‖(V : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix _ _ ℂ)ᴴ -
      (U : Matrix _ _ ℂ)ᴴ * (V : Matrix _ _ ℂ)ᴴ‖ ≤ δ := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, ← conjTranspose_sub, l2_opNorm_conjTranspose]
    exact h
  set A : Matrix (Fin d) (Fin d) ℂ := U.1
  set B : Matrix (Fin d) (Fin d) ℂ := V.1
  have e : (a • (A + s • Aᴴ)) * (b • (B + t • Bᴴ)) - (b • (B + t • Bᴴ)) * (a • (A + s • Aᴴ)) =
      (a * b) • ((A * B - B * A) + t • (A * Bᴴ - Bᴴ * A) - s • (B * Aᴴ - Aᴴ * B) -
        (s * t) • (Bᴴ * Aᴴ - Aᴴ * Bᴴ)) := by
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, smul_add, smul_sub, smul_smul]
    module
  rw [e, norm_smul, norm_mul, ha, hb]
  have k1 : ‖t • (A * Bᴴ - Bᴴ * A)‖ ≤ δ := by rw [norm_smul, ht, one_mul]; exact h1
  have k2 : ‖s • (B * Aᴴ - Aᴴ * B)‖ ≤ δ := by rw [norm_smul, hs, one_mul]; exact h2
  have k3 : ‖(s * t) • (Bᴴ * Aᴴ - Aᴴ * Bᴴ)‖ ≤ δ := by
    rw [norm_smul, norm_mul, hs, ht, one_mul, one_mul]; exact h3
  have n1 := norm_sub_le ((A * B - B * A) + t • (A * Bᴴ - Bᴴ * A) - s • (B * Aᴴ - Aᴴ * B))
    ((s * t) • (Bᴴ * Aᴴ - Aᴴ * Bᴴ))
  have n2 := norm_sub_le ((A * B - B * A) + t • (A * Bᴴ - Bᴴ * A)) (s • (B * Aᴴ - Aᴴ * B))
  have n3 := norm_add_le (A * B - B * A) (t • (A * Bᴴ - Bᴴ * A))
  linarith

end comm

/-- The phase of a complex number, `1` at `0`. -/
noncomputable def phase (z : ℂ) : ℂ := if z = 0 then 1 else z / ‖z‖

lemma norm_phase (z : ℂ) : ‖phase z‖ = 1 := by
  unfold phase
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

lemma phase_mul (z : ℂ) : phase z * ‖z‖ = z := by
  unfold phase
  split_ifs with h
  · simp [h]
  · have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    field_simp

lemma phase_sub (z : ℂ) : phase z - z = phase z / (1 + ‖z‖) * (1 - star z * z) := by
  have h : (1 + ‖z‖ : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 1 + ‖z‖ := by positivity
    exact_mod_cast this.ne'
  have h2 : star z * z = (‖z‖ : ℂ) ^ 2 := by
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [h2, div_mul_eq_mul_div, eq_div_iff h]
  linear_combination (1 + (‖z‖ : ℂ)) * phase_mul z

/-- Replacing a diagonal almost intertwiner by its phase. -/
lemma phase_intertwines {d k : ℕ} {W : Matrix (Fin k) (Fin d) ℂ}
    (U : unitaryGroup (Fin d) ℂ) (z : Fin k → ℂ) (hz : ∀ p, ‖z p‖ ≤ 4) {e : ℝ}
    (h1 : ‖diagonal z * W - W * (U : Matrix (Fin d) (Fin d) ℂ)‖ ≤ e) (h2 : ‖diagonal (star z) * W - W * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ‖ ≤ e) :
    ‖diagonal (fun p => phase (z p)) * W - W * (U : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 6 * e := by
  have u1 : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 := Unitary.coe_star_mul_self U
  have e0 : 0 ≤ e := (norm_nonneg _).trans h1
  have h3 : ‖W - diagonal (star z) * (diagonal z * W)‖ ≤ 5 * e := by
    rw [show W - diagonal (star z) * (diagonal z * W) =
      -((diagonal (star z) * W - W * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) * (U : Matrix (Fin d) (Fin d) ℂ)) -
        diagonal (star z) * (diagonal z * W - W * (U : Matrix (Fin d) (Fin d) ℂ)) by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc W, u1, Matrix.mul_one,
        Matrix.mul_assoc (diagonal (star z)) W]
      abel]
    have k1 : ‖(diagonal (star z) * W - W * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) * (U : Matrix (Fin d) (Fin d) ℂ)‖ ≤ e :=
      (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_unitary_le U)).trans h2)
    have k2 : ‖diagonal (star z)‖ ≤ 4 := by
      rw [l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun p => by simpa using hz p
    have k3 : ‖diagonal (star z) * (diagonal z * W - W * (U : Matrix (Fin d) (Fin d) ℂ))‖ ≤ 4 * e :=
      (l2_opNorm_mul _ _).trans (mul_le_mul k2 h1 (norm_nonneg _) (by norm_num))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]; linarith
  rw [show diagonal (fun p => phase (z p)) * W - W * (U : Matrix (Fin d) (Fin d) ℂ) =
    diagonal (fun p => phase (z p) / (1 + ‖z p‖)) * (W - diagonal (star z) * (diagonal z * W)) +
      (diagonal z * W - W * (U : Matrix (Fin d) (Fin d) ℂ)) by
    rw [← sub_eq_zero]
    ext p q
    simp only [Matrix.sub_apply, Matrix.add_apply, diagonal_mul, Pi.star_apply, Matrix.zero_apply]
    linear_combination W p q * phase_sub (z p)]
  have k4 : ‖diagonal (fun p => phase (z p) / (1 + ‖z p‖ : ℂ))‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => ?_
    have : ‖(1 + ‖z p‖ : ℂ)‖ = 1 + ‖z p‖ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [norm_div, norm_phase, this, div_le_one (by positivity)]
    linarith [norm_nonneg (z p)]
  refine (norm_add_le _ _).trans ?_
  have := (l2_opNorm_mul (diagonal fun p => phase (z p) / (1 + ‖z p‖ : ℂ))
    (W - diagonal (star z) * (diagonal z * W))).trans (mul_le_of_le_one_left (norm_nonneg _) k4)
  linarith

/-- **Commuting dilations of almost commuting unitary matrices.** The size of the dilation is at
most `(1 + ε)` times the original size, and the admissible commutator bound `δ` does not depend on
the size. -/
theorem exists_commuting_dilation (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (d : ℕ) (U : Fin r → unitaryGroup (Fin d) ℂ),
      (∀ i j, ‖(U i * U j - U j * U i : Matrix (Fin d) (Fin d) ℂ)‖ ≤ δ) →
      ∃ (k : ℕ) (W : Matrix (Fin k) (Fin d) ℂ) (Z : Fin r → unitaryGroup (Fin k) ℂ),
        (k : ℝ) ≤ (1 + ε) * d ∧ Wᴴ * W = 1 ∧ (∀ i j, Z i * Z j = Z j * Z i) ∧
        ∀ j, ‖(Z j : Matrix (Fin k) (Fin k) ℂ) * W - W * (U j : Matrix (Fin d) (Fin d) ℂ)‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := exists_diagonal_dilation (r + r) (ε := ε / 12) (by positivity)
  refine ⟨δ, hδ, fun d U hU => ?_⟩
  let a : Fin (r + r) → ℂ := Fin.append (fun _ => 1 / 2) fun _ => -Complex.I / 2
  let s : Fin (r + r) → ℂ := Fin.append (fun _ => 1) fun _ => -1
  let v : Fin (r + r) → Fin r := Fin.append id id
  let H : Fin (r + r) → Matrix (Fin d) (Fin d) ℂ := fun j =>
    a j • ((U (v j) : Matrix (Fin d) (Fin d) ℂ) + s j • (U (v j) : Matrix _ _ ℂ)ᴴ)
  have ha : ∀ j, ‖a j‖ = 1 / 2 := Fin.addCases (fun j => by simp only [a, Fin.append_left]; simp)
    fun j => by simp only [a, Fin.append_right]; simp
  have hs : ∀ j, ‖s j‖ = 1 := Fin.addCases (fun j => by simp only [s, Fin.append_left]; simp)
    fun j => by simp only [s, Fin.append_right]; simp
  have sa : ∀ j, IsSelfAdjoint (H j) := by
    refine Fin.addCases (fun j => ?_) fun j => ?_
    · simp only [H, a, s, v, Fin.append_left, id, IsSelfAdjoint, star_eq_conjTranspose,
        conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, one_smul]
      rw [add_comm]; congr 1; simp
    · simp only [H, a, s, v, Fin.append_right, id, IsSelfAdjoint, star_eq_conjTranspose,
        conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
      simp only [star_div₀, star_neg, RCLike.star_def, Complex.conj_I, map_one, map_ofNat]
      module
  have le : ∀ j, ‖H j‖ ≤ 1 := fun j => by
    have h1 := norm_add_le (U (v j) : Matrix (Fin d) (Fin d) ℂ) (s j • (U (v j) : Matrix _ _ ℂ)ᴴ)
    rw [norm_smul, hs, one_mul, l2_opNorm_conjTranspose] at h1
    have h2 := norm_unitary_le (U (v j))
    simp only [H]
    rw [norm_smul, ha]; linarith
  obtain ⟨k, W, z, hk, hW, z2, hz⟩ := h d H sa le fun i j =>
    comm_comb _ _ (hU _ _) (ha i) (ha j) (hs i) (hs j)
  let ζ : Fin r → Fin k → ℂ := fun j p =>
    (z (Fin.castAdd r j) p : ℂ) + Complex.I * (z (Fin.natAdd r j) p : ℂ)
  have hU1 : ∀ j, (U j : Matrix (Fin d) (Fin d) ℂ) =
      H (Fin.castAdd r j) + Complex.I • H (Fin.natAdd r j) := fun j => by
    simp only [H, a, s, v, Fin.append_left, Fin.append_right, id, smul_smul, one_smul]
    rw [show Complex.I * (-Complex.I / 2) = 1 / 2 by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]]
    module
  have hU2 : ∀ j, (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ =
      H (Fin.castAdd r j) - Complex.I • H (Fin.natAdd r j) := fun j => by
    simp only [H, a, s, v, Fin.append_left, Fin.append_right, id, smul_smul, one_smul]
    rw [show Complex.I * (-Complex.I / 2) = 1 / 2 by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]]
    module
  clear_value H
  have key : ∀ j, ‖diagonal (fun p => phase (ζ j p)) * W - W * (U j : Matrix (Fin d) (Fin d) ℂ)‖ ≤ ε := fun j => by
    have b1 := hz (Fin.castAdd r j)
    have b2 := hz (Fin.natAdd r j)
    set X := diagonal (fun p => (z (Fin.castAdd r j) p : ℂ)) * W - W * H (Fin.castAdd r j)
    set Y := diagonal (fun p => (z (Fin.natAdd r j) p : ℂ)) * W - W * H (Fin.natAdd r j)
    have b3 : ‖Complex.I • Y‖ ≤ ε / 12 := by rw [norm_smul, Complex.norm_I, one_mul]; exact b2
    have e1 : diagonal (ζ j) * W - W * (U j : Matrix (Fin d) (Fin d) ℂ) = X + Complex.I • Y := by
      have q : diagonal (ζ j) = diagonal (fun p => (z (Fin.castAdd r j) p : ℂ)) +
          Complex.I • diagonal (fun p => (z (Fin.natAdd r j) p : ℂ)) := by
        rw [← diagonal_smul, diagonal_add]; rfl
      rw [hU1, q, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul]
      simp only [X, Y, smul_sub]
      abel
    have e2 : diagonal (star (ζ j)) * W - W * (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ = X - Complex.I • Y := by
      have q : diagonal (star (ζ j)) = diagonal (fun p => (z (Fin.castAdd r j) p : ℂ)) -
          Complex.I • diagonal (fun p => (z (Fin.natAdd r j) p : ℂ)) := by
        rw [← diagonal_smul, diagonal_sub]
        congr 1; ext1 p
        simp [ζ, sub_eq_add_neg]
      rw [hU2, q, Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul]
      simp only [X, Y, smul_sub]
      abel
    have := phase_intertwines (U j) (ζ j) (fun p => ?_) (e := ε / 6)
      (by rw [e1]; linarith [norm_add_le X (Complex.I • Y)])
      (by rw [e2]; linarith [norm_sub_le X (Complex.I • Y)])
    · linarith
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
      linarith [z2 (Fin.castAdd r j) p, z2 (Fin.natAdd r j) p, Real.norm_eq_abs (z (Fin.castAdd r j) p),
        Real.norm_eq_abs (z (Fin.natAdd r j) p)]
  have hZ : ∀ j, diagonal (fun p => phase (ζ j p)) ∈ unitaryGroup (Fin k) ℂ := fun j => by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1; ext1 p
    rw [Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase]
    simp
  refine ⟨k, W, fun j => ⟨_, hZ j⟩, hk.trans (by gcongr; linarith), hW, fun i j => ?_, key⟩
  apply Subtype.ext
  change diagonal _ * diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; ext1 p; exact mul_comm _ _

end FlexStab
