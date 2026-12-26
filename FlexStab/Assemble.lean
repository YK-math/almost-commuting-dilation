module

public import FlexStab.Nested
public import FlexStab.Commutator
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

/-! From an approximate resolution of the identity by positive matrices to a matrix `B` with few rows
that almost intertwines the given matrices with diagonal ones, and from `B` to an isometry. -/

namespace FlexStab
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : ℕ}

lemma smul_one_eq (c : ℝ) : c • (1 : Matrix (Fin d) (Fin d) ℂ) = algebraMap ℝ _ c :=
  (Algebra.algebraMap_eq_smul_one c).symm

lemma norm_le_of_sq_le {p : Type*} [Fintype p] [DecidableEq p] {X : Matrix p (Fin d) ℂ} {c : ℝ}
    (hc : 0 ≤ c) (h : Xᴴ * X ≤ c ^ 2 • (1 : Matrix (Fin d) (Fin d) ℂ)) : ‖X‖ ≤ c := by
  rw [smul_one_eq] at h
  have h0 : (0 : Matrix (Fin d) (Fin d) ℂ) ≤ Xᴴ * X :=
    nonneg_iff_posSemidef.2 (posSemidef_conjTranspose_mul_self X)
  have := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg c) h0).2 h
  rw [l2_opNorm_conjTranspose_mul_self, ← pow_two] at this
  exact le_of_sq_le_sq this hc

lemma le_add_norm {X Y : Matrix (Fin d) (Fin d) ℂ} (h : IsSelfAdjoint (X - Y)) {η : ℝ}
    (hη : ‖X - Y‖ ≤ η) : X ≤ Y + η • 1 := by
  have h1 := IsSelfAdjoint.le_algebraMap_norm_self (X - Y) h
  rw [← smul_one_eq] at h1
  have h2 : ‖X - Y‖ • (1 : Matrix (Fin d) (Fin d) ℂ) ≤ η • 1 :=
    smul_le_smul_of_nonneg_right hη zero_le_one
  exact sub_le_iff_le_add'.1 (h1.trans h2)

lemma exists_diag {E : Matrix (Fin d) (Fin d) ℂ} (h0 : 0 ≤ E) (h1 : E ≤ 1) :
    ∃ (V : Matrix (Fin d) (Fin d) ℂ) (l : Fin d → ℝ), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      E = V * diagonal (fun i => (l i : ℂ)) * Vᴴ ∧ ∀ i, 0 ≤ l i ∧ l i ≤ 1 := by
  have hE := (nonneg_iff_posSemidef.1 h0).isHermitian
  set V : Matrix (Fin d) (Fin d) ℂ := (hE.eigenvectorUnitary : unitaryGroup (Fin d) ℂ).1
  have v1 : Vᴴ * V = 1 := Unitary.coe_star_mul_self hE.eigenvectorUnitary
  have v2 : V * Vᴴ = 1 := Unitary.coe_mul_star_self hE.eigenvectorUnitary
  have e : E = V * diagonal (fun i => (hE.eigenvalues i : ℂ)) * Vᴴ := by
    have := hE.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  refine ⟨V, hE.eigenvalues, v1, v2, e, fun i =>
    ⟨(nonneg_iff_posSemidef.1 h0).eigenvalues_nonneg i, ?_⟩⟩
  have h2 := conj_mono V h1
  rw [e, star_eq_conjTranspose, mul_one, v1, show Vᴴ * (V * diagonal (fun i => (hE.eigenvalues i : ℂ))
    * Vᴴ) * V = (Vᴴ * V) * diagonal (fun i => (hE.eigenvalues i : ℂ)) * (Vᴴ * V) by
    simp only [mul_assoc], v1, one_mul, mul_one, le_iff, ← diagonal_one, diagonal_sub,
    posSemidef_diagonal_iff] at h2
  have := (Complex.le_def.1 (h2 i)).1
  simpa using this

/-- Rows of a stack of matrices, selected by `P`. -/
def rows {α : Type*} (P : α × Fin d → Prop) (C : α → Matrix (Fin d) (Fin d) ℂ) :
    Matrix {p // P p} (Fin d) ℂ := fun p k => C p.1.1 p.1.2 k

lemma rows_sq {α : Type*} [Fintype α] (P : α × Fin d → Prop) [DecidablePred P]
    (C : α → Matrix (Fin d) (Fin d) ℂ) : (rows P C)ᴴ * rows P C =
      ∑ a, (C a)ᴴ * diagonal (fun i => if P (a, i) then (1 : ℂ) else 0) * C a := by
  ext j k
  have e : ∀ a, ((C a)ᴴ * diagonal (fun i => if P (a, i) then (1 : ℂ) else 0) * C a) j k =
      ∑ i, star (C a i j) * (if P (a, i) then (1 : ℂ) else 0) * C a i k := fun a => by
    rw [Matrix.mul_apply]; simp only [mul_diagonal, conjTranspose_apply]
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [e, conjTranspose_apply, rows]
  rw [← Fintype.sum_prod_type' fun (a : α) (i : Fin d) =>
    star (C a i j) * (if P (a, i) then (1 : ℂ) else 0) * C a i k]
  refine (Finset.sum_subtype (univ.filter P) (by simp)
    (fun p => star (C p.1 p.2 j) * C p.1 p.2 k)).symm.trans ?_
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

lemma indicator_le (P : Fin d → Prop) [DecidablePred P] :
    diagonal (fun i => if P i then (1 : ℂ) else 0) ≤ 1 := by
  rw [le_iff, ← diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
  intro i; split_ifs <;> simp

/-- The rows of `E a`, in an eigenbasis of `E a`, that belong to eigenvalues at least `θ`. -/
theorem exists_intertwiner {α : Type} [Fintype α] [DecidableEq α] {m : ℕ}
    (H : Fin m → Matrix (Fin d) (Fin d) ℂ) (E : α → Matrix (Fin d) (Fin d) ℂ) (c : α → Fin m → ℝ)
    (E0 : ∀ a, 0 ≤ E a) (E1 : ∑ a, E a ≤ 1) {θ κ η : ℝ} (hθ : 0 < θ) (hη : 0 ≤ η)
    (h2 : (2 * θ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤ ∑ a, E a ^ 2)
    (htr : rtr (1 - ∑ a, E a ^ 2) ≤ κ * d)
    (hloc : ∀ j, ∑ a, (E a * (algebraMap ℝ _ (c a j) - H j))ᴴ * (E a * (algebraMap ℝ _ (c a j) - H j)) ≤
      η ^ 2 • 1) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (B : Matrix K (Fin d) ℂ) (z : Fin m → K → ℝ),
      (Fintype.card K : ℝ) ≤ (1 + κ / θ) * d ∧ θ • (1 : Matrix (Fin d) (Fin d) ℂ) ≤ Bᴴ * B ∧
      Bᴴ * B ≤ 1 ∧ (∀ j, ‖diagonal (fun p => (z j p : ℂ)) * B - B * H j‖ ≤ η) ∧
      ∀ j p, ∃ a, z j p = c a j := by
  classical
  have Ea1 : ∀ a, E a ≤ 1 := fun a =>
    (single_le_sum (f := E) (fun b _ => E0 b) (mem_univ a)).trans E1
  choose V l v1 v2 e hl using fun a => exists_diag (E0 a) (Ea1 a)
  have eh : ∀ a, (E a)ᴴ = E a := fun a => (nonneg_iff_posSemidef.1 (E0 a)).isHermitian
  let P : α × Fin d → Prop := fun p => θ ≤ l p.1 p.2
  let B := rows P fun a => (V a)ᴴ * E a
  have VE : ∀ a, (V a)ᴴ * E a = diagonal (fun i => (l a i : ℂ)) * (V a)ᴴ := fun a => by
    conv_lhs => rw [e a]
    rw [← mul_assoc, ← mul_assoc, v1, one_mul]
  have BB : Bᴴ * B = ∑ a, V a * diagonal (fun i => if θ ≤ l a i then ((l a i : ℂ)) ^ 2 else 0) *
      (V a)ᴴ := by
    rw [rows_sq]
    refine sum_congr rfl fun a _ => ?_
    rw [VE, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose]
    rw [show V a * diagonal (star fun i => (l a i : ℂ)) *
      diagonal (fun i => if P (a, i) then (1 : ℂ) else 0) * (diagonal (fun i => (l a i : ℂ)) * (V a)ᴴ) =
      V a * (diagonal (star fun i => (l a i : ℂ)) *
      diagonal (fun i => if P (a, i) then (1 : ℂ) else 0) * diagonal (fun i => (l a i : ℂ))) * (V a)ᴴ by
      simp only [mul_assoc], diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 3
    ext i
    simp only [P, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    split_ifs <;> ring
  have E2 : ∀ a, E a ^ 2 = V a * diagonal (fun i => ((l a i : ℂ)) ^ 2) * (V a)ᴴ := fun a => by
    rw [pow_two]
    conv_lhs => rw [e a]
    rw [show V a * diagonal (fun i => (l a i : ℂ)) * (V a)ᴴ * (V a * diagonal (fun i => (l a i : ℂ)) *
      (V a)ᴴ) = V a * (diagonal (fun i => (l a i : ℂ)) * ((V a)ᴴ * V a) *
      diagonal (fun i => (l a i : ℂ))) * (V a)ᴴ by simp only [mul_assoc], v1, mul_one,
      diagonal_mul_diagonal]
    simp only [pow_two]
  have low : ∑ a, E a ^ 2 ≤ Bᴴ * B + θ • ∑ a, E a := by
    rw [BB, smul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    have q : diagonal (fun i => ((l a i : ℂ)) ^ 2) ≤
        diagonal (fun i => if θ ≤ l a i then ((l a i : ℂ)) ^ 2 else 0) +
          θ • diagonal (fun i => (l a i : ℂ)) := by
      rw [le_iff, ← diagonal_smul, diagonal_add, diagonal_sub, posSemidef_diagonal_iff]
      intro i
      have h := hl a i
      split_ifs with hh
      · rw [add_sub_cancel_left]
        simp only [Pi.smul_apply, Complex.real_smul]
        exact_mod_cast mul_nonneg hθ.le h.1
      · rw [zero_add]
        simp only [Pi.smul_apply, Complex.real_smul]
        have : 0 ≤ θ * l a i - l a i ^ 2 := by nlinarith
        exact_mod_cast this
    have := star_right_conjugate_le_conjugate q (V a)
    rw [star_eq_conjTranspose, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← e a, ← E2 a] at this
    exact this
  have up : Bᴴ * B ≤ ∑ a, E a ^ 2 := by
    rw [rows_sq]
    refine sum_le_sum fun a _ => (conj_mono _ (indicator_le fun i => P (a, i))).trans_eq ?_
    rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, eh, mul_one, mul_assoc,
      ← mul_assoc (V a), v2, one_mul, pow_two]
  have sqle : ∀ a, E a ^ 2 ≤ E a := fun a => by
    rw [E2]
    conv_rhs => rw [e a]
    refine star_right_conjugate_le_conjugate ?_ (V a)
    rw [le_iff, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    have h := hl a i
    have : 0 ≤ l a i - l a i ^ 2 := by nlinarith
    exact_mod_cast this
  refine ⟨{p // P p}, inferInstance, inferInstance, B, fun j p => c p.1.1 j, ?_, ?_, ?_, fun j => ?_,
    fun j p => ⟨p.1.1, rfl⟩⟩
  · have t1 : ∀ a, rtr (E a) = ∑ i, l a i := fun a => by
      conv_lhs => rw [e a]
      rw [rtr_comm, ← mul_assoc, v1, one_mul]
      simp [rtr, trace_diagonal]
    have t2 : ∀ a, rtr (E a ^ 2) = ∑ i, l a i ^ 2 := fun a => by
      rw [E2, rtr_comm, ← mul_assoc, v1, one_mul]
      simp only [rtr, trace_diagonal, Complex.re_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have t3 := rtr_mono E1
    rw [rtr_one, Fintype.card_fin, rtr_sum] at t3
    rw [rtr_sub, rtr_one, Fintype.card_fin, rtr_sum] at htr
    simp only [t1] at t3
    simp only [t2] at htr
    calc (Fintype.card {p // P p} : ℝ) = ∑ a, ∑ i, if θ ≤ l a i then (1 : ℝ) else 0 := by
          rw [Fintype.card_subtype, ← Fintype.sum_prod_type' fun a i =>
            if θ ≤ l a i then (1 : ℝ) else 0]
          simp [P]
      _ ≤ ∑ a, ∑ i, (l a i + θ⁻¹ * (l a i - l a i ^ 2)) := by
          gcongr with a _ i _
          obtain ⟨h0, h1⟩ := hl a i
          split_ifs with h
          · have : 1 - l a i ≤ θ⁻¹ * (l a i - l a i ^ 2) := by
              rw [inv_mul_eq_div, le_div_iff₀ hθ]; nlinarith
            linarith
          · have : 0 ≤ θ⁻¹ * (l a i - l a i ^ 2) := mul_nonneg (by positivity) (by nlinarith)
            linarith
      _ = ∑ a, ∑ i, l a i + θ⁻¹ * (∑ a, ∑ i, l a i - ∑ a, ∑ i, l a i ^ 2) := by
          simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib]
      _ ≤ d + θ⁻¹ * (κ * d) := by gcongr; linarith
      _ = _ := by ring
  · have h3 := h2.trans (low.trans (add_le_add_right (smul_mono hθ.le E1) _))
    rw [two_mul, add_smul] at h3
    exact le_of_add_le_add_right h3
  · exact up.trans ((sum_le_sum fun a _ => sqle a).trans E1)
  · refine norm_le_of_sq_le hη (le_trans ?_ (hloc j))
    have r : diagonal (fun p : {p // P p} => ((c p.1.1 j : ℝ) : ℂ)) * B - B * H j =
        rows P fun a => (V a)ᴴ * (E a * (algebraMap ℝ _ (c a j) - H j)) := by
      ext p k
      rw [Matrix.sub_apply, diagonal_mul]
      simp only [rows, B]
      rw [mul_sub (E _), mul_sub, Matrix.sub_apply, ← mul_assoc, ← mul_assoc, ← Algebra.commutes,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply]
      simp [Matrix.mul_apply, rows]
    rw [r, rows_sq]
    refine sum_le_sum fun a _ => (conj_mono _ (indicator_le fun i => P (a, i))).trans_eq ?_
    rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, mul_one, mul_assoc,
      ← mul_assoc (V a), v2, one_mul]

/-- Normalization of an approximate intertwiner. -/
theorem exists_isometry {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ η > 0, ∀ (d : ℕ) (K : Type) [Fintype K] [DecidableEq K] (B : Matrix K (Fin d) ℂ),
      θ • (1 : Matrix (Fin d) (Fin d) ℂ) ≤ Bᴴ * B → Bᴴ * B ≤ 1 →
      ∃ W : Matrix K (Fin d) ℂ, Wᴴ * W = 1 ∧
        ∀ (Z : Matrix K K ℂ) (H : Matrix (Fin d) (Fin d) ℂ), Zᴴ = Z → Hᴴ = H → ‖H‖ ≤ 1 →
          ‖Z * B - B * H‖ ≤ η → ‖Z * W - W * H‖ ≤ ε := by
  let g : ℝ → ℝ := fun x => (√(max x θ))⁻¹
  have pos : ∀ x, 0 < √(max x θ) := fun x => Real.sqrt_pos.2 (lt_max_of_lt_right hθ)
  have hg : Continuous g := Continuous.inv₀ (by fun_prop) fun x => (pos x).ne'
  obtain ⟨δ, hδ, h⟩ := exists_comm_cfc hg (half_pos hε)
  have hs : 0 < √θ := Real.sqrt_pos.2 hθ
  refine ⟨min (δ / 2) (ε / 2 * √θ), by positivity, fun d K _ _ B hB hB1 => ?_⟩
  set S := Bᴴ * B with hS
  have Sa : IsSelfAdjoint S := isHermitian_conjTranspose_mul_self B
  have S0 : 0 ≤ S := nonneg_iff_posSemidef.2 (posSemidef_conjTranspose_mul_self B)
  have S1 : ‖S‖ ≤ 1 := (CStarAlgebra.norm_le_iff_le_algebraMap _ zero_le_one S0).2 (by simpa using hB1)
  have B1 : ‖B‖ ≤ 1 := norm_le_of_sq_le zero_le_one (by simpa using hB1)
  have sp : ∀ x ∈ spectrum ℝ S, θ ≤ x := by
    rw [smul_one_eq] at hB
    exact (algebraMap_le_iff_le_spectrum (a := S) (r := θ)).1 hB
  set T := cfc g S with hT
  have Ta : Tᴴ = T := cfc_predicate g S
  have T1 : ‖T‖ ≤ (√θ)⁻¹ := norm_cfc_le (by positivity) fun x _ => by
    rw [Real.norm_of_nonneg (inv_nonneg.2 (pos x).le)]
    exact inv_anti₀ hs (Real.sqrt_le_sqrt (le_max_right _ _))
  have TST : T * S * T = 1 := by
    have hc : ∀ s, ContinuousOn g s := fun s => hg.continuousOn
    conv_lhs => rw [← cfc_id' ℝ S]
    rw [hT, ← cfc_mul g (fun x => x) S (hc _), ← cfc_mul (fun x => g x * x) g S
      ((hc _).mul continuousOn_id) (hc _), ← cfc_one ℝ S]
    refine cfc_congr fun x hx => ?_
    have hx' := sp x hx
    have : √(max x θ) * √(max x θ) = x := by
      rw [Real.mul_self_sqrt (by positivity), max_eq_left hx']
    have p := (pos x).ne'
    simp only [g, Pi.one_apply]
    field_simp
    rw [pow_two, this]
  refine ⟨B * T, ?_, fun Z H hZ hH H1 hη => ?_⟩
  · rw [conjTranspose_mul, Ta, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, ← Matrix.mul_assoc]; exact TST
  · set D := Z * B - B * H with hD
    have DS : S * H - H * S = Dᴴ * B - Bᴴ * D := by
      rw [hD, hS, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hZ, hH, Matrix.sub_mul, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]; abel
    have c1 : ‖S * H - H * S‖ ≤ δ := by
      rw [DS]
      have a1 : ‖Dᴴ * B‖ ≤ δ / 2 := (l2_opNorm_mul _ _).trans <| by
        rw [l2_opNorm_conjTranspose]
        exact (mul_le_of_le_one_right (norm_nonneg _) B1).trans (hη.trans (min_le_left _ _))
      have a2 : ‖Bᴴ * D‖ ≤ δ / 2 := (l2_opNorm_mul _ _).trans <| by
        rw [l2_opNorm_conjTranspose]
        exact (mul_le_of_le_one_left (norm_nonneg _) B1).trans (hη.trans (min_le_left _ _))
      linarith [norm_sub_le (Dᴴ * B) (Bᴴ * D)]
    have c2 := h d S H Sa S1 H1 c1
    rw [show Z * (B * T) - B * T * H = D * T - B * (T * H - H * T) by
      rw [hD, Matrix.sub_mul, Matrix.mul_sub]; simp only [Matrix.mul_assoc]; abel]
    have a1 : ‖D * T‖ ≤ ε / 2 := (l2_opNorm_mul _ _).trans <| by
      calc _ ≤ ε / 2 * √θ * (√θ)⁻¹ := by gcongr; exact hη.trans (min_le_right _ _)
        _ = _ := by field_simp
    have a2 : ‖B * (T * H - H * T)‖ ≤ ε / 2 := (l2_opNorm_mul _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) B1).trans c2)
    linarith [norm_sub_le (D * T) (B * (T * H - H * T))]

end FlexStab
