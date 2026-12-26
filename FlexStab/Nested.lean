module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Products of self-adjoint matrices, one from each of `m` finite families, summed over all choices. -/

set_option linter.unusedSectionVars false

namespace FlexStab
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- The ordered product `F 0 * F 1 * ⋯ * F (m - 1)`. -/
def oprod {R : Type*} [Monoid R] {m : ℕ} (F : Fin m → R) : R := (List.ofFn F).prod

@[simp] lemma oprod_zero {R : Type*} [Monoid R] (F : Fin 0 → R) : oprod F = 1 := by simp [oprod]

lemma oprod_succ {R : Type*} [Monoid R] {m : ℕ} (F : Fin (m + 1) → R) :
    oprod F = F 0 * oprod fun j => F j.succ := by simp [oprod, List.ofFn_succ]

lemma sum_pi_succ {β : Type*} [AddCommMonoid β] {m N : ℕ} (Φ : (Fin (m + 1) → Fin N) → β) :
    ∑ a, Φ a = ∑ i, ∑ a : Fin m → Fin N, Φ (Fin.cons i a) := by
  rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ => Fin N).sum_comp]
  rfl

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "A" => Matrix n n ℂ

lemma conj_mono (X : A) {S T : A} (h : S ≤ T) : star X * S * X ≤ star X * T * X :=
  star_left_conjugate_le_conjugate h X

lemma sum_conj_mono {ι : Type*} (s : Finset ι) (X : ι → A) {S T : A} (h : S ≤ T) :
    ∑ i ∈ s, star (X i) * S * X i ≤ ∑ i ∈ s, star (X i) * T * X i :=
  sum_le_sum fun i _ => conj_mono (X i) h

lemma smul_mono {c : ℝ} (hc : 0 ≤ c) {S T : A} (h : S ≤ T) : c • S ≤ c • T :=
  smul_le_smul_of_nonneg_left h hc

variable {m N : ℕ}

lemma nested_succ (g : Fin (m + 1) → Fin N → A) (hg : ∀ j i, star (g j i) = g j i) :
    ∑ a : Fin (m + 1) → Fin N, star (oprod fun j => g j (a j)) * oprod (fun j => g j (a j)) =
      ∑ a : Fin m → Fin N, star (oprod fun j => g j.succ (a j)) * (∑ i, g 0 i ^ 2) *
        oprod (fun j => g j.succ (a j)) := by
  rw [sum_pi_succ, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [oprod_succ, Fin.cons_zero, Fin.cons_succ, star_mul, hg, pow_two, mul_assoc]

lemma nested_le (g : Fin m → Fin N → A) (hg : ∀ j i, star (g j i) = g j i) (c : Fin m → ℝ)
    (hc : ∀ j, 0 ≤ c j) (h : ∀ j, ∑ i, g j i ^ 2 ≤ c j • (1 : A)) :
    ∑ a : Fin m → Fin N, star (oprod fun j => g j (a j)) * oprod (fun j => g j (a j)) ≤
      (∏ j, c j) • (1 : A) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [nested_succ g hg, Fin.prod_univ_succ, mul_smul]
    refine (sum_conj_mono _ _ (h 0)).trans ?_
    have := smul_mono (hc 0) (ih (fun j => g j.succ) (fun j => hg _) (fun j => c j.succ)
      (fun j => hc _) (fun j => h _))
    simpa [smul_sum] using this

lemma le_nested (g : Fin m → Fin N → A) (hg : ∀ j i, star (g j i) = g j i) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ j, c • (1 : A) ≤ ∑ i, g j i ^ 2) :
    c ^ m • (1 : A) ≤
      ∑ a : Fin m → Fin N, star (oprod fun j => g j (a j)) * oprod (fun j => g j (a j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [nested_succ g hg, pow_succ', mul_smul]
    refine le_trans ?_ (sum_conj_mono _ _ (h 0))
    have := smul_mono hc (ih (fun j => g j.succ) (fun j => hg _) (fun j => h _))
    simpa [smul_sum] using this

/-- The other order of the factors. -/
lemma nested'_le (g : Fin m → Fin N → A) (hg : ∀ j i, star (g j i) = g j i)
    (h : ∀ j, ∑ i, g j i ^ 2 ≤ 1) :
    ∑ a : Fin m → Fin N, oprod (fun j => g j (a j)) * star (oprod fun j => g j (a j)) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_pi_succ]
    calc _ = ∑ i, star (g 0 i) * (∑ a : Fin m → Fin N, oprod (fun j => g j.succ (a j)) *
          star (oprod fun j => g j.succ (a j))) * g 0 i := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum, sum_mul]
          refine sum_congr rfl fun a _ => ?_
          simp only [oprod_succ, Fin.cons_zero, Fin.cons_succ, star_mul, hg, mul_assoc]
      _ ≤ ∑ i, star (g 0 i) * 1 * g 0 i :=
          sum_conj_mono _ _ (ih (fun j => g j.succ) (fun j => hg _) (fun j => h _))
      _ ≤ 1 := by simpa [hg, pow_two] using h 0

/-- The real part of the trace. -/
def rtr (X : A) : ℝ := (trace X).re

lemma rtr_add (X Y : A) : rtr (X + Y) = rtr X + rtr Y := by simp [rtr]
lemma rtr_sub (X Y : A) : rtr (X - Y) = rtr X - rtr Y := by simp [rtr]
lemma rtr_sum {ι : Type*} (s : Finset ι) (X : ι → A) : rtr (∑ i ∈ s, X i) = ∑ i ∈ s, rtr (X i) := by
  simp [rtr, trace_sum]
lemma rtr_comm (X Y : A) : rtr (X * Y) = rtr (Y * X) := by rw [rtr, trace_mul_comm, rtr]
lemma rtr_nonneg {X : A} (h : 0 ≤ X) : 0 ≤ rtr X :=
  (Complex.le_def.1 (nonneg_iff_posSemidef.1 h).trace_nonneg).1
lemma rtr_mono {X Y : A} (h : X ≤ Y) : rtr X ≤ rtr Y := by
  have := rtr_nonneg (sub_nonneg.2 h); rw [rtr_sub] at this; linarith
lemma rtr_smul (c : ℝ) (X : A) : rtr (c • X) = c * rtr X := by simp [rtr, trace_smul]
lemma rtr_one : rtr (1 : A) = Fintype.card n := by simp [rtr, trace_one]

lemma rtr_nested (g : Fin m → Fin N → A) (hg : ∀ j i, star (g j i) = g j i)
    (h : ∀ j, ∑ i, g j i ^ 2 ≤ 1) :
    rtr (1 - ∑ a : Fin m → Fin N, star (oprod fun j => g j (a j)) * oprod (fun j => g j (a j))) ≤
      ∑ j, rtr (1 - ∑ i, g j i ^ 2) := by
  induction m with
  | zero => simp [rtr]
  | succ m ih =>
    rw [nested_succ g hg, Fin.sum_univ_succ]
    have ih' := ih (fun j => g j.succ) (fun j => hg _) (fun j => h _)
    set Q : A := 1 - ∑ i, g 0 i ^ 2 with hQ
    have Q0 : 0 ≤ Q := sub_nonneg.2 (h 0)
    have e : ∑ i, g 0 i ^ 2 = 1 - Q := by rw [hQ, sub_sub_cancel]
    obtain ⟨q, hq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 Q0
    have key : rtr (∑ a : Fin m → Fin N, star (oprod fun j => g j.succ (a j)) * Q *
        oprod (fun j => g j.succ (a j))) ≤ rtr Q := by
      calc _ = rtr (q * (∑ a : Fin m → Fin N, oprod (fun j => g j.succ (a j)) *
            star (oprod fun j => g j.succ (a j))) * star q) := by
            rw [mul_sum, sum_mul, rtr_sum, rtr_sum]
            refine sum_congr rfl fun a _ => ?_
            have e' (p : A) : star p * (star q * q) * p = (star p * star q) * (q * p) := by
              simp only [mul_assoc]
            rw [hq, e', rtr_comm]
            simp only [mul_assoc]
        _ ≤ rtr (q * 1 * star q) := rtr_mono (star_right_conjugate_le_conjugate
            (nested'_le (fun j => g j.succ) (fun j => hg _) (fun j => h _)) q)
        _ = rtr Q := by rw [mul_one, rtr_comm, ← hq]
    simp only [e, mul_sub, sub_mul, mul_one, sum_sub_distrib]
    rw [rtr_sub, rtr_sub]
    rw [rtr_sub] at ih'
    linarith

end FlexStab
