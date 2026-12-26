module

public import FlexStab.Defs
public import FlexStab.Unitary
public import Mathlib.GroupTheory.NoncommPiCoprod

@[expose] public section

/-! Finitely generated free abelian groups are flexibly stable in the operator norm. -/

namespace FlexStab
open Matrix Filter Topology Finset
open scoped Matrix.Norms.L2Operator

/-- The approximation property of one tuple. -/
def Dil (r d : ℕ) (U : Fin r → unitaryGroup (Fin d) ℂ) (ε : ℝ) : Prop :=
  ∃ (k : ℕ) (W : Matrix (Fin k) (Fin d) ℂ) (Z : Fin r → unitaryGroup (Fin k) ℂ),
    (k : ℝ) ≤ (1 + ε) * d ∧ Wᴴ * W = 1 ∧ (∀ i j, Z i * Z j = Z j * Z i) ∧
    ∀ j, ‖(Z j : Matrix (Fin k) (Fin k) ℂ) * W - W * (U j : Matrix (Fin d) (Fin d) ℂ)‖ ≤ ε

lemma dil_two (r d : ℕ) (U : Fin r → unitaryGroup (Fin d) ℂ) : Dil r d U 2 := by
  refine ⟨d, 1, fun _ => 1, ?_, by simp, fun _ _ => rfl, fun j => ?_⟩
  · have : (0 : ℝ) ≤ d := by positivity
    linarith
  · rw [Matrix.mul_one, Matrix.one_mul]
    have := norm_sub_le ((1 : unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) (U j)
    linarith [norm_unitary_le (1 : unitaryGroup (Fin d) ℂ), norm_unitary_le (U j)]

lemma exists_rate (P : ℕ → ℝ → Prop) (h2 : ∀ n, P n 2) (h : ∀ ε > 0, ∀ᶠ n in atTop, P n ε) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ n, 0 ≤ e n) ∧ ∀ n, P n (e n) := by
  let S : ℕ → Set ℝ := fun n => {ε | 0 ≤ ε ∧ P n ε}
  have ne : ∀ n, (S n).Nonempty := fun n => ⟨2, by norm_num, h2 n⟩
  have bd : ∀ n, BddBelow (S n) := fun n => ⟨0, fun _ h => h.1⟩
  have ex : ∀ n, ∃ e ∈ S n, e < sInf (S n) + 1 / ((n : ℝ) + 1) := fun n =>
    exists_lt_of_csInf_lt (ne n) (by have : 0 < 1 / ((n : ℝ) + 1) := by positivity
                                     linarith)
  choose e he hlt using ex
  refine ⟨e, ?_, fun n => (he n).1, fun n => (he n).2⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (half_pos hε)
  filter_upwards [h (ε / 2) (half_pos hε), t] with n h1 h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he n).1]
  have := csInf_le (bd n) (show ε / 2 ∈ S n from ⟨by positivity, h1⟩)
  linarith [hlt n]

lemma card_le_of_isometry {d k : ℕ} {W : Matrix (Fin k) (Fin d) ℂ} (h : Wᴴ * W = 1) : d ≤ k := by
  have h1 := rank_mul_le_right Wᴴ W
  rw [h, rank_one, Fintype.card_fin] at h1
  exact h1.trans ((rank_le_card_height W).trans_eq (Fintype.card_fin k))

/-- The standard generators of `ℤ^r`. -/
def gen {r : ℕ} (j : Fin r) : Multiplicative (Fin r → ℤ) := Multiplicative.ofAdd (Pi.single j 1)

lemma exists_hom {r : ℕ} {G : Type*} [Group G] (Z : Fin r → G) (hZ : ∀ i j, Z i * Z j = Z j * Z i) :
    ∃ π : Multiplicative (Fin r → ℤ) →* G, ∀ j, π (gen j) = Z j := by
  have hc : Pairwise fun i j => ∀ x y, Commute (zpowersHom G (Z i) x) (zpowersHom G (Z j) y) :=
    fun i j _ x y => by
      simp only [zpowersHom_apply]
      exact Commute.zpow_zpow (hZ i j) _ _
  let q : Multiplicative (Fin r → ℤ) →* (Fin r → Multiplicative ℤ) :=
    { toFun := fun g j => Multiplicative.ofAdd (Multiplicative.toAdd g j)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨(MonoidHom.noncommPiCoprod (fun j => zpowersHom G (Z j)) hc).comp q, fun j => ?_⟩
  have e : q (gen j) = Pi.mulSingle j (Multiplicative.ofAdd 1) := by
    funext i
    by_cases h : i = j
    · subst h; simp [q, gen]
    · simp [q, gen, h, Pi.mulSingle_eq_of_ne]
  rw [MonoidHom.comp_apply, e, MonoidHom.noncommPiCoprod_mulSingle]
  simp

lemma mem_of_gen {r : ℕ} (S : Subgroup (Multiplicative (Fin r → ℤ))) (h : ∀ j, gen j ∈ S)
    (g : Multiplicative (Fin r → ℤ)) : g ∈ S := by
  have e : g = ∏ j, gen j ^ (Multiplicative.toAdd g j) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    conv_lhs => rw [← Finset.univ_sum_single (Multiplicative.toAdd g)]
    refine sum_congr rfl fun j _ => ?_
    rw [toAdd_zpow, gen, toAdd_ofAdd, ← Pi.single_smul]
    simp
  rw [e]
  exact S.prod_mem fun j _ => S.zpow_mem (h j) _

section intertwine
variable {Γ : Type*} [Group Γ] {d k : ℕ → ℕ} (u : ∀ n, Γ → unitaryGroup (Fin (d n)) ℂ)
  (hu : ∀ g h, Tendsto (fun n =>
    ‖(u n (g * h) - u n g * u n h : Matrix (Fin (d n)) (Fin (d n)) ℂ)‖) atTop (𝓝 0))
  (W : ∀ n, Matrix (Fin (k n)) (Fin (d n)) ℂ) (hW : ∀ n, (W n)ᴴ * W n = 1)
  (π : ∀ n, Γ →* unitaryGroup (Fin (k n)) ℂ)

/-- The defect of intertwining at `g`. -/
noncomputable def defect (g : Γ) (n : ℕ) : ℝ :=
  ‖(π n g : Matrix (Fin (k n)) (Fin (k n)) ℂ) * W n - W n * (u n g : Matrix (Fin (d n)) (Fin (d n)) ℂ)‖

include hu in
lemma tendsto_one : Tendsto (fun n => ‖(1 - u n 1 : Matrix (Fin (d n)) (Fin (d n)) ℂ)‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (hu 1 1)
  have u1 : (u n 1 : Matrix (Fin (d n)) (Fin (d n)) ℂ)ᴴ * u n 1 = 1 := Unitary.coe_star_mul_self _
  have e : (1 - u n 1 : Matrix (Fin (d n)) (Fin (d n)) ℂ) =
      (u n 1 : Matrix (Fin (d n)) (Fin (d n)) ℂ)ᴴ * (u n (1 * 1) - u n 1 * u n 1 : Matrix (Fin (d n)) (Fin (d n)) ℂ) := by
    rw [mul_one, mul_sub, ← mul_assoc, u1, one_mul]
  rw [e]
  refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [l2_opNorm_conjTranspose]; exact norm_unitary_le _

include hu hW in
lemma defect_mul {g h : Γ} (hg : Tendsto (defect u W π g) atTop (𝓝 0))
    (hh : Tendsto (defect u W π h) atTop (𝓝 0)) : Tendsto (defect u W π (g * h)) atTop (𝓝 0) := by
  have t := (hh.add hg).add (hu g h)
  rw [add_zero, add_zero] at t
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) t
  have e : (π n (g * h) : Matrix (Fin (k n)) (Fin (k n)) ℂ) * W n -
      W n * (u n (g * h) : Matrix (Fin (d n)) (Fin (d n)) ℂ) =
      (π n g : Matrix (Fin (k n)) (Fin (k n)) ℂ) * ((π n h : Matrix (Fin (k n)) (Fin (k n)) ℂ) * W n -
        W n * (u n h : Matrix (Fin (d n)) (Fin (d n)) ℂ)) +
      ((π n g : Matrix (Fin (k n)) (Fin (k n)) ℂ) * W n - W n * (u n g : Matrix (Fin (d n)) (Fin (d n)) ℂ)) *
        (u n h : Matrix (Fin (d n)) (Fin (d n)) ℂ) - W n * (u n (g * h) - u n g * u n h : Matrix (Fin (d n)) (Fin (d n)) ℂ) := by
    rw [map_mul, UnitaryGroup.mul_val]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [defect, e]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_unitary_le _))
  · exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_unitary_le _))
  · exact (l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_isometry (hW n)))

include hu hW in
lemma defect_one : Tendsto (defect u W π 1) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_one u hu)
  have e : (π n 1 : Matrix (Fin (k n)) (Fin (k n)) ℂ) * W n -
      W n * (u n 1 : Matrix (Fin (d n)) (Fin (d n)) ℂ) = W n * (1 - u n 1 : Matrix (Fin (d n)) (Fin (d n)) ℂ) := by
    rw [map_one, UnitaryGroup.one_val, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
  rw [defect, e]
  exact (l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_isometry (hW n)))

include hu hW in
lemma defect_inv {g : Γ} (hg : Tendsto (defect u W π g) atTop (𝓝 0)) :
    Tendsto (defect u W π g⁻¹) atTop (𝓝 0) := by
  have t := ((defect_one u hu W hW π).add hg).add (hu g g⁻¹)
  rw [add_zero, add_zero] at t
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) t
  have p1 : (π n g⁻¹ : Matrix (Fin (k n)) (Fin (k n)) ℂ) * (π n g : Matrix (Fin (k n)) (Fin (k n)) ℂ) =
      1 := by rw [← UnitaryGroup.mul_val, ← map_mul, inv_mul_cancel, map_one, UnitaryGroup.one_val]
  have e : (π n g⁻¹ : Matrix (Fin (k n)) (Fin (k n)) ℂ) * W n -
      W n * (u n g⁻¹ : Matrix (Fin (d n)) (Fin (d n)) ℂ) =
      (π n g⁻¹ : Matrix (Fin (k n)) (Fin (k n)) ℂ) *
        (((π n 1 : Matrix (Fin (k n)) (Fin (k n)) ℂ) * W n -
          W n * (u n 1 : Matrix (Fin (d n)) (Fin (d n)) ℂ)) -
        ((π n g : Matrix (Fin (k n)) (Fin (k n)) ℂ) * W n -
          W n * (u n g : Matrix (Fin (d n)) (Fin (d n)) ℂ)) * (u n g⁻¹ : Matrix (Fin (d n)) (Fin (d n)) ℂ) +
        W n * (u n (g * g⁻¹) - u n g * u n g⁻¹ : Matrix (Fin (d n)) (Fin (d n)) ℂ)) := by
    rw [map_one, UnitaryGroup.one_val, mul_inv_cancel]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul]
    rw [← Matrix.mul_assoc _ _ (u n g⁻¹ : Matrix (Fin (d n)) (Fin (d n)) ℂ),
      ← Matrix.mul_assoc _ _ (W n), p1, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [defect, e]
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_unitary_le _)).trans ?_)
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) ?_)
  · exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_unitary_le _))
  · exact (l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_isometry (hW n)))

end intertwine

/-- **`ℤ^r` is flexibly stable in the operator norm**, for every `r`. -/
theorem isFlexiblyStable_int (r : ℕ) : IsFlexiblyStable (Multiplicative (Fin r → ℤ)) := by
  intro d u hd hu
  have hP : ∀ ε > 0, ∀ᶠ n in atTop, Dil r (d n) (fun j => u n (gen j)) ε := fun ε hε => by
    obtain ⟨δ, hδ, h⟩ := exists_commuting_dilation r hε
    have : ∀ i j : Fin r, ∀ᶠ n in atTop,
        ‖(u n (gen i) * u n (gen j) - u n (gen j) * u n (gen i) :
          Matrix (Fin (d n)) (Fin (d n)) ℂ)‖ ≤ δ := fun i j => by
      have t := (hu (gen j) (gen i)).add (hu (gen i) (gen j))
      rw [add_zero] at t
      filter_upwards [t.eventually_lt_const hδ] with n hn
      rw [mul_comm (gen i) (gen j)] at hn
      refine le_trans ?_ hn.le
      rw [show (u n (gen i) * u n (gen j) - u n (gen j) * u n (gen i) :
        Matrix (Fin (d n)) (Fin (d n)) ℂ) = (u n (gen j * gen i) - u n (gen j) * u n (gen i)) -
          (u n (gen j * gen i) - u n (gen i) * u n (gen j)) by abel]
      exact norm_sub_le _ _
    filter_upwards [eventually_all.2 fun i => eventually_all.2 (this i)] with n hn
    exact h (d n) _ hn
  obtain ⟨e, he, e0, hD⟩ := exists_rate _ (fun n => dil_two r (d n) fun j => u n (gen j)) hP
  choose k W Z hk hW hZ hj using hD
  choose π hπ using fun n => exists_hom (Z n) (hZ n)
  refine ⟨k, W, π, hW, ?_, fun g => ?_⟩
  · have t : Tendsto (fun n => 1 + e n) atTop (𝓝 1) := by simpa using he.const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun n => ?_) fun n => ?_
    · have : (0 : ℝ) < d n := by exact_mod_cast hd n
      change 1 ≤ (k n : ℝ) / d n
      rw [le_div_iff₀ this, one_mul]
      exact_mod_cast card_le_of_isometry (hW n)
    · have : (0 : ℝ) < d n := by exact_mod_cast hd n
      change (k n : ℝ) / d n ≤ 1 + e n
      rw [div_le_iff₀ this]; exact hk n
  · let S : Subgroup (Multiplicative (Fin r → ℤ)) :=
      { carrier := {g | Tendsto (defect u W π g) atTop (𝓝 0)}
        mul_mem' := fun hg hh => defect_mul u hu W hW π hg hh
        one_mem' := defect_one u hu W hW π
        inv_mem' := fun hg => defect_inv u hu W hW π hg }
    have hS : g ∈ S := mem_of_gen S (fun j => by
      change Tendsto (defect u W π (gen j)) atTop (𝓝 0)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) he
      rw [defect, hπ]; exact hj n j) g
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hS
    rw [show (W n)ᴴ * (π n g : Matrix (Fin (k n)) (Fin (k n)) ℂ) * W n -
      (u n g : Matrix (Fin (d n)) (Fin (d n)) ℂ) =
      (W n)ᴴ * ((π n g : Matrix (Fin (k n)) (Fin (k n)) ℂ) * W n -
        W n * (u n g : Matrix (Fin (d n)) (Fin (d n)) ℂ)) by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc _ (W n), hW, Matrix.one_mul, Matrix.mul_assoc]]
    refine (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [l2_opNorm_conjTranspose]; exact norm_le_one_of_isometry (hW n)

/-- `ℤ³` is flexibly stable in the operator norm. -/
theorem isFlexiblyStable_int_three : IsFlexiblyStable (Multiplicative (Fin 3 → ℤ)) :=
  isFlexiblyStable_int 3

end FlexStab
