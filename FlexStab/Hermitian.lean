module

public import FlexStab.Calc
public import FlexStab.Assemble
public import FlexStab.Asymptotic

@[expose] public section

/-! Almost commuting self-adjoint contractions are compressions, up to a small error, of commuting
ones on a space whose dimension is only slightly larger. -/

namespace FlexStab
open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

set_option linter.unusedSectionVars false

variable {m N : ℕ}

section pointwise
variable {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}

lemma cfc_le_smul (hs : IsSelfAdjoint H) (hH : ‖H‖ ≤ 1) {u : ℝ → ℝ} (hu : Continuous u) {c : ℝ}
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, u x ≤ c) : cfc u H ≤ c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [smul_one_eq]
  exact cfc_le_algebraMap u c H (fun x hx => h x (mem_Icc_of_mem_spectrum hH hx))
    hu.continuousOn hs

lemma smul_le_cfc (hs : IsSelfAdjoint H) (hH : ‖H‖ ≤ 1) {u : ℝ → ℝ} (hu : Continuous u) {c : ℝ}
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, c ≤ u x) : c • (1 : Matrix (Fin d) (Fin d) ℂ) ≤ cfc u H := by
  rw [smul_one_eq]
  exact algebraMap_le_cfc u c H (fun x hx => h x (mem_Icc_of_mem_spectrum hH hx))
    hu.continuousOn hs

lemma sum_cfc_sq (hs : IsSelfAdjoint H) (g : Fin N → ℝ → ℝ) (hg : ∀ i, Continuous (g i)) :
    ∑ i, cfc (g i) H ^ 2 = cfc (fun x => ∑ i, g i x ^ 2) H := by
  have e : (fun x => ∑ i, g i x ^ 2) = ∑ i, fun x => g i x ^ 2 := by ext x; simp
  rw [e, cfc_sum_univ (fun i x => g i x ^ 2) H fun i => ((hg i).pow 2).continuousOn]
  exact sum_congr rfl fun i _ => (cfc_pow (g i) 2 H (hg i).continuousOn hs).symm

end pointwise

section families
variable (f : Fin m → Fin N → ℝ → ℝ) (c : Fin m → Fin N → ℝ)

/-- The positive matrices of the approximate resolution. -/
noncomputable def Efam (a : Fin m → Fin N) : Fam m :=
  oprod (fun j => cf (f j (a j)) j) * star (oprod fun j => cf (f j (a j)) j)

/-- The product of the squares. -/
noncomputable def Dfam (a : Fin m → Fin N) : Fam m :=
  oprod fun j => cf (fun x => f j (a j) x ^ 2) j

/-- The product of the squares, with the localizing factor in position `j`. -/
noncomputable def Qfam (j : Fin m) (a : Fin m → Fin N) : Fam m :=
  oprod fun i => cf (fun x => if i = j then f i (a i) x ^ 2 * (c i (a i) - x) else f i (a i) x ^ 2) i

variable (hf : ∀ j i, Continuous (f j i)) (f1 : ∀ j i, ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f j i x| ≤ 1)
include hf f1

lemma bdd_cf {g : ℝ → ℝ} (g1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x| ≤ 1) (j : Fin m) : Bdd (cf g j) :=
  ⟨1, zero_le_one, cf_le g1 j⟩

lemma sq_le (j : Fin m) (i : Fin N) : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f j i x ^ 2| ≤ 1 := fun x hx => by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (f1 j i x hx)

lemma ap_E_D (a : Fin m → Fin N) : Ap (Efam f a) (Dfam f a) := by
  have := ap_oprod_sq (fun j => cf (f j (a j)) j) (fun j => bdd_cf f hf f1 (f1 j (a j)) j)
    (fun j => star_cf _ j) fun i j => ac_cf (hf _ _) (hf _ _) (f1 _ _) i j
  have e : (fun j => cf (f j (a j)) j ^ 2) = fun j => cf (fun x => f j (a j) x ^ 2) j := by
    funext j x
    exact (cfc_pow (f j (a j)) 2 (x.H j) (hf _ _).continuousOn (x.sa j)).symm
  rwa [e] at this

lemma bdd_D (a : Fin m → Fin N) : Bdd (Dfam f a) :=
  bdd_oprod _ fun j => bdd_cf f hf f1 (sq_le f hf f1 j (a j)) j

lemma bdd_E (a : Fin m → Fin N) : Bdd (Efam f a) := by
  have := bdd_oprod (fun j => cf (f j (a j)) j) fun j => bdd_cf f hf f1 (f1 j (a j)) j
  exact this.mul this.star

lemma star_E (a : Fin m → Fin N) : star (Efam f a) = Efam f a := by
  rw [Efam, star_mul, star_star]

/-- The scalar minus the `j`-th matrix. -/
noncomputable def shift (c : ℝ) (j : Fin m) : Fam m := fun x => algebraMap ℝ _ c - x.H j

omit hf f1 in
lemma bdd_shift (c : ℝ) (j : Fin m) : Bdd (shift c j) := by
  refine ⟨|c| + 1, by positivity, fun x => (norm_sub_le _ _).trans (add_le_add ?_ (x.le j))⟩
  rw [Algebra.algebraMap_eq_smul_one, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) norm_one_le'

lemma ap_E_shift (j : Fin m) (a : Fin m → Fin N) :
    Ap (Efam f a * shift (c j (a j)) j) (Qfam f c j a) := by
  have hc2 : ∀ i, AC (cf (fun x => f i (a i) x ^ 2) i) (shift (c j (a j)) j) := fun i => by
    refine (Null.neg (ac_cf_H ((hf i (a i)).pow 2) i j)).congr ?_
    funext x
    simp only [shift, Pi.neg_apply, Pi.sub_apply, Pi.mul_apply, mul_sub, sub_mul]
    rw [Algebra.commutes]; abel
  have h1 := ap_oprod_update (fun i => cf (fun x => f i (a i) x ^ 2) i)
    (fun i => bdd_cf f hf f1 (sq_le f hf f1 i (a i)) i) _ hc2 j
  have e : Function.update (fun i => cf (fun x => f i (a i) x ^ 2) i) j
      (cf (fun x => f j (a j) x ^ 2) j * shift (c j (a j)) j) = fun i =>
      cf (fun x => if i = j then f i (a i) x ^ 2 * (c i (a i) - x) else f i (a i) x ^ 2) i := by
    funext i
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self]
      funext x
      simp only [ite_true, cf, Pi.mul_apply, shift]
      have h2 : ContinuousOn (fun y => f i (a i) y ^ 2) (spectrum ℝ (x.H i)) :=
        ((hf i (a i)).pow 2).continuousOn
      rw [cfc_mul (fun y => f i (a i) y ^ 2) (fun y => c i (a i) - y) (x.H i) h2 (by fun_prop),
        cfc_sub (fun _ => c i (a i)) (fun y => y) (x.H i) (by fun_prop) (by fun_prop),
        cfc_const _ _ (x.sa i), cfc_id' ℝ (x.H i) (x.sa i)]
    · rw [Function.update_of_ne hi]; simp [hi]
  rw [e] at h1
  refine Ap.trans ?_ h1
  exact (ap_E_D f hf f1 a).mul (ap_refl _) (bdd_E f hf f1 a) (bdd_shift _ _)

/-- All estimates that hold for almost commuting tuples and a fixed partition. -/
lemma eventually_close {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in ac m,
    ‖∑ a, Efam f a x ^ 2 - ∑ a, star (Dfam f a x) * Dfam f a x‖ ≤ ε ∧
    ∀ j, ‖∑ a, star (Efam f a x * shift (c j (a j)) j x) * (Efam f a x * shift (c j (a j)) j x) -
      ∑ a, star (Qfam f c j a x) * Qfam f c j a x‖ ≤ ε := by
  have h1 : Ap (∑ a, star (Efam f a) * Efam f a) (∑ a, star (Dfam f a) * Dfam f a) :=
    ap_sum _ _ _ fun a _ => (ap_E_D f hf f1 a).star.mul (ap_E_D f hf f1 a) (bdd_E f hf f1 a).star
      (bdd_D f hf f1 a)
  have bQ : ∀ j a, Bdd (Efam f a * shift (c j (a j)) j) := fun j a =>
    (bdd_E f hf f1 a).mul (bdd_shift _ _)
  have h2 : ∀ j, Ap (∑ a, star (Efam f a * shift (c j (a j)) j) * (Efam f a * shift (c j (a j)) j))
      (∑ a, star (Qfam f c j a) * Qfam f c j a) := fun j =>
    ap_sum _ _ _ fun a _ => by
      have h := ap_E_shift f c hf f1 j a
      set X := Efam f a * shift (c j (a j)) j
      set Q := Qfam f c j a
      -- `Q` is bounded on small commutators only through `X`; expand around `X`.
      have h3 : Null (star (X - Q) * (X - Q)) := by
        have := Tendsto.mul h h
        rw [mul_zero] at this
        refine squeeze_zero (fun _ => norm_nonneg _) (fun x => (norm_mul_le _ _).trans ?_) this
        rw [Pi.star_apply, norm_star]
      refine (((Null.mul_left (bQ j a).star h).add (Null.mul_right (Null.star h) (bQ j a))).add
        h3.neg).congr ?_
      simp only [star_sub]
      noncomm_ring
  have t : ∀ {X : Fam m}, Null X → ∀ᶠ x in ac m, ‖X x‖ ≤ ε := fun h => by
    filter_upwards [Metric.tendsto_nhds.1 h ε hε] with x hx
    rw [Real.dist_eq, sub_zero, abs_norm] at hx
    exact hx.le
  have h1' := t h1
  have h2' := eventually_all.2 fun j => t (h2 j)
  filter_upwards [h1', h2'] with x hx hx'
  constructor
  · simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, Pi.star_apply] at hx
    convert hx using 4 with a
    rw [pow_two]
    congr 1
    exact (congrFun (star_E f hf f1 a) x).symm
  · intro j
    have := hx' j
    simpa only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, Pi.star_apply] using this

end families

lemma oprod_apply {n : ℕ} (F : Fin n → Fam m) (x : Datum m) :
    oprod F x = oprod fun j => F j x := by
  induction n with
  | zero => simp
  | succ n ih => rw [oprod_succ, oprod_succ, Pi.mul_apply, ih]

lemma exists_small (m : ℕ) {p : Datum m → Prop} (h : ∀ᶠ x in ac m, p x) :
    ∃ δ > 0, ∀ x : Datum m, (∀ i j, ‖x.H i * x.H j - x.H j * x.H i‖ ≤ δ) → p x := by
  obtain ⟨δ, hδ, h⟩ := ((Metric.nhds_basis_closedBall (x := (0 : ℝ))).comap Datum.cn).eventually_iff.1 h
  refine ⟨δ / (m * m + 1), by positivity, fun x hx => h ?_⟩
  rw [Set.mem_preimage, mem_closedBall_zero_iff, Real.norm_of_nonneg x.cn_nonneg]
  calc x.cn ≤ ∑ _i : Fin m, ∑ _j : Fin m, δ / (m * m + 1) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hx i j
    _ = (m * m) * (δ / (m * m + 1)) := by simp; ring
    _ ≤ (m * m + 1) * (δ / (m * m + 1)) := by gcongr; linarith
    _ = δ := by field_simp

/-- The approximate resolution of the identity. -/
theorem exists_resolution (m : ℕ) {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) :
    ∃ δ > 0, ∀ x : Datum m, (∀ i j, ‖x.H i * x.H j - x.H j * x.H i‖ ≤ δ) →
      ∃ (N : ℕ) (E : (Fin m → Fin N) → Matrix (Fin x.d) (Fin x.d) ℂ) (c : Fin m → Fin N → ℝ),
        (∀ a, 0 ≤ E a) ∧ ∑ a, E a ≤ 1 ∧ (∀ j i, |c j i| ≤ 2) ∧
        ((1 / 8 : ℝ) ^ m / 2) • (1 : Matrix (Fin x.d) (Fin x.d) ℂ) ≤ ∑ a, E a ^ 2 ∧
        rtr (1 - ∑ a, E a ^ 2) ≤ κ * x.d ∧
        ∀ j, ∑ a, (E a * (algebraMap ℝ _ (c j (a j)) - x.H j))ᴴ *
          (E a * (algebraMap ℝ _ (c j (a j)) - x.H j)) ≤ η ^ 2 • 1 := by
  obtain ⟨L, hL⟩ := exists_nat_ge (2 / η)
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * m / κ)
  obtain ⟨N, f, c, hf, f0, hc, h⟩ :=
    exists_partitions (L := L + 1) (M := M + 1) (by omega) (by omega)
  have f1 : ∀ s i, ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f s i x| ≤ 1 := fun s i x hx => by
    rw [abs_of_nonneg (f0 s i x)]
    have := (single_le_sum (f := fun i => f s i x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
      ((h x hx).1 s)
    exact (sq_le_one_iff₀ (f0 s i x)).1 this
  set ε := min (min ((1 / 8 : ℝ) ^ m / 2) (κ / 2)) (η ^ 2 / 2) with hε'
  have hε : 0 < ε := by positivity
  have ε1 : ε ≤ (1 / 8 : ℝ) ^ m / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have ε2 : ε ≤ κ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have ε3 : ε ≤ η ^ 2 / 2 := min_le_right _ _
  obtain ⟨δ, hδ, hh⟩ := exists_small m (eventually_all.2 fun s : Fin m → Fin (M + 1) =>
    eventually_close (fun j => f (s j)) (fun j => c (s j)) (fun j => hf (s j)) (fun j => f1 (s j)) hε)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  -- choose the shift
  have hs : ∀ j : Fin m, ∃ s : Fin (M + 1),
      rtr (1 - ∑ i, cfc (fun y => f s i y ^ 2) (x.H j) ^ 2) ≤ x.d / (M + 1) := fun j => by
    by_contra! hcon
    have e : ∀ s, 1 - ∑ i, cfc (fun y => f s i y ^ 2) (x.H j) ^ 2 =
        cfc (fun y => 1 - ∑ i, f s i y ^ 4) (x.H j) := fun s => by
      rw [sum_cfc_sq (x.sa j) (fun i y => f s i y ^ 2) fun i => (hf s i).pow 2]
      have hcs : Continuous fun y => ∑ i, f s i y ^ 4 := by
        have := hf s; fun_prop
      rw [cfc_sub (fun _ => (1 : ℝ)) (fun y => ∑ i, f s i y ^ 4) (x.H j) (by fun_prop)
        hcs.continuousOn, cfc_const _ _ (x.sa j), map_one]
      simp only [← pow_mul]
    have hle : ∑ s, (1 - ∑ i, cfc (fun y => f s i y ^ 2) (x.H j) ^ 2) ≤
        (1 : ℝ) • (1 : Matrix (Fin x.d) (Fin x.d) ℂ) := by
      have e2 : (∑ s, fun y => 1 - ∑ i, f s i y ^ 4) = fun y => ∑ s, (1 - ∑ i, f s i y ^ 4) := by
        ext y; simp only [Finset.sum_apply]
      have hcs : ∀ s, Continuous fun y => 1 - ∑ i, f s i y ^ 4 := fun s => by
        have := hf s; fun_prop
      simp only [e]
      rw [← cfc_sum_univ _ _ fun s => (hcs s).continuousOn, e2]
      exact cfc_le_smul (x.sa j) (x.le j) (continuous_finsetSum _ fun s _ => hcs s)
        fun y hy => (h y hy).2.2.2
    have h1 := rtr_mono hle
    rw [one_smul, rtr_one, Fintype.card_fin, rtr_sum] at h1
    have h2 := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin (M + 1)))) univ_nonempty
      fun s _ => hcon s
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have : ((M + 1 : ℕ) : ℝ) * (x.d / (M + 1)) = x.d := by push_cast; field_simp
    linarith
  choose s hs using hs
  obtain ⟨cl1, cl2⟩ := hh x hx s
  set F : Fin m → Fin N → ℝ → ℝ := fun j => f (s j)
  set C : Fin m → Fin N → ℝ := fun j => c (s j)
  let g : Fin m → Fin N → Matrix (Fin x.d) (Fin x.d) ℂ := fun j i => cfc (F j i) (x.H j)
  let g2 : Fin m → Fin N → Matrix (Fin x.d) (Fin x.d) ℂ := fun j i => cfc (fun y => F j i y ^ 2) (x.H j)
  have gs : ∀ j i, star (g j i) = g j i := fun j i => cfc_predicate (F j i) (x.H j)
  have g2s : ∀ j i, star (g2 j i) = g2 j i := fun j i =>
    cfc_predicate (fun y => F j i y ^ 2) (x.H j)
  have eE : ∀ a, Efam F a x = oprod (fun j => g j (a j)) * star (oprod fun j => g j (a j)) :=
    fun a => by rw [Efam, Pi.mul_apply, Pi.star_apply, oprod_apply]; rfl
  have eD : ∀ a, Dfam F a x = oprod fun j => g2 j (a j) := fun a => by rw [Dfam, oprod_apply]; rfl
  have F4 : ∀ j i y, (F j i y ^ 2) ^ 2 = F j i y ^ 4 := fun j i y => by ring
  have F42 : ∀ j, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∑ i, F j i y ^ 4 ≤ 1 := fun j y hy =>
    (sum_le_sum fun i _ => by
      have h0 := f0 (s j) i y
      have h1 := (abs_le.1 (f1 (s j) i y hy)).2
      show f (s j) i y ^ 4 ≤ f (s j) i y ^ 2
      exact pow_le_pow_of_le_one h0 h1 (by norm_num)).trans ((h y hy).1 (s j))
  have g2le : ∀ j, ∑ i, g2 j i ^ 2 ≤ 1 := fun j => by
    rw [sum_cfc_sq (x.sa j) (fun i y => F j i y ^ 2) fun i => (hf (s j) i).pow 2, ← one_smul ℝ (1 : Matrix _ _ ℂ)]
    refine cfc_le_smul (x.sa j) (x.le j)
      (continuous_finsetSum _ fun i _ => ((hf (s j) i).pow 2).pow 2) fun y hy => ?_
    exact (sum_congr rfl fun i _ => F4 j i y).trans_le (F42 j y hy)
  have saE : IsSelfAdjoint (∑ a, Efam F a x ^ 2) := by
    refine isSelfAdjoint_sum _ fun a _ => IsSelfAdjoint.pow ?_ 2
    exact congrFun (star_E F (fun j => hf (s j)) (fun j => f1 (s j)) a) x
  have saD : IsSelfAdjoint (∑ a, star (Dfam F a x) * Dfam F a x) :=
    isSelfAdjoint_sum _ fun a _ => IsSelfAdjoint.star_mul_self _
  have E0 : ∀ a, 0 ≤ Efam F a x := fun a => by rw [eE]; exact mul_star_self_nonneg _
  refine ⟨N, fun a => Efam F a x, C, E0, ?_, fun j i => hc _ _, ?_, ?_, fun j => ?_⟩
  · simp only [eE]
    refine nested'_le g gs fun j => ?_
    rw [sum_cfc_sq (x.sa j) _ fun i => hf (s j) i, ← one_smul ℝ (1 : Matrix _ _ ℂ)]
    exact cfc_le_smul (x.sa j) (x.le j) (continuous_finsetSum _ fun i _ => (hf (s j) i).pow 2)
      fun y hy => (h y hy).1 (s j)
  · have h1 := le_nested g2 g2s (1 / 8) (by norm_num) fun j => by
      rw [sum_cfc_sq (x.sa j) (fun i y => F j i y ^ 2) fun i => (hf (s j) i).pow 2]
      refine smul_le_cfc (x.sa j) (x.le j)
        (continuous_finsetSum _ fun i _ => ((hf (s j) i).pow 2).pow 2) fun y hy => ?_
      exact ((h y hy).2.1 (s j)).trans_eq (sum_congr rfl fun i _ => (F4 j i y).symm)
    simp only [← eD] at h1
    have h2 := le_add_norm (saD.sub saE) (η := ε) (by rw [norm_sub_rev]; exact cl1)
    have h3 := h1.trans h2
    have h4 : ((1 / 8 : ℝ) ^ m / 2) • (1 : Matrix (Fin x.d) (Fin x.d) ℂ) + ε • 1 ≤
        (1 / 8 : ℝ) ^ m • 1 := by
      rw [← add_smul]
      exact smul_le_smul_of_nonneg_right (by linarith) zero_le_one
    exact le_of_add_le_add_right (h4.trans h3)
  · have h1 := rtr_nested g2 g2s g2le
    simp only [← eD] at h1
    have h2 := rtr_mono (le_add_norm (saD.sub saE) (η := ε) (by rw [norm_sub_rev]; exact cl1))
    rw [rtr_add, rtr_smul, rtr_one, Fintype.card_fin] at h2
    rw [rtr_sub] at h1 ⊢
    have h3 : ∑ j, rtr (1 - ∑ i, g2 j i ^ 2) ≤ ∑ _j : Fin m, (x.d : ℝ) / (M + 1) :=
      sum_le_sum fun j _ => hs j
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    have h4 : (m : ℝ) * (x.d / (M + 1)) ≤ κ / 2 * x.d := by
      rw [div_le_iff₀ hκ] at hM
      have : (m : ℝ) / (M + 1) ≤ κ / 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      calc _ = (m : ℝ) / (M + 1) * x.d := by ring
        _ ≤ _ := by gcongr
    have h5 : ε * x.d ≤ κ / 2 * x.d := by gcongr
    linarith
  · let q : Fin m → Fin N → Matrix (Fin x.d) (Fin x.d) ℂ := fun i k =>
      cfc (fun y => if i = j then F i k y ^ 2 * (C i k - y) else F i k y ^ 2) (x.H i)
    have qs : ∀ i k, star (q i k) = q i k := fun i k => cfc_predicate
      (fun y => if i = j then F i k y ^ 2 * (C i k - y) else F i k y ^ 2) (x.H i)
    have eQ : ∀ a, Qfam F C j a x = oprod fun i => q i (a i) := fun a => by
      rw [Qfam, oprod_apply]; rfl
    have hη2 : (1 / ((L + 1 : ℕ) : ℝ)) ^ 2 ≤ η ^ 2 / 2 := by
      have : 1 / ((L + 1 : ℕ) : ℝ) ≤ η / 2 := by
        rw [div_le_iff₀ hη] at hL
        rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith
      calc _ ≤ (η / 2) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg η]
    have h1 := nested_le q qs (fun i => if i = j then η ^ 2 / 2 else 1)
      (fun i => by split_ifs <;> positivity) fun i => by
        have hcont : ∀ k, Continuous fun y =>
            if i = j then F i k y ^ 2 * (C i k - y) else F i k y ^ 2 := fun k => by
          have := hf (s i) k
          split_ifs
          · exact (this.pow 2).mul (by fun_prop)
          · exact this.pow 2
        rw [sum_cfc_sq (x.sa i) _ hcont]
        refine cfc_le_smul (x.sa i) (x.le i) (continuous_finsetSum _ fun k _ => (hcont k).pow 2)
          fun y hy => ?_
        by_cases hi : i = j
        · simp only [hi, ite_true]
          exact ((h y hy).2.2.1 (s j)).trans hη2
        · simp only [hi, ite_false]
          exact (sum_congr rfl fun k _ => F4 i k y).trans_le (F42 i y hy)
    rw [prod_ite_eq' univ j fun _ => η ^ 2 / 2] at h1
    simp only [mem_univ, ite_true, ← eQ] at h1
    have sa1 : IsSelfAdjoint (∑ a, star (Efam F a x * shift (C j (a j)) j x) *
        (Efam F a x * shift (C j (a j)) j x)) :=
      isSelfAdjoint_sum _ fun a _ => IsSelfAdjoint.star_mul_self _
    have sa2 : IsSelfAdjoint (∑ a, star (Qfam F C j a x) * Qfam F C j a x) :=
      isSelfAdjoint_sum _ fun a _ => IsSelfAdjoint.star_mul_self _
    refine (le_add_norm (sa1.sub sa2) (cl2 j)).trans ((add_le_add_left h1 _).trans ?_)
    rw [← add_smul]
    exact smul_le_smul_of_nonneg_right (by linarith) zero_le_one

lemma norm_submatrix {K K' : Type} [Fintype K] [Fintype K'] [DecidableEq K] [DecidableEq K'] {d : ℕ}
    (e : K' ≃ K) (X : Matrix K (Fin d) ℂ) : ‖X.submatrix e id‖ = ‖X‖ := by
  have : (X.submatrix e id)ᴴ * X.submatrix e id = Xᴴ * X := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  have h := l2_opNorm_conjTranspose_mul_self (X.submatrix e id)
  rw [this, l2_opNorm_conjTranspose_mul_self] at h
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 h.symm

/-- **Almost commuting self-adjoint contractions**: commuting real diagonal matrices of size at most
`(1 + ε) d` and one isometry that almost intertwines. -/
theorem exists_diagonal_dilation (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (d : ℕ) (H : Fin m → Matrix (Fin d) (Fin d) ℂ), (∀ j, IsSelfAdjoint (H j)) →
      (∀ j, ‖H j‖ ≤ 1) → (∀ i j, ‖H i * H j - H j * H i‖ ≤ δ) →
      ∃ (k : ℕ) (W : Matrix (Fin k) (Fin d) ℂ) (z : Fin m → Fin k → ℝ),
        (k : ℝ) ≤ (1 + ε) * d ∧ Wᴴ * W = 1 ∧ (∀ j p, |z j p| ≤ 2) ∧
        ∀ j, ‖diagonal (fun p => (z j p : ℂ)) * W - W * H j‖ ≤ ε := by
  set θ : ℝ := (1 / 8 : ℝ) ^ m / 4
  have hθ : 0 < θ := by positivity
  obtain ⟨η, hη, h1⟩ := exists_isometry hθ hε
  obtain ⟨δ, hδ, h2⟩ := exists_resolution m (mul_pos hε hθ) hη
  refine ⟨δ, hδ, fun d H sa le hc => ?_⟩
  obtain ⟨N, E, c, E0, E1, c2, e2, tr, loc⟩ := h2 ⟨d, H, sa, le⟩ hc
  obtain ⟨K, _, _, B, z, card, b0, b1, bz, zc⟩ := exists_intertwiner H E (fun a j => c j (a j)) E0 E1 hθ
    hη.le (by convert e2 using 2; ring) tr loc
  obtain ⟨W, hW, h3⟩ := h1 d K B b0 b1
  let e := (Fintype.equivFin K).symm
  refine ⟨Fintype.card K, W.submatrix e id, fun j p => z j (e p), ?_, ?_, fun j p => ?_, fun j => ?_⟩
  · rwa [mul_div_cancel_right₀ _ hθ.ne'] at card
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id, hW]
  · obtain ⟨a, ha⟩ := zc j (e p)
    change |z j (e p)| ≤ 2
    rw [ha]; exact c2 _ _
  · have := h3 (diagonal fun p => (z j p : ℂ)) (H j) (by
      rw [diagonal_conjTranspose]; congr 1; ext p; simp) (sa j) (le j) (bz j)
    rw [← norm_submatrix e] at this
    refine le_of_eq_of_le (congrArg _ ?_) this
    ext p k
    rw [submatrix_apply, Matrix.sub_apply, Matrix.sub_apply, diagonal_mul, diagonal_mul]
    rfl

end FlexStab
