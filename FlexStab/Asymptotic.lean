module

public import FlexStab.Nested
public import FlexStab.Commutator

@[expose] public section

/-! Families of matrices indexed by all tuples of self-adjoint contractions of all sizes, and
smallness along the filter "the commutators of the tuple tend to zero". -/

namespace FlexStab
open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- A tuple of self-adjoint contractions of some size. -/
structure Datum (m : ℕ) where
  /-- size -/
  d : ℕ
  /-- the matrices -/
  H : Fin m → Matrix (Fin d) (Fin d) ℂ
  sa : ∀ j, IsSelfAdjoint (H j)
  le : ∀ j, ‖H j‖ ≤ 1

variable {m N : ℕ}

/-- The sum of the norms of the commutators. -/
noncomputable def Datum.cn (x : Datum m) : ℝ := ∑ i, ∑ j, ‖x.H i * x.H j - x.H j * x.H i‖

lemma Datum.cn_nonneg (x : Datum m) : 0 ≤ x.cn := by unfold cn; positivity

/-- The filter of almost commuting tuples. -/
noncomputable def ac (m : ℕ) : Filter (Datum m) := comap Datum.cn (𝓝 0)

/-- A matrix for every tuple. -/
abbrev Fam (m : ℕ) := (x : Datum m) → Matrix (Fin x.d) (Fin x.d) ℂ

/-- Uniform boundedness. -/
def Bdd (X : Fam m) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖X x‖ ≤ C

/-- Smallness. -/
def Null (X : Fam m) : Prop := Tendsto (fun x => ‖X x‖) (ac m) (𝓝 0)

lemma Bdd.mul {X Y : Fam m} : Bdd X → Bdd Y → Bdd (X * Y) := by
  rintro ⟨C, hC, h⟩ ⟨D, hD, h'⟩
  exact ⟨C * D, by positivity, fun x => (norm_mul_le _ _).trans
    (mul_le_mul (h x) (h' x) (norm_nonneg _) hC)⟩

lemma Bdd.star {X : Fam m} : Bdd X → Bdd (star X) := by
  rintro ⟨C, hC, h⟩
  exact ⟨C, hC, fun x => by simpa using h x⟩

lemma bdd_one : Bdd (1 : Fam m) := ⟨1, zero_le_one, fun _ => norm_one_le'⟩

lemma Null.congr {X Y : Fam m} (h : Null X) (e : X = Y) : Null Y := e ▸ h

lemma null_zero : Null (0 : Fam m) := by simp [Null, tendsto_const_nhds]

lemma Null.add {X Y : Fam m} (hX : Null X) (hY : Null Y) : Null (X + Y) :=
  squeeze_zero (fun _ => norm_nonneg _) (fun x => norm_add_le (X x) (Y x))
    (by simpa using Tendsto.add hX hY)

lemma Null.neg {X : Fam m} (hX : Null X) : Null (-X) := by
  simpa [Null] using hX

lemma Null.star {X : Fam m} (hX : Null X) : Null (star X) := by
  simpa [Null] using hX

lemma Null.mul_left {X Y : Fam m} (hY : Bdd Y) (hX : Null X) : Null (Y * X) := by
  obtain ⟨C, hC, h⟩ := hY
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => (norm_mul_le (Y x) (X x)).trans
    (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))) ?_
  simpa using Tendsto.const_mul C hX

lemma Null.mul_right {X Y : Fam m} (hX : Null X) (hY : Bdd Y) : Null (X * Y) := by
  obtain ⟨C, hC, h⟩ := hY
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => (norm_mul_le (X x) (Y x)).trans
    (mul_le_mul_of_nonneg_left (h x) (norm_nonneg _))) ?_
  simpa using Tendsto.mul_const C hX

lemma null_sum {ι : Type*} (s : Finset ι) (X : ι → Fam m) (h : ∀ i ∈ s, Null (X i)) :
    Null (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using null_zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- `X` and `Y` are asymptotically equal. -/
def Ap (X Y : Fam m) : Prop := Null (X - Y)

lemma Ap.trans {X Y Z : Fam m} (h : Ap X Y) (h' : Ap Y Z) : Ap X Z :=
  (Null.add h h').congr (by abel)

lemma Ap.star {X Y : Fam m} (h : Ap X Y) : Ap (star X) (star Y) :=
  (Null.star h).congr (star_sub X Y)

lemma ap_refl (X : Fam m) : Ap X X := null_zero.congr (by simp)

lemma Ap.mul {X X' Y Y' : Fam m} (h : Ap X X') (h' : Ap Y Y') (hX : Bdd X) (hY : Bdd Y') :
    Ap (X * Y) (X' * Y') :=
  ((Null.mul_left hX h').add (Null.mul_right h hY)).congr (by noncomm_ring)

lemma ap_sum {ι : Type*} (s : Finset ι) (X Y : ι → Fam m) (h : ∀ i ∈ s, Ap (X i) (Y i)) :
    Ap (∑ i ∈ s, X i) (∑ i ∈ s, Y i) :=
  (null_sum s _ h).congr (sum_sub_distrib _ _)

/-- `X` and `Y` asymptotically commute. -/
def AC (X Y : Fam m) : Prop := Ap (X * Y) (Y * X)

lemma AC.symm {X Y : Fam m} (h : AC X Y) : AC Y X := (Null.neg h).congr (by abel)

lemma AC.mul {X Y K : Fam m} (hX : Bdd X) (hY : Bdd Y) (h : AC X K) (h' : AC Y K) : AC (X * Y) K :=
  ((Null.mul_left hX h').add (Null.mul_right h hY)).congr (by noncomm_ring)

lemma bdd_oprod {n : ℕ} (F : Fin n → Fam m) (h : ∀ j, Bdd (F j)) : Bdd (oprod F) := by
  induction n with
  | zero => simpa using bdd_one
  | succ n ih => rw [oprod_succ]; exact (h 0).mul (ih _ fun j => h j.succ)

lemma ac_oprod {n : ℕ} (F : Fin n → Fam m) (h : ∀ j, Bdd (F j)) (K : Fam m) (hK : ∀ j, AC (F j) K) :
    AC (oprod F) K := by
  induction n with
  | zero => rw [oprod_zero]; exact null_zero.congr (by simp)
  | succ n ih =>
    rw [oprod_succ]
    exact AC.mul (h 0) (bdd_oprod _ fun j => h j.succ) (hK 0) (ih _ (fun j => h j.succ) fun j => hK _)

lemma ap_oprod_sq {n : ℕ} (F : Fin n → Fam m) (h : ∀ j, Bdd (F j)) (hs : ∀ j, star (F j) = F j)
    (hc : ∀ i j, AC (F i) (F j)) : Ap (oprod F * star (oprod F)) (oprod fun j => F j ^ 2) := by
  induction n with
  | zero => simpa using ap_refl _
  | succ n ih =>
    rw [oprod_succ, oprod_succ (fun j => F j ^ 2)]
    set P := oprod fun j : Fin n => F j.succ
    set D := oprod fun j : Fin n => F j.succ ^ 2
    have h1 : Ap (P * star P) D :=
      ih (fun j => F j.succ) (fun j => h _) (fun j => hs _) fun i j => hc _ _
    have b2 : ∀ j, Bdd (F j ^ 2) := fun j => by rw [pow_two]; exact (h j).mul (h j)
    have bD : Bdd D := bdd_oprod _ fun j => b2 _
    have h2 : AC D (F 0) := ac_oprod _ (fun j => b2 _) _ fun j => by
      rw [pow_two]; exact AC.mul (h _) (h _) (hc _ _) (hc _ _)
    refine Null.congr (((Null.mul_left (h 0) h1).mul_right (h 0)).add (Null.mul_left (h 0) h2)) ?_
    rw [star_mul, hs]
    noncomm_ring

lemma ap_oprod_update {n : ℕ} (F : Fin n → Fam m) (h : ∀ j, Bdd (F j)) (K : Fam m)
    (hK : ∀ j, AC (F j) K) (j : Fin n) :
    Ap (oprod F * K) (oprod (Function.update F j (F j * K))) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [oprod_succ, oprod_succ (Function.update F j (F j * K))]
    set P := oprod fun j : Fin n => F j.succ
    refine Fin.cases ?_ (fun i => ?_) j
    · have h1 : AC P K := ac_oprod _ (fun j => h _) _ fun j => hK _
      refine (Null.mul_left (h 0) h1).congr ?_
      simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
      noncomm_ring
    · have h1 : Ap (P * K) _ := ih (fun j => F j.succ) (fun j => h _) (fun j => hK _) i
      refine (Null.mul_left (h 0) h1).congr ?_
      have e : (fun k : Fin n => Function.update F i.succ (F i.succ * K) k.succ) =
          Function.update (fun k : Fin n => F k.succ) i (F i.succ * K) := by
        ext1 k
        by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk, Function.update_of_ne (Fin.succ_injective _ |>.ne hk)]
      rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, e]
      noncomm_ring

/-- The family of a function of the `j`-th matrix. -/
noncomputable def cf (f : ℝ → ℝ) (j : Fin m) : Fam m := fun x => cfc f (x.H j)

lemma star_cf (f : ℝ → ℝ) (j : Fin m) : star (cf f j) = cf f j :=
  funext fun x => cfc_predicate f (x.H j)

lemma cf_le {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ 1) (j : Fin m) (x : Datum m) :
    ‖cf f j x‖ ≤ 1 :=
  norm_cfc_le zero_le_one fun _ hy => hf _ (mem_Icc_of_mem_spectrum (x.le j) hy)

lemma ac_cf_left {f : ℝ → ℝ} (hf : Continuous f) (j : Fin m) (K : Fam m) (hK : ∀ x, ‖K x‖ ≤ 1)
    (h : AC (fun x => x.H j) K) : AC (cf f j) K := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h'⟩ := exists_comm_cfc hf (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.1 h δ hδ] with x hx
  rw [Real.dist_eq, sub_zero, abs_norm] at hx ⊢
  exact (h' _ _ _ (x.sa j) (x.le j) (hK x) hx.le).trans_lt (half_lt_self hε)

lemma ac_H (i j : Fin m) : AC (fun x => x.H i) (fun x => x.H j) := by
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) tendsto_comap
  exact (single_le_sum (f := fun j => ‖x.H i * x.H j - x.H j * x.H i‖)
    (fun _ _ => norm_nonneg _) (mem_univ j)).trans
    (single_le_sum (f := fun i => ∑ j, ‖x.H i * x.H j - x.H j * x.H i‖)
    (fun _ _ => by positivity) (mem_univ i))

lemma ac_cf_H {f : ℝ → ℝ} (hf : Continuous f) (i j : Fin m) : AC (cf f i) (fun x => x.H j) :=
  ac_cf_left hf i _ (fun x => x.le j) (ac_H i j)

lemma ac_cf {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (g1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x| ≤ 1) (i j : Fin m) : AC (cf f i) (cf g j) :=
  ac_cf_left hf i _ (cf_le g1 j) (ac_cf_H hg j i).symm

end FlexStab
