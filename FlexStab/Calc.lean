module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-! Partitions of `[-1, 1]` into short intervals with bounded overlap, in finitely many translated
versions such that every point lies in an overlap zone of at most one version. -/

namespace FlexStab
open Finset

/-- The ramp: `0` for `t ≤ 0`, `1` for `t ≥ 1 / M`, linear in between. -/
noncomputable def ramp (M : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (M * t))

/-- A trapezoid supported in `[0, 1 + 1 / M]`. -/
noncomputable def bump (M : ℕ) (t : ℝ) : ℝ := ramp M t - ramp M (t - 1)

variable {M : ℕ}

lemma continuous_bump : Continuous (bump M) := by unfold bump ramp; fun_prop

lemma ramp_nonneg (t : ℝ) : 0 ≤ ramp M t := le_max_left _ _

lemma ramp_le_one (t : ℝ) : ramp M t ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma ramp_mono {s t : ℝ} (h : s ≤ t) : ramp M s ≤ ramp M t := by unfold ramp; gcongr

lemma ramp_of_nonpos {t : ℝ} (h : t ≤ 0) : ramp M t = 0 :=
  max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h))

lemma ramp_of_le {t : ℝ} (h : 1 ≤ M * t) : ramp M t = 1 := by
  rw [ramp, min_eq_left h, max_eq_right zero_le_one]

lemma bump_nonneg (t : ℝ) : 0 ≤ bump M t := sub_nonneg.2 (ramp_mono (by linarith))

lemma bump_le_one (t : ℝ) : bump M t ≤ 1 := by
  have := ramp_nonneg (M := M) (t - 1); have := ramp_le_one (M := M) t; unfold bump; linarith

lemma one_le_mul (hM : 1 ≤ M) {t : ℝ} (h : 1 ≤ t) : 1 ≤ M * t := by
  have : (1 : ℝ) ≤ M := by exact_mod_cast hM
  nlinarith

/-- The support of `bump` is contained in `[0, 2]`. -/
lemma bump_support (hM : 1 ≤ M) (t : ℝ) : bump M t = 0 ∨ |t - 1| ≤ 1 := by
  by_cases h : 0 ≤ t
  · by_cases h' : t ≤ 2
    · right; rw [abs_le]; constructor <;> linarith
    · left
      rw [bump, ramp_of_le (one_le_mul hM (by linarith)), ramp_of_le (one_le_mul hM (by linarith)),
        sub_self]
  · left; rw [bump, ramp_of_nonpos (by linarith), ramp_of_nonpos (by linarith), sub_self]

/-- At each point only two consecutive translates of `bump` are nonzero, with values `a` and `1 - a`. -/
lemma sum_bump (hM : 1 ≤ M) {N : ℕ} {y : ℝ} (h1 : 1 ≤ y) (hN : y < N) (G : ℝ → ℝ) (G0 : G 0 = 0) :
    ∑ i : Fin N, G (bump M (y - (i : ℕ))) =
      G (ramp M (Int.fract y)) + G (1 - ramp M (Int.fract y)) := by
  rw [Fin.sum_univ_eq_sum_range fun i => G (bump M (y - (i : ℕ)))]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, y = (n + 1 : ℕ) + Int.fract y := by
    have h := Nat.floor_pos.2 h1
    refine ⟨⌊y⌋₊ - 1, ?_⟩
    rw [Nat.sub_add_cancel h, natCast_floor_eq_intCast_floor (by linarith), Int.floor_add_fract]
  set u := Int.fract y with hu
  have u0 : 0 ≤ u := Int.fract_nonneg y
  have u1 : u < 1 := Int.fract_lt_one y
  have hnN : n + 1 < N := by
    have : ((n + 1 : ℕ) : ℝ) < N := by linarith
    exact_mod_cast this
  rw [Finset.sum_eq_add_of_mem (n + 1) n (by simpa using hnN) (by simp; omega) (by omega)]
  · congr 2
    · rw [bump, show y - (n + 1 : ℕ) = u by linarith, ramp_of_nonpos (t := u - 1) (by linarith),
        sub_zero]
    · have e : y - (n : ℕ) = u + 1 := by push_cast at hn; linarith
      rw [bump, e, add_sub_cancel_right, ramp_of_le (one_le_mul hM (by linarith))]
  · intro i _ hi
    have : bump M (y - (i : ℕ)) = 0 := by
      rcases lt_or_gt_of_ne hi.1 with h | h
      · have h' : i + 1 ≤ n := by omega
        have : (i : ℝ) + 1 ≤ n := by exact_mod_cast h'
        push_cast at hn
        rw [bump, ramp_of_le (one_le_mul hM (by linarith)), ramp_of_le (one_le_mul hM (by linarith)),
          sub_self]
      · have h' : n + 1 + 1 ≤ i := h
        have : (n : ℝ) + 1 + 1 ≤ i := by exact_mod_cast h'
        push_cast at hn
        rw [bump, ramp_of_nonpos (by linarith), ramp_of_nonpos (by linarith), sub_self]
    rw [this, G0]

lemma fract_shift {y : ℝ} {s t : ℕ} (hs : t < M) (hst : s < t)
    (h1 : Int.fract (y + s / M) < 1 / M) (h2 : Int.fract (y + t / M) < 1 / M) : False := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have a1 := Int.fract_nonneg (y + s / M)
  have a2 := Int.fract_nonneg (y + t / M)
  have b1 := Int.floor_add_fract (y + s / M)
  have b2 := Int.floor_add_fract (y + t / M)
  have c1 : (s : ℝ) / M + 1 / M ≤ t / M := by
    rw [← add_div]; gcongr; exact_mod_cast hst
  have c2 : (t : ℝ) / M + 1 / M ≤ 1 + s / M := by
    have : (t : ℝ) / M + 1 / M ≤ 1 := by
      rw [← add_div, div_le_one hM]; exact_mod_cast hs
    have : (0 : ℝ) ≤ s / M := by positivity
    linarith
  have d1 : ((⌊y + s / M⌋ : ℤ) : ℝ) < ⌊y + t / M⌋ := by linarith
  have d2 : ((⌊y + t / M⌋ : ℤ) : ℝ) < ⌊y + s / M⌋ + 1 := by linarith
  have e1 : ⌊y + s / M⌋ < ⌊y + t / M⌋ := by exact_mod_cast d1
  have e2 : ⌊y + t / M⌋ < ⌊y + s / M⌋ + 1 := by exact_mod_cast d2
  omega

/-- The partitions of `[-1, 1]`: `M` versions, pieces of length about `1 / L`. -/
theorem exists_partitions {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M) :
    ∃ (N : ℕ) (f : Fin M → Fin N → ℝ → ℝ) (c : Fin M → Fin N → ℝ),
      (∀ s i, Continuous (f s i)) ∧ (∀ s i x, 0 ≤ f s i x) ∧ (∀ s i, |c s i| ≤ 2) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        (∀ s, ∑ i, f s i x ^ 2 ≤ 1) ∧ (∀ s, 1 / 8 ≤ ∑ i, f s i x ^ 4) ∧
        (∀ s, ∑ i, (f s i x ^ 2 * (c s i - x)) ^ 2 ≤ (1 / L) ^ 2) ∧
        ∑ s, (1 - ∑ i, f s i x ^ 4) ≤ 1 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨2 * L + 2, fun s i x => bump M (L * (x + 1) + 1 + (s : ℕ) / M - (i : ℕ)),
    fun s i => ((i : ℕ) - (s : ℕ) / M) / L - 1, fun s i => continuous_bump.comp (by fun_prop),
    fun s i x => bump_nonneg _, fun s i => ?_, ?_⟩
  · have h1 : 0 ≤ ((s : ℕ) : ℝ) / M := by positivity
    have h2 : ((s : ℕ) : ℝ) / M < 1 := by rw [div_lt_one hM']; exact_mod_cast s.2
    have h3 : ((i : ℕ) : ℝ) ≤ 2 * L + 1 := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have h4 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have h5 : (0 : ℝ) ≤ (i : ℕ) := by positivity
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hL']; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hL']; linarith
  rintro x ⟨x1, x2⟩
  have hs : ∀ s : Fin M, 0 ≤ ((s : ℕ) : ℝ) / M ∧ ((s : ℕ) : ℝ) / M < 1 := fun s =>
    ⟨by positivity, by rw [div_lt_one hM']; exact_mod_cast s.2⟩
  have y1 : ∀ s : Fin M, 1 ≤ L * (x + 1) + 1 + ((s : ℕ) : ℝ) / M := fun s => by
    have := (hs s).1; have : 0 ≤ L * (x + 1) := by apply mul_nonneg hL'.le; linarith
    linarith
  have y2 : ∀ s : Fin M, L * (x + 1) + 1 + ((s : ℕ) : ℝ) / M < ((2 * L + 2 : ℕ) : ℝ) := fun s => by
    have := (hs s).2; have : L * (x + 1) ≤ L * 2 := by gcongr; linarith
    push_cast; linarith
  have r0 : ∀ t, 0 ≤ ramp M t := ramp_nonneg
  have r1 : ∀ t, ramp M t ≤ 1 := ramp_le_one
  have sq : ∀ s : Fin M, ∑ i : Fin (2 * L + 2),
      bump M (L * (x + 1) + 1 + ((s : ℕ) : ℝ) / M - (i : ℕ)) ^ 2 ≤ 1 := fun s => by
    rw [sum_bump hM (y1 s) (y2 s) (fun t => t ^ 2) (by norm_num)]
    nlinarith [r0 (Int.fract (L * (x + 1) + 1 + ((s : ℕ) : ℝ) / M)),
      r1 (Int.fract (L * (x + 1) + 1 + ((s : ℕ) : ℝ) / M))]
  refine ⟨sq, fun s => ?_, fun s => ?_, ?_⟩
  · rw [sum_bump hM (y1 s) (y2 s) (fun t => t ^ 4) (by norm_num)]
    set a := ramp M (Int.fract (L * (x + 1) + 1 + ((s : ℕ) : ℝ) / M))
    nlinarith [sq_nonneg (a ^ 2 - (1 - a) ^ 2), sq_nonneg (a - (1 - a)),
      sq_nonneg (a ^ 2 + (1 - a) ^ 2 - 1 / 2)]
  · calc _ ≤ ∑ i : Fin (2 * L + 2), (1 / (L : ℝ)) ^ 2 *
          bump M (L * (x + 1) + 1 + ((s : ℕ) : ℝ) / M - (i : ℕ)) ^ 2 := by
          gcongr with i
          set b := bump M (L * (x + 1) + 1 + ((s : ℕ) : ℝ) / M - (i : ℕ)) with hb
          rcases bump_support hM (L * (x + 1) + 1 + ((s : ℕ) : ℝ) / M - (i : ℕ)) with h | h
          · simp [h, hb.trans h]
          · have b0 : 0 ≤ b := bump_nonneg _
            have b1 : b ≤ 1 := bump_le_one _
            have e : (((i : ℕ) : ℝ) - ((s : ℕ) : ℝ) / M) / L - 1 - x =
                -(1 / L) * (L * (x + 1) + 1 + ((s : ℕ) : ℝ) / M - (i : ℕ) - 1) := by
              field_simp; ring
            rw [e]
            set w := L * (x + 1) + 1 + ((s : ℕ) : ℝ) / M - (i : ℕ) - 1
            have w1 : w ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 h
            have b2 : b ^ 2 ≤ 1 := pow_le_one₀ b0 b1
            calc _ = (1 / (L : ℝ)) ^ 2 * (b ^ 2 * (b ^ 2 * w ^ 2)) := by ring
              _ ≤ (1 / (L : ℝ)) ^ 2 * (b ^ 2 * (1 * 1)) := by gcongr
              _ = _ := by ring
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) (sq s)
  · have one : ∀ s : Fin M, ¬ Int.fract (L * (x + 1) + 1 + ((s : ℕ) : ℝ) / M) < 1 / M →
        1 - ∑ i : Fin (2 * L + 2),
          bump M (L * (x + 1) + 1 + ((s : ℕ) : ℝ) / M - (i : ℕ)) ^ 4 = 0 := fun s h => by
      rw [sum_bump hM (y1 s) (y2 s) (fun t => t ^ 4) (by norm_num), ramp_of_le]
      · norm_num
      · rw [not_lt, div_le_iff₀ hM'] at h; linarith
    by_cases h : ∃ s : Fin M, Int.fract (L * (x + 1) + 1 + ((s : ℕ) : ℝ) / M) < 1 / M
    · obtain ⟨s, h⟩ := h
      rw [Finset.sum_eq_single s]
      · exact sub_le_self _ (sum_nonneg fun i _ => pow_nonneg (bump_nonneg _) _)
      · intro t _ ht
        refine one t fun h' => ?_
        rcases lt_or_gt_of_ne ht with g | g
        · exact fract_shift s.2 g h' h
        · exact fract_shift t.2 g h h'
      · simp
    · push Not at h
      rw [Finset.sum_eq_zero fun s _ => one s (not_lt.2 (h s))]
      exact zero_le_one

end FlexStab
