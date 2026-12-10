import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Count
import SofaProof.Acute.Setup

/-!
# The area formula with multiplicity

For a continuous map `f : ℝ² → ℝ²` that is differentiable on a measurable set `s` with
nowhere vanishing Jacobian determinant there, the number of preimages in `s` integrates to the
integral of the absolute Jacobian:
`∫⁻ z, #{x ∈ s | f x = z} = ∫⁻ x in s, |det f'(x)|` (`lintegral_encard_fiber`).

The proof splits `s` into countably many measurable pieces on which `f` is close to an
invertible linear map, hence injective (Mathlib's
`exists_partition_approximatesLinearOn_of_hasFDerivWithinAt`), and applies the injective change
of variables on each piece. This is used for `n_B` in Lemma 19.4.5.
-/

noncomputable section

namespace AngledSofa.Wind

open Set MeasureTheory Function
open scoped ENNReal NNReal

/-- The radius used for the partition: half the inverse norm of the inverse, for invertible
maps. -/
def invRadius (A : ℝ² →L[ℝ] ℝ²) : ℝ≥0 :=
  if h : A.det ≠ 0 then
    ‖((A.toContinuousLinearEquivOfDetNeZero h).symm : ℝ² →L[ℝ] ℝ²)‖₊⁻¹ / 2
  else 1

theorem nnnorm_symm_ne_zero {A : ℝ² →L[ℝ] ℝ²} (h : A.det ≠ 0) :
    ‖((A.toContinuousLinearEquivOfDetNeZero h).symm : ℝ² →L[ℝ] ℝ²)‖₊ ≠ 0 := by
  intro h0
  rw [nnnorm_eq_zero] at h0
  set B := A.toContinuousLinearEquivOfDetNeZero h
  have e : (EuclideanSpace.single 0 1 : ℝ²) = B (B.symm (EuclideanSpace.single 0 1)) :=
    (B.apply_symm_apply _).symm
  have h1 : B.symm (EuclideanSpace.single 0 1) = 0 := by
    have := congrArg (fun L : ℝ² →L[ℝ] ℝ² => L (EuclideanSpace.single 0 1)) h0
    simp at this
  rw [h1, map_zero] at e
  have := congrArg (fun w : ℝ² => w 0) e
  simp at this

theorem invRadius_ne_zero (A : ℝ² →L[ℝ] ℝ²) : invRadius A ≠ 0 := by
  unfold invRadius
  split_ifs with h
  · exact div_ne_zero (inv_ne_zero (nnnorm_symm_ne_zero h)) two_ne_zero
  · exact one_ne_zero

theorem injOn_of_approx {f : ℝ² → ℝ²} {A : ℝ² →L[ℝ] ℝ²} {t : Set ℝ²} (h : A.det ≠ 0)
    (hf : ApproximatesLinearOn f A t (invRadius A)) : InjOn f t := by
  set B := A.toContinuousLinearEquivOfDetNeZero h
  have hB : (B : ℝ² →L[ℝ] ℝ²) = A := A.coe_toContinuousLinearEquivOfDetNeZero h
  rw [← hB] at hf
  refine hf.injOn (Or.inr ?_)
  have hr : invRadius A = ‖(B.symm : ℝ² →L[ℝ] ℝ²)‖₊⁻¹ / 2 := by
    unfold invRadius; rw [dif_pos h]
  rw [hB, hr]
  have : 0 < ‖(B.symm : ℝ² →L[ℝ] ℝ²)‖₊⁻¹ :=
    pos_iff_ne_zero.2 (inv_ne_zero (nnnorm_symm_ne_zero h))
  exact NNReal.half_lt_self this.ne'

/-- **The area formula with multiplicity.** -/
theorem lintegral_encard_fiber {f : ℝ² → ℝ²} (hfc : Continuous f) {s : Set ℝ²}
    (hs : MeasurableSet s) {f' : ℝ² → ℝ² →L[ℝ] ℝ²}
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hdet : ∀ x ∈ s, (f' x).det ≠ 0) :
    ∫⁻ z, (({x ∈ s | f x = z}.encard : ℕ∞) : ℝ≥0∞) = ∫⁻ x in s, ENNReal.ofReal |(f' x).det| := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨t, A, hdisj, hmeas, hcov, happrox, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s f' hf' invRadius
      invRadius_ne_zero
  set P : ℕ → Set ℝ² := fun n => s ∩ t n
  have hPm : ∀ n, MeasurableSet (P n) := fun n => hs.inter (hmeas n)
  have hPd : Pairwise (Disjoint on P) := fun m n hmn =>
    (hdisj hmn).mono inter_subset_right inter_subset_right
  have hPU : (⋃ n, P n) = s := by rw [← inter_iUnion]; exact inter_eq_left.2 hcov
  have hPs : ∀ n, P n ⊆ s := fun n => inter_subset_left
  have hinj : ∀ n, InjOn f (P n) := by
    intro n
    obtain ⟨y, hy, hAy⟩ := hA hne n
    have hd : (A n).det ≠ 0 := by rw [hAy]; exact hdet y hy
    exact injOn_of_approx hd (happrox n)
  have hf'P : ∀ n, ∀ x ∈ P n, HasFDerivWithinAt f (f' x) (P n) x := fun n x hx =>
    (hf' x (hPs n hx)).mono (hPs n)
  -- the fiber count is a sum of indicators
  have hfib : ∀ z, (({x ∈ s | f x = z}.encard : ℕ∞) : ℝ≥0∞) =
      ∑' n, (f '' P n).indicator 1 z := by
    intro z
    have hmz : ∀ n, MeasurableSet {x ∈ P n | f x = z} := fun n =>
      (hPm n).inter ((measurableSet_singleton z).preimage hfc.measurable)
    have hU : {x ∈ s | f x = z} = ⋃ n, {x ∈ P n | f x = z} := by
      ext x; simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨hx, hfx⟩
        rw [← hPU] at hx
        obtain ⟨n, hn⟩ := mem_iUnion.1 hx
        exact ⟨n, hn, hfx⟩
      · rintro ⟨n, hn, hfx⟩; exact ⟨hPs n hn, hfx⟩
    have hm0 : MeasurableSet {x ∈ s | f x = z} :=
      hs.inter ((measurableSet_singleton z).preimage hfc.measurable)
    rw [← Measure.count_apply hm0, hU, measure_iUnion (fun m n hmn => (hPd hmn).mono
        (fun x hx => hx.1) (fun x hx => hx.1)) hmz]
    congr 1; funext n
    rw [Measure.count_apply (hmz n)]
    by_cases hz : z ∈ f '' P n
    · obtain ⟨x, hx, rfl⟩ := hz
      rw [indicator_of_mem (mem_image_of_mem f hx), Pi.one_apply]
      have : {y ∈ P n | f y = f x} = {x} := by
        ext y; simp only [mem_ofPred_eq, mem_singleton_iff]
        constructor
        · rintro ⟨hy, hfy⟩; exact hinj n hy hx hfy
        · rintro rfl; exact ⟨hx, rfl⟩
      rw [this, encard_singleton]; simp
    · rw [indicator_of_notMem hz]
      have : {y ∈ P n | f y = z} = ∅ := by
        ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hy hfy; exact hz ⟨y, hy, hfy⟩
      rw [this, encard_empty]; simp
  have himg : ∀ n, MeasurableSet (f '' P n) := fun n =>
    measurable_image_of_fderivWithin (hPm n) (hf'P n) (hinj n)
  simp_rw [hfib]
  rw [lintegral_tsum (fun n => (measurable_one.indicator (himg n)).aemeasurable)]
  simp_rw [lintegral_indicator_one (himg _)]
  rw [← hPU, lintegral_iUnion hPm hPd]
  refine tsum_congr fun n => ?_
  exact (lintegral_abs_det_fderiv_eq_addHaar_image volume (hPm n) (hf'P n) (hinj n)).symm

end AngledSofa.Wind
