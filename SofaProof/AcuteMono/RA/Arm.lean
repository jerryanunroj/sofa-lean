import SofaProof.FiveSofa.Arm
import SofaProof.AcuteMono.RA.Frame

/-!
# The five-phase arm (Proposition 10.2.2, Lemma 10.6.1)

Fix `0 < θ ≤ π / 2` and constants with `FivePhaseSpec θ φ ψ lam`; write
`f = fivePhaseArm θ φ ψ lam` and `g(t) = f(θ - t)`.

* `rhoA` is the radius of curvature `ρ_α` of the table of Definition 10.2.1
  (`0`, `G`, `G`, `(1 + G) / 2`, `1 / 2` on the five phases).  Off the three phase boundaries
  `φ`, `θ - ψ`, `θ - φ` the arm satisfies the arm equation `f' = (g + c f) / s - ρ_α`
  (equation (10.1); `hasDerivAt_arm`), which is Proposition 10.2.2 read backward.
* **Lemma 10.6.1**: `f` is strictly increasing on `[0, θ]` (`strictMonoOn_arm`), so
  `f, g > τ` and `F, G > 0` there.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

namespace RA

open Real Set MeasureTheory Filter Topology FivePhase

/-- The standing hypotheses: an acute angle and constants of a five-phase sofa. -/
structure Setup (θ φ ψ lam : ℝ) : Prop where
  h0 : 0 < θ
  h1 : θ ≤ π / 2
  spec : FivePhaseSpec θ φ ψ lam

theorem breaks_countable (θ φ ψ : ℝ) : (breaks θ φ ψ).Countable :=
  ((Set.countable_singleton _).insert _).insert _

namespace Setup

variable {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam)
include S

-- The `Setup` argument is kept on every lemma so that dot notation `S.foo` works.
set_option linter.unusedSectionVars false

theorem φpos : 0 < φ := S.spec.1
theorem φψ : φ < ψ := S.spec.2.1
theorem ψθ : ψ < θ / 2 := S.spec.2.2.1
theorem junction : fIV θ φ ψ lam (θ - φ) = gI θ lam φ := S.spec.2.2.2.2.2.1
theorem matching :
    innerCorner θ (fivePhaseArm θ φ ψ lam) φ = tailB θ (fivePhaseArm θ φ ψ lam) (θ - ψ) :=
  S.spec.2.2.2.2.2.2

theorem hs : 0 < sin θ := sin_pos' S.h0 S.h1
theorem hc : 0 ≤ cos θ := cos_nonneg' S.h0 S.h1

theorem cos_lt_one : cos θ < 1 := by
  have := S.hs
  nlinarith [sin_sq_add_cos_sq θ, cos_le_one θ, S.hc]

theorem tau_pos : 0 < tan (θ / 2) :=
  tan_pos_of_pos_of_lt_pi_div_two (by linarith [S.h0]) (by linarith [S.h1, pi_pos])

theorem tau_eq' : tan (θ / 2) = (1 - cos θ) / sin θ := tan_half_eq S.hs.ne'

/-- `τ / s = 1 / (1 + c) > 1 / 2`. -/
theorem half_lt_tau_div : 1 / 2 < tan (θ / 2) / sin θ := by
  have hs := S.hs
  have hc := S.hc
  rw [S.tau_eq', div_div, lt_div_iff₀ (by positivity)]
  nlinarith [sin_sq_add_cos_sq θ, S.cos_lt_one]

/-- `τ ≤ 1 / s`. -/
theorem tau_le_inv : tan (θ / 2) ≤ 1 / sin θ := by
  rw [S.tau_eq']
  exact div_le_div_of_nonneg_right (by linarith [S.hc]) S.hs.le

theorem continuous_arm : Continuous (fivePhaseArm θ φ ψ lam) :=
  continuous_fivePhaseArm S.φψ.le (by linarith [S.φψ, S.ψθ]) S.junction

theorem ψ_le : ψ ≤ θ - ψ := by linarith [S.ψθ]
theorem φ_lt_θψ : φ < θ - ψ := by linarith [S.φψ, S.ψθ]
theorem θψ_lt_θφ : θ - ψ < θ - φ := by linarith [S.φψ]
theorem φ_lt_θφ : φ < θ - φ := by linarith [S.φψ, S.ψθ]

/-- The arm on the five phases. -/
theorem arm_I {t : ℝ} (h : t ≤ φ) : fivePhaseArm θ φ ψ lam t = fI θ lam t :=
  fivePhaseArm_of_le h

theorem arm_mid {t : ℝ} (h₁ : φ < t) (h₂ : t ≤ θ - ψ) :
    fivePhaseArm θ φ ψ lam t = fMid θ φ lam t := fivePhaseArm_of_mid h₁ h₂

theorem arm_IV {t : ℝ} (h₁ : θ - ψ < t) (h₂ : t ≤ θ - φ) :
    fivePhaseArm θ φ ψ lam t = fIV θ φ ψ lam t :=
  fivePhaseArm_of_IV (by linarith [S.φ_lt_θψ]) h₁ h₂

theorem arm_V {t : ℝ} (h : θ - φ < t) : fivePhaseArm θ φ ψ lam t = gI θ lam (θ - t) :=
  fivePhaseArm_of_gt (by linarith [S.φ_lt_θφ]) (by linarith [S.θψ_lt_θφ]) h

/-- The arm equation `f' = (g + c f) / s - ρ_α` off the phase boundaries (equation (10.1),
Definition 10.2.1). -/
theorem hasDerivAt_arm {t : ℝ} (ht : t ∉ breaks θ φ ψ) :
    HasDerivAt (fivePhaseArm θ φ ψ lam)
      ((fivePhaseArm θ φ ψ lam (θ - t) + cos θ * fivePhaseArm θ φ ψ lam t) / sin θ -
        rhoA θ φ ψ lam t) t := by
  have hs := S.hs
  simp only [breaks, mem_insert_iff, mem_singleton_iff, not_or] at ht
  obtain ⟨ht1, ht2, ht3⟩ := ht
  rcases lt_or_gt_of_ne ht1 with hA | hA
  · -- phase I
    have hev : fI θ lam =ᶠ[𝓝 t] fivePhaseArm θ φ ψ lam :=
      eventuallyEq_of_mem (Iio_mem_nhds hA) fun x hx => (S.arm_I (le_of_lt hx)).symm
    have h := (hasDerivAt_fI_ode hs.ne' lam t).congr_of_eventuallyEq hev.symm
    rw [S.arm_I hA.le, S.arm_V (by linarith [S.φ_lt_θφ]), sub_sub_cancel]
    rw [rhoA, if_pos hA.le]
    exact h
  rcases lt_or_gt_of_ne ht2 with hB | hB
  · -- phases II and III
    have h := hasDerivAt_fivePhaseArm_mid (lam := lam) hA hB
    refine h.congr_deriv ?_
    rw [rhoA, if_neg (not_le.mpr hA), if_pos hB.le, Ga]
    field_simp
    ring
  rcases lt_or_gt_of_ne ht3 with hC | hC
  · -- phase IV
    have hev : fIV θ φ ψ lam =ᶠ[𝓝 t] fivePhaseArm θ φ ψ lam :=
      eventuallyEq_of_mem (Ioo_mem_nhds hB hC) fun x hx => (S.arm_IV hx.1 hx.2.le).symm
    have h := (hasDerivAt_fIV θ φ ψ lam t).congr_of_eventuallyEq hev.symm
    refine h.congr_deriv ?_
    rw [rhoA, if_neg (by linarith [S.φ_lt_θψ]), if_neg (not_le.mpr hB), if_pos hC.le, Ga,
      S.arm_IV hB hC.le, S.arm_mid (by linarith) (by linarith [S.ψ_le])]
    field_simp
    ring
  · -- phase V
    have hev : (fun x => gI θ lam (θ - x)) =ᶠ[𝓝 t] fivePhaseArm θ φ ψ lam :=
      eventuallyEq_of_mem (Ioi_mem_nhds hC) fun x hx => (S.arm_V hx).symm
    have h := ((hasDerivAt_gI_ode hs.ne' lam (θ - t)).comp_const_sub θ t).congr_of_eventuallyEq
      hev.symm
    refine h.congr_deriv ?_
    rw [rhoA, if_neg (by linarith [S.φ_lt_θφ]), if_neg (by linarith [S.θψ_lt_θφ]),
      if_neg (not_le.mpr hC), S.arm_V hC, S.arm_I (by linarith)]
    ring

theorem measurable_rhoA : Measurable (rhoA θ φ ψ lam) := by
  have hG : Measurable (Ga θ (fivePhaseArm θ φ ψ lam)) :=
    (continuous_Ga S.continuous_arm).measurable
  unfold rhoA
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  refine Measurable.ite measurableSet_Iic hG ?_
  exact Measurable.ite measurableSet_Iic ((hG.const_add 1).div_const 2) measurable_const

theorem abs_rhoA_le (t : ℝ) : |rhoA θ φ ψ lam t| ≤ |Ga θ (fivePhaseArm θ φ ψ lam) t| + 1 := by
  unfold rhoA
  split_ifs
  · simp only [abs_zero]; positivity
  · linarith
  · rw [abs_div, abs_two]
    have := abs_add_le 1 (Ga θ (fivePhaseArm θ φ ψ lam) t)
    rw [abs_one] at this
    have := abs_nonneg (Ga θ (fivePhaseArm θ φ ψ lam) t)
    linarith
  · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_nonneg (Ga θ (fivePhaseArm θ φ ψ lam) t)]

theorem intervalIntegrable_rhoA (a b : ℝ) :
    IntervalIntegrable (rhoA θ φ ψ lam) volume a b := by
  have hG := continuous_Ga (θ := θ) S.continuous_arm
  refine IntervalIntegrable.mono_fun
    (f := fun t => |Ga θ (fivePhaseArm θ φ ψ lam) t| + 1)
    (Continuous.intervalIntegrable (by fun_prop) a b) S.measurable_rhoA.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |Ga θ (fivePhaseArm θ φ ψ lam) t| + 1)]
  exact S.abs_rhoA_le t

theorem intervalIntegrable_rhoA_mul {k : ℝ → ℝ} (hk : Continuous k) (a b : ℝ) :
    IntervalIntegrable (fun t => rhoA θ φ ψ lam t * k t) volume a b :=
  (S.intervalIntegrable_rhoA a b).mul_continuousOn hk.continuousOn

/-! ### Lemma 10.6.1: the arm length increases -/

theorem fI_phi_ge : tan (θ / 2) ≤ fI θ lam φ := by
  have := S.spec.2.2.2.1
  rwa [S.arm_I le_rfl] at this

theorem gI_phi_ge : tan (θ / 2) ≤ gI θ lam φ := by
  have := S.spec.2.2.2.2.1
  rwa [fivePhaseArm_of_IV (by linarith [S.φ_lt_θφ]) S.θψ_lt_θφ le_rfl, S.junction] at this

theorem deriv_fI_eq (t : ℝ) :
    -sin t / (2 * sin θ) + lam * cos t = (gI θ lam t + cos θ * fI θ lam t) / sin θ := by
  have := (hasDerivAt_fI θ lam t).unique (hasDerivAt_fI_ode S.hs.ne' lam t)
  linarith

/-- On phase I, `f' > 0`. -/
theorem deriv_fI_pos {t : ℝ} (ht : t ∈ Icc 0 φ) : 0 < -sin t / (2 * sin θ) + lam * cos t := by
  have hs := S.hs
  have hc := S.hc
  have hφ := S.φpos
  have hφπ : φ < π / 2 := by linarith [S.φ_lt_θφ, S.h1]
  have h0 : 0 < -sin φ / (2 * sin θ) + lam * cos φ := by
    rw [S.deriv_fI_eq]
    have := S.fI_phi_ge; have := S.gI_phi_ge; have := S.tau_pos
    apply div_pos _ hs
    nlinarith
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hφπ⟩
  have hsφ : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ.le (by linarith [pi_pos])
  have hlam : 0 < lam := by
    have : sin φ / (2 * sin θ) < lam * cos φ := by
      have e : -sin φ / (2 * sin θ) = -(sin φ / (2 * sin θ)) := by ring
      linarith
    have : 0 ≤ sin φ / (2 * sin θ) := by positivity
    by_contra hl; push Not at hl
    nlinarith
  have hcos : cos φ ≤ cos t := cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [pi_pos]) ht.2
  have hsin : sin t ≤ sin φ :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1, pi_pos]) hφπ.le ht.2
  have : -sin φ / (2 * sin θ) ≤ -sin t / (2 * sin θ) := by
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
  nlinarith

theorem strictMonoOn_I : StrictMonoOn (fI θ lam) (Icc 0 φ) :=
  strictMonoOn_Icc_of_deriv (Continuous.continuousOn (by unfold fI; fun_prop))
    (fun t _ => hasDerivAt_fI θ lam t) fun t ht => S.deriv_fI_pos (Ioo_subset_Icc_self ht)

theorem fI_zero : fI θ lam 0 = 1 / sin θ := by
  rw [fI]; simp; ring

theorem fMid_nonneg {t : ℝ} (ht : φ ≤ t) : 0 ≤ fMid θ φ lam t :=
  linODE_nonneg ht (by linarith [S.fI_phi_ge, S.tau_pos])
    fun _ _ => div_nonneg S.tau_pos.le S.hs.le

theorem fMid_ge {t : ℝ} (ht : φ ≤ t) : fI θ lam φ ≤ fMid θ φ lam t := by
  have hm : MonotoneOn (fMid θ φ lam) (Icc φ t) := by
    refine monotoneOn_Icc_of_deriv (continuous_fMid θ φ lam).continuousOn
      (fun x _ => hasDerivAt_fMid θ φ lam x) fun x hx => ?_
    have := S.fMid_nonneg hx.1.le
    have := div_nonneg S.tau_pos.le S.hs.le
    have := div_nonneg S.hc S.hs.le
    positivity
  have := hm ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  rwa [fMid_self] at this

theorem strictMonoOn_mid : StrictMonoOn (fivePhaseArm θ φ ψ lam) (Icc φ (θ - ψ)) := by
  have heq : EqOn (fMid θ φ lam) (fivePhaseArm θ φ ψ lam) (Icc φ (θ - ψ)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with e | e
    · rw [← e, fMid_self, S.arm_I le_rfl]
    · rw [S.arm_mid e ht.2]
  refine StrictMonoOn.congr ?_ heq
  refine strictMonoOn_Icc_of_deriv (continuous_fMid θ φ lam).continuousOn
    (fun x _ => hasDerivAt_fMid θ φ lam x) fun x hx => ?_
  have := S.fMid_nonneg hx.1.le
  have := div_pos S.tau_pos S.hs
  have := div_nonneg S.hc S.hs.le
  positivity

theorem forcingIV_pos {t : ℝ} (ht : t ∈ Icc (θ - ψ) (θ - φ)) :
    0 < (fMid θ φ lam (θ - t) + tan (θ / 2)) / (2 * sin θ) - 1 / 2 := by
  have hs := S.hs
  have h1 := S.fMid_ge (t := θ - t) (by linarith [ht.2])
  have h2 := S.fI_phi_ge
  have h3 := S.half_lt_tau_div
  have : tan (θ / 2) / sin θ ≤ (fMid θ φ lam (θ - t) + tan (θ / 2)) / (2 * sin θ) := by
    rw [div_le_div_iff₀ hs (by positivity)]
    nlinarith
  linarith

theorem fIV_nonneg {t : ℝ} (ht : t ∈ Icc (θ - ψ) (θ - φ)) : 0 ≤ fIV θ φ ψ lam t :=
  linODE_nonneg ht.1 (S.fMid_nonneg (by linarith [S.φ_lt_θψ]))
    fun x hx => (S.forcingIV_pos ⟨hx.1, hx.2.trans ht.2⟩).le

theorem strictMonoOn_IV : StrictMonoOn (fivePhaseArm θ φ ψ lam) (Icc (θ - ψ) (θ - φ)) := by
  have heq : EqOn (fIV θ φ ψ lam) (fivePhaseArm θ φ ψ lam) (Icc (θ - ψ) (θ - φ)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with e | e
    · rw [← e, fIV_self, S.arm_mid S.φ_lt_θψ le_rfl]
    · rw [S.arm_IV e ht.2]
  refine StrictMonoOn.congr ?_ heq
  refine strictMonoOn_Icc_of_deriv
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_fIV θ φ ψ lam t).continuousAt).continuousOn
    (fun x _ => hasDerivAt_fIV θ φ ψ lam x) fun x hx => ?_
  have := S.fIV_nonneg (Ioo_subset_Icc_self hx)
  have := S.forcingIV_pos (Ioo_subset_Icc_self hx)
  have := div_nonneg S.hc S.hs.le
  positivity

theorem strictMonoOn_V : StrictMonoOn (fivePhaseArm θ φ ψ lam) (Icc (θ - φ) θ) := by
  have hs := S.hs
  have hc := S.hc
  have heq : EqOn (fun t => gI θ lam (θ - t)) (fivePhaseArm θ φ ψ lam) (Icc (θ - φ) θ) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with e | e
    · simp only
      rw [← e, sub_sub_cancel, fivePhaseArm_of_IV (by linarith [S.φ_lt_θφ]) S.θψ_lt_θφ le_rfl,
        S.junction]
    · rw [S.arm_V e]
  refine StrictMonoOn.congr ?_ heq
  refine strictMonoOn_Icc_of_deriv (Continuous.continuousOn (by unfold gI; fun_prop))
    (fun x _ => (hasDerivAt_gI_ode hs.ne' lam (θ - x)).comp_const_sub θ x) fun x hx => ?_
  have hu : θ - x ∈ Icc 0 φ := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hd := S.deriv_fI_pos hu
  rw [S.deriv_fI_eq] at hd
  have hmono := S.strictMonoOn_I ⟨le_rfl, S.φpos.le⟩ hu (by linarith [hx.2])
  rw [S.fI_zero] at hmono
  -- `f + c g = s² f + c s f' > s² f ≥ s`
  have hg : gI θ lam (θ - x) + cos θ * fI θ lam (θ - x) > 0 := by
    have := div_pos_iff.mp hd
    rcases this with h | h
    · exact h.1
    · exact absurd h.2 (not_lt.mpr hs.le)
  have key : fI θ lam (θ - x) + cos θ * gI θ lam (θ - x) ≥
      sin θ ^ 2 * fI θ lam (θ - x) := by
    have e : fI θ lam (θ - x) + cos θ * gI θ lam (θ - x) - sin θ ^ 2 * fI θ lam (θ - x) =
        cos θ * (gI θ lam (θ - x) + cos θ * fI θ lam (θ - x)) := by
      linear_combination (-fI θ lam (θ - x)) * sin_sq_add_cos_sq θ
    nlinarith [mul_nonneg hc hg.le]
  have h1s : sin θ ^ 2 * (1 / sin θ) = sin θ := by field_simp
  have : sin θ < fI θ lam (θ - x) + cos θ * gI θ lam (θ - x) := by
    nlinarith [mul_lt_mul_of_pos_left hmono (pow_pos hs 2)]
  have : 1 < (fI θ lam (θ - x) + cos θ * gI θ lam (θ - x)) / sin θ := by
    rw [lt_div_iff₀ hs]; linarith
  linarith

/-- **Lemma 10.6.1**: the five-phase arm length is strictly increasing on `[0, θ]`. -/
theorem strictMonoOn_arm : StrictMonoOn (fivePhaseArm θ φ ψ lam) (Icc 0 θ) := by
  have hI : StrictMonoOn (fivePhaseArm θ φ ψ lam) (Icc 0 φ) :=
    S.strictMonoOn_I.congr fun t ht => (S.arm_I ht.2).symm
  have h1 := StrictMonoOn.Icc_glue hI S.strictMonoOn_mid S.φpos.le S.φ_lt_θψ.le
  have h2 := StrictMonoOn.Icc_glue h1 S.strictMonoOn_IV (by linarith [S.φpos, S.φ_lt_θψ])
    S.θψ_lt_θφ.le
  exact StrictMonoOn.Icc_glue h2 S.strictMonoOn_V (by linarith [S.φpos, S.φ_lt_θψ, S.θψ_lt_θφ])
    (by linarith [S.φpos])

theorem arm_zero : fivePhaseArm θ φ ψ lam 0 = 1 / sin θ := by
  rw [S.arm_I S.φpos.le, S.fI_zero]

theorem tau_le_arm {t : ℝ} (ht : t ∈ Icc 0 θ) : tan (θ / 2) ≤ fivePhaseArm θ φ ψ lam t := by
  have := S.strictMonoOn_arm.monotoneOn ⟨le_rfl, S.h0.le⟩ ht ht.1
  rw [S.arm_zero] at this
  linarith [S.tau_le_inv]

theorem tau_lt_arm {t : ℝ} (ht : t ∈ Icc 0 θ) (ht0 : 0 < t) :
    tan (θ / 2) < fivePhaseArm θ φ ψ lam t := by
  have := S.strictMonoOn_arm ⟨le_rfl, S.h0.le⟩ ht ht0
  rw [S.arm_zero] at this
  linarith [S.tau_le_inv]

theorem tau_lt_arm_sub {t : ℝ} (ht : t ∈ Icc 0 θ) (ht1 : t < θ) :
    tan (θ / 2) < fivePhaseArm θ φ ψ lam (θ - t) :=
  S.tau_lt_arm ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by linarith)

theorem tau_le_arm_sub {t : ℝ} (ht : t ∈ Icc 0 θ) :
    tan (θ / 2) ≤ fivePhaseArm θ φ ψ lam (θ - t) :=
  S.tau_le_arm ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem Fa_pos {t : ℝ} (ht : t ∈ Icc 0 θ) (ht0 : 0 < t) : 0 < Fa θ (fivePhaseArm θ φ ψ lam) t :=
  div_pos (sub_pos.mpr (S.tau_lt_arm ht ht0)) S.hs

theorem Ga_pos {t : ℝ} (ht : t ∈ Icc 0 θ) (ht1 : t < θ) : 0 < Ga θ (fivePhaseArm θ φ ψ lam) t :=
  div_pos (sub_pos.mpr (S.tau_lt_arm_sub ht ht1)) S.hs

theorem Fa_nonneg {t : ℝ} (ht : t ∈ Icc 0 θ) : 0 ≤ Fa θ (fivePhaseArm θ φ ψ lam) t :=
  div_nonneg (sub_nonneg.mpr (S.tau_le_arm ht)) S.hs.le

theorem Ga_nonneg {t : ℝ} (ht : t ∈ Icc 0 θ) : 0 ≤ Ga θ (fivePhaseArm θ φ ψ lam) t :=
  div_nonneg (sub_nonneg.mpr (S.tau_le_arm_sub ht)) S.hs.le

theorem Fa_le {x y : ℝ} (hx : x ∈ Icc 0 θ) (hy : y ∈ Icc 0 θ) (hxy : x ≤ y) :
    Fa θ (fivePhaseArm θ φ ψ lam) x ≤ Fa θ (fivePhaseArm θ φ ψ lam) y :=
  div_le_div_of_nonneg_right (by linarith [S.strictMonoOn_arm.monotoneOn hx hy hxy]) S.hs.le

theorem Fa_lt {x y : ℝ} (hx : x ∈ Icc 0 θ) (hy : y ∈ Icc 0 θ) (hxy : x < y) :
    Fa θ (fivePhaseArm θ φ ψ lam) x < Fa θ (fivePhaseArm θ φ ψ lam) y :=
  div_lt_div_of_pos_right (by linarith [S.strictMonoOn_arm hx hy hxy]) S.hs

theorem Ga_le {x y : ℝ} (hx : x ∈ Icc 0 θ) (hy : y ∈ Icc 0 θ) (hxy : x ≤ y) :
    Ga θ (fivePhaseArm θ φ ψ lam) y ≤ Ga θ (fivePhaseArm θ φ ψ lam) x :=
  S.Fa_le ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
    (by linarith)

theorem Ga_lt {x y : ℝ} (hx : x ∈ Icc 0 θ) (hy : y ∈ Icc 0 θ) (hxy : x < y) :
    Ga θ (fivePhaseArm θ φ ψ lam) y < Ga θ (fivePhaseArm θ φ ψ lam) x :=
  S.Fa_lt ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
    (by linarith)

theorem rhoA_nonneg {t : ℝ} (ht : t ∈ Icc 0 θ) : 0 ≤ rhoA θ φ ψ lam t := by
  have := S.Ga_nonneg ht
  unfold rhoA
  split_ifs <;> linarith

end Setup

end RA

end FiveSofa

end AngledSofa
