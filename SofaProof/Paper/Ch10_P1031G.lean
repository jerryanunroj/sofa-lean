import SofaProof.Paper.Ch10_P1031

/-!
# Proposition 10.3.1 (c) without the matching equation

**Proposition 10.3.1 (c).** For the five-phase cap of Definition 10.2.3,
`a(φ) + b(θ − φ) = ℓ_bot sin χ`, where `ℓ_bot = 2c/s + (2/s) ∫₀^θ f(t) cos t dt` is the length of
its bottom edge. So it satisfies (W) iff `∫₀^θ f(t) cos t dt > s cot(χ/2) − c`.

`Paper.prop1031c` (in `Ch10_P1031.lean`) proves this under `FiveSofa.RA.Setup θ φ ψ lam`, that
is `0 < θ ≤ π/2` and `FivePhaseSpec θ φ ψ lam`. That proof never uses the matching equation
`q(φ) = E_B(θ − ψ)` (the second clause of `gerverTypeMatch`); it uses only `0 < θ ≤ π/2`, the cuts
`0 < φ < ψ < θ/2`, the arm bounds `τ ≤ f(φ)`, `τ ≤ f(θ − φ)` (for Lemma 10.6.1, `f` increasing,
hence `ρ_α, ρ_β ≥ 0` and the contacts lie in `K`), and the continuity of `f` at `θ − φ`. This file
proves (c) for every five-phase cap with prescribed cuts:

* `FiveSofa.RA.Setup.NoMatch`: the hypotheses above, without the matching equation;
* `FiveSofa.RA.Setup.NoMatch.of_junction`: the arm bounds follow from the continuity equation
  (Proposition 10.5.2, sign conditions, `FivePhase.tan_half_lt_of_junction`);
* `Paper.prop1031cG`: all claims of (c) under `NoMatch` (the same four statements as
  `Paper.prop1031c`: the bottom edge, its length `ℓ_bot`, the identity
  `a(φ) + b(θ − φ) = ℓ_bot sin χ`, and (W) iff (W-G));
* `Paper.prop1031cG_cuts`: the same under `0 < θ ≤ π/2`, `0 < φ < ψ < θ/2` and continuity at
  `θ − φ` only;
* `Paper.prop1031cG_lamOf`: the same for `lam = FivePhase.lamOf θ φ ψ`, the unique constant
  making the arm continuous (`FivePhase.junction_iff`), with only `0 < θ ≤ π/2` and the cuts.

Continuity of the arm is part of Definition 10.2.2 ("the contacts are continuous"), so these are
the hypotheses under which the five-phase cap is a five-phase cap at all.

## Frame

The cap `Acute.fiveCap θ φ ψ lam = FiveSofa.cap θ f` has outer corner `y(0) = (tan(θ/2), 1)`
(`FiveSofa.Y1_zero`, `FiveSofa.Y2_zero`): it is the paper's cap (normalized by `y(0) = (0, 1)`)
translated by `(tan(θ/2), 0)`. The length `ℓ_bot`, the sum `a(φ) + b(θ − φ)` and (W) are invariant
under horizontal translations (the horizontal components of `u_{α(φ)}` and `u_{β(θ − φ)}` are
`sin(θ − φ)` and `−sin(θ − φ)`); only the endpoint abscissas `c_β(θ)₁`, `c_α(0)₁` of the bottom edge
are shifted by `tan(θ/2)`.

## Method

The `NoMatch` namespace repeats, with `NoMatch` in place of `Setup`, exactly the lemmas of
`AcuteMono/RA/{Arm, Curves, Clearance, Connected, Slices}.lean`, `Acute/Thm1041Value.lean` and
`Acute/FiveWidth.lean` on which `Paper.prop1031c` depends (proofs unchanged, docstrings dropped;
each block is marked with its source file). The only changed proof is `junction`, because the
conjunction `spec` has one clause fewer.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

namespace RA

namespace Setup

open Real in
/-- The hypotheses of `FiveSofa.RA.Setup` without the matching equation `q(φ) = E_B(θ − ψ)`:
`0 < θ ≤ π/2`, the cuts `0 < φ < ψ < θ/2`, the arm bounds `τ ≤ f(φ)`, `τ ≤ f(θ − φ)`, and the
continuity of the arm at `θ − φ` (the junction `f_IV(θ − φ) = g_I(φ)`, which fixes `λ`).
These are the clauses of `FivePhaseSpec θ φ ψ lam` except the second clause of
`gerverTypeMatch`. -/
structure NoMatch (θ φ ψ lam : ℝ) : Prop where
  h0 : 0 < θ
  h1 : θ ≤ π / 2
  spec : 0 < φ ∧ φ < ψ ∧ ψ < θ / 2 ∧ tan (θ / 2) ≤ fivePhaseArm θ φ ψ lam φ ∧
    tan (θ / 2) ≤ fivePhaseArm θ φ ψ lam (θ - φ) ∧ fIV θ φ ψ lam (θ - φ) = gI θ lam φ

/-- Every `FiveSofa.RA.Setup` gives a `NoMatch`. -/
theorem NoMatch.of_setup {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam) : NoMatch θ φ ψ lam :=
  ⟨S.h0, S.h1, S.spec.1, S.spec.2.1, S.spec.2.2.1, S.spec.2.2.2.1, S.spec.2.2.2.2.1,
    S.spec.2.2.2.2.2.1⟩

open Real in
/-- The arm bounds are automatic (Proposition 10.5.2, sign conditions,
`FivePhase.tan_half_lt_of_junction`): `NoMatch` needs only `0 < θ ≤ π/2`, the cuts
`0 < φ < ψ < θ/2` and the continuity of the arm at `θ − φ`. -/
theorem NoMatch.of_junction {θ φ ψ lam : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ : 0 < φ)
    (hφψ : φ < ψ) (hψ : ψ < θ / 2) (hJ : fIV θ φ ψ lam (θ - φ) = gI θ lam φ) :
    NoMatch θ φ ψ lam := by
  obtain ⟨h1, h2⟩ := FivePhase.tan_half_lt_of_junction hθ0 hθ1 hφ hφψ hψ hJ
  refine ⟨hθ0, hθ1, hφ, hφψ, hψ, ?_, ?_, hJ⟩
  · rw [fivePhaseArm_of_le le_rfl]; exact h1.le
  · rw [fivePhaseArm_of_IV (by linarith) (by linarith) le_rfl]; exact h2.le

namespace NoMatch

/-! ### Copied from `SofaProof.AcuteMono.RA.Arm` -/

section
open Real Set MeasureTheory Filter Topology FivePhase

variable {θ φ ψ lam : ℝ} (S : NoMatch θ φ ψ lam)
include S

set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

theorem φpos : 0 < φ := S.spec.1

theorem φψ : φ < ψ := S.spec.2.1

theorem ψθ : ψ < θ / 2 := S.spec.2.2.1

theorem junction : fIV θ φ ψ lam (θ - φ) = gI θ lam φ := S.spec.2.2.2.2.2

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

theorem Ga_pos {t : ℝ} (ht : t ∈ Icc 0 θ) (ht1 : t < θ) : 0 < Ga θ (fivePhaseArm θ φ ψ lam) t :=
  div_pos (sub_pos.mpr (S.tau_lt_arm_sub ht ht1)) S.hs

theorem Ga_nonneg {t : ℝ} (ht : t ∈ Icc 0 θ) : 0 ≤ Ga θ (fivePhaseArm θ φ ψ lam) t :=
  div_nonneg (sub_nonneg.mpr (S.tau_le_arm_sub ht)) S.hs.le

theorem rhoA_nonneg {t : ℝ} (ht : t ∈ Icc 0 θ) : 0 ≤ rhoA θ φ ψ lam t := by
  have := S.Ga_nonneg ht
  unfold rhoA
  split_ifs <;> linarith

end

/-! ### Copied from `SofaProof.AcuteMono.RA.Curves` -/

section
open Real Set MeasureTheory Filter Topology FivePhase

variable {θ φ ψ lam : ℝ} (S : NoMatch θ φ ψ lam)
include S

set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

theorem hf : Continuous 𝔣 := S.continuous_arm

/-- `c_α' = ρ_α v_α`, first coordinate. -/
theorem hasDerivAt_Ca1 {t : ℝ} (ht : t ∉ breaks θ φ ψ) :
    HasDerivAt (Ca1 θ 𝔣) (-(rhoA θ φ ψ lam t * cos (θ - t))) t := by
  have hs := S.hs
  have h := (hasDerivAt_Y1 (θ := θ) S.hf t).add
    ((S.hasDerivAt_arm ht).mul ((hasDerivAt_cos (θ - t)).comp_const_sub θ t))
  refine h.congr_deriv ?_
  have hcos : cos t = cos θ * cos (θ - t) + sin θ * sin (θ - t) := by
    rw [← cos_sub, sub_sub_cancel]
  rw [hcos]
  field_simp
  ring

/-- `c_α' = ρ_α v_α`, second coordinate. -/
theorem hasDerivAt_Ca2 {t : ℝ} (ht : t ∉ breaks θ φ ψ) :
    HasDerivAt (Ca2 θ 𝔣) (rhoA θ φ ψ lam t * sin (θ - t)) t := by
  have hs := S.hs
  have h := (hasDerivAt_Y2 (θ := θ) S.hf t).sub
    ((S.hasDerivAt_arm ht).mul ((hasDerivAt_sin (θ - t)).comp_const_sub θ t))
  refine h.congr_deriv ?_
  have hsin : sin t = sin θ * cos (θ - t) - cos θ * sin (θ - t) := by
    rw [← sin_sub, sub_sub_cancel]
  rw [hsin]
  field_simp
  ring

theorem hasDerivAt_avalCa (t : ℝ) {x : ℝ} (hx : x ∉ breaks θ φ ψ) :
    HasDerivAt (fun x => aval θ 𝔣 t (Ca1 θ 𝔣 x) (Ca2 θ 𝔣 x))
      (rhoA θ φ ψ lam x * sin (t - x)) x := by
  refine (hasDerivAt_aval_along t (S.hasDerivAt_Ca1 hx) (S.hasDerivAt_Ca2 hx)).congr_deriv ?_
  have e : sin (t - x) = sin (θ - x) * cos (θ - t) - cos (θ - x) * sin (θ - t) := by
    rw [← sin_sub]; ring_nf
  rw [e]
  ring

theorem continuous_avalCa (t : ℝ) :
    Continuous (fun x => aval θ 𝔣 t (Ca1 θ 𝔣 x) (Ca2 θ 𝔣 x)) :=
  continuous_aval_along t (continuous_Ca1 S.hf) (continuous_Ca2 S.hf)

/-- Along `c_α`, the `α`-wall value at `t` does not increase where `ρ_α sin (t - x) ≤ 0`. -/
theorem avalCa_le (t : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hneg : ∀ x ∈ Icc a b, rhoA θ φ ψ lam x * sin (t - x) ≤ 0) :
    aval θ 𝔣 t (Ca1 θ 𝔣 b) (Ca2 θ 𝔣 b) ≤ aval θ 𝔣 t (Ca1 θ 𝔣 a) (Ca2 θ 𝔣 a) := by
  have := le_of_deriv_off (h := fun x => -aval θ 𝔣 t (Ca1 θ 𝔣 x) (Ca2 θ 𝔣 x))
    (breaks_countable θ φ ψ) (S.continuous_avalCa t).neg
    (fun x hx => (S.hasDerivAt_avalCa t hx).neg) hab
    ((S.intervalIntegrable_rhoA_mul (k := fun x => sin (t - x)) (by fun_prop) a b).neg)
    fun x hx => neg_nonneg.mpr (hneg x hx)
  linarith

end

/-! ### Copied from `SofaProof.AcuteMono.RA.Clearance` -/

section
open Real Set MeasureTheory Filter Topology FivePhase

variable {θ φ ψ lam : ℝ} (S : NoMatch θ φ ψ lam)
include S

set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

theorem φθ : φ ≤ θ := by linarith [S.φ_lt_θφ, S.φpos]

theorem θψ_le : θ - ψ ≤ θ := by linarith [S.φpos, S.φψ]

end

/-! ### Copied from `SofaProof.AcuteMono.RA.Connected` -/

section
open Real Set MeasureTheory Filter Topology FivePhase

variable {θ φ ψ lam : ℝ} (S : NoMatch θ φ ψ lam)
include S

set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

theorem Ca1_self : Ca1 θ 𝔣 θ = Y1 θ 𝔣 θ + 𝔣 θ := by simp [Ca1]

theorem Ca2_self : Ca2 θ 𝔣 θ = 1 := by simp [Ca2, Y2_self S.hf]

theorem Cb1_zero : Cb1 θ 𝔣 0 = tan (θ / 2) - 𝔣 θ := by simp [Cb1, Y1_zero]

theorem Cb1_zero_eq : Cb1 θ 𝔣 0 = Mid θ 𝔣 - Ca1 θ 𝔣 θ := by rw [Cb1_eq S.hf, sub_zero]

/-- The cap is at least as wide as it is high: `c_β(0)₁ ≤ c_α(θ)₁`. -/
theorem Cb1_le_Ca1 : Cb1 θ 𝔣 0 ≤ Ca1 θ 𝔣 θ := by
  have hs := S.hs
  set M := 𝔣 θ
  have hm : MonotoneOn (fun t => Y1 θ 𝔣 t - M * (sin (θ - t) - sin t) / sin θ) (Icc 0 θ) := by
    refine monotoneOn_Icc_of_deriv (f' := fun t =>
        -(𝔣 (θ - t) * cos (θ - t) + 𝔣 t * cos t) / sin θ - M * (-cos (θ - t) - cos t) / sin θ)
      (Continuous.continuousOn ?_) (fun t _ => ?_) fun t ht => ?_
    · have := continuous_Y1 (θ := θ) S.hf; fun_prop
    · exact (hasDerivAt_Y1 S.hf t).sub ((((hasDerivAt_sin (θ - t)).comp_const_sub θ t).sub
        (hasDerivAt_sin t)).const_mul M |>.div_const _) |>.congr_deriv (by ring)
    · have ht' := Ioo_subset_Icc_self ht
      have h1 := S.strictMonoOn_arm.monotoneOn ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
        ⟨S.h0.le, le_rfl⟩ (by linarith [ht'.1] : θ - t ≤ θ)
      have h2 := S.strictMonoOn_arm.monotoneOn ht' ⟨S.h0.le, le_rfl⟩ ht'.2
      have c1 := (cos_sub_nonneg_of_mem S.h0 S.h1 ht')
      have c2 := (cos_nonneg_of_mem' S.h0 S.h1 ht')
      have : 0 ≤ (M - 𝔣 (θ - t)) * cos (θ - t) + (M - 𝔣 t) * cos t := by
        have := mul_nonneg (sub_nonneg.mpr h1) c1
        have := mul_nonneg (sub_nonneg.mpr h2) c2
        linarith
      have e : -(𝔣 (θ - t) * cos (θ - t) + 𝔣 t * cos t) / sin θ -
          M * (-cos (θ - t) - cos t) / sin θ =
          ((M - 𝔣 (θ - t)) * cos (θ - t) + (M - 𝔣 t) * cos t) / sin θ := by ring
      rw [e]; positivity
  have := hm ⟨le_rfl, S.h0.le⟩ ⟨S.h0.le, le_rfl⟩ S.h0.le
  simp only [sub_zero, sub_self, sin_zero, Y1_zero] at this
  rw [S.Cb1_zero, S.Ca1_self]
  have e : M * sin θ / sin θ = M := by rw [mul_div_assoc, div_self hs.ne', mul_one]
  have e' : M * (0 - sin θ) / sin θ = -M := by
    rw [zero_sub, mul_neg, neg_div, mul_div_assoc, div_self hs.ne', mul_one]
  rw [e, e'] at this
  linarith

end

/-! ### Copied from `SofaProof.AcuteMono.RA.Slices` -/

section
open Real Set MeasureTheory Filter Topology FivePhase

variable {θ φ ψ lam : ℝ} (S : NoMatch θ φ ψ lam)
include S

set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

theorem rhoA_of_I {t : ℝ} (h : t ≤ φ) : rhoA θ φ ψ lam t = 0 := by rw [rhoA, if_pos h]

theorem rhoA_pos {t : ℝ} (h₁ : φ < t) (h₂ : t ≤ θ) : 0 < rhoA θ φ ψ lam t := by
  have := S.Ga_nonneg ⟨by linarith [S.φpos], h₂⟩
  unfold rhoA
  rw [if_neg (not_le.mpr h₁)]
  split_ifs with hA hB
  · exact S.Ga_pos ⟨by linarith [S.φpos], h₂⟩ (by linarith [S.ψθ, S.φψ, S.φpos])
  · linarith
  · norm_num

theorem not_mem_breaks_of_I {t : ℝ} (h : t < φ) : t ∉ breaks θ φ ψ := by
  simp only [breaks, mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨h.ne, (by linarith [S.φ_lt_θψ] : t < θ - ψ).ne, (by linarith [S.φ_lt_θφ] : t < θ - φ).ne⟩

theorem Ca2_zero : Ca2 θ 𝔣 0 = 0 := by
  have hs := S.hs
  rw [Ca2, Y2_zero, S.arm_zero, sub_zero]; field_simp; ring

/-- On phase I the contact point `c_α` does not move. -/
theorem Ca_const {t : ℝ} (ht : t ∈ Icc 0 φ) :
    Ca1 θ 𝔣 t = Ca1 θ 𝔣 0 ∧ Ca2 θ 𝔣 t = Ca2 θ 𝔣 0 := by
  have hzero : ∀ {k : ℝ → ℝ} {k' : ℝ → ℝ}, Continuous k → (∀ x ∈ Ioo 0 φ, HasDerivAt k (k' x) x) →
      (∀ x ∈ Ioo 0 φ, k' x = 0) → k t = k 0 := fun hk hd h0 => by
    have h1 := monotoneOn_Icc_of_deriv hk.continuousOn hd fun x hx => (h0 x hx).symm.le
    have h2 := antitoneOn_Icc_of_deriv hk.continuousOn hd fun x hx => (h0 x hx).le
    exact le_antisymm (h2 ⟨le_rfl, S.φpos.le⟩ ht ht.1) (h1 ⟨le_rfl, S.φpos.le⟩ ht ht.1)
  exact ⟨hzero (continuous_Ca1 S.hf) (fun x hx => S.hasDerivAt_Ca1 (S.not_mem_breaks_of_I hx.2))
      fun x hx => by rw [S.rhoA_of_I hx.2.le]; ring,
    hzero (continuous_Ca2 S.hf) (fun x hx => S.hasDerivAt_Ca2 (S.not_mem_breaks_of_I hx.2))
      fun x hx => by rw [S.rhoA_of_I hx.2.le]; ring⟩

theorem Ca2_phi : Ca2 θ 𝔣 φ = 0 := by
  rw [(S.Ca_const ⟨S.φpos.le, le_rfl⟩).2, S.Ca2_zero]

theorem Ioo_not_mem_breaks {a b t : ℝ} (ht : t ∈ Ioo a b)
    (h : ∀ c ∈ breaks θ φ ψ, c ∉ Ioo a b) : t ∉ breaks θ φ ψ := fun hb => h t hb ht

/-- The height of `c_α` increases strictly on `[φ, θ]`. -/
theorem Ca2_strictMonoOn : StrictMonoOn (Ca2 θ 𝔣) (Icc φ θ) := by
  have hpiece : ∀ a b, φ ≤ a → b ≤ θ → (∀ c ∈ breaks θ φ ψ, c ∉ Ioo a b) →
      StrictMonoOn (Ca2 θ 𝔣) (Icc a b) := fun a b ha hb hbr =>
    strictMonoOn_Icc_of_deriv (continuous_Ca2 S.hf).continuousOn (fun x hx => S.hasDerivAt_Ca2 (S.Ioo_not_mem_breaks hx hbr))
      fun x hx => mul_pos (S.rhoA_pos (by linarith [hx.1]) (by linarith [hx.2]))
        (sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1, S.φpos, pi_pos, S.h1]))
  have hbr : ∀ a b : ℝ, (φ ≤ a ∨ b ≤ φ) → (θ - ψ ≤ a ∨ b ≤ θ - ψ) → (θ - φ ≤ a ∨ b ≤ θ - φ) →
      ∀ c ∈ breaks θ φ ψ, c ∉ Ioo a b := by
    intro a b h1 h2 h3 c hc hcab
    simp only [breaks, mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl
    · rcases h1 with h | h <;> linarith [hcab.1, hcab.2]
    · rcases h2 with h | h <;> linarith [hcab.1, hcab.2]
    · rcases h3 with h | h <;> linarith [hcab.1, hcab.2]
  have h1 := hpiece φ (θ - ψ) le_rfl S.θψ_le
    (hbr _ _ (Or.inl le_rfl) (Or.inr le_rfl) (Or.inr S.θψ_lt_θφ.le))
  have h2 := hpiece (θ - ψ) (θ - φ) S.φ_lt_θψ.le (by linarith [S.φpos])
    (hbr _ _ (Or.inl S.φ_lt_θψ.le) (Or.inl le_rfl) (Or.inr le_rfl))
  have h3 := hpiece (θ - φ) θ S.φ_lt_θφ.le le_rfl
    (hbr _ _ (Or.inl S.φ_lt_θφ.le) (Or.inl S.θψ_lt_θφ.le) (Or.inl le_rfl))
  exact StrictMonoOn.Icc_glue (StrictMonoOn.Icc_glue h1 h2 S.φ_lt_θψ.le S.θψ_lt_θφ.le) h3
    (by linarith [S.φ_lt_θψ, S.θψ_lt_θφ]) (by linarith [S.φpos])

theorem Ca2_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ θ) : Ca2 θ 𝔣 a ≤ Ca2 θ 𝔣 b :=
  le_of_deriv_off (breaks_countable θ φ ψ) (continuous_Ca2 S.hf)
    (fun x hx => S.hasDerivAt_Ca2 hx) hab
    (S.intervalIntegrable_rhoA_mul (k := fun x => sin (θ - x)) (by fun_prop) a b) fun x hx =>
      mul_nonneg (S.rhoA_nonneg ⟨ha.trans hx.1, hx.2.trans hb⟩)
        (sin_sub_nonneg_of_mem S.h0 S.h1 ⟨ha.trans hx.1, hx.2.trans hb⟩)

theorem Ca1_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ θ) : Ca1 θ 𝔣 b ≤ Ca1 θ 𝔣 a := by
  have := le_of_deriv_off (h := fun x => -Ca1 θ 𝔣 x) (breaks_countable θ φ ψ)
    (continuous_Ca1 S.hf).neg (fun x hx => (S.hasDerivAt_Ca1 hx).neg) hab
    ((S.intervalIntegrable_rhoA_mul (k := fun x => cos (θ - x)) (by fun_prop) a b).neg.neg)
    fun x hx => by
      simp only [neg_neg]
      exact mul_nonneg (S.rhoA_nonneg ⟨ha.trans hx.1, hx.2.trans hb⟩)
        (cos_sub_nonneg_of_mem S.h0 S.h1 ⟨ha.trans hx.1, hx.2.trans hb⟩)
  linarith

/-- Every contact point `c_α(x)` lies in the cap. -/
theorem inCap_Ca {x : ℝ} (hx : x ∈ Icc 0 θ) : InCap θ 𝔣 (Ca1 θ 𝔣 x) (Ca2 θ 𝔣 x) := by
  have hθπ : θ < π := by linarith [S.h1, pi_pos]
  have ha : ∀ t ∈ Icc 0 θ, aval θ 𝔣 t (Ca1 θ 𝔣 x) (Ca2 θ 𝔣 x) ≤ 0 := fun t ht => by
    rcases le_total t x with htx | hxt
    · have := S.avalCa_le t htx fun r hr => mul_nonpos_of_nonneg_of_nonpos
        (S.rhoA_nonneg ⟨ht.1.trans hr.1, hr.2.trans hx.2⟩)
        (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hr.1]) (by linarith [hr.2, hx.2, ht.1]))
      rwa [aval_Ca_self] at this
    · have := le_of_deriv_off (h := fun x => aval θ 𝔣 t (Ca1 θ 𝔣 x) (Ca2 θ 𝔣 x))
        (breaks_countable θ φ ψ) (S.continuous_avalCa t) (fun x hx => S.hasDerivAt_avalCa t hx)
        hxt (S.intervalIntegrable_rhoA_mul (k := fun x => sin (t - x)) (by fun_prop) x t)
        fun r hr => mul_nonneg (S.rhoA_nonneg ⟨hx.1.trans hr.1, hr.2.trans ht.2⟩)
          (sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.2]) (by linarith [hr.1, hx.1, ht.2]))
      simp only [aval_Ca_self] at this
      exact this
  have hw : Mid θ 𝔣 - Ca1 θ 𝔣 x ≤ Ca1 θ 𝔣 x := by
    have := S.Ca1_le hx.1 hx.2 le_rfl
    have := S.Cb1_le_Ca1
    rw [S.Cb1_zero_eq] at this
    linarith
  refine ⟨?_, ?_, fun t ht => ⟨ha t ht, ?_⟩⟩
  · rw [← S.Ca2_zero]; exact S.Ca2_le le_rfl hx.1 hx.2
  · rw [← S.Ca2_self]; exact S.Ca2_le hx.1 hx.2 le_rfl
  · have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [bval_eq_aval S.hf]
    exact (aval_le_aval S.h0 S.h1 ht' hw le_rfl).trans (ha _ ht')

theorem image_Ca2 : Ca2 θ 𝔣 '' Icc φ θ = Icc 0 1 := by
  refine Subset.antisymm ?_ ?_
  · have := S.Ca2_strictMonoOn.monotoneOn.image_Icc_subset
    rwa [S.Ca2_phi, S.Ca2_self] at this
  · have := intermediate_value_Icc S.φθ (continuous_Ca2 (θ := θ) S.hf).continuousOn
    rwa [S.Ca2_phi, S.Ca2_self] at this

theorem σa_spec {y : ℝ} (hy : y ∈ Icc 0 1) :
    σa θ φ ψ lam y ∈ Icc φ θ ∧ Ca2 θ 𝔣 (σa θ φ ψ lam y) = y := by
  rw [← S.image_Ca2] at hy
  exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩

/-- **The horizontal slices of the cap.** -/
theorem inCap_iff_of_lt_one {x y : ℝ} (hy : y ∈ Ico 0 1) :
    InCap θ 𝔣 x y ↔ x ∈ Icc (Mid θ 𝔣 - Rk θ φ ψ lam y) (Rk θ φ ψ lam y) := by
  obtain ⟨ha, ea⟩ := S.σa_spec (Ico_subset_Icc_self hy)
  set ta := σa θ φ ψ lam y
  have hta : ta < θ := by
    rcases eq_or_lt_of_le ha.2 with e | e
    · rw [e, S.Ca2_self] at ea; linarith [hy.2]
    · exact e
  have ha' : ta ∈ Icc 0 θ := ⟨S.φpos.le.trans ha.1, ha.2⟩
  have hsin : 0 < sin (θ - ta) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ha'.1, S.h1, pi_pos])
  have hright : ∀ x, InCap θ 𝔣 x y → x ≤ Rk θ φ ψ lam y := fun x hx => by
    have h2 := (hx.2.2 ta ha').1
    have e := aval_sub θ 𝔣 ta x y (Ca1 θ 𝔣 ta) (Ca2 θ 𝔣 ta)
    rw [aval_Ca_self, ea, sub_self, zero_mul, add_zero] at e
    by_contra hlt
    have : 0 < (x - Ca1 θ 𝔣 ta) * sin (θ - ta) :=
      mul_pos (by simp only [Rk] at hlt; linarith) hsin
    linarith
  have hA := S.inCap_Ca ha'
  rw [ea] at hA
  have hw : Mid θ 𝔣 - Ca1 θ 𝔣 ta ≤ Ca1 θ 𝔣 ta := by
    have := S.Ca1_le ha'.1 ha'.2 le_rfl
    have := S.Cb1_le_Ca1
    rw [S.Cb1_zero_eq] at this
    linarith
  constructor
  · intro hx
    refine ⟨?_, hright x hx⟩
    have := hright _ (inCap_mirror S.hf hx)
    linarith
  · rintro ⟨hl, hr⟩
    have hB := inCap_mirror S.hf hA
    simp only [Rk] at hl hr
    rcases eq_or_lt_of_le hw with e | e
    · rw [show x = Ca1 θ 𝔣 ta by linarith]; exact hA
    · set D := Ca1 θ 𝔣 ta - (Mid θ 𝔣 - Ca1 θ 𝔣 ta)
      have hd : 0 < D := by simp only [D]; linarith
      have := inCap_combo (a := (Ca1 θ 𝔣 ta - x) / D) (b := (x - (Mid θ 𝔣 - Ca1 θ 𝔣 ta)) / D)
        (div_nonneg (by linarith) hd.le) (div_nonneg (by linarith) hd.le) (by field_simp; ring)
        hB hA
      convert this using 1
      · field_simp; ring
      · field_simp; ring

end

/-! ### Copied from `SofaProof.Acute.Thm1041Value` -/

section
open Real Set Sofa MeasureTheory FivePhase
open scoped RealInnerProductSpace

variable {θ φ ψ lam : ℝ} (S : NoMatch θ φ ψ lam)
include S

set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

theorem mem_fiveCap (p : ℝ²) :
    p ∈ Acute.fiveCap θ φ ψ lam ↔ InCap θ 𝔣 (p 0) (p 1) := Iff.rfl

/-- The outer contact `c_α(t)` lies in `K`. -/
theorem Ca_mem {t : ℝ} (ht : t ∈ Icc 0 θ) :
    pt (Ca1 θ 𝔣 t) (Ca2 θ 𝔣 t) ∈ Acute.fiveCap θ φ ψ lam := by
  rw [S.mem_fiveCap, pt_zero, pt_one]; exact S.inCap_Ca ht

/-- The outer contact `c_β(t)` lies in `K` (mirror image of `c_α(θ - t)`). -/
theorem Cb_mem {t : ℝ} (ht : t ∈ Icc 0 θ) :
    pt (Cb1 θ 𝔣 t) (Cb2 θ 𝔣 t) ∈ Acute.fiveCap θ φ ψ lam := by
  rw [S.mem_fiveCap, pt_zero, pt_one, Cb1_eq S.hf, Cb2_eq S.hf]
  exact inCap_mirror S.hf (S.inCap_Ca ⟨by linarith [ht.2], by linarith [ht.1]⟩)

/-- `h_K(α(t)) = y(t) · u_α(t)` for `t ∈ [0, θ]`. -/
theorem supportFn_al {t : ℝ} (ht : t ∈ Icc 0 θ) :
    supportFn (Acute.fiveCap θ φ ψ lam) (Acute.al θ t) =
      Y1 θ 𝔣 t * sin (θ - t) + Y2 θ 𝔣 t * cos (θ - t) := by
  have hub : ∀ p ∈ Acute.fiveCap θ φ ψ lam,
      ⟪p, u (Acute.al θ t)⟫ ≤ Y1 θ 𝔣 t * sin (θ - t) + Y2 θ 𝔣 t * cos (θ - t) := by
    intro p hp
    have := (hp.2.2 t ht).1
    rw [Acute.inner_u_al]; unfold aval at this; linarith
  have hval : proj (Acute.al θ t) (pt (Ca1 θ 𝔣 t) (Ca2 θ 𝔣 t)) =
      Y1 θ 𝔣 t * sin (θ - t) + Y2 θ 𝔣 t * cos (θ - t) := by
    have := aval_Ca_self θ 𝔣 t
    unfold aval at this
    simp only [proj, Acute.inner_u_al, pt_zero, pt_one]; linarith
  apply le_antisymm
  · exact csSup_le ⟨_, mem_image_of_mem _ (S.Ca_mem ht)⟩
      (by rintro _ ⟨p, hp, rfl⟩; exact hub p hp)
  · rw [← hval]
    exact le_csSup ⟨_, by rintro _ ⟨p, hp, rfl⟩; exact hub p hp⟩
      (mem_image_of_mem _ (S.Ca_mem ht))

/-- `h_K(β(t)) = y(t) · u_β(t)` for `t ∈ [0, θ]`. -/
theorem supportFn_be {t : ℝ} (ht : t ∈ Icc 0 θ) :
    supportFn (Acute.fiveCap θ φ ψ lam) (Acute.be t) =
      -(Y1 θ 𝔣 t * sin t) + Y2 θ 𝔣 t * cos t := by
  have hub : ∀ p ∈ Acute.fiveCap θ φ ψ lam,
      ⟪p, u (Acute.be t)⟫ ≤ -(Y1 θ 𝔣 t * sin t) + Y2 θ 𝔣 t * cos t := by
    intro p hp
    have := (hp.2.2 t ht).2
    rw [Acute.inner_u_be]; unfold bval at this; linarith
  have hval : proj (Acute.be t) (pt (Cb1 θ 𝔣 t) (Cb2 θ 𝔣 t)) =
      -(Y1 θ 𝔣 t * sin t) + Y2 θ 𝔣 t * cos t := by
    have := bval_Cb_self θ 𝔣 t
    unfold bval at this
    simp only [proj, Acute.inner_u_be, pt_zero, pt_one]; linarith
  apply le_antisymm
  · exact csSup_le ⟨_, mem_image_of_mem _ (S.Cb_mem ht)⟩
      (by rintro _ ⟨p, hp, rfl⟩; exact hub p hp)
  · rw [← hval]
    exact le_csSup ⟨_, by rintro _ ⟨p, hp, rfl⟩; exact hub p hp⟩
      (mem_image_of_mem _ (S.Cb_mem ht))

end

/-! ### Copied from `SofaProof.Acute.FiveWidth` -/

section
open Real Set Sofa MeasureTheory FivePhase intervalIntegral
open scoped RealInnerProductSpace

variable {θ φ ψ lam : ℝ} (S : NoMatch θ φ ψ lam)
include S

set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

/-- `y₁(θ) − y₁(0) = −(2/s) ∫_0^θ f cos`. -/
theorem Y1_self_sub_zero :
    Y1 θ 𝔣 θ - Y1 θ 𝔣 0 = -(2 / sin θ) * ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t := by
  have hf := S.hf
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t => 𝔣 t * cos t) volume a b :=
    fun a b => (hf.mul continuous_cos).intervalIntegrable a b
  have hsym : ∫ t in (0 : ℝ)..θ, 𝔣 (θ - t) * cos (θ - t) = ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t := by
    have := intervalIntegral.integral_comp_sub_left (fun x => 𝔣 x * cos x) (a := 0) (b := θ) θ
    simpa using this
  have hc1 : Continuous fun x => 𝔣 (θ - x) * cos (θ - x) := by fun_prop
  have hc2 : Continuous fun x => 𝔣 x * cos x := by fun_prop
  have hsum2 : ∫ x in (0 : ℝ)..θ, (𝔣 (θ - x) * cos (θ - x) + 𝔣 x * cos x) =
      2 * ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t := by
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      hsym]; ring
  have hd : ∫ x in (0 : ℝ)..θ, -(𝔣 (θ - x) * cos (θ - x) + 𝔣 x * cos x) / sin θ =
      Y1 θ 𝔣 θ - Y1 θ 𝔣 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_Y1 (θ := θ) hf t)
      ((hc1.add hc2).neg.div_const _ |>.intervalIntegrable _ _)
  rw [← hd, intervalIntegral.integral_div, intervalIntegral.integral_neg, hsum2]
  ring

/-- **Proposition 10.3.1(c)**: `a(φ) + b(χ) = (2/s)(c + ∫_0^θ f cos) sin χ`. -/
theorem width_sum :
    supportFn (Acute.fiveCap θ φ ψ lam) (Acute.al θ φ) +
        supportFn (Acute.fiveCap θ φ ψ lam) (Acute.be (θ - φ)) =
      2 / sin θ * (cos θ + ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t) * sin (θ - φ) := by
  have hs := S.hs.ne'
  have hφ : φ ∈ Icc 0 θ := ⟨S.φpos.le, by linarith [S.φ_lt_θφ, S.φpos]⟩
  have hχ : θ - φ ∈ Icc 0 θ := ⟨by linarith [S.φ_lt_θφ, S.φpos], by linarith [S.φpos]⟩
  rw [S.supportFn_al hφ, S.supportFn_be hχ]
  have h1 := aval_Ca_self θ 𝔣 φ
  have h2 := bval_Cb_self θ 𝔣 (θ - φ)
  rw [Cb1_eq S.hf, Cb2_eq S.hf, sub_sub_cancel] at h2
  unfold aval at h1
  unfold bval at h2
  rw [S.Ca2_phi] at h1 h2
  have hC := (S.Ca_const ⟨S.φpos.le, le_rfl⟩).1
  have hC0 : Ca1 θ 𝔣 0 = tan (θ / 2) + cos θ / sin θ := by
    simp only [Ca1, Y1_zero, sub_zero, S.arm_zero]; ring
  have hY := S.Y1_self_sub_zero
  have hMid : Mid θ 𝔣 = Y1 θ 𝔣 0 + Y1 θ 𝔣 θ := rfl
  rw [hMid, Y1_zero] at h2
  rw [Y1_zero] at hY
  set I := ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t
  have e : 2 / sin θ * (cos θ + I) = 2 * Ca1 θ 𝔣 φ - (tan (θ / 2) + Y1 θ 𝔣 θ) := by
    rw [hC, hC0]
    have : Y1 θ 𝔣 θ = tan (θ / 2) - 2 / sin θ * I := by linarith
    rw [this]; field_simp; ring
  rw [e]
  linear_combination -h1 - h2

end

end NoMatch

end Setup

end RA

end FiveSofa

namespace Paper

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.FiveSofa FivePhase
open scoped RealInnerProductSpace

section Five

variable {θ φ ψ lam : ℝ} (S : FiveSofa.RA.Setup.NoMatch θ φ ψ lam)
include S

local notation "𝔣" => fivePhaseArm θ φ ψ lam

/-- The floor slice of the five-phase cap is the segment from `c_β(θ)` to `c_α(0)`. -/
theorem prop1031cG_bottom {x : ℝ} :
    InCap θ 𝔣 x 0 ↔ x ∈ Icc (Cb1 θ 𝔣 θ) (Ca1 θ 𝔣 0) := by
  rw [S.inCap_iff_of_lt_one ⟨le_rfl, zero_lt_one⟩]
  obtain ⟨hmem, he⟩ := S.σa_spec (y := 0) ⟨le_rfl, zero_le_one⟩
  have hφmem : φ ∈ Icc φ θ := ⟨le_rfl, S.φθ⟩
  have hσ : RA.Setup.σa θ φ ψ lam 0 = φ :=
    S.Ca2_strictMonoOn.injOn hmem hφmem (by rw [he, S.Ca2_phi])
  have hR : RA.Setup.Rk θ φ ψ lam 0 = Ca1 θ 𝔣 0 := by
    rw [RA.Setup.Rk, hσ, (S.Ca_const ⟨S.φpos.le, le_rfl⟩).1]
  have hL : Mid θ 𝔣 - Ca1 θ 𝔣 0 = Cb1 θ 𝔣 θ := by
    rw [Cb1_eq S.hf θ, sub_self]
  rw [hR, hL]

/-- The bottom edge `{p ∈ K : p₂ = 0}` of the five-phase cap, as a set. -/
theorem prop1031cG_bottom_set :
    {p ∈ fiveCap θ φ ψ lam | p 1 = 0} =
      {p : ℝ² | p 1 = 0 ∧ Cb1 θ 𝔣 θ ≤ p 0 ∧ p 0 ≤ Ca1 θ 𝔣 0} := by
  ext p
  simp only [fiveCap, FiveSofa.cap, mem_ofPred_eq]
  constructor
  · rintro ⟨hc, h0⟩
    rw [h0] at hc
    exact ⟨h0, ((prop1031cG_bottom S).1 hc).1, ((prop1031cG_bottom S).1 hc).2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, h0⟩
    rw [h0]
    exact (prop1031cG_bottom S).2 ⟨h1, h2⟩

/-- The length of the bottom edge: `c_α(0)₁ − c_β(θ)₁ = ℓ_bot`. -/
theorem prop1031cG_length : Ca1 θ 𝔣 0 - Cb1 θ 𝔣 θ = prop1031Lbot θ φ ψ lam := by
  have hY := S.Y1_self_sub_zero
  rw [Y1_zero] at hY
  have hC0 : Ca1 θ 𝔣 0 = tan (θ / 2) + cos θ / sin θ := by
    simp only [Ca1, Y1_zero, sub_zero, S.arm_zero]; ring
  rw [Cb1_eq S.hf θ, sub_self]
  simp only [Mid, Y1_zero]
  have e : Y1 θ 𝔣 θ = tan (θ / 2) - 2 / sin θ * ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t := by
    linarith
  rw [hC0, prop1031Lbot, e]
  ring

/-- **Proposition 10.3.1 (c)**, the identity: `a(φ) + b(θ − φ) = ℓ_bot sin χ`. -/
theorem prop1031cG_sum :
    supportFn (fiveCap θ φ ψ lam) (al θ φ) + supportFn (fiveCap θ φ ψ lam) (be (θ - φ)) =
      prop1031Lbot θ φ ψ lam * sin (θ - φ) := by
  rw [S.width_sum, prop1031Lbot]
  ring

/-- **Proposition 10.3.1 (c)**, (W-G): the five-phase cap satisfies (W) iff
`∫₀^θ f cos > s cot(χ/2) − c`. -/
theorem prop1031cG_iff :
    WidthCond θ φ (fiveCap θ φ ψ lam) ↔
      sin θ * (cos ((θ - φ) / 2) / sin ((θ - φ) / 2)) - cos θ <
        ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t := by
  have hs := S.hs
  have hχ0 : 0 < θ - φ := by linarith [S.φ_lt_θφ, S.φpos]
  have hχ1 : θ - φ < π := by linarith [S.φpos, S.h1, pi_pos]
  have hsχ2 : 0 < sin ((θ - φ) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcχ2 : 0 < cos ((θ - φ) / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  -- `(1 + cos χ)/sin χ = cot(χ/2)`
  have hsχ : sin (θ - φ) = 2 * sin ((θ - φ) / 2) * cos ((θ - φ) / 2) := by
    rw [← sin_two_mul]; ring_nf
  have hcχ : 1 + cos (θ - φ) = 2 * cos ((θ - φ) / 2) ^ 2 := by
    have := cos_sq ((θ - φ) / 2)
    rw [show 2 * ((θ - φ) / 2) = θ - φ by ring] at this
    linarith
  unfold WidthCond
  rw [S.width_sum]
  set I := ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t
  set c2 := cos ((θ - φ) / 2)
  set s2 := sin ((θ - φ) / 2)
  rw [hsχ, show 2 + 2 * cos (θ - φ) = 2 * (1 + cos (θ - φ)) by ring, hcχ]
  have h1 : 2 * (2 * c2 ^ 2) < 2 / sin θ * (cos θ + I) * (2 * s2 * c2) ↔
      sin θ * c2 < (cos θ + I) * s2 := by
    rw [show 2 / sin θ * (cos θ + I) * (2 * s2 * c2) = 4 * c2 * ((cos θ + I) * s2) / sin θ by
      ring, lt_div_iff₀ hs]
    constructor
    · intro h
      by_contra hcon
      push Not at hcon
      nlinarith [mul_le_mul_of_nonneg_left hcon (by linarith : (0 : ℝ) ≤ 4 * c2)]
    · intro h
      nlinarith [mul_lt_mul_of_pos_left h (by linarith : (0 : ℝ) < 4 * c2)]
  have h2 : sin θ * (c2 / s2) - cos θ < I ↔ sin θ * c2 < (cos θ + I) * s2 := by
    rw [sub_lt_iff_lt_add, mul_div_assoc', div_lt_iff₀ hsχ2]
    constructor <;> intro h <;> linarith
  rw [h1, h2]

/-- **Proposition 10.3.1 (c)**, all claims. -/
theorem prop1031cG :
    {p ∈ fiveCap θ φ ψ lam | p 1 = 0} =
        {p : ℝ² | p 1 = 0 ∧ Cb1 θ 𝔣 θ ≤ p 0 ∧ p 0 ≤ Ca1 θ 𝔣 0} ∧
      Ca1 θ 𝔣 0 - Cb1 θ 𝔣 θ = prop1031Lbot θ φ ψ lam ∧
      supportFn (fiveCap θ φ ψ lam) (al θ φ) + supportFn (fiveCap θ φ ψ lam) (be (θ - φ)) =
        prop1031Lbot θ φ ψ lam * sin (θ - φ) ∧
      (WidthCond θ φ (fiveCap θ φ ψ lam) ↔
        sin θ * (cos ((θ - φ) / 2) / sin ((θ - φ) / 2)) - cos θ <
          ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t) :=
  ⟨(prop1031cG_bottom_set S), (prop1031cG_length S), (prop1031cG_sum S), (prop1031cG_iff S)⟩

end Five

/-- **Proposition 10.3.1 (c)** for every five-phase cap with prescribed cuts
`0 < φ < ψ < θ/2` (`0 < θ ≤ π/2`): the arm is continuous at `θ − φ` (equivalently
`lam = FivePhase.lamOf θ φ ψ`, Proposition 10.5.2), and the matching equation is not assumed. -/
theorem prop1031cG_cuts {θ φ ψ lam : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ : 0 < φ)
    (hφψ : φ < ψ) (hψ : ψ < θ / 2) (hJ : fIV θ φ ψ lam (θ - φ) = gI θ lam φ) :
    {p ∈ fiveCap θ φ ψ lam | p 1 = 0} =
        {p : ℝ² | p 1 = 0 ∧ Cb1 θ (fivePhaseArm θ φ ψ lam) θ ≤ p 0 ∧
          p 0 ≤ Ca1 θ (fivePhaseArm θ φ ψ lam) 0} ∧
      Ca1 θ (fivePhaseArm θ φ ψ lam) 0 - Cb1 θ (fivePhaseArm θ φ ψ lam) θ =
        prop1031Lbot θ φ ψ lam ∧
      supportFn (fiveCap θ φ ψ lam) (al θ φ) + supportFn (fiveCap θ φ ψ lam) (be (θ - φ)) =
        prop1031Lbot θ φ ψ lam * sin (θ - φ) ∧
      (WidthCond θ φ (fiveCap θ φ ψ lam) ↔
        sin θ * (cos ((θ - φ) / 2) / sin ((θ - φ) / 2)) - cos θ <
          ∫ t in (0 : ℝ)..θ, fivePhaseArm θ φ ψ lam t * cos t) :=
  prop1031cG (FiveSofa.RA.Setup.NoMatch.of_junction hθ0 hθ1 hφ hφψ hψ hJ)

/-- **Proposition 10.3.1 (c)** for the five-phase cap with cuts `0 < φ < ψ < θ/2` and its
unique phase-I constant `lamOf θ φ ψ` (`FivePhase.junction_iff`). -/
theorem prop1031cG_lamOf {θ φ ψ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ : 0 < φ)
    (hφψ : φ < ψ) (hψ : ψ < θ / 2) :
    {p ∈ fiveCap θ φ ψ (lamOf θ φ ψ) | p 1 = 0} =
        {p : ℝ² | p 1 = 0 ∧ Cb1 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) θ ≤ p 0 ∧
          p 0 ≤ Ca1 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) 0} ∧
      Ca1 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) 0 - Cb1 θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) θ =
        prop1031Lbot θ φ ψ (lamOf θ φ ψ) ∧
      supportFn (fiveCap θ φ ψ (lamOf θ φ ψ)) (al θ φ) +
          supportFn (fiveCap θ φ ψ (lamOf θ φ ψ)) (be (θ - φ)) =
        prop1031Lbot θ φ ψ (lamOf θ φ ψ) * sin (θ - φ) ∧
      (WidthCond θ φ (fiveCap θ φ ψ (lamOf θ φ ψ)) ↔
        sin θ * (cos ((θ - φ) / 2) / sin ((θ - φ) / 2)) - cos θ <
          ∫ t in (0 : ℝ)..θ, fivePhaseArm θ φ ψ (lamOf θ φ ψ) t * cos t) :=
  prop1031cG_cuts hθ0 hθ1 hφ hφψ hψ ((junction_iff hθ0 hθ1 hφ hφψ hψ).2 rfl)

end Paper

end AngledSofa
