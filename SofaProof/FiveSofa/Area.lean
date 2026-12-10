import SofaProof.FiveSofa.Niche
import SofaProof.OnePhase.Area

/-!
# The area of the five-phase sofa (Theorem 10.4.1, "Value")

The proof of Theorem 10.4.1 computes the area of the five-phase sofa as
`|G_θ| = Q_θ(K, B_K, D_K) = |K| - |N(K)|`: the cap minus its niche, whose boundary is the
`D`-tail, the reversed core and the `B`-tail ("integrating the height of this graph from left to
right gives its negative signed area").  We compute both terms by Cavalieri's principle:

* horizontal slices of the cap and the substitution `y = c_α(t)₂` give
  `|K| = 2 ∫_φ^θ ρ_α(t) sin (θ - t) c_α(t)₁ dt - M`, where `M = y₁(0) + y₁(θ)` is the abscissa
  of the axis of symmetry doubled (`volume_cap`);
* vertical slices of the niche and the substitutions `x = E_D(t)₁`, `x = q(t)₁`, `x = E_B(t)₁`
  give `|N(K)| = ∫_0^ψ E_D₂ E_D₁' - ∫_φ^{θ-φ} q₂ q₁' + ∫_{θ-ψ}^θ E_B₂ E_B₁'` (`volume_niche`),
  with `E_D₁' = (1 - ρ_α(θ - t)) cos t`, `q₁' = -(G cos (θ - t) + F cos t)` and
  `E_B₁' = (1 - ρ_α) cos (θ - t)`.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set MeasureTheory Filter Topology FivePhase

/-- **The area of the five-phase sofa**, `|G_θ| = |K| - |N(K)|` (Theorem 10.4.1, "Value"; the
terms are those of `Q_θ` in Definition 9.5.1 for the five-phase cap):

`2 ∫_φ^θ ρ_α(t) sin (θ - t) c_α(t)₁ dt - M`
`  - ∫_0^ψ (1 - ρ_α(θ - t)) cos t · E_D(t)₂ dt`
`  - ∫_φ^{θ-φ} (G(t) cos (θ - t) + F(t) cos t) · q(t)₂ dt`
`  - ∫_{θ-ψ}^θ (1 - ρ_α(t)) cos (θ - t) · E_B(t)₂ dt`,

where `ρ_α` is the table of Definition 10.2.1 (`rhoA`), `c_α`, `q`, `E_B`, `E_D` are the contact
point, inner corner and tails of Definition 10.2.3 for the arm `fivePhaseArm θ φ ψ lam`, and
`M = y₁(0) + y₁(θ)`. -/
def fivePhaseArea (θ φ ψ lam : ℝ) : ℝ :=
  2 * (∫ t in φ..θ, rhoA θ φ ψ lam t * sin (θ - t) * Ca1 θ (fivePhaseArm θ φ ψ lam) t) -
    Mid θ (fivePhaseArm θ φ ψ lam) -
    ((∫ t in (0 : ℝ)..ψ, (1 - rhoA θ φ ψ lam (θ - t)) * cos t * ED2 θ (fivePhaseArm θ φ ψ lam) t) +
      (∫ t in φ..θ - φ, (Ga θ (fivePhaseArm θ φ ψ lam) t * cos (θ - t) +
        Fa θ (fivePhaseArm θ φ ψ lam) t * cos t) * Q2 θ (fivePhaseArm θ φ ψ lam) t) +
      (∫ t in θ - ψ..θ, (1 - rhoA θ φ ψ lam t) * cos (θ - t) * EB2 θ (fivePhaseArm θ φ ψ lam) t))

namespace Setup

variable {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam)
include S

-- The `Setup` argument is kept on every lemma so that dot notation `S.foo` works.
set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

/-! ### The cap -/

theorem Rk_ge {y : ℝ} (hy : y ∈ Ico 0 1) : Mid θ 𝔣 - Rk θ φ ψ lam y ≤ Rk θ φ ψ lam y := by
  obtain ⟨ha, ea⟩ := S.σa_spec (Ico_subset_Icc_self hy)
  have := S.inCap_Ca ⟨S.φpos.le.trans ha.1, ha.2⟩
  rw [ea, S.inCap_iff_of_lt_one hy] at this
  simp only [Rk] at this ⊢
  linarith [this.1, this.2]

theorem volume_cap :
    volume (cap θ 𝔣) = ENNReal.ofReal (∫ y in Icc 0 1, (2 * Rk θ φ ψ lam y - Mid θ 𝔣)) := by
  obtain ⟨hR, -⟩ := S.integral_Rk
  rw [OnePhase.volume_eq_lintegral_horiz (isClosed_cap θ 𝔣).measurableSet]
  have hae : (fun y => volume {x : ℝ | !₂[x, y] ∈ cap θ 𝔣}) =ᵐ[volume]
      (Ico 0 1).indicator (fun y => ENNReal.ofReal (2 * Rk θ φ ψ lam y - Mid θ 𝔣)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with y hy1
    simp only [mem_compl_iff, mem_singleton_iff] at hy1
    have hmem : ∀ x : ℝ, (!₂[x, y] ∈ cap θ 𝔣 ↔ InCap θ 𝔣 x y) := fun x => by simp [cap]
    by_cases hy : y ∈ Ico 0 1
    · rw [indicator_of_mem hy]
      have : {x : ℝ | !₂[x, y] ∈ cap θ 𝔣} = Icc (Mid θ 𝔣 - Rk θ φ ψ lam y) (Rk θ φ ψ lam y) := by
        ext x; rw [mem_ofPred_eq, hmem, S.inCap_iff_of_lt_one hy]
      rw [this, Real.volume_Icc]
      congr 1; ring
    · rw [indicator_of_notMem hy]
      have : {x : ℝ | !₂[x, y] ∈ cap θ 𝔣} = ∅ := by
        ext x
        simp only [hmem, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hy0, hy1', -⟩
        exact hy ⟨hy0, lt_of_le_of_ne hy1' hy1⟩
      rw [this, measure_empty]
  have hi : IntegrableOn (fun y => 2 * Rk θ φ ψ lam y - Mid θ 𝔣) (Icc 0 1) :=
    (hR.const_mul 2).sub (integrableOn_const (by simp))
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ico,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun y => 2 * Rk θ φ ψ lam y - Mid θ 𝔣)
      (hi.mono_set Ico_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ico).mpr
        (Filter.Eventually.of_forall fun y hy => by
          show (0 : ℝ) ≤ 2 * Rk θ φ ψ lam y - Mid θ 𝔣
          linarith [S.Rk_ge hy])),
    integral_Icc_eq_integral_Ico]

theorem integral_cap :
    ∫ y in Icc 0 1, (2 * Rk θ φ ψ lam y - Mid θ 𝔣) =
      2 * (∫ t in φ..θ, rhoA θ φ ψ lam t * sin (θ - t) * Ca1 θ 𝔣 t) - Mid θ 𝔣 := by
  obtain ⟨hR, eR⟩ := S.integral_Rk
  rw [integral_sub (hR.const_mul 2) (integrableOn_const (by simp)), integral_const_mul, eR,
    setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, one_smul,
    intervalIntegral.integral_of_le S.φθ, ← integral_Icc_eq_integral_Ioc]
  congr 2
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have hu' : u ∈ Icc 0 θ := ⟨S.φpos.le.trans hu.1, hu.2⟩
  rw [abs_of_nonneg (mul_nonneg (S.rhoA_nonneg hu') (sin_sub_nonneg_of_mem S.h0 S.h1 hu'))]

/-! ### The niche -/

/-- The mirrored phase boundaries. -/
theorem countable_mbreaks : ((fun b => θ - b) '' breaks θ φ ψ).Countable :=
  (breaks_countable θ φ ψ).image _

theorem hasDerivAt_ED1 {u : ℝ} (hu : u ∉ (fun b => θ - b) '' breaks θ φ ψ) :
    HasDerivAt (ED1 θ 𝔣) ((1 - rhoA θ φ ψ lam (θ - u)) * cos u) u := by
  have hb : θ - u ∉ breaks θ φ ψ := fun h => hu ⟨θ - u, h, sub_sub_cancel θ u⟩
  have e : ED1 θ 𝔣 = fun u => Mid θ 𝔣 - EB1 θ 𝔣 (θ - u) := funext (ED1_eq S.hf)
  rw [e]
  refine (((S.hasDerivAt_EB1 hb).comp_const_sub θ u).const_sub (Mid θ 𝔣)).congr_deriv ?_
  rw [sub_sub_cancel]; ring

theorem le_xL_a1 : ED1 θ 𝔣 0 ≤ Q1 θ 𝔣 (θ - φ) := by
  rw [← S.ED1_psi]
  exact S.ED1_strictMonoOn.monotoneOn ⟨le_rfl, by linarith [S.φpos, S.φψ]⟩
    ⟨by linarith [S.φpos, S.φψ], le_rfl⟩ (by linarith [S.φpos, S.φψ])

theorem le_a2_xR : Q1 θ 𝔣 φ ≤ EB1 θ 𝔣 θ := by
  rw [S.match1]
  exact S.EB1_strictMonoOn.monotoneOn S.mem_T' ⟨S.mem_T.2, le_rfl⟩ S.θψ_le

theorem integral_niche_D :
    IntegrableOn (sigH θ φ ψ lam) (Icc (ED1 θ 𝔣 0) (Q1 θ 𝔣 (θ - φ))) ∧
      ∫ x in Icc (ED1 θ 𝔣 0) (Q1 θ 𝔣 (θ - φ)), sigH θ φ ψ lam x =
        ∫ t in (0 : ℝ)..ψ, (1 - rhoA θ φ ψ lam (θ - t)) * cos t * ED2 θ 𝔣 t := by
  have hψ : (0 : ℝ) ≤ ψ := by linarith [S.φpos, S.φψ]
  have h1 : IntervalIntegrable (fun u => rhoA θ φ ψ lam (θ - u)) volume 0 ψ := by
    have := (S.intervalIntegrable_rhoA (θ - ψ) θ).comp_sub_left θ
    rw [sub_sub_cancel, sub_self] at this
    exact this.symm
  have h2 := (intervalIntegrable_const (c := (1 : ℝ)).sub h1).mul_continuousOn
    continuous_cos.continuousOn
  have hint : IntegrableOn (fun u => |(1 - rhoA θ φ ψ lam (θ - u)) * cos u| * ED2 θ 𝔣 u)
      (Icc 0 ψ) :=
    (show IntegrableOn (fun u => |(1 - rhoA θ φ ψ lam (θ - u)) * cos u|) (Icc 0 ψ) volume from
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hψ).mp h2).abs).mul_continuousOn
      (continuous_ED2 S.hf).continuousOn isCompact_Icc
  obtain ⟨hi, he⟩ := integral_image_invFunOn_off S.countable_mbreaks
    (fun x hx => S.hasDerivAt_ED1 hx) S.ED1_strictMonoOn.injOn hint
  rw [S.image_ED1] at hi he
  have hcongr : EqOn (sigH θ φ ψ lam)
      (fun x => ED2 θ 𝔣 (Function.invFunOn (ED1 θ 𝔣) (Icc 0 ψ) x))
      (Icc (ED1 θ 𝔣 0) (Q1 θ 𝔣 (θ - φ))) := fun x hx => by
    simp only [sigH, if_pos hx.2]; rfl
  refine ⟨hi.congr_fun hcongr.symm measurableSet_Icc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Icc hcongr, he, intervalIntegral.integral_of_le hψ,
    ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have hu' : θ - u ∈ Icc (θ - ψ) θ := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [abs_of_nonneg (mul_nonneg (by linarith [S.rhoA_le_one hu'])
    (cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, pi_pos], by linarith [hu.2, S.ψθ, S.h1]⟩))]

theorem integral_niche_Q :
    IntegrableOn (sigH θ φ ψ lam) (Ioc (Q1 θ 𝔣 (θ - φ)) (Q1 θ 𝔣 φ)) ∧
      ∫ x in Ioc (Q1 θ 𝔣 (θ - φ)) (Q1 θ 𝔣 φ), sigH θ φ ψ lam x =
        ∫ t in φ..θ - φ, (Ga θ 𝔣 t * cos (θ - t) + Fa θ 𝔣 t * cos t) * Q2 θ 𝔣 t := by
  have hG := continuous_Ga (θ := θ) S.hf
  have hF := continuous_Fa (θ := θ) S.hf
  have hQ := continuous_Q2 (θ := θ) S.hf
  obtain ⟨hi, he⟩ := integral_image_invFunOn_off (S := (∅ : Set ℝ)) (g := Q2 θ 𝔣)
    (f' := fun x => -(Ga θ 𝔣 x * cos (θ - x)) - Fa θ 𝔣 x * cos x) countable_empty
    (fun x _ => hasDerivAt_Q1 S.hs.ne' S.hf x)
    (S.Q1_strictAntiOn.injOn.mono fun x hx => S.mem_core_sub hx)
    (Continuous.integrableOn_Icc (by fun_prop))
  rw [S.image_Q1] at hi he
  have hcongr : EqOn (sigH θ φ ψ lam)
      (fun x => Q2 θ 𝔣 (Function.invFunOn (Q1 θ 𝔣) (Icc φ (θ - φ)) x))
      (Ioc (Q1 θ 𝔣 (θ - φ)) (Q1 θ 𝔣 φ)) := fun x hx => by
    simp only [sigH, if_neg (not_le.mpr hx.1), if_pos hx.2]; rfl
  refine ⟨(hi.mono_set Ioc_subset_Icc_self).congr_fun hcongr.symm measurableSet_Ioc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← integral_Icc_eq_integral_Ioc, he,
    intervalIntegral.integral_of_le S.φ_lt_θφ.le, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have hu' := S.mem_core_sub hu
  have := mul_pos (S.Ga_pos hu') (cos_sub_pos_of_mem S.h0 S.h1 hu')
  have := mul_pos (S.Fa_pos hu') (cos_pos_of_mem S.h0 S.h1 hu')
  rw [abs_of_neg (by linarith)]
  ring

theorem integral_niche_B :
    IntegrableOn (sigH θ φ ψ lam) (Ioc (Q1 θ 𝔣 φ) (EB1 θ 𝔣 θ)) ∧
      ∫ x in Ioc (Q1 θ 𝔣 φ) (EB1 θ 𝔣 θ), sigH θ φ ψ lam x =
        ∫ t in θ - ψ..θ, (1 - rhoA θ φ ψ lam t) * cos (θ - t) * EB2 θ 𝔣 t := by
  have hint : IntegrableOn (fun u => |(1 - rhoA θ φ ψ lam u) * cos (θ - u)| * EB2 θ 𝔣 u)
      (Icc (θ - ψ) θ) :=
    (show IntegrableOn (fun u => |(1 - rhoA θ φ ψ lam u) * cos (θ - u)|) (Icc (θ - ψ) θ)
        volume from ((intervalIntegrable_iff_integrableOn_Icc_of_le S.θψ_le).mp
      (S.intervalIntegrable_one_sub_rhoA_mul (k := fun u => cos (θ - u)) (by fun_prop) _ _)).abs
      ).mul_continuousOn (continuous_EB2 S.hf).continuousOn isCompact_Icc
  obtain ⟨hi, he⟩ := integral_image_invFunOn_off (breaks_countable θ φ ψ)
    (fun x hx => S.hasDerivAt_EB1 hx) S.EB1_strictMonoOn.injOn hint
  rw [S.image_EB1] at hi he
  have hcongr : EqOn (sigH θ φ ψ lam)
      (fun x => EB2 θ 𝔣 (Function.invFunOn (EB1 θ 𝔣) (Icc (θ - ψ) θ) x))
      (Ioc (Q1 θ 𝔣 φ) (EB1 θ 𝔣 θ)) := fun x hx => by
    simp only [sigH, if_neg (not_le.mpr (S.a1_le_a2.trans_lt hx.1)), if_neg (not_le.mpr hx.1)]
    rfl
  refine ⟨(hi.mono_set Ioc_subset_Icc_self).congr_fun hcongr.symm measurableSet_Ioc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← integral_Icc_eq_integral_Ioc, he,
    intervalIntegral.integral_of_le S.θψ_le, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  rw [abs_of_nonneg (mul_nonneg (by linarith [S.rhoA_le_one hu])
    (cos_sub_pos_of_mem S.h0 S.h1 ⟨S.mem_T.1.trans hu.1, hu.2⟩).le)]

theorem integral_sigH :
    IntegrableOn (sigH θ φ ψ lam) (Icc (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ)) ∧
      ∫ x in Icc (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ), sigH θ φ ψ lam x =
        (∫ t in (0 : ℝ)..ψ, (1 - rhoA θ φ ψ lam (θ - t)) * cos t * ED2 θ 𝔣 t) +
        (∫ t in φ..θ - φ, (Ga θ 𝔣 t * cos (θ - t) + Fa θ 𝔣 t * cos t) * Q2 θ 𝔣 t) +
        (∫ t in θ - ψ..θ, (1 - rhoA θ φ ψ lam t) * cos (θ - t) * EB2 θ 𝔣 t) := by
  obtain ⟨hiD, heD⟩ := S.integral_niche_D
  obtain ⟨hiQ, heQ⟩ := S.integral_niche_Q
  obtain ⟨hiB, heB⟩ := S.integral_niche_B
  have hD : IntervalIntegrable (sigH θ φ ψ lam) volume (ED1 θ 𝔣 0) (Q1 θ 𝔣 (θ - φ)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.le_xL_a1).mpr hiD
  have hQ : IntervalIntegrable (sigH θ φ ψ lam) volume (Q1 θ 𝔣 (θ - φ)) (Q1 θ 𝔣 φ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le S.a1_le_a2).mpr hiQ
  have hB : IntervalIntegrable (sigH θ φ ψ lam) volume (Q1 θ 𝔣 φ) (EB1 θ 𝔣 θ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le S.le_a2_xR).mpr hiB
  have hle : ED1 θ 𝔣 0 ≤ EB1 θ 𝔣 θ := S.le_xL_a1.trans (S.a1_le_a2.trans S.le_a2_xR)
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp ((hD.trans hQ).trans hB), ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    ← intervalIntegral.integral_add_adjacent_intervals (hD.trans hQ) hB,
    ← intervalIntegral.integral_add_adjacent_intervals hD hQ,
    intervalIntegral.integral_of_le S.le_xL_a1, intervalIntegral.integral_of_le S.a1_le_a2,
    intervalIntegral.integral_of_le S.le_a2_xR, ← integral_Icc_eq_integral_Ioc, heD, heQ, heB]

theorem volume_niche (hH : FiveHeight θ φ ψ lam) :
    volume (cap θ 𝔣 \ fivePhaseSofa θ φ ψ lam) =
      ENNReal.ofReal (∫ x in Icc (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ), sigH θ φ ψ lam x) := by
  obtain ⟨hY, -⟩ := S.integral_sigH
  have hmeas : MeasurableSet (cap θ 𝔣 \ fivePhaseSofa θ φ ψ lam) :=
    (isClosed_cap θ 𝔣).measurableSet.diff (isClosed_sofaOfArm _ _).measurableSet
  rw [OnePhase.volume_eq_lintegral_vert hmeas]
  have hslice : ∀ x, volume {y : ℝ | !₂[x, y] ∈ cap θ 𝔣 \ fivePhaseSofa θ φ ψ lam} =
      (Ioo (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ)).indicator (fun x => ENNReal.ofReal (sigH θ φ ψ lam x)) x := by
    intro x
    have hmem : ∀ y : ℝ, (!₂[x, y] ∈ cap θ 𝔣 \ fivePhaseSofa θ φ ψ lam ↔
        x ∈ Ioo (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ) ∧ y ∈ Ico 0 (sigH θ φ ψ lam x)) := fun y => by
      rw [Set.mem_sdiff, S.mem_sofa_iff, ← S.mem_niche_iff hH]
      simp [cap]
    by_cases hx : x ∈ Ioo (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ)
    · rw [indicator_of_mem hx]
      have : {y : ℝ | !₂[x, y] ∈ cap θ 𝔣 \ fivePhaseSofa θ φ ψ lam} =
          Ico 0 (sigH θ φ ψ lam x) := by
        ext y; rw [mem_ofPred_eq, hmem]; exact and_iff_right hx
      rw [this, Real.volume_Ico, sub_zero]
    · rw [indicator_of_notMem hx]
      have : {y : ℝ | !₂[x, y] ∈ cap θ 𝔣 \ fivePhaseSofa θ φ ψ lam} = ∅ := by
        ext y; rw [mem_ofPred_eq, hmem]; simp [hx]
      rw [this, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal (hY.mono_set Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall fun x hx => S.sigH_nonneg hH (Ioo_subset_Icc_self hx))),
    integral_Icc_eq_integral_Ioo]

theorem integral_sigH_nonneg (hH : FiveHeight θ φ ψ lam) :
    0 ≤ ∫ x in Icc (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ), sigH θ φ ψ lam x :=
  setIntegral_nonneg measurableSet_Icc fun _ hx => S.sigH_nonneg hH hx

/-- The area of the five-phase sofa. -/
theorem volume_sofa (hH : FiveHeight θ φ ψ lam) :
    volume (fivePhaseSofa θ φ ψ lam) = ENNReal.ofReal (fivePhaseArea θ φ ψ lam) := by
  have hsub : fivePhaseSofa θ φ ψ lam ⊆ cap θ 𝔣 := fun p hp => ((S.mem_sofa_iff p).mp hp).1
  have hadd : volume (fivePhaseSofa θ φ ψ lam) + volume (cap θ 𝔣 \ fivePhaseSofa θ φ ψ lam) =
      volume (fivePhaseSofa θ φ ψ lam ∪ cap θ 𝔣) :=
    measure_add_sdiff (isClosed_sofaOfArm θ 𝔣).measurableSet.nullMeasurableSet _
  rw [union_eq_right.mpr hsub, S.volume_cap, S.volume_niche hH] at hadd
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hadd,
    ← ENNReal.ofReal_sub _ (S.integral_sigH_nonneg hH), S.integral_cap, S.integral_sigH.2,
    fivePhaseArea]

end Setup

/-- **The area of the five-phase sofa** (Theorem 10.4.1, "Value"): for `0 < θ < π / 2` and
constants with `FivePhaseSpec θ φ ψ lam`, given the height bound of Proposition A.5.1,
`|G_θ| = fivePhaseArea θ φ ψ lam`. -/
theorem volume_fivePhaseSofa {θ φ ψ lam : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2)
    (hspec : FivePhaseSpec θ φ ψ lam) (hH : FiveHeight θ φ ψ lam) :
    volume (fivePhaseSofa θ φ ψ lam) = ENNReal.ofReal (fivePhaseArea θ φ ψ lam) :=
  (⟨h0, h1, hspec⟩ : Setup θ φ ψ lam).volume_sofa hH

/-- **The five-phase sofa** (Theorem 10.4.1 with the validity conditions of Section 10.6): a
moving sofa with area `fivePhaseArea θ φ ψ lam`, given the height bound of Proposition A.5.1. -/
theorem fivePhaseSofa_spec {θ φ ψ lam : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2)
    (hspec : FivePhaseSpec θ φ ψ lam) (hH : FiveHeight θ φ ψ lam) :
    (∃ m, IsMovingSofa θ (fivePhaseSofa θ φ ψ lam) m) ∧
      volume (fivePhaseSofa θ φ ψ lam) = ENNReal.ofReal (fivePhaseArea θ φ ψ lam) :=
  ⟨fivePhaseSofa_isMovingSofa h0 h1 hspec hH, volume_fivePhaseSofa h0 h1 hspec hH⟩


end FiveSofa

end AngledSofa
