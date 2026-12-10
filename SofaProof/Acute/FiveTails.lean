import SofaProof.Acute.FiveInjCond

/-!
# The tails of the five-phase cap ((S3) of Theorem 10.4.1)

This file isolates the part of (S3) of Theorem 10.4.1 that identifies the two tail arcs
`b_B` and `d_D` of Definition 9.5.1 for the five-phase triple `(K, B_K, D_K)` ("The boundary
in (S3)" in Section 10.6 and "Contact lengths" in the proof of Theorem 10.4.1). It is stated as
the named Prop `FiveTails` (with the per-root data `FiveTailData`):

* the joins `X_B = v⁺_B(α(φ) + π) = q(φ)` and `Y_D = v⁻_D(β(χ) + π) = q(χ)`, `χ = θ − φ`;
* the length measures of the tails, `dσ̆_B = (1 − ρ_α) 𝟙_{(θ−ψ, θ)} dt` and
  `dσ̆_D = (1 − ρ_β) 𝟙_{(0, ψ)} dt` with `ρ_β(t) = ρ_α(θ − t)`;
* the contact of the tails: on the tail, the normal `−u_{α(t)}` supports `B_K` at `E_B(t)`, and
  the normal `−u_{β(t)}` supports `D_K` at `E_D(t)`.

Everything else needed for "Contact lengths", "Balance" and "Value" is proved here and in
`FiveContactBalance.lean` and `FiveQValue.lean`. In this file:

* `sigAl_fiveCap`, `sigBe_fiveCap`: the length measure of `K` in the directions `α(t)` and
  `β(t)` has density `ρ_α` and `ρ_β` on `(0, θ)`. The faces are single points
  (`FiveInjCond.lean`), so `v⁺_K(α(t)) = c_α(t)`, and the arc-length function
  `⟪v⁺, v⟫ + ∫ h` of sofa-formal has derivative `ρ_α`, since `c_α' = ρ_α v_α`.
* `FiveTailData.contactB`, `contactD`: `a + p = 1` and `b + r = 1` almost everywhere for the
  tail measures.
* `FiveTailData.arcJ_B`, `arcJ_D`: `J(b_B) = ½ ∫_{θ−ψ}^θ (1 − ρ_α)(1 − a)` and the mirror
  statement, i.e. `J` of the tail curves `E_B`, `E_D`.
-/

noncomputable section

namespace AngledSofa

open Real Set Sofa MeasureTheory Filter Topology FivePhase
open scoped RealInnerProductSpace ENNReal

namespace Acute

/-! ## Two measure-theoretic tools -/

/-- A measure on `(c, d)` whose values on the intervals `(a, b] ⊆ (c, d)` are `∫_a^b ρ` is
`ρ dt` on `(c, d)`. -/
theorem restrict_Ioo_eq_withDensity_of_Ioc {μ : Measure ℝ} {ρ : ℝ → ℝ} {c d : ℝ}
    (hρm : Measurable ρ) (hρi : ∀ a b, IntegrableOn ρ (Ioc a b))
    (hρ0 : ∀ t ∈ Ioo c d, 0 ≤ ρ t)
    (h : ∀ a b, c < a → a < b → b < d → μ (Ioc a b) = ENNReal.ofReal (∫ t in a..b, ρ t)) :
    μ.restrict (Ioo c d) =
      (volume.restrict (Ioo c d)).withDensity (fun t => ENNReal.ofReal (ρ t)) := by
  set f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (ρ t)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp hρm
  rw [← restrict_withDensity measurableSet_Ioo]
  set ν := volume.withDensity f
  have hI : ∀ a b, c < a → b < d → μ (Ioc a b) = ν (Ioc a b) := by
    intro a b ha hb
    rcases lt_or_ge a b with hab | hab
    · rw [h a b ha hab hb, withDensity_apply _ measurableSet_Ioc,
        intervalIntegral.integral_of_le hab.le, ofReal_integral_eq_lintegral_ofReal (hρi a b)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hρ0 t ⟨ha.trans ht.1, ht.2.trans_lt hb⟩
    · rw [Ioc_eq_empty (not_lt.2 hab), measure_empty, measure_empty]
  have hfin : ∀ a b, c < a → b < d → μ (Ioc a b) ≠ ∞ := by
    intro a b ha hb
    rcases lt_or_ge a b with hab | hab
    · rw [h a b ha hab hb]; exact ENNReal.ofReal_ne_top
    · rw [Ioc_eq_empty (not_lt.2 hab), measure_empty]; exact ENNReal.zero_ne_top
  have hU : Ioo c d = ⋃ n : ℕ, Ioc (c + 1 / ((n : ℝ) + 1)) (d - 1 / ((n : ℝ) + 1)) := by
    ext x
    simp only [mem_Ioo, mem_iUnion, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 h1) (sub_pos.2 h2))
      exact ⟨n, by linarith [min_le_left (x - c) (d - x)],
        by linarith [min_le_right (x - c) (d - x)]⟩
    · rintro ⟨n, h1, h2⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      constructor <;> linarith
  rw [hU, Measure.restrict_iUnion_congr]
  intro n
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  set a := c + 1 / ((n : ℝ) + 1)
  set b := d - 1 / ((n : ℝ) + 1)
  have ha : c < a := by linarith
  have hb : b < d := by linarith
  have : IsFiniteMeasure (μ.restrict (Ioc a b)) := isFiniteMeasure_restrict.2 (hfin a b ha hb)
  refine Measure.ext_of_Ioc_finite _ _ ?_ fun a' b' _ => ?_
  · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]; exact hI a b ha hb
  · rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
      Ioc_inter_Ioc]
    exact hI _ _ (lt_sup_of_lt_right ha) (inf_lt_of_right_lt hb)

/-- An integral over `(a + c, b + c)` against `σ` as an integral against the shifted measure
restricted to `(a, b)`. -/
theorem setIntegral_Ioo_eq_integral_map_restrict (σ : Measure ℝ) (a b c : ℝ) (g : ℝ → ℝ) :
    ∫ x in Ioo (a + c) (b + c), g x ∂σ =
      ∫ t, g (t + c) ∂((σ.map (fun x => x - c)).restrict (Ioo a b)) := by
  rw [Measure.restrict_map (measurable_sub_const c) measurableSet_Ioo, preimage_sub_const_Ioo]
  have e : (fun x : ℝ => x - c) = ⇑(MeasurableEquiv.subRight c) := rfl
  rw [e, (MeasurableEquiv.subRight c).measurableEmbedding.integral_map]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  show g x = g ((x - c) + c)
  rw [sub_add_cancel]

/-! ## The tail data of (S3) -/

/-- **The tail arcs of (S3) of Theorem 10.4.1** for the five-phase triple
`(K, B_K, D_K)`, `K = fiveCap θ φ ψ lam` ("The boundary in (S3)" in Section 10.6 and
"Contact lengths" in the proof of Theorem 10.4.1):

* `joinB`, `joinD`: the tails join the core, `X_B = q(φ)` and `Y_D = q(θ − φ)`;
* `sigB`, `sigD`: the tail length measures `dσ̆_B = (1 − ρ_α) 𝟙_{(θ−ψ, θ)} dt` and
  `dσ̆_D = (1 − ρ_β) 𝟙_{(0, ψ)} dt`, `ρ_β(t) = ρ_α(θ − t)`;
* `suppB`, `suppD`: on the tails, `−u_{α(t)}` supports `B_K` at `E_B(t)` and `−u_{β(t)}`
  supports `D_K` at `E_D(t)`. -/
structure FiveTailData (θ φ ψ lam : ℝ) : Prop where
  joinB : vtxP (Bcut θ φ (fiveCap θ φ ψ lam)) (al θ φ + π) =
    FiveSofa.pt (FiveSofa.Q1 θ (fivePhaseArm θ φ ψ lam) φ)
      (FiveSofa.Q2 θ (fivePhaseArm θ φ ψ lam) φ)
  joinD : vtxM (Dcut θ φ (fiveCap θ φ ψ lam)) (be (θ - φ) + π) =
    FiveSofa.pt (FiveSofa.Q1 θ (fivePhaseArm θ φ ψ lam) (θ - φ))
      (FiveSofa.Q2 θ (fivePhaseArm θ φ ψ lam) (θ - φ))
  sigB : brSigB θ φ (Bcut θ φ (fiveCap θ φ ψ lam)) =
    (volume.restrict (Ioo (θ - ψ) θ)).withDensity
      (fun t => ENNReal.ofReal (1 - FiveSofa.rhoA θ φ ψ lam t))
  sigD : brSigD θ φ (Dcut θ φ (fiveCap θ φ ψ lam)) =
    (volume.restrict (Ioo 0 ψ)).withDensity
      (fun t => ENNReal.ofReal (1 - FiveSofa.rhoA θ φ ψ lam (θ - t)))
  suppB : ∀ t ∈ Ioo (θ - ψ) θ, supportFn (Bcut θ φ (fiveCap θ φ ψ lam)) (al θ t + π) =
    -⟪FiveSofa.pt (FiveSofa.EB1 θ (fivePhaseArm θ φ ψ lam) t)
      (FiveSofa.EB2 θ (fivePhaseArm θ φ ψ lam) t), u (al θ t)⟫
  suppD : ∀ t ∈ Ioo 0 ψ, supportFn (Dcut θ φ (fiveCap θ φ ψ lam)) (be t + π) =
    -⟪FiveSofa.pt (FiveSofa.ED1 θ (fivePhaseArm θ φ ψ lam) t)
      (FiveSofa.ED2 θ (fivePhaseArm θ φ ψ lam) t), u (be t)⟫

/-- **(S3) of Theorem 10.4.1**, the identification of the tail arcs, at every five-phase root
`φ* < θ ≤ π/2`. -/
def FiveTails : Prop :=
  ∀ θ, φStar < θ → θ ≤ π / 2 → ∀ φ ψ lam, FivePhaseSpec θ φ ψ lam → FiveTailData θ φ ψ lam

end Acute

namespace FiveSofa

namespace RA

namespace Setup

variable {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam)
include S

set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

local notation "𝒦" => Acute.fiveCap θ φ ψ lam

theorem fiveCap_nonempty : (𝒦).Nonempty := ⟨_, S.Ca_mem ⟨le_rfl, S.h0.le⟩⟩

/-! ## The length measure of `K` on the walls -/

/-- `σ_K(α((a, b])) = ∫_a^b ρ_α` for `0 ≤ a ≤ b < θ`, from the arc-length function. -/
theorem arcFn_al_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < θ) :
    arcFn 𝒦 (Acute.al θ b) - arcFn 𝒦 (Acute.al θ a) = ∫ t in a..b, rhoA θ φ ψ lam t := by
  have hh := continuous_supportFn S.isCompact_fiveCap S.fiveCap_nonempty
  set G : ℝ → ℝ := fun t => -(Ca1 θ 𝔣 t * cos (θ - t)) + Ca2 θ 𝔣 t * sin (θ - t) with hGdef
  set H : ℝ → ℝ := fun t => Ca1 θ 𝔣 t * sin (θ - t) + Ca2 θ 𝔣 t * cos (θ - t) with hHdef
  have hG : ∀ t ∈ Ico 0 θ, ⟪vtxP 𝒦 (Acute.al θ t), v (Acute.al θ t)⟫ = G t := fun t ht => by
    rw [S.vtxP_al ht, inner_eq]
    simp only [pt_zero, pt_one, Acute.v_al_zero, Acute.v_al_one, hGdef]; ring
  have hH : ∀ t ∈ Icc 0 θ, supportFn 𝒦 (Acute.al θ t) = H t := fun t ht => by
    rw [S.supportFn_al ht]; simp only [hHdef, Ca1, Ca2]; ring
  have hc1 := continuous_Ca1 (θ := θ) S.hf
  have hc2 := continuous_Ca2 (θ := θ) S.hf
  have hGc : Continuous G := by simp only [hGdef]; fun_prop
  have hHc : Continuous H := by simp only [hHdef]; fun_prop
  have hGd : ∀ t ∉ breaks θ φ ψ, HasDerivAt G (rhoA θ φ ψ lam t - H t) t := fun t ht => by
    have hsn : HasDerivAt (fun s => sin (θ - s)) (cos (θ - t) * (-1)) t :=
      ((hasDerivAt_id t).const_sub θ).sin
    have hcs : HasDerivAt (fun s => cos (θ - s)) (-sin (θ - t) * (-1)) t :=
      ((hasDerivAt_id t).const_sub θ).cos
    refine (((S.hasDerivAt_Ca1 ht).mul hcs).neg.add ((S.hasDerivAt_Ca2 ht).mul hsn)).congr_deriv ?_
    simp only [hHdef]
    linear_combination rhoA θ φ ψ lam t * sin_sq_add_cos_sq (θ - t)
  have hFTC := integral_eq_sub_of_deriv_off (breaks_countable θ φ ψ) hGc hGd
    ((S.intervalIntegrable_rhoA a b).sub (hHc.intervalIntegrable a b))
  rw [intervalIntegral.integral_sub (S.intervalIntegrable_rhoA a b)
    (hHc.intervalIntegrable a b)] at hFTC
  have hint : ∫ s in Acute.al θ a..Acute.al θ b, supportFn 𝒦 s = ∫ t in a..b, H t := by
    rw [show Acute.al θ a = a + (π / 2 - θ) from rfl, show Acute.al θ b = b + (π / 2 - θ) from rfl,
      ← intervalIntegral.integral_comp_add_right]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    exact hH t ⟨ha.trans ht.1, ht.2.trans hb.le⟩
  have hsub := intervalIntegral.integral_interval_sub_left (hh.intervalIntegrable (μ := volume) 0 (Acute.al θ b))
    (hh.intervalIntegrable (μ := volume) 0 (Acute.al θ a))
  unfold arcFn
  rw [hG b ⟨ha.trans hab, hb⟩, hG a ⟨ha, hab.trans_lt hb⟩]
  linarith

/-- `σ_K(β((a, b])) = ∫_a^b ρ_α(θ − t)` for `0 < a ≤ b ≤ θ`. -/
theorem arcFn_be_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ θ) :
    arcFn 𝒦 (Acute.be b) - arcFn 𝒦 (Acute.be a) = ∫ t in a..b, rhoA θ φ ψ lam (θ - t) := by
  have hh := continuous_supportFn S.isCompact_fiveCap S.fiveCap_nonempty
  set G : ℝ → ℝ := fun t => -(Cb1 θ 𝔣 t * cos t) - Cb2 θ 𝔣 t * sin t with hGdef
  set H : ℝ → ℝ := fun t => -(Cb1 θ 𝔣 t * sin t) + Cb2 θ 𝔣 t * cos t with hHdef
  have hG : ∀ t ∈ Ioc 0 θ, ⟪vtxP 𝒦 (Acute.be t), v (Acute.be t)⟫ = G t := fun t ht => by
    rw [S.vtxP_be ht, inner_eq]
    simp only [pt_zero, pt_one, Acute.v_be_zero, Acute.v_be_one, hGdef]; ring
  have hH : ∀ t ∈ Icc 0 θ, supportFn 𝒦 (Acute.be t) = H t := fun t ht => by
    rw [S.supportFn_be ht]; simp only [hHdef, Cb1, Cb2]; ring
  have hc1 := continuous_Cb1 (θ := θ) S.hf
  have hc2 := continuous_Cb2 (θ := θ) S.hf
  have hGc : Continuous G := by simp only [hGdef]; fun_prop
  have hHc : Continuous H := by simp only [hHdef]; fun_prop
  have hGd : ∀ t ∉ (fun b => θ - b) '' breaks θ φ ψ,
      HasDerivAt G (rhoA θ φ ψ lam (θ - t) - H t) t := fun t ht => by
    have hb' : θ - t ∉ breaks θ φ ψ := fun h => ht ⟨θ - t, h, sub_sub_cancel θ t⟩
    have e1 : Cb1 θ 𝔣 = fun u => Mid θ 𝔣 - Ca1 θ 𝔣 (θ - u) := funext (Cb1_eq S.hf)
    have e2 : Cb2 θ 𝔣 = fun u => Ca2 θ 𝔣 (θ - u) := funext (Cb2_eq S.hf)
    have d1 : HasDerivAt (Cb1 θ 𝔣) (-(rhoA θ φ ψ lam (θ - t) * cos t)) t := by
      rw [e1]
      refine (((S.hasDerivAt_Ca1 hb').comp_const_sub θ t).const_sub (Mid θ 𝔣)).congr_deriv ?_
      rw [sub_sub_cancel]; ring
    have d2 : HasDerivAt (Cb2 θ 𝔣) (-(rhoA θ φ ψ lam (θ - t) * sin t)) t := by
      rw [e2]
      refine ((S.hasDerivAt_Ca2 hb').comp_const_sub θ t).congr_deriv ?_
      rw [sub_sub_cancel]
    refine ((d1.mul (hasDerivAt_cos t)).neg.sub (d2.mul (hasDerivAt_sin t))).congr_deriv ?_
    simp only [hHdef]
    linear_combination rhoA θ φ ψ lam (θ - t) * sin_sq_add_cos_sq t
  have hFTC := integral_eq_sub_of_deriv_off S.countable_mbreaks hGc hGd
    ((S.intervalIntegrable_rhoA_sub a b).sub (hHc.intervalIntegrable a b))
  rw [intervalIntegral.integral_sub (S.intervalIntegrable_rhoA_sub a b)
    (hHc.intervalIntegrable a b)] at hFTC
  have hint : ∫ s in Acute.be a..Acute.be b, supportFn 𝒦 s = ∫ t in a..b, H t := by
    rw [show Acute.be a = a + π / 2 from rfl, show Acute.be b = b + π / 2 from rfl,
      ← intervalIntegral.integral_comp_add_right]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    exact hH t ⟨ha.le.trans ht.1, ht.2.trans hb⟩
  have hsub := intervalIntegral.integral_interval_sub_left (hh.intervalIntegrable (μ := volume) 0 (Acute.be b))
    (hh.intervalIntegrable (μ := volume) 0 (Acute.be a))
  unfold arcFn
  rw [hG b ⟨ha.trans_le hab, hb⟩, hG a ⟨ha, hab.trans hb⟩]
  linarith

/-- **The length measure of `K` on the `α`-wall**: `σ^α_K = ρ_α dt` on `(0, θ)`. -/
theorem sigAl_fiveCap :
    Acute.sigAl θ 𝒦 =
      (volume.restrict (Ioo 0 θ)).withDensity (fun t => ENNReal.ofReal (rhoA θ φ ψ lam t)) := by
  unfold Acute.sigAl
  refine Acute.restrict_Ioo_eq_withDensity_of_Ioc S.measurable_rhoA
    (fun a b => (S.intervalIntegrable_rhoA a b).def'.mono_set Ioc_subset_uIoc)
    (fun t ht => S.rhoA_nonneg (Ioo_subset_Icc_self ht)) fun a b ha hab hb => ?_
  rw [Measure.map_apply (measurable_sub_const _) measurableSet_Ioc, preimage_sub_const_Ioc,
    sigmaK_Ioc S.isCompact_fiveCap S.fiveCap_nonempty]
  exact congrArg ENNReal.ofReal (S.arcFn_al_sub ha.le hab.le hb)

/-- **The length measure of `K` on the `β`-wall**: `σ^β_K = ρ_β dt` on `(0, θ)`, with
`ρ_β(t) = ρ_α(θ − t)`. -/
theorem sigBe_fiveCap :
    Acute.sigBe θ 𝒦 =
      (volume.restrict (Ioo 0 θ)).withDensity
        (fun t => ENNReal.ofReal (rhoA θ φ ψ lam (θ - t))) := by
  unfold Acute.sigBe
  refine Acute.restrict_Ioo_eq_withDensity_of_Ioc
    (S.measurable_rhoA.comp (measurable_const.sub measurable_id))
    (fun a b => (S.intervalIntegrable_rhoA_sub a b).def'.mono_set Ioc_subset_uIoc)
    (fun t ht => S.rhoA_nonneg ⟨by linarith [ht.2], by linarith [ht.1]⟩) fun a b ha hab hb => ?_
  rw [Measure.map_apply (measurable_sub_const _) measurableSet_Ioc, preimage_sub_const_Ioc,
    sigmaK_Ioc S.isCompact_fiveCap S.fiveCap_nonempty]
  exact congrArg ENNReal.ofReal (S.arcFn_be_sub ha hab.le hb.le)

/-! ## Consequences of the tail data -/

/-- `a + p = 1` `σ̆_B`-almost everywhere. -/
theorem contactB_of (T : Acute.FiveTailData θ φ ψ lam) :
    ∀ᵐ t ∂(Acute.brSigB θ φ (Acute.Bcut θ φ 𝒦)),
      supportFn 𝒦 (Acute.al θ t) + supportFn (Acute.Bcut θ φ 𝒦) (Acute.al θ t + π) = 1 := by
  rw [T.sigB]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [T.suppB t ht, S.supportFn_al ⟨by linarith [ht.1, S.θψ_le, S.mem_T.1], ht.2.le⟩,
    Acute.inner_u_al, pt_zero, pt_one]
  simp only [EB1, EB2, Ca1, Ca2]
  linear_combination sin_sq_add_cos_sq (θ - t)

/-- `b + r = 1` `σ̆_D`-almost everywhere. -/
theorem contactD_of (T : Acute.FiveTailData θ φ ψ lam) :
    ∀ᵐ t ∂(Acute.brSigD θ φ (Acute.Dcut θ φ 𝒦)),
      supportFn 𝒦 (Acute.be t) + supportFn (Acute.Dcut θ φ 𝒦) (Acute.be t + π) = 1 := by
  rw [T.sigD]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [T.suppD t ht, S.supportFn_be ⟨ht.1.le, by linarith [ht.2, S.ψθ, S.h0]⟩,
    Acute.inner_u_be, pt_zero, pt_one]
  simp only [ED1, ED2, Cb1, Cb2]
  linear_combination sin_sq_add_cos_sq t

/-- `J(b_B) = ½ ∫_{θ−ψ}^θ (1 − ρ_α) (−E_B · u_α) dt`. -/
theorem arcJ_B_of (T : Acute.FiveTailData θ φ ψ lam) :
    Acute.arcJ (Acute.Bcut θ φ 𝒦) (Acute.al θ φ + π) (3 * π / 2) =
      (1 / 2) * ∫ t in (θ - ψ)..θ, (1 - rhoA θ φ ψ lam t) *
        -(EB1 θ 𝔣 t * sin (θ - t) + EB2 θ 𝔣 t * cos (θ - t)) := by
  set c := π + (π / 2 - θ) with hc
  have e1 : Acute.al θ φ + π = φ + c := by simp only [Acute.al, hc]; ring
  have e2 : 3 * π / 2 = θ + c := by simp only [hc]; ring
  have e3 : Acute.brSigB θ φ (Acute.Bcut θ φ 𝒦) =
      ((sigmaK (Acute.Bcut θ φ 𝒦)).map (fun x => x - c)).restrict (Ioo φ θ) := by
    unfold Acute.brSigB
    rw [show (fun ψ' : ℝ => ψ' - π - (π / 2 - θ)) = (fun x => x - c) from
      funext fun x => by simp only [hc]; ring]
  have hm : Measurable fun t => ENNReal.ofReal (1 - rhoA θ φ ψ lam t) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub S.measurable_rhoA)
  unfold Acute.arcJ
  rw [e1, e2, Acute.setIntegral_Ioo_eq_integral_map_restrict, ← e3, T.sigB,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le S.θψ_le, integral_Ioc_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hρ : 0 ≤ 1 - rhoA θ φ ψ lam t := by linarith [S.rhoA_le_one (Ioo_subset_Icc_self ht)]
  have hal : t + c = Acute.al θ t + π := by simp only [Acute.al, hc]; ring
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal hρ, hal, T.suppB t ht, Acute.inner_u_al, pt_zero, pt_one]

/-- `J(d_D) = ½ ∫_0^ψ (1 − ρ_β) (−E_D · u_β) dt`. -/
theorem arcJ_D_of (T : Acute.FiveTailData θ φ ψ lam) :
    Acute.arcJ (Acute.Dcut θ φ 𝒦) (3 * π / 2) (Acute.be (θ - φ) + π) =
      (1 / 2) * ∫ t in (0 : ℝ)..ψ, (1 - rhoA θ φ ψ lam (θ - t)) *
        -(-(ED1 θ 𝔣 t * sin t) + ED2 θ 𝔣 t * cos t) := by
  set c := π + π / 2 with hc
  have e1 : 3 * π / 2 = 0 + c := by simp only [hc]; ring
  have e2 : Acute.be (θ - φ) + π = (θ - φ) + c := by simp only [Acute.be, hc]; ring
  have e3 : Acute.brSigD θ φ (Acute.Dcut θ φ 𝒦) =
      ((sigmaK (Acute.Dcut θ φ 𝒦)).map (fun x => x - c)).restrict (Ioo 0 (θ - φ)) := by
    unfold Acute.brSigD
    rw [show (fun ψ' : ℝ => ψ' - π - π / 2) = (fun x => x - c) from
      funext fun x => by simp only [hc]; ring]
  have hm : Measurable fun t => ENNReal.ofReal (1 - rhoA θ φ ψ lam (θ - t)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.sub (S.measurable_rhoA.comp (measurable_const.sub measurable_id)))
  have hψ : (0 : ℝ) ≤ ψ := by linarith [S.φpos, S.φψ]
  unfold Acute.arcJ
  rw [e1, e2, Acute.setIntegral_Ioo_eq_integral_map_restrict, ← e3, T.sigD,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le hψ, integral_Ioc_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hρ : 0 ≤ 1 - rhoA θ φ ψ lam (θ - t) := by
    linarith [S.rhoA_le_one (x := θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  have hbe : t + c = Acute.be t + π := by simp only [Acute.be, hc]; ring
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal hρ, hbe, T.suppD t ht, Acute.inner_u_be, pt_zero, pt_one]

end Setup

end RA

end FiveSofa

end AngledSofa
