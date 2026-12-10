import SofaProof.Obtuse.PatternI.S1931Tails

/-!
# The value of the reference triple (Lemma 19.3.3(c), Section 19.3.1)

Under the tail hypotheses `TailD θ φ ψ f ρ E` (`S1931Tails.lean`), write `χ = θ − φ`,
`K = capOf θ (sofaOfArm θ f)`, `B = B_K`, `D = D_K`. The two junction segments of `Q_θ` are
points (`Y_B = q(φ)`, `Y_D = q(χ)`), so
`Q_θ(K, B, D) = |K| + J(d_D) − J(q|_I) + J(b_B)`.

* `arcJ_D_eq`, `arcJ_B_eq'`: from the tail length measures, `J(d_D) = ½ ∫_0^ψ E_D × E_D'` and
  `J(b_B) = ½ ∫_{θ−ψ}^θ E_B × E_B'`; by the reflection `E_B(x) = σ(E_D(θ − x))` the latter is
  an integral over `[0, ψ]`.
* `curveJ_eq`: `J(q|_I) = ½ ∫_I q × q'` with `q' = G v_α + F v_β`.
* `jsum_eq`: the Green step. Integrating by parts and folding the core at `θ/2` by the
  symmetry `q(θ − t) = σ(q(t))`, `J(d_D) − J(q|_I) + J(b_B) = −2N`, where
  `N = ∫_0^ψ (1 − ρ) sin t (M/2 − E_{D,1}) dt + ∫_{θ/2}^χ (−q₂') (M/2 − q₁) dt` (`nicheN`) is
  `∫ (M/2 − x) dy` over the left half of the niche boundary, i.e. half the area of the niche
  `N(K) ∩ {p₂ > 0}` (in the paper: (G4) of Proposition 19.3.2).
* `refValue`: if `|K| = 2C` and `|S| = 2C − 2N` (the horizontal slice formulas of the cap and of
  the sofa, Proposition 13.3.5), then `Q_θ(K*, B, D) = G(θ)`, i.e. `RefValue θ`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.FiveSofa (aval bval InCap Y1 Y2 Q1 Q2 Ca1 Ca2 Cb1 Cb2 Mid Fa Ga ED1 ED2
  EB1 EB2)
open scoped RealInnerProductSpace Interval ENNReal

/-- The niche integral: `∫ (M/2 − x) dy` along the left half of the niche boundary, the
`D`-tail `E_D|_{[0, ψ]}` and the half `q|_{[θ/2, χ]}` of the core. -/
def nicheN (θ φ ψ : ℝ) (f ρ : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..ψ, (1 - ρ t) * sin t * (Mid θ f / 2 - ED1 θ f t)) +
    ∫ t in (θ / 2)..(θ - φ),
      -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t)

namespace TailD

variable {θ φ ψ : ℝ} {f ρ : ℝ → ℝ} {E : Set ℝ} (H : TailD θ φ ψ f ρ E)
include H

set_option linter.unusedSectionVars false

local notation "𝒦" => capOf θ (sofaOfArm θ f)

local notation "𝔇" => Dcut θ φ (capOf θ (sofaOfArm θ f))

local notation "𝔅" => Bcut θ φ (capOf θ (sofaOfArm θ f))

/-! ## The arcs -/

/-- `J(d_D) = ½ ∫_0^ψ (1 − ρ) (−E_D · u_β) dt`. -/
theorem arcJ_D_eq :
    arcJ 𝔇 (3 * π / 2) (be (θ - φ) + π) =
      (1 / 2) * ∫ t in (0 : ℝ)..ψ, (1 - ρ t) * -(-(ED1 θ f t * sin t) + ED2 θ f t * cos t) := by
  set c := π + π / 2 with hc
  have e1 : 3 * π / 2 = 0 + c := by simp only [hc]; ring
  have e2 : be (θ - φ) + π = (θ - φ) + c := by simp only [be, hc]; ring
  have e3 : brSigD θ φ 𝔇 = ((sigmaK 𝔇).map (fun x => x - c)).restrict (Ioo 0 (θ - φ)) := by
    unfold brSigD
    rw [show (fun ψ' : ℝ => ψ' - π - π / 2) = (fun x => x - c) from
      funext fun x => by simp only [hc]; ring]
  have hm : Measurable fun t => ENNReal.ofReal (1 - ρ t) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub H.dens.meas)
  unfold arcJ
  rw [e1, e2, setIntegral_Ioo_eq_integral_map_restrict, ← e3, H.brSigD_Dcut,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le H.hψ0.le, integral_Ioc_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hρ : 0 ≤ 1 - ρ t := by linarith [H.le_one t ht]
  have hbe : t + c = be t + π := by simp only [be, hc]; ring
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal hρ, hbe, H.supportFn_Dcut ⟨ht.1.le, by linarith [ht.2, H.hψχ]⟩,
    min_eq_left ht.2.le]

/-- `J(b_B) = ½ ∫_{θ−ψ}^θ (1 − ρ(θ − t)) (−E_B · u_α) dt`. -/
theorem arcJ_B_eq :
    arcJ 𝔅 (al θ φ + π) (3 * π / 2) =
      (1 / 2) * ∫ t in (θ - ψ)..θ, (1 - ρ (θ - t)) *
        -(EB1 θ f t * sin (θ - t) + EB2 θ f t * cos (θ - t)) := by
  set c := π + (π / 2 - θ) with hc
  have e1 : al θ φ + π = φ + c := by simp only [al, hc]; ring
  have e2 : 3 * π / 2 = θ + c := by simp only [hc]; ring
  have e3 : brSigB θ φ 𝔅 = ((sigmaK 𝔅).map (fun x => x - c)).restrict (Ioo φ θ) := by
    unfold brSigB
    rw [show (fun ψ' : ℝ => ψ' - π - (π / 2 - θ)) = (fun x => x - c) from
      funext fun x => by simp only [hc]; ring]
  have hm : Measurable fun t => ENNReal.ofReal (1 - ρ (θ - t)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.sub (H.dens.meas.comp (measurable_const.sub measurable_id)))
  unfold arcJ
  rw [e1, e2, setIntegral_Ioo_eq_integral_map_restrict, ← e3, H.brSigB_Bcut,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by linarith [H.hψ0] : θ - ψ ≤ θ),
    integral_Ioc_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hρ : 0 ≤ 1 - ρ (θ - t) := by
    linarith [H.le_one (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  have hal : t + c = al θ t + π := by simp only [al, hc]; ring
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal hρ, hal,
    H.supportFn_Bcut ⟨by linarith [ht.1, H.φ_le_T], ht.2.le⟩, max_eq_left ht.1.le]

/-- `J(b_B)` as an integral over the `D`-tail, by the reflection `E_B(x) = σ(E_D(θ − x))`. -/
theorem arcJ_B_eq' :
    arcJ 𝔅 (al θ φ + π) (3 * π / 2) =
      (1 / 2) * ∫ s in (0 : ℝ)..ψ, (1 - ρ s) *
        -((Mid θ f - ED1 θ f s) * sin s + ED2 θ f s * cos s) := by
  rw [H.arcJ_B_eq]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left
    (fun s => (1 - ρ s) * -((Mid θ f - ED1 θ f s) * sin s + ED2 θ f s * cos s))
    (a := θ - ψ) (b := θ) θ
  simp only [sub_self, sub_sub_cancel] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [H.EB1_eq, H.EB2_eq]

/-! ## The core -/

/-- `J(q|_I) = ½ ∫_I q × q'`, `q' = G v_α + F v_β`. -/
theorem curveJ_eq (hφm : φ ≤ θ - φ) :
    Acute.curveJ (innerC θ 𝒦) φ (θ - φ) =
      (1 / 2) * ∫ t in φ..(θ - φ),
        (Q1 θ f t * (Ga θ f t * sin (θ - t) - Fa θ f t * sin t) -
          Q2 θ f t * (-(Ga θ f t * cos (θ - t)) - Fa θ f t * cos t)) := by
  unfold Acute.curveJ
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ θ - φ := by
    rw [ae_iff]; simp
  filter_upwards [hne] with t hne ht
  rw [uIoc_of_le hφm] at ht
  have ht' : t ∈ Ioo 0 θ :=
    ⟨by linarith [ht.1, H.hφ0], lt_of_lt_of_le (lt_of_le_of_ne ht.2 hne) (by linarith [H.hφ0])⟩
  have hd : HasDerivAt (innerC θ 𝒦)
      (FiveSofa.pt (-(Ga θ f t * cos (θ - t)) - Fa θ f t * cos t)
        (Ga θ f t * sin (θ - t) - Fa θ f t * sin t)) t := by
    refine (FiveSofa.hasDerivAt_pt (FiveSofa.hasDerivAt_Q1 H.hs.ne' H.hf t)
      (FiveSofa.hasDerivAt_Q2 H.hs.ne' H.hf t)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht'.1 ht'.2] with s hs
    exact H.A.innerC_K hs
  rw [hd.deriv, H.A.innerC_K (Ioo_subset_Icc_self ht')]
  change Acute.cross (FiveSofa.pt _ _) (FiveSofa.pt _ _) = _
  rw [FiveSofa.cross_pt]

/-! ## The Green step -/

theorem ii_one_sub_rho (a b : ℝ) : IntervalIntegrable (fun t => 1 - ρ t) volume a b :=
  intervalIntegrable_const.sub (H.dens.integ a b)

/-- The `D`-tail by the fundamental theorem of calculus. -/
theorem tail_ftc :
    ∫ t in (0 : ℝ)..ψ, (1 - ρ t) *
        (-(cos t * ED2 θ f t + sin t * ED1 θ f t) + Mid θ f / 2 * sin t) =
      -(ED1 θ f ψ * ED2 θ f ψ) + Mid θ f / 2 * ED2 θ f ψ := by
  have hc1 := FiveSofa.continuous_ED1 (θ := θ) H.hf
  have hc2 := FiveSofa.continuous_ED2 (θ := θ) H.hf
  have hi : IntervalIntegrable (fun t => (1 - ρ t) *
      (-(cos t * ED2 θ f t + sin t * ED1 θ f t) + Mid θ f / 2 * sin t)) volume 0 ψ :=
    (H.ii_one_sub_rho 0 ψ).mul_continuousOn (by fun_prop)
  have h := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => -(ED1 θ f t * ED2 θ f t) + Mid θ f / 2 * ED2 θ f t) _ H.hψ0.le H.dens.countable
    (by fun_prop) (fun t ht => ?_) hi
  · rw [h]
    simp only [FiveSofa.ED2_zero_gen, mul_zero, neg_zero, add_zero, sub_zero]
  · have ht0 : t ∈ Ioo 0 θ := ⟨ht.1.1, by linarith [ht.1.2, H.hψχ, H.hφ0]⟩
    have d1 := H.hasDerivAt_ED1 ht0 ht.2
    have d2 := H.hasDerivAt_ED2 ht0 ht.2
    exact ((d1.mul d2).neg.add (d2.const_mul _)).congr_deriv (by ring)

/-- The two tails: `J(d_D) + J(b_B) + 2 N_tail = −E_{D,1}(ψ) E_{D,2}(ψ) + (M/2) E_{D,2}(ψ)`. -/
theorem tails_sum :
    arcJ 𝔇 (3 * π / 2) (be (θ - φ) + π) + arcJ 𝔅 (al θ φ + π) (3 * π / 2) +
        2 * ∫ t in (0 : ℝ)..ψ, (1 - ρ t) * sin t * (Mid θ f / 2 - ED1 θ f t) =
      -(ED1 θ f ψ * ED2 θ f ψ) + Mid θ f / 2 * ED2 θ f ψ := by
  have hc1 := FiveSofa.continuous_ED1 (θ := θ) H.hf
  have hc2 := FiveSofa.continuous_ED2 (θ := θ) H.hf
  have hI := H.ii_one_sub_rho 0 ψ
  have i1 : IntervalIntegrable (fun t => (1 - ρ t) *
      -(-(ED1 θ f t * sin t) + ED2 θ f t * cos t)) volume 0 ψ :=
    hI.mul_continuousOn (by fun_prop)
  have i2 : IntervalIntegrable (fun t => (1 - ρ t) *
      -((Mid θ f - ED1 θ f t) * sin t + ED2 θ f t * cos t)) volume 0 ψ :=
    hI.mul_continuousOn (by fun_prop)
  have i3 : IntervalIntegrable (fun t => (1 - ρ t) * sin t * (Mid θ f / 2 - ED1 θ f t))
      volume 0 ψ :=
    (hI.mul_continuousOn continuous_sin.continuousOn).mul_continuousOn (by fun_prop)
  rw [H.arcJ_D_eq, H.arcJ_B_eq', ← H.tail_ftc, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
    ← intervalIntegral.integral_add ((i1.const_mul _).add (i2.const_mul _)) (i3.const_mul _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

/-- The fold of the core at `θ/2`: `∫_φ^χ q₁ q₂' = 2 N_core`. -/
theorem core_fold :
    ∫ t in φ..(θ - φ), Q1 θ f t * (Ga θ f t * sin (θ - t) - Fa θ f t * sin t) =
      2 * ∫ t in (θ / 2)..(θ - φ),
        -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t) := by
  have hG := FiveSofa.continuous_Ga (θ := θ) H.hf
  have hF := FiveSofa.continuous_Fa (θ := θ) H.hf
  have hQ1 := FiveSofa.continuous_Q1 (θ := θ) H.hf
  set P : ℝ → ℝ := fun t => Ga θ f t * sin (θ - t) - Fa θ f t * sin t with hP
  have hPc : Continuous P := by simp only [hP]; fun_prop
  have hPs : ∀ s, P (θ - s) = -P s := fun s => by
    simp only [hP, FiveSofa.Ga_eq, sub_sub_cancel]; ring
  have hQs : ∀ s, Q1 θ f (θ - s) = Mid θ f - Q1 θ f s := FiveSofa.Q1_sub H.hs.ne' H.hf
  have hsym : ∫ t in φ..θ / 2, Q1 θ f t * P t =
      ∫ s in (θ / 2)..(θ - φ), (Mid θ f - Q1 θ f s) * -P s := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun s => (Mid θ f - Q1 θ f s) * -P s) (a := φ) (b := θ / 2) θ
    rw [show θ - θ / 2 = θ / 2 by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hPs, hQs, neg_neg, sub_sub_cancel]
  have hc : ∀ a b, IntervalIntegrable (fun t => Q1 θ f t * P t) volume a b := fun a b =>
    (hQ1.mul hPc).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc φ (θ / 2)) (hc (θ / 2) (θ - φ)),
    hsym, ← intervalIntegral.integral_add ((by fun_prop : Continuous fun s =>
      (Mid θ f - Q1 θ f s) * -P s).intervalIntegrable _ _) (hc _ _),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

/-- The core: `J(q|_I) = 2 N_core − ½ [q₁ q₂]_φ^χ`. -/
theorem core_eq (hφm : φ ≤ θ - φ) :
    Acute.curveJ (innerC θ 𝒦) φ (θ - φ) =
      2 * (∫ t in (θ / 2)..(θ - φ),
        -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t)) -
      (1 / 2) * (Q1 θ f (θ - φ) * Q2 θ f (θ - φ) - Q1 θ f φ * Q2 θ f φ) := by
  have hG := FiveSofa.continuous_Ga (θ := θ) H.hf
  have hF := FiveSofa.continuous_Fa (θ := θ) H.hf
  have hQ1 := FiveSofa.continuous_Q1 (θ := θ) H.hf
  have hQ2 := FiveSofa.continuous_Q2 (θ := θ) H.hf
  set P : ℝ → ℝ := fun t => Ga θ f t * sin (θ - t) - Fa θ f t * sin t with hP
  set R : ℝ → ℝ := fun t => -(Ga θ f t * cos (θ - t)) - Fa θ f t * cos t with hR
  have hPc : Continuous P := by simp only [hP]; fun_prop
  have hRc : Continuous R := by simp only [hR]; fun_prop
  have hd : ∀ t ∈ uIcc φ (θ - φ), HasDerivAt (fun t => Q1 θ f t * Q2 θ f t)
      (R t * Q2 θ f t + Q1 θ f t * P t) t := fun t _ =>
    (FiveSofa.hasDerivAt_Q1 H.hs.ne' H.hf t).mul (FiveSofa.hasDerivAt_Q2 H.hs.ne' H.hf t)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((hRc.mul hQ2).add (hQ1.mul hPc)).intervalIntegrable _ _)
  have hfold := H.core_fold
  rw [H.curveJ_eq hφm, ← hfold]
  have e : ∫ t in φ..(θ - φ), (Q1 θ f t * P t - Q2 θ f t * R t) =
      2 * (∫ t in φ..(θ - φ), Q1 θ f t * P t) -
        ∫ t in φ..(θ - φ), (R t * Q2 θ f t + Q1 θ f t * P t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t => 2 * (Q1 θ f t * P t)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => R t * Q2 θ f t + Q1 θ f t * P t).intervalIntegrable
        _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [e, hFTC]
  ring

/-- **The Green step**: `J(d_D) − J(q|_I) + J(b_B) = −2N`. -/
theorem jsum_eq (hφm : φ ≤ θ - φ) :
    arcJ 𝔇 (3 * π / 2) (be (θ - φ) + π) - Acute.curveJ (innerC θ 𝒦) φ (θ - φ) +
        arcJ 𝔅 (al θ φ + π) (3 * π / 2) = -(2 * nicheN θ φ ψ f ρ) := by
  have h1 := H.tails_sum
  have h2 := H.core_eq hφm
  have q1 := FiveSofa.Q1_sub H.hs.ne' H.hf φ
  have q2 := FiveSofa.Q2_sub H.hs.ne' H.hf φ
  rw [H.join1, H.join2] at h1
  unfold nicheN
  rw [h2, ← q2, show Q1 θ f φ = Mid θ f - Q1 θ f (θ - φ) by linarith]
  linarith

/-- **`RefValue θ`** for `G_θ = sofaOfArm θ f` with datum `(φ, ψ)`, from the horizontal slice
formulas `|K| = 2C` and `|S| = 2C − 2N` of the cap and the sofa. -/
theorem refValue (hG : Gobtuse θ = sofaOfArm θ f) (hφ : phiG θ = φ) (hφm : φ ≤ θ - φ)
    (C : ℝ) (hK : (volume 𝒦).toReal = 2 * C)
    (hS : (volume (sofaOfArm θ f)).toReal = 2 * C - 2 * nicheN θ φ ψ f ρ) : RefValue θ := by
  have hKs : Kstar θ = 𝒦 := by rw [Kstar, hG]
  have hφθ := H.hφθ
  unfold RefValue QθI Gval
  simp only [Bstar, Dstar]
  rw [hKs, hφ, hG, H.vtxM_Dcut_chi, H.vtxP_Bcut_phi,
    H.A.innerC_K ⟨by linarith, by linarith [H.hφ0]⟩, H.A.innerC_K ⟨H.hφ0, hφθ.le⟩]
  change _ + _ + Acute.segJ (FiveSofa.pt _ _) (FiveSofa.pt _ _) - _ +
    Acute.segJ (FiveSofa.pt _ _) (FiveSofa.pt _ _) + _ = _
  rw [FiveSofa.segJ_self, FiveSofa.segJ_self, hK, hS]
  have := H.jsum_eq hφm
  linarith

end TailD

end AngledSofa.Obtuse.PatternI
