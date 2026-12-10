import SofaProof.Acute.FiveTails

/-!
# The value step of Theorem 10.4.1: `Q_θ(K, B_K, D_K) = |K| − |N(K)|`

`fiveQValue_of : FiveTails → FiveQValue` ("Value" in the proof of Theorem 10.4.1). By the tail
identification of (S3) (`FiveTails`):

* the two connecting segments `J(Y_D, q^L)`, `J(q^R, X_B)` of `Q_θ` are degenerate
  (`segJ_self`);
* `J(d_D) = ½ ∫_0^ψ E_D × E_D'` and `J(b_B) = ½ ∫_{θ−ψ}^θ E_B × E_B'` (`arcJ_D_of`,
  `arcJ_B_of`).

The Green step: on each of the three pieces of the niche boundary (the `D`-tail, the core
`q|_I` and the `B`-tail), `½ ∫ (x y' − y x') = ½ [x y] − ∫ y x'` (`tailJ_D`, `curveJ_core`,
`tailJ_B`). The boundary terms cancel at the joins `E_D(ψ) = q(χ)`, `E_B(θ − ψ) = q(φ)`
(the matching equation) and vanish at the floor points `E_D(0)`, `E_B(θ)`. What remains is
`−∫ y dx` along the niche boundary from left to right, which is `−|N(K)|` by the slice formula
`volume_niche` / `integral_sigH` of the five-phase sofa.
-/

noncomputable section

namespace AngledSofa

open Real Set Sofa MeasureTheory Filter Topology FivePhase intervalIntegral
open scoped RealInnerProductSpace ENNReal

namespace FiveSofa

/-- A degenerate segment has `J = 0`. -/
theorem segJ_self (p : ℝ²) : Acute.segJ p p = 0 := by
  simp only [Acute.segJ, Acute.cross]; ring

/-- `J`'s cross product in coordinates. -/
theorem cross_pt (a b c d : ℝ) : Acute.cross (pt a b) (pt c d) = a * d - b * c := by
  simp only [Acute.cross, pt_zero, pt_one]

/-- A planar curve given by its coordinates is differentiable when they are. -/
theorem hasDerivAt_pt {f g : ℝ → ℝ} {a b t : ℝ} (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun s => pt (f s) (g s)) (pt a b) t := by
  have e : (fun s => pt (f s) (g s)) = fun s => f s • pt 1 0 + g s • pt 0 1 := by
    funext s
    ext i
    fin_cases i <;> simp [pt]
  rw [e]
  refine ((hf.smul_const (pt 1 0)).add (hg.smul_const (pt 0 1))).congr_deriv ?_
  ext i
  fin_cases i <;> simp [pt]

namespace RA

namespace Setup

variable {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam)
include S

set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

local notation "𝒦" => Acute.fiveCap θ φ ψ lam

/-! ## The Green step on the three pieces of the niche boundary -/

/-- The `D`-tail: `½ ∫_0^ψ E_D × E_D' = ½ q₁ q₂(χ) − ∫_0^ψ E_{D,2} E_{D,1}'`. -/
theorem tailJ_D :
    (1 / 2) * ∫ t in (0 : ℝ)..ψ, (1 - rhoA θ φ ψ lam (θ - t)) *
        -(-(ED1 θ 𝔣 t * sin t) + ED2 θ 𝔣 t * cos t) =
      (1 / 2) * (Q1 θ 𝔣 (θ - φ) * Q2 θ 𝔣 (θ - φ)) -
        ∫ t in (0 : ℝ)..ψ, (1 - rhoA θ φ ψ lam (θ - t)) * cos t * ED2 θ 𝔣 t := by
  have hc1 := continuous_ED1 (θ := θ) S.hf
  have hc2 := continuous_ED2 (θ := θ) S.hf
  have hI1 : IntervalIntegrable (fun t => 1 - rhoA θ φ ψ lam (θ - t)) volume 0 ψ :=
    intervalIntegrable_const.sub (S.intervalIntegrable_rhoA_sub 0 ψ)
  set h' : ℝ → ℝ := fun t =>
    (1 - rhoA θ φ ψ lam (θ - t)) * (cos t * ED2 θ 𝔣 t + sin t * ED1 θ 𝔣 t) with hh'
  have hd : ∀ t ∉ (fun b => θ - b) '' breaks θ φ ψ,
      HasDerivAt (fun t => ED1 θ 𝔣 t * ED2 θ 𝔣 t) (h' t) t := fun t ht =>
    ((S.hasDerivAt_ED1 ht).mul (S.hasDerivAt_ED2 ht)).congr_deriv (by simp only [hh']; ring)
  have hi' : IntervalIntegrable h' volume 0 ψ :=
    hI1.mul_continuousOn (by fun_prop)
  have hg : IntervalIntegrable (fun t => (1 - rhoA θ φ ψ lam (θ - t)) * cos t * ED2 θ 𝔣 t)
      volume 0 ψ :=
    (hI1.mul_continuousOn continuous_cos.continuousOn).mul_continuousOn hc2.continuousOn
  have hFTC := integral_eq_sub_of_deriv_off S.countable_mbreaks (hc1.mul hc2) hd hi'
  calc (1 / 2) * ∫ t in (0 : ℝ)..ψ, (1 - rhoA θ φ ψ lam (θ - t)) *
        -(-(ED1 θ 𝔣 t * sin t) + ED2 θ 𝔣 t * cos t)
      = (1 / 2) * ∫ t in (0 : ℝ)..ψ,
          (h' t - 2 * ((1 - rhoA θ φ ψ lam (θ - t)) * cos t * ED2 θ 𝔣 t)) := by
        congr 1; refine integral_congr fun t _ => ?_; simp only [hh']; ring
    _ = (1 / 2) * ((∫ t in (0 : ℝ)..ψ, h' t) -
          2 * ∫ t in (0 : ℝ)..ψ, (1 - rhoA θ φ ψ lam (θ - t)) * cos t * ED2 θ 𝔣 t) := by
        rw [integral_sub hi' (hg.const_mul 2), intervalIntegral.integral_const_mul]
    _ = _ := by
        rw [hFTC]
        simp only [Pi.mul_apply, S.ED2_zero, S.ED1_psi, S.ED2_psi, mul_zero, sub_zero]
        ring

/-- The `B`-tail: `½ ∫_{θ−ψ}^θ E_B × E_B' = −½ q₁ q₂(φ) − ∫_{θ−ψ}^θ E_{B,2} E_{B,1}'`. -/
theorem tailJ_B :
    (1 / 2) * ∫ t in (θ - ψ)..θ, (1 - rhoA θ φ ψ lam t) *
        -(EB1 θ 𝔣 t * sin (θ - t) + EB2 θ 𝔣 t * cos (θ - t)) =
      -((1 / 2) * (Q1 θ 𝔣 φ * Q2 θ 𝔣 φ)) -
        ∫ t in (θ - ψ)..θ, (1 - rhoA θ φ ψ lam t) * cos (θ - t) * EB2 θ 𝔣 t := by
  have hc1 := continuous_EB1 (θ := θ) S.hf
  have hc2 := continuous_EB2 (θ := θ) S.hf
  have hI1 : IntervalIntegrable (fun t => 1 - rhoA θ φ ψ lam t) volume (θ - ψ) θ :=
    intervalIntegrable_const.sub (S.intervalIntegrable_rhoA _ _)
  set h' : ℝ → ℝ := fun t =>
    (1 - rhoA θ φ ψ lam t) * (cos (θ - t) * EB2 θ 𝔣 t - sin (θ - t) * EB1 θ 𝔣 t) with hh'
  have hd : ∀ t ∉ breaks θ φ ψ, HasDerivAt (fun t => EB1 θ 𝔣 t * EB2 θ 𝔣 t) (h' t) t :=
    fun t ht =>
      ((S.hasDerivAt_EB1 ht).mul (S.hasDerivAt_EB2 ht)).congr_deriv (by simp only [hh']; ring)
  have hi' : IntervalIntegrable h' volume (θ - ψ) θ :=
    hI1.mul_continuousOn (by fun_prop)
  have hg : IntervalIntegrable (fun t => (1 - rhoA θ φ ψ lam t) * cos (θ - t) * EB2 θ 𝔣 t)
      volume (θ - ψ) θ :=
    (hI1.mul_continuousOn (by fun_prop)).mul_continuousOn hc2.continuousOn
  have hFTC := integral_eq_sub_of_deriv_off (breaks_countable θ φ ψ) (hc1.mul hc2) hd hi'
  calc (1 / 2) * ∫ t in (θ - ψ)..θ, (1 - rhoA θ φ ψ lam t) *
        -(EB1 θ 𝔣 t * sin (θ - t) + EB2 θ 𝔣 t * cos (θ - t))
      = (1 / 2) * ∫ t in (θ - ψ)..θ,
          (h' t - 2 * ((1 - rhoA θ φ ψ lam t) * cos (θ - t) * EB2 θ 𝔣 t)) := by
        congr 1; refine integral_congr fun t _ => ?_; simp only [hh']; ring
    _ = (1 / 2) * ((∫ t in (θ - ψ)..θ, h' t) -
          2 * ∫ t in (θ - ψ)..θ, (1 - rhoA θ φ ψ lam t) * cos (θ - t) * EB2 θ 𝔣 t) := by
        rw [integral_sub hi' (hg.const_mul 2), intervalIntegral.integral_const_mul]
    _ = _ := by
        rw [hFTC]
        simp only [Pi.mul_apply, S.EB2_self, ← S.match1, ← S.match2, mul_zero, zero_sub]
        ring

/-- The inner corner of `K` near an interior time. -/
theorem hasDerivAt_innerC {t : ℝ} (ht : t ∈ Ioo 0 θ) :
    HasDerivAt (Acute.innerC θ 𝒦)
      (pt (-(Ga θ 𝔣 t * cos (θ - t)) - Fa θ 𝔣 t * cos t)
        (Ga θ 𝔣 t * sin (θ - t) - Fa θ 𝔣 t * sin t)) t := by
  refine (hasDerivAt_pt (hasDerivAt_Q1 S.hs.ne' S.hf t)
    (hasDerivAt_Q2 S.hs.ne' S.hf t)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact S.innerC_fiveCap hs

/-- The core: `J(q|_I) = ½ [q₁ q₂]_φ^χ + ∫_I q₂ (−q₁')`. -/
theorem curveJ_core :
    Acute.curveJ (Acute.innerC θ 𝒦) φ (θ - φ) =
      (1 / 2) * (Q1 θ 𝔣 (θ - φ) * Q2 θ 𝔣 (θ - φ) - Q1 θ 𝔣 φ * Q2 θ 𝔣 φ) +
        ∫ t in φ..θ - φ, (Ga θ 𝔣 t * cos (θ - t) + Fa θ 𝔣 t * cos t) * Q2 θ 𝔣 t := by
  have hG := continuous_Ga (θ := θ) S.hf
  have hF := continuous_Fa (θ := θ) S.hf
  have hQ1 := continuous_Q1 (θ := θ) S.hf
  have hQ2 := continuous_Q2 (θ := θ) S.hf
  have hle : φ ≤ θ - φ := S.φ_lt_θφ.le
  set Q1' : ℝ → ℝ := fun t => -(Ga θ 𝔣 t * cos (θ - t)) - Fa θ 𝔣 t * cos t with hQ1'
  set Q2' : ℝ → ℝ := fun t => Ga θ 𝔣 t * sin (θ - t) - Fa θ 𝔣 t * sin t with hQ2'
  have hcross : ∫ t in φ..θ - φ, Acute.cross (Acute.innerC θ 𝒦 t) (deriv (Acute.innerC θ 𝒦) t) =
      ∫ t in φ..θ - φ, (Q1 θ 𝔣 t * Q2' t - Q2 θ 𝔣 t * Q1' t) := by
    refine integral_congr_ae ?_
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ θ - φ := by
      rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [uIoc_of_le hle] at ht
    have ht' : t ∈ Ioo 0 θ := ⟨by linarith [ht.1, S.φpos], by linarith [ht.2, S.φpos]⟩
    rw [(S.hasDerivAt_innerC ht').deriv, S.innerC_fiveCap (Ioo_subset_Icc_self ht'), cross_pt]
  have hd : ∀ t ∈ uIcc φ (θ - φ), HasDerivAt (fun t => Q1 θ 𝔣 t * Q2 θ 𝔣 t)
      (Q1' t * Q2 θ 𝔣 t + Q1 θ 𝔣 t * Q2' t) t := fun t _ =>
    (hasDerivAt_Q1 S.hs.ne' S.hf t).mul (hasDerivAt_Q2 S.hs.ne' S.hf t)
  have hc' : Continuous fun t => Q1' t * Q2 θ 𝔣 t + Q1 θ 𝔣 t * Q2' t := by
    simp only [hQ1', hQ2']; fun_prop
  have hFTC := integral_eq_sub_of_hasDerivAt hd (hc'.intervalIntegrable _ _)
  have hcg : Continuous fun t => (Ga θ 𝔣 t * cos (θ - t) + Fa θ 𝔣 t * cos t) * Q2 θ 𝔣 t := by
    fun_prop
  unfold Acute.curveJ
  rw [hcross]
  calc (1 / 2) * ∫ t in φ..θ - φ, (Q1 θ 𝔣 t * Q2' t - Q2 θ 𝔣 t * Q1' t)
      = (1 / 2) * ∫ t in φ..θ - φ, ((Q1' t * Q2 θ 𝔣 t + Q1 θ 𝔣 t * Q2' t) +
          2 * ((Ga θ 𝔣 t * cos (θ - t) + Fa θ 𝔣 t * cos t) * Q2 θ 𝔣 t)) := by
        congr 1; refine integral_congr fun t _ => ?_; simp only [hQ1', hQ2']; ring
    _ = _ := by
        rw [integral_add (hc'.intervalIntegrable _ _) ((hcg.intervalIntegrable _ _).const_mul 2),
          intervalIntegral.integral_const_mul, hFTC]
        ring

/-! ## The value -/

/-- `|N(K)| = ∫ σ_H`, the slice formula for the niche. -/
theorem volume_nicheθ_fiveCap (hH : FiveHeight θ φ ψ lam) :
    (volume (Acute.nicheθ θ θ 𝒦)).toReal =
      ∫ x in Icc (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ), sigH θ φ ψ lam x := by
  have hN : Acute.nicheθ θ θ 𝒦 = 𝒦 \ fivePhaseSofa θ φ ψ lam := by
    rw [S.fivePhaseSofa_eq, sdiff_sdiff_cancel_left (S.niche_subset hH)]
  rw [hN, show (𝒦) = cap θ 𝔣 from rfl, S.volume_niche hH,
    ENNReal.toReal_ofReal (S.integral_sigH_nonneg hH)]

/-- **The value step of Theorem 10.4.1**, from the tail data: `Q_θ(K, B_K, D_K) = A(K)`. -/
theorem qValue_of (T : Acute.FiveTailData θ φ ψ lam) (hH : FiveHeight θ φ ψ lam) :
    Acute.Qθ θ φ 𝒦 (Acute.Bcut θ φ 𝒦) (Acute.Dcut θ φ 𝒦) = Acute.areaθ θ θ 𝒦 := by
  have hD := S.tailJ_D
  have hB := S.tailJ_B
  have hQ := S.curveJ_core
  have hN := S.volume_nicheθ_fiveCap hH
  rw [(S.integral_sigH).2] at hN
  unfold Acute.Qθ Acute.areaθ
  rw [T.joinD, T.joinB, S.innerC_fiveCap ⟨by linarith [S.φ_lt_θφ, S.φpos], by linarith [S.φpos]⟩,
    S.innerC_fiveCap S.mem_φ, segJ_self, segJ_self, S.arcJ_D_of T, S.arcJ_B_of T, hD, hB, hQ, hN]
  ring

end Setup

end RA

end FiveSofa

namespace Acute

/-- **The value step of Theorem 10.4.1** ("Value" in its proof), from the tail identification
of (S3): `Q_θ(K, B_K, D_K) = |K| − |N(K)|` at every five-phase root. -/
theorem fiveQValue_of (hT : FiveTails) : FiveQValue := fun θ hθ h1 φ ψ lam hs =>
  (⟨φStar_pos'.trans hθ, h1, hs⟩ : FiveSofa.RA.Setup θ φ ψ lam).qValue_of
    (hT θ hθ h1 φ ψ lam hs) (FiveSofa.RA.fiveHeight_of_root hθ h1 hs)

end Acute

end AngledSofa
