import SofaProof.AcuteMono.Root
import SofaProof.AcuteMono.AreaCont
import SofaProof.AcuteMono.Reduce
import SofaProof.AcuteMono.ClosedForms

/-!
# The five-phase area at the two ends of the acute branch

`Reduce` reduces Corollary 22.2.1 on `[φ*, π/2]` to the variation formula and to the two
one-sided limits `FiveAreaLimitLeft` and `FiveAreaLimitRight`. Here:

* **The right end** (`fiveAreaLimitRight_of`): the constants `c(θ)` are continuous at `π/2`
  from the left (`Root`), the area is jointly continuous in the angle and the constants
  (`AreaCont`), so `area5 θ → area5 (π/2)`. Gerver's sofa is the five-phase sofa at `π/2`
  (`Bridge.fivePhaseSofa_pi_div_two_eq_gerversSofa`), so the limit is its area once the area
  formula of Theorem 10.4.1 ("Value") holds at `θ = π/2` (`FiveAreaValueRight`, open).
* **The left end** (`fiveAreaLimitLeft_of`): given the limit of the cuts at `φ*`
  (`CutsTendToZero`, part of Theorem 10.5.1, open), the constant `λ` stays bounded
  (`lam_bounded`), and at `φ = ψ = 0` the area does not depend on `λ`
  (`fivePhaseArea_degenerate`), so `area5 θ → fivePhaseArea φ* 0 0 0` (`tendsto_area5_left`).
  `Degenerate` proves that this value is `A₁(φ*)` (`fiveAreaValueLeft`), which gives
  `fiveAreaLimitLeft_of_cuts`.
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory FivePhase FiveSofa

/-! ## Continuity of the area along the branch -/

/-- The point `(θ, c(θ))` of the parameter space. -/
def parOf (θ : ℝ) : Par := (θ, fivePhaseConstants θ)

theorem area5_eq (θ : ℝ) :
    area5 θ = fivePhaseArea (parOf θ).1 (parOf θ).2.1 (parOf θ).2.2.1 (parOf θ).2.2.2 := rfl

/-- The area is continuous along the branch at every `θ₀ ∈ (φ*, π/2]`, within `(φ*, π/2]`. -/
theorem continuousWithinAt_area5 {θ₀ : ℝ} (h₀ : φStar < θ₀) (h₁ : θ₀ ≤ π / 2) :
    ContinuousWithinAt area5 (Ioc φStar (π / 2)) θ₀ := by
  have hc : ContinuousWithinAt parOf (Ioc φStar (π / 2)) θ₀ :=
    continuousWithinAt_id.prodMk (continuousOn_fivePhaseConstants_Ioc θ₀ ⟨h₀, h₁⟩)
  obtain ⟨h1, h2, h3, -, -⟩ := cutRoot_cuts h₀ h₁
  have hθ₀ : 0 < θ₀ := φStar_pos'.trans h₀
  have hA := continuousAt_fivePhaseArea (q₀ := parOf θ₀) ⟨hθ₀, show θ₀ < π by linarith [pi_pos]⟩
    ⟨h1.le, by simp only [parOf, cuts] at h1 h2 h3 ⊢; linarith⟩
    ⟨by simp only [parOf, cuts] at h1 h2 h3 ⊢; linarith,
      by simp only [parOf, cuts] at h1 h2 h3 ⊢; linarith⟩
  exact hA.comp_continuousWithinAt hc

/-- The area tends to its value at `π/2` as `θ ↑ π/2`. -/
theorem tendsto_area5_right :
    Tendsto area5 (𝓝[<] (π / 2)) (𝓝 (area5 (π / 2))) := by
  have h := continuousWithinAt_area5 φStar_lt_pi_div_two' le_rfl
  have hmem : Ioc φStar (π / 2) ∈ 𝓝[<] (π / 2) :=
    mem_of_superset (Ioo_mem_nhdsLT φStar_lt_pi_div_two') Ioo_subset_Ioc_self
  exact (h.mono_of_mem_nhdsWithin hmem)

/-! ## The right end -/

/-- **Theorem 10.4.1 ("Value") at `θ = π/2`** (open obligation): the area of the five-phase
sofa at the right angle is given by the five-phase area formula. `FiveSofa.volume_fivePhaseSofa`
proves it for `θ < π/2`, given the height bound of Proposition A.5.1. -/
def FiveAreaValueRight : Prop :=
  volume (fivePhaseSofa (π / 2) (fivePhaseConstants (π / 2)).1
    (fivePhaseConstants (π / 2)).2.1 (fivePhaseConstants (π / 2)).2.2) =
    ENNReal.ofReal (area5 (π / 2))

theorem fivePhaseSofa_pi_div_two_eq :
    fivePhaseSofa (π / 2) (fivePhaseConstants (π / 2)).1
      (fivePhaseConstants (π / 2)).2.1 (fivePhaseConstants (π / 2)).2.2 =
      GerverFormula.sofa := by
  have pa : AcuteParameters :=
    ⟨phiStar_existsUnique, fun _ h₀ h₁ => existsUnique_acuteTriple h₀ h₁, admissible⟩
  rw [← G_of_lt φStar_lt_pi_div_two']
  exact Bridge.G_eq_gerverFormula pa gerverParameters

/-- Under Theorem 10.4.1 at `π/2`, the area at `π/2` is that of Gerver's sofa. -/
theorem area5_pi_div_two (hV : FiveAreaValueRight) :
    area5 (π / 2) = (volume GerverFormula.sofa).toReal := by
  have e : volume GerverFormula.sofa = ENNReal.ofReal (area5 (π / 2)) := by
    rw [← fivePhaseSofa_pi_div_two_eq]; exact hV
  have h1 := one_le_gerver
  rw [e] at h1 ⊢
  by_cases h : 0 ≤ area5 (π / 2)
  · rw [ENNReal.toReal_ofReal h]
  · rw [ENNReal.ofReal_of_nonpos (not_le.mp h).le] at h1
    simp at h1
    linarith

/-- **`FiveAreaLimitRight`** from Theorem 10.4.1 at `π/2`. -/
theorem fiveAreaLimitRight_of (hV : FiveAreaValueRight) : FiveAreaLimitRight := by
  unfold FiveAreaLimitRight
  rw [← area5_pi_div_two hV]
  exact tendsto_area5_right

/-! ## The left end -/

/-- **Theorem 10.5.1, the limit at `φ*`** (open obligation): the cuts tend to `(0, 0)` as
`θ ↓ φ*`. The paper proves it with the implicit function theorem at the origin
(Section A.3, Remark A.3.2). -/
def CutsTendToZero : Prop := Tendsto cuts (𝓝[>] φStar) (𝓝 (0, 0))

/-- The numerator of `λ = lamE`. -/
def numE (q : ℝ × ℝ × ℝ) : ℝ :=
  tan (q.1 / 2) + dE q.1 q.2.1 q.2.2 - (1 + cos q.2.1) / (2 * sin q.1)

theorem numE_phi_zero {θ ψ : ℝ} (hs : sin θ ≠ 0) : numE (θ, 0, ψ) = 0 := by
  simp only [numE, dE, sin_zero, mul_zero, add_zero, sub_zero, cos_zero, sub_self, zero_div,
    tan_half_eq hs]
  field_simp
  ring

theorem lamE_eq_numE (θ φ ψ : ℝ) : lamE θ φ ψ = numE (θ, φ, ψ) / sin φ := rfl

theorem sin_phiStar_ne : sin φStar ≠ 0 :=
  (sin_pos_of_pos_of_lt_pi φStar_pos' (by linarith [φStar_lt_pi_div_two', pi_pos])).ne'

theorem cos_phiStar_ne : cos φStar ≠ 0 :=
  (cos_pos_of_mem_Ioo ⟨by linarith [φStar_pos', pi_pos], φStar_lt_pi_div_two'⟩).ne'

theorem contDiffAt_numE : ContDiffAt ℝ ⊤ numE (φStar, 0, 0) := by
  have hs : sin (φStar, (0 : ℝ), (0 : ℝ)).1 ≠ 0 := sin_phiStar_ne
  have hc : cos (φStar, (0 : ℝ), (0 : ℝ)).1 ≠ 0 := cos_phiStar_ne
  have hm : sin ((φStar, (0 : ℝ), (0 : ℝ)).1 - (φStar, (0 : ℝ), (0 : ℝ)).2.1) -
      Bde (φStar, (0 : ℝ), (0 : ℝ)).1 (φStar, (0 : ℝ), (0 : ℝ)).2.1
        (φStar, (0 : ℝ), (0 : ℝ)).2.2 * sin (φStar, (0 : ℝ), (0 : ℝ)).2.1 ≠ 0 := by
    simpa using sin_phiStar_ne
  have hd := contDiffAt_dE hs hc hm
  have hc2 : cos ((φStar, (0 : ℝ), (0 : ℝ)).1 / 2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [φStar_pos', pi_pos],
      by simp only; linarith [φStar_lt_pi_div_two', pi_pos]⟩).ne'
  have ht : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ × ℝ => tan (q.1 / 2)) (φStar, 0, 0) := by
    have : ContDiffAt ℝ ⊤ tan ((φStar, (0 : ℝ), (0 : ℝ)).1 / 2) := contDiffAt_tan.2 hc2
    exact ContDiffAt.comp (g := Real.tan) (f := fun q : ℝ × ℝ × ℝ => q.1 / 2) _ this
      (by fun_prop)
  have h2 : 2 * sin (φStar, (0 : ℝ), (0 : ℝ)).1 ≠ 0 := mul_ne_zero two_ne_zero hs
  unfold numE; fun_prop (disch := assumption)

theorem tendsto_fst_left : Tendsto (fun θ : ℝ => θ) (𝓝[>] φStar) (𝓝 φStar) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem eventually_mem_branch : ∀ᶠ θ in 𝓝[>] φStar, θ ∈ Ioo φStar (π / 2) :=
  Ioo_mem_nhdsGT φStar_lt_pi_div_two'

/-- **`λ` stays bounded as `θ ↓ φ*`**: the numerator of `λ` vanishes on `φ = 0` and is
Lipschitz near the origin, so `|λ| ≤ K φ / sin φ`. -/
theorem lam_bounded (hT : CutsTendToZero) :
    ∃ M, ∀ᶠ θ in 𝓝[>] φStar, |(fivePhaseConstants θ).2.2| ≤ M := by
  obtain ⟨K, t, ht, hK⟩ := ((contDiffAt_numE).of_le le_top).exists_lipschitzOnWith
  have h1 : Tendsto (fun θ => (θ, (cuts θ).1, (cuts θ).2)) (𝓝[>] φStar)
      (𝓝 (φStar, (0 : ℝ), (0 : ℝ))) :=
    tendsto_fst_left.prodMk_nhds ((continuous_fst.tendsto _).comp hT |>.prodMk_nhds
      ((continuous_snd.tendsto _).comp hT))
  have h2 : Tendsto (fun θ => (θ, (0 : ℝ), (cuts θ).2)) (𝓝[>] φStar)
      (𝓝 (φStar, (0 : ℝ), (0 : ℝ))) :=
    tendsto_fst_left.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      ((continuous_snd.tendsto _).comp hT))
  refine ⟨K * (π / 2), ((h1.eventually ht).and ((h2.eventually ht).and
    eventually_mem_branch)).mono fun θ ⟨hq1, hq2, hθ⟩ => ?_⟩
  have hθ₀ : 0 < θ := φStar_pos'.trans hθ.1
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [hθ.2, pi_pos])).ne'
  have hc : cos θ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ.2⟩).ne'
  obtain ⟨c1, c2, c3, -, -⟩ := cutRoot_cuts hθ.1 hθ.2.le
  have hl : (fivePhaseConstants θ).2.2 = numE (θ, (cuts θ).1, (cuts θ).2) / sin (cuts θ).1 := by
    rw [(cutRoot_eq hθ.1 hθ.2.le (cutRoot_cuts hθ.1 hθ.2.le)).2, lamOf_eq hs hc]; rfl
  have hd := hK.dist_le_mul _ hq1 _ hq2
  rw [numE_phi_zero hs, dist_zero_right, Real.norm_eq_abs] at hd
  have hdist : dist (θ, (cuts θ).1, (cuts θ).2) (θ, (0 : ℝ), (cuts θ).2) = (cuts θ).1 := by
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos c1]
    simp [c1.le]
  rw [hdist] at hd
  have hsφ : 2 / π * (cuts θ).1 ≤ sin (cuts θ).1 :=
    mul_le_sin c1.le (by linarith [hθ.2])
  have hsφ0 : 0 < sin (cuts θ).1 := by
    have : 0 < 2 / π * (cuts θ).1 := by positivity
    linarith
  rw [hl, abs_div, abs_of_pos hsφ0, div_le_iff₀ hsφ0]
  have hK0 : (0 : ℝ) ≤ K := K.2
  calc |numE (θ, (cuts θ).1, (cuts θ).2)| ≤ K * (cuts θ).1 := hd
    _ = K * (π / 2) * (2 / π * (cuts θ).1) := by field_simp
    _ ≤ K * (π / 2) * sin (cuts θ).1 := by
      apply mul_le_mul_of_nonneg_left hsφ; positivity

/-! ### At `φ = ψ = 0` the area does not depend on `λ` -/

section Degenerate

variable {θ : ℝ} (lam : ℝ)

theorem arm_degenerate {t : ℝ} (ht : t ∈ Icc 0 θ) :
    fivePhaseArm θ 0 0 lam t = fivePhaseArm θ 0 0 0 t := by
  have hfI : fI θ lam 0 = fI θ 0 0 := by simp [fI]
  unfold fivePhaseArm
  by_cases h0 : t ≤ 0
  · have : t = 0 := le_antisymm h0 ht.1
    subst this
    simp only [le_refl, if_true, hfI]
  · rw [if_neg h0, if_neg h0, sub_zero, if_pos ht.2, if_pos ht.2, fMid, fMid, hfI]

theorem arm_degenerate_refl {x t : ℝ} (hx : x ∈ uIcc 0 t) (ht : t ∈ Icc 0 θ) :
    fivePhaseArm θ 0 0 lam (θ - x) * cos (θ - x) + fivePhaseArm θ 0 0 lam x * cos x =
      fivePhaseArm θ 0 0 0 (θ - x) * cos (θ - x) + fivePhaseArm θ 0 0 0 x * cos x ∧
    fivePhaseArm θ 0 0 lam (θ - x) * sin (θ - x) - fivePhaseArm θ 0 0 lam x * sin x =
      fivePhaseArm θ 0 0 0 (θ - x) * sin (θ - x) - fivePhaseArm θ 0 0 0 x * sin x := by
  rw [uIcc_of_le ht.1] at hx
  have h1 := arm_degenerate lam (θ := θ) (t := x) ⟨hx.1, hx.2.trans ht.2⟩
  have h2 := arm_degenerate lam (θ := θ) (t := θ - x) ⟨by linarith [hx.2, ht.2], by linarith [hx.1]⟩
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

theorem Y1_degenerate {t : ℝ} (ht : t ∈ Icc 0 θ) :
    Y1 θ (fivePhaseArm θ 0 0 lam) t = Y1 θ (fivePhaseArm θ 0 0 0) t := by
  simp only [Y1, outerCorner, PiLp.toLp_apply, Matrix.cons_val_zero]
  rw [intervalIntegral.integral_congr fun x hx => (arm_degenerate_refl lam hx ht).1]

theorem Y2_degenerate {t : ℝ} (ht : t ∈ Icc 0 θ) :
    Y2 θ (fivePhaseArm θ 0 0 lam) t = Y2 θ (fivePhaseArm θ 0 0 0) t := by
  simp only [Y2, outerCorner, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [intervalIntegral.integral_congr fun x hx => (arm_degenerate_refl lam hx ht).2]

theorem rhoA_degenerate {t : ℝ} (ht : t ∈ Icc 0 θ) :
    rhoA θ 0 0 lam t = rhoA θ 0 0 0 t := by
  have h := arm_degenerate lam (θ := θ) (t := θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  unfold rhoA Ga
  rw [h]

/-- **At `φ = ψ = 0` the five-phase area does not depend on `λ`**: on `[0, θ]` the arm is
`fMid θ 0 λ`, whose initial value `fI θ λ 0 = 1/s` does not involve `λ`. -/
theorem fivePhaseArea_degenerate (hθ : 0 ≤ θ) :
    fivePhaseArea θ 0 0 lam = fivePhaseArea θ 0 0 0 := by
  have hI1 : ∫ t in (0 : ℝ)..θ, rhoA θ 0 0 lam t * sin (θ - t) * Ca1 θ (fivePhaseArm θ 0 0 lam) t =
      ∫ t in (0 : ℝ)..θ, rhoA θ 0 0 0 t * sin (θ - t) * Ca1 θ (fivePhaseArm θ 0 0 0) t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hθ] at ht
    simp only [Ca1, rhoA_degenerate lam ht, Y1_degenerate lam ht, arm_degenerate lam ht]
  have hM : Mid θ (fivePhaseArm θ 0 0 lam) = Mid θ (fivePhaseArm θ 0 0 0) := by
    unfold Mid
    rw [Y1_degenerate lam ⟨le_rfl, hθ⟩, Y1_degenerate lam ⟨hθ, le_rfl⟩]
  have hI3 : ∫ t in (0 : ℝ)..θ - 0, (Ga θ (fivePhaseArm θ 0 0 lam) t * cos (θ - t) +
        Fa θ (fivePhaseArm θ 0 0 lam) t * cos t) * Q2 θ (fivePhaseArm θ 0 0 lam) t =
      ∫ t in (0 : ℝ)..θ - 0, (Ga θ (fivePhaseArm θ 0 0 0) t * cos (θ - t) +
        Fa θ (fivePhaseArm θ 0 0 0) t * cos t) * Q2 θ (fivePhaseArm θ 0 0 0) t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [sub_zero, uIcc_of_le hθ] at ht
    have h := arm_degenerate lam (θ := θ) (t := θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simp only [Ga, Fa, Q2, h, arm_degenerate lam ht, Y2_degenerate lam ht]
  unfold fivePhaseArea
  rw [hI1, hM, hI3]
  simp only [sub_zero, intervalIntegral.integral_same]

end Degenerate

/-! ### The limit of the area at `φ*` -/

theorem eq_of_mapClusterPt_of_tendsto {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {l : Filter ι} {u : ι → X} {g : X → Y} {x : X} {y : Y} (hg : Continuous g)
    (hx : MapClusterPt x l u) (ht : Tendsto (g ∘ u) l (𝓝 y)) : g x = y :=
  eq_of_nhds_neBot (ClusterPt.mono (hx.continuousAt_comp hg.continuousAt) ht)

/-- **The area tends to its degenerate value as `θ ↓ φ*`**, given the limit of the cuts: the
parameters `(θ, c(θ))` stay in a compact set (`lam_bounded`), every cluster point is
`(φ*, 0, 0, λ*)`, where the area is continuous (`continuousAt_fivePhaseArea`) with the value
`fivePhaseArea φ* 0 0 0` (`fivePhaseArea_degenerate`). -/
theorem tendsto_area5_left (hT : CutsTendToZero) :
    Tendsto area5 (𝓝[>] φStar) (𝓝 (fivePhaseArea φStar 0 0 0)) := by
  obtain ⟨M, hM⟩ := lam_bounded hT
  obtain ⟨Z, hZ⟩ : ∃ Z : Set Par, Z = {x | x.1 = φStar ∧ x.2.1 = 0 ∧ x.2.2.1 = 0} := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ Kc : Set Par,
      Kc = Icc (φStar - 1) (φStar + 1) ×ˢ (Icc (-1) 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-M) M)) := ⟨_, rfl⟩
  have hKcc : IsCompact Kc := hKc ▸
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hg : Tendsto (fun θ => ((parOf θ).1, (parOf θ).2.1, (parOf θ).2.2.1)) (𝓝[>] φStar)
      (𝓝 (φStar, (0 : ℝ), (0 : ℝ))) :=
    tendsto_fst_left.prodMk_nhds ((continuous_fst.tendsto _).comp hT |>.prodMk_nhds
      ((continuous_snd.tendsto _).comp hT))
  have hmem : ∀ᶠ θ in 𝓝[>] φStar, parOf θ ∈ Kc := by
    have hU : Icc (φStar - 1) (φStar + 1) ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∈
        𝓝 (φStar, (0 : ℝ), (0 : ℝ)) :=
      prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
        (prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
          (Icc_mem_nhds (by norm_num) (by norm_num)))
    filter_upwards [hg.eventually hU, hM] with θ h1 h2
    rw [hKc]
    exact ⟨h1.1, h1.2.1, h1.2.2, abs_le.mp h2⟩
  have hcl : ∀ x ∈ Kc, MapClusterPt x (𝓝[>] φStar) parOf → x ∈ Z := by
    intro x _ hx
    have := eq_of_mapClusterPt_of_tendsto (g := fun x : Par => (x.1, x.2.1, x.2.2.1))
      (by fun_prop) hx hg
    rw [hZ]
    exact ⟨congrArg Prod.fst this, congrArg (fun p => p.2.1) this,
      congrArg (fun p => p.2.2) this⟩
  have hq : Tendsto parOf (𝓝[>] φStar) (𝓝ˢ Z) := hKcc.tendsto_nhdsSet_of_mapClusterPt hmem hcl
  have hΦ : Tendsto (fun q : Par => fivePhaseArea q.1 q.2.1 q.2.2.1 q.2.2.2) (𝓝ˢ Z)
      (𝓝 (fivePhaseArea φStar 0 0 0)) := by
    rw [tendsto_iff_comap]
    refine nhdsSet_le.mpr fun x hx => ?_
    rw [hZ] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    have hφ := φStar_pos'
    have hc := continuousAt_fivePhaseArea (q₀ := x)
      ⟨by rw [h1]; exact hφ, by rw [h1]; linarith [φStar_lt_pi_div_two', pi_pos]⟩
      ⟨by rw [h2], by rw [h2, h1]; exact hφ.le⟩ ⟨by rw [h3], by rw [h3, h1]; exact hφ.le⟩
    have hv : fivePhaseArea x.1 x.2.1 x.2.2.1 x.2.2.2 = fivePhaseArea φStar 0 0 0 := by
      rw [h1, h2, h3]; exact fivePhaseArea_degenerate _ hφ.le
    have := hc.tendsto
    rw [hv] at this
    exact tendsto_iff_comap.mp this
  exact (hΦ.comp hq).congr fun θ => (area5_eq θ).symm

/-- **The degenerate five-phase area at `φ*` is the one-phase area** (proof of
Corollary 22.2.1: "as `θ ↓ φ*` the cuts and the displacement tend to zero"). At `φ = ψ = 0`
the five-phase arm on `[0, θ]` is the one-phase arm. Proved in `Degenerate`
(`fiveAreaValueLeft`). -/
def FiveAreaValueLeft : Prop := fivePhaseArea φStar 0 0 0 = A₁ φStar

/-- **`FiveAreaLimitLeft`** from the limit of the cuts (Theorem 10.5.1) and the value of the
degenerate area. -/
theorem fiveAreaLimitLeft_of (hT : CutsTendToZero) (hV : FiveAreaValueLeft) :
    FiveAreaLimitLeft := by
  unfold FiveAreaLimitLeft
  rw [← hV]
  exact tendsto_area5_left hT

end AngledSofa.AcuteMono
