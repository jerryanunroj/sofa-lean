import SofaProof.ObtuseFive.LocalBranchRed
import SofaProof.ObtuseFive.SwitchRed

/-!
# The interface `ψ = θ / 2`: `InterfaceBranch` and `SwitchTransversal` (Section 16.4.3)

Section 16.4.3, "Regularity at the switch": "Both systems extend analytically across `d = L`
... The moment matrix stays invertible locally ... The two continuations have the same first
variations ... so the implicit solutions have the same tangent and cross the interface
transversally. Indeed the implicit function theorem applied to the analytic extensions gives
`d(L - M)/dk < 0` at the switch."

The Gerver system `PhiG` and the obtuse system `PhiO` are `C¹` on the whole strip, across the
interface (`RootSmooth.lean`). We isolate the content of the quoted paragraph as the named
`Prop` `InterfaceTransversal`: at every root on the interface,
* the root is also a zero of the Gerver system (the two systems agree on the interface);
* both partial Jacobians in `(φ, ψ, λ)` have nonzero determinant;
* the two implicit curves have the same `ψ`-slope, and it exceeds `1/2`, the slope of the
  interface (transversality).

From it we derive `InterfaceBranch` (the roots near an interface root form a single branch:
Gerver roots on the left, obtuse roots on the right) and, with `FiveUnique`,
`SwitchTransversal`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology AngledSofa.FivePhase

local notation "E3" => ℝ × ℝ × ℝ

/-- The `ψ`-slope at `p` of the implicit curve of `Φ = 0` through `p`: the `ψ`-component of
`-(∂_c Φ)⁻¹ ∂_θ Φ`. -/
def psiSlope (Φ : ℝ × E3 → E3) (p : ℝ × E3) : ℝ :=
  (-((partialC Φ p).inverse ((fderiv ℝ Φ p ∘L ContinuousLinearMap.inl ℝ ℝ E3) 1))).2.1

/-- **"Regularity at the switch"** (Section 16.4.3): at every root on the interface
`ψ = θ / 2` over `[π/2, θ₂)`, the root is a zero of both systems, both partial Jacobians are
invertible, and the two implicit curves have the same `ψ`-slope, which exceeds the slope `1/2`
of the interface (`d(L - M)/dk < 0`). -/
def InterfaceTransversal : Prop :=
  ∀ θ₀ ∈ Ico (π / 2) θ₂, ∀ c₀ : E3, ObtuseTypeRoot θ₀ c₀.1 c₀.2.1 c₀.2.2 → c₀.2.1 = θ₀ / 2 →
    PhiG (θ₀, c₀) = 0 ∧
    LinearMap.det (partialC PhiG (θ₀, c₀) : E3 →ₗ[ℝ] E3) ≠ 0 ∧
    LinearMap.det (partialC PhiO (θ₀, c₀) : E3 →ₗ[ℝ] E3) ≠ 0 ∧
    psiSlope PhiG (θ₀, c₀) = psiSlope PhiO (θ₀, c₀) ∧ 1 / 2 < psiSlope PhiO (θ₀, c₀)

/-! ## Generic facts -/

/-- **The implicit curve** of a `C¹` system with invertible partial Jacobian at a zero. -/
theorem implicit_curve {Φ : ℝ × E3 → E3} {θ₀ : ℝ} {c₀ : E3} (hθ₀ : θ₀ ∈ Ico (π / 2) θ₂)
    (hC : ContDiffOn ℝ 1 Φ SP) (hdet : LinearMap.det (partialC Φ (θ₀, c₀) : E3 →ₗ[ℝ] E3) ≠ 0)
    (h0 : Φ (θ₀, c₀) = 0) :
    ∃ cf : ℝ → E3, cf θ₀ = c₀ ∧
      HasDerivAt (fun θ => (cf θ).2.1 - θ / 2) (psiSlope Φ (θ₀, c₀) - 1 / 2) θ₀ ∧
      Tendsto cf (𝓝 θ₀) (𝓝 c₀) ∧
      ∃ r > 0, ∀ θ c, |θ - θ₀| < r → dist c c₀ < r → (Φ (θ, c) = 0 ↔ cf θ = c) := by
  have hSP : (θ₀, c₀) ∈ SP := Ico_sub_W hθ₀
  have hd : HasStrictFDerivAt Φ (fderiv ℝ Φ (θ₀, c₀)) (θ₀, c₀) :=
    (hC.contDiffAt (isOpen_SP.mem_nhds hSP)).hasStrictFDerivAt (by norm_num)
  have hinv := isInvertible_of_det_ne hdet
  have H := hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  have hF := hd.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  have hT := hd.tendsto_implicitFunctionOfProdDomain hinv
  set cf := hd.implicitFunctionOfProdDomain hinv
  have e0 : cf θ₀ = c₀ := H.self_of_nhds.mp rfl
  refine ⟨cf, e0, ?_, hT, ?_⟩
  · have h2 := (hF.hasFDerivAt.snd.fst).hasDerivAt
    have h3 := h2.sub ((hasDerivAt_id θ₀).div_const 2)
    exact h3
  · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp H
    refine ⟨r, hr, fun θ c h1 h2 => ?_⟩
    have hv : dist ((θ, c) : ℝ × E3) (θ₀, c₀) < r := by
      rw [Prod.dist_eq, Real.dist_eq]; exact max_lt h1 h2
    have := hball hv
    rwa [h0] at this

/-- A function with positive derivative at a zero is negative on the left and positive on the
right. -/
theorem sign_near {g : ℝ → ℝ} {d x : ℝ} (hd : 0 < d) (hg : HasDerivAt g d x) (h0 : g x = 0) :
    ∀ᶠ y in 𝓝 x, (y < x → g y < 0) ∧ (x < y → 0 < g y) := by
  have hev : ∀ᶠ y in 𝓝[≠] x, 0 < slope g x y :=
    (hasDerivAt_iff_tendsto_slope.mp hg).eventually (lt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with y hy
  constructor
  · intro hlt
    have h1 := hy hlt.ne
    rw [slope_def_field, h0, sub_zero] at h1
    have h2 : y - x < 0 := by linarith
    by_contra h
    push Not at h
    have : g y / (y - x) ≤ 0 := div_nonpos_of_nonneg_of_nonpos h h2.le
    linarith
  · intro hlt
    have h1 := hy hlt.ne'
    rw [slope_def_field, h0, sub_zero] at h1
    exact (div_pos_iff_of_pos_right (by linarith)).mp h1

/-! ## Obtuse roots with `ψ ≥ θ / 2` -/

theorem phiO_of_root {θ : ℝ} {c : E3} (hθ : θ ∈ Ico (π / 2) θ₂)
    (h : ObtuseTypeRoot θ c.1 c.2.1 c.2.2) : PhiO (θ, c) = 0 := by
  obtain ⟨φ, ψ, lam⟩ := c
  obtain ⟨hφ, hψ1, hψ2, hM⟩ := h
  have hπ : θ < π := hθ.2.trans θ₂_lt_pi'
  obtain ⟨hJ, hI, hR⟩ := (obtuseTypeMatch_iff (φ := φ) (ψ := ψ) (lam := lam) hθ.1 hπ hφ.le
    (by simp only at *; linarith) hψ1 (by simp only at *; linarith)).mp hM
  exact phiO_eq_zero_iff.mpr ⟨junctionO_iff_JOf.mp hJ, hI, hR⟩

theorem root_of_phiO {θ : ℝ} {c : E3} (hθ : θ ∈ Ico (π / 2) θ₂) (hφ : 0 < c.1)
    (hψ1 : θ / 2 ≤ c.2.1) (hψ2 : c.2.1 < θ - c.1) (h : PhiO (θ, c) = 0) :
    obtuseTriple θ c := by
  obtain ⟨φ, ψ, lam⟩ := c
  simp only at hφ hψ1 hψ2
  have hπ : θ < π := hθ.2.trans θ₂_lt_pi'
  obtain ⟨hJ, hI, hR⟩ := phiO_eq_zero_iff.mp h
  exact Or.inr ⟨hφ, hψ1, hψ2, (obtuseTypeMatch_iff (φ := φ) (ψ := ψ) (lam := lam) hθ.1 hπ hφ.le
    (by linarith) hψ1 (by linarith)).mpr ⟨junctionO_iff_JOf.mpr hJ, hI, hR⟩⟩

/-! ## The two curves at an interface root -/

/-- **The local picture at an interface root**: the Gerver curve `cG` and the obtuse curve
`cO` cross the interface with the same positive speed; near the root every root is on `cG` to
the left and on `cO` to the right (or at the root). -/
theorem interface_data (hT : InterfaceTransversal) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ico (π / 2) θ₂)
    {c₀ : E3} (hc₀ : obtuseTriple θ₀ c₀) (he : c₀.2.1 = θ₀ / 2) :
    ∃ cG cO : ℝ → E3, ∃ d > 0, cG θ₀ = c₀ ∧ cO θ₀ = c₀ ∧
      HasDerivAt (fun θ => (cG θ).2.1 - θ / 2) d θ₀ ∧
      HasDerivAt (fun θ => (cO θ).2.1 - θ / 2) d θ₀ ∧
      Tendsto cG (𝓝 θ₀) (𝓝 c₀) ∧ Tendsto cO (𝓝 θ₀) (𝓝 c₀) ∧
      ∃ r > 0, (∀ θ ∈ Ico (π / 2) θ₂, |θ - θ₀| < r → ∀ c, obtuseTriple θ c → dist c c₀ < r →
          (c = cG θ ∧ θ < θ₀) ∨ (c = cO θ ∧ θ₀ ≤ θ)) ∧
        ∀ θ ∈ Ico (π / 2) θ₂, |θ - θ₀| < r →
          (θ < θ₀ → obtuseTriple θ (cG θ)) ∧ (θ₀ ≤ θ → obtuseTriple θ (cO θ)) := by
  have hroot : ObtuseTypeRoot θ₀ c₀.1 c₀.2.1 c₀.2.2 := by
    rcases hc₀ with hc | hc
    · exact absurd he hc.2.2.1.ne
    · exact hc
  obtain ⟨hG0, hdG, hdO, hsl, hsl2⟩ := hT θ₀ hθ₀ c₀ hroot he
  have hO0 := phiO_of_root hθ₀ hroot
  obtain ⟨cG, eG, DG, tG, rG, hrG, iG⟩ := implicit_curve hθ₀ contDiffOn_PhiG hdG hG0
  obtain ⟨cO, eO, DO, tO, rO, hrO, iO⟩ := implicit_curve hθ₀ contDiffOn_PhiO hdO hO0
  rw [hsl] at DG
  have hd : 0 < psiSlope PhiO (θ₀, c₀) - 1 / 2 := by linarith
  set d := psiSlope PhiO (θ₀, c₀) - 1 / 2
  have hφ₀ : 0 < c₀.1 := hroot.1
  have hφψ₀ : c₀.1 < c₀.2.1 := by have := hroot.2.2.1; linarith
  have hψ₀ : c₀.2.1 < θ₀ - c₀.1 := hroot.2.2.1
  have Q1 := sign_near hd DG (by simp only [eG, he, sub_self])
  have Q2 := sign_near hd DO (by simp only [eO, he, sub_self])
  have Z3 : ∀ᶠ θ in 𝓝 θ₀, 0 < (cG θ).1 :=
    ((continuous_fst.tendsto _).comp tG).eventually (lt_mem_nhds hφ₀)
  have Q4 : ∀ᶠ θ in 𝓝 θ₀, 0 < (cG θ).2.1 - (cG θ).1 :=
    (((continuous_snd.fst.sub continuous_fst).tendsto c₀).comp tG).eventually
      (lt_mem_nhds (sub_pos.mpr hφψ₀))
  have Q5 : ∀ᶠ θ in 𝓝 θ₀, 0 < (cO θ).1 :=
    ((continuous_fst.tendsto _).comp tO).eventually (lt_mem_nhds hφ₀)
  have Q6 : ∀ᶠ θ in 𝓝 θ₀, 0 < θ - (cO θ).1 - (cO θ).2.1 :=
    ((tendsto_id.sub ((continuous_fst.tendsto _).comp tO)).sub
      ((continuous_snd.fst.tendsto _).comp tO)).eventually
      (lt_mem_nhds (show (0:ℝ) < θ₀ - c₀.1 - c₀.2.1 by linarith))
  have Q7 : ∀ᶠ θ in 𝓝 θ₀, dist (cG θ) c₀ < rG := tG.eventually (Metric.ball_mem_nhds c₀ hrG)
  have Q8 : ∀ᶠ θ in 𝓝 θ₀, dist (cO θ) c₀ < rO := tO.eventually (Metric.ball_mem_nhds c₀ hrO)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (Q1.and (Q2.and (Z3.and (Q4.and (Q5.and (Q6.and (Q7.and Q8)))))))
  refine ⟨cG, cO, d, hd, eG, eO, DG, DO, tG, tO, min δ (min rG rO),
    lt_min hδ (lt_min hrG hrO), ?_, ?_⟩
  · intro θ hθ hθd c hc hcd
    have hθδ : dist θ θ₀ < δ := by
      rw [Real.dist_eq]; exact lt_of_lt_of_le hθd (min_le_left _ _)
    obtain ⟨⟨F1, F1'⟩, ⟨F2, F2'⟩, -⟩ := hball hθδ
    have hθG : |θ - θ₀| < rG := lt_of_lt_of_le hθd ((min_le_right _ _).trans (min_le_left _ _))
    have hθO : |θ - θ₀| < rO := lt_of_lt_of_le hθd ((min_le_right _ _).trans (min_le_right _ _))
    have hcG : dist c c₀ < rG := lt_of_lt_of_le hcd ((min_le_right _ _).trans (min_le_left _ _))
    have hcO : dist c c₀ < rO := lt_of_lt_of_le hcd ((min_le_right _ _).trans (min_le_right _ _))
    rcases hc with h | h
    · have hz : PhiG (θ, c) = 0 :=
        (obtuseTriple_iff_G hθ ⟨h.1, h.2.1, h.2.2.1⟩).mp (Or.inl h)
      have hcθ : cG θ = c := (iG θ c hθG hcG).mp hz
      refine Or.inl ⟨hcθ.symm, ?_⟩
      have hneg : (cG θ).2.1 - θ / 2 < 0 := by rw [hcθ]; linarith [h.2.2.1]
      rcases lt_trichotomy θ θ₀ with hlt | heq | hgt
      · exact hlt
      · subst heq; rw [eG, he, sub_self] at hneg; exact absurd hneg (lt_irrefl _)
      · exact absurd (F1' hgt) (not_lt.mpr hneg.le)
    · have hz : PhiO (θ, c) = 0 := phiO_of_root hθ h
      have hcθ : cO θ = c := (iO θ c hθO hcO).mp hz
      refine Or.inr ⟨hcθ.symm, ?_⟩
      have hnn : 0 ≤ (cO θ).2.1 - θ / 2 := by rw [hcθ]; linarith [h.2.1]
      by_contra hlt
      push Not at hlt
      exact absurd (F2 hlt) (not_lt.mpr hnn)
  · intro θ hθ hθd
    have hθδ : dist θ θ₀ < δ := by
      rw [Real.dist_eq]; exact lt_of_lt_of_le hθd (min_le_left _ _)
    obtain ⟨⟨F1, -⟩, ⟨-, F2'⟩, F3, F4, F5, F6, F7, F8⟩ := hball hθδ
    have hθG : |θ - θ₀| < rG := lt_of_lt_of_le hθd ((min_le_right _ _).trans (min_le_left _ _))
    have hθO : |θ - θ₀| < rO := lt_of_lt_of_le hθd ((min_le_right _ _).trans (min_le_right _ _))
    constructor
    · intro hlt
      have hneg := F1 hlt
      exact (obtuseTriple_iff_G hθ ⟨F3, by linarith, by linarith⟩).mpr
        ((iG θ (cG θ) hθG F7).mpr rfl)
    · intro hle
      have hnn : 0 ≤ (cO θ).2.1 - θ / 2 := by
        rcases hle.lt_or_eq with hlt | heq
        · exact (F2' hlt).le
        · subst heq; rw [eO, he, sub_self]
      exact root_of_phiO hθ F5 (by linarith) (by linarith) ((iO θ (cO θ) hθO F8).mpr rfl)

/-! ## The two consequences -/

/-- **`InterfaceBranch`** from the transversality at the switch. -/
theorem interfaceBranch_of (hT : InterfaceTransversal) : InterfaceBranch := by
  intro θ₀ hθ₀ c₀ hc₀ he
  obtain ⟨cG, cO, d, -, -, -, -, -, tG, tO, r, hr, huniq, hex⟩ := interface_data hT hθ₀ hc₀ he
  refine ⟨r, hr, fun θ hθ hθd c c' hc hc' h1 h2 => ?_, fun ε hε => ?_⟩
  · rcases huniq θ hθ hθd c hc h1 with ⟨e, h⟩ | ⟨e, h⟩ <;>
      rcases huniq θ hθ hθd c' hc' h2 with ⟨e', h'⟩ | ⟨e', h'⟩
    · rw [e, e']
    · exact absurd h (not_lt.mpr h')
    · exact absurd h' (not_lt.mpr h)
    · rw [e, e']
  · filter_upwards [tG.eventually (Metric.ball_mem_nhds c₀ hε),
      tO.eventually (Metric.ball_mem_nhds c₀ hε), Metric.ball_mem_nhds θ₀ hr]
      with θ h1 h2 h3 hθ
    rw [Metric.mem_ball, Real.dist_eq] at h3
    rcases lt_or_ge θ θ₀ with h | h
    · exact ⟨cG θ, (hex θ hθ h3).1 h, h1⟩
    · exact ⟨cO θ, (hex θ hθ h3).2 h, h2⟩

/-- **`SwitchTransversal`** from the uniqueness of the root and the transversality at the
switch: the gap `ψ(θ) - θ / 2` follows the Gerver curve on the left and the obtuse curve on the
right, and both have the same positive derivative. -/
theorem switchTransversal_of (hU : FiveUnique) (hT : InterfaceTransversal) :
    SwitchTransversal := by
  intro θ₀ hθ₀ hg
  have hθ₀I : θ₀ ∈ Ico (π / 2) θ₂ := Ioo_subset_Ico_self hθ₀
  have hc₀ := root_constants hU hθ₀I
  have he : (obtuseFivePhaseConstants θ₀).2.1 = θ₀ / 2 := by unfold gap at hg; linarith
  obtain ⟨cG, cO, d, hd, eG, eO, DG, DO, -, -, r, hr, -, hex⟩ := interface_data hT hθ₀I hc₀ he
  have hnear : ∀ᶠ θ in 𝓝 θ₀, |θ - θ₀| < r ∧ θ ∈ Ioo (π / 2) θ₂ := by
    filter_upwards [Metric.ball_mem_nhds θ₀ hr, Ioo_mem_nhds hθ₀.1 hθ₀.2] with θ h1 h2
    rw [Metric.mem_ball, Real.dist_eq] at h1
    exact ⟨h1, h2⟩
  have hg0 : gap θ₀ = (cG θ₀).2.1 - θ₀ / 2 := by rw [hg, eG, he, sub_self]
  have hg0' : gap θ₀ = (cO θ₀).2.1 - θ₀ / 2 := by rw [hg, eO, he, sub_self]
  have hL : HasDerivWithinAt gap d (Iic θ₀) θ₀ := by
    refine DG.hasDerivWithinAt.congr_of_eventuallyEq ?_ hg0
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [hnear] with θ ⟨h1, h2⟩ hle
    rcases (show θ ≤ θ₀ from hle).lt_or_eq with hlt | heq
    · have hθI : θ ∈ Ico (π / 2) θ₂ := Ioo_subset_Ico_self h2
      have := eq_constants hU hθI ((hex θ hθI h1).1 hlt)
      unfold gap; rw [← this]
    · rw [heq, hg0]
  have hR : HasDerivWithinAt gap d (Ici θ₀) θ₀ := by
    refine DO.hasDerivWithinAt.congr_of_eventuallyEq ?_ hg0'
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [hnear] with θ ⟨h1, h2⟩ hle
    have hθI : θ ∈ Ico (π / 2) θ₂ := Ioo_subset_Ico_self h2
    have := eq_constants hU hθI ((hex θ hθI h1).2 hle)
    unfold gap; rw [← this]
  have := hL.union hR
  rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
  exact ⟨d, hd, this⟩

end AngledSofa.ObtuseFive
