import SofaProof.Acute.PolyCap

/-!
# Arm lengths and the curvature bounds (Chapter 7, definitions)

## Main definitions

* `armFp θ K t`, `armFm θ K t`, `armGp θ K t`, `armGm θ K t`: the arm lengths `f^±(t)`,
  `g^±(t)` of Section 7.1, defined by `c^±_α(t) = y(t) − f^±(t) v_α` and
  `c^±_β(t) = y(t) + g^±(t) v_β`, with the contacts `c^±_α(t) = v^±_K(α(t))` and
  `c^±_β(t) = v^±_K(β(t))` (sofa-formal's `vtxP`, `vtxM`).
* `DensityBounds θ ω K`: the conclusions of Proposition 7.3.2.
* `CurvBounds θ ω K`: the conclusions of Proposition 7.3.2 and Theorem 7.4.3.

Throughout, the paper's `f` and `g` on `[0, ω]` are `f = f⁻ = armFm` and `g = g⁺ = armGp`:
the α-contact is unique on `[0, ω)` and the β-contact on `(0, ω]` (Proposition 7.3.2), and the
paper sets `f(ω) = f⁻(ω)`, `g(0) = g⁺(0)`. This is the convention of sofa-formal's
`IsInjectiveCap` (Baek's Definition 6.1.2).

## Main statements

* `armFp_pi_div_two` and friends: the arms reduce to sofa-formal's at `θ = π/2`.
* `armFm_sub_armFp`, `armGp_sub_armGm`: `f⁻ − f⁺ = σ_K({α(t)})` and
  `g⁺ − g⁻ = σ_K({β(t)})` (Section 7.1).
* `CurvBounds.isInjectiveCap`: at `θ = ω = π/2`, `CurvBounds` implies Baek's injectivity
  condition `IsInjectiveCap` (Baek's Definition 6.1.2).
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ## Arm lengths -/

/-- `f⁺(t) = (y(t) − c⁺_α(t)) · v_α` (Section 7.1). -/
def armFp (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := ⟪outerC θ K t - vtxP K (al θ t), v (al θ t)⟫

/-- `f⁻(t) = (y(t) − c⁻_α(t)) · v_α` (Section 7.1). -/
def armFm (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := ⟪outerC θ K t - vtxM K (al θ t), v (al θ t)⟫

/-- `g⁺(t) = (c⁺_β(t) − y(t)) · v_β` (Section 7.1). -/
def armGp (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := ⟪vtxP K (be t) - outerC θ K t, v (be t)⟫

/-- `g⁻(t) = (c⁻_β(t) − y(t)) · v_β` (Section 7.1). -/
def armGm (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ := ⟪vtxM K (be t) - outerC θ K t, v (be t)⟫

variable {θ ω : ℝ} {K : Set ℝ²}

/-- `f⁻(t) − f⁺(t) = σ_K({α(t)})` (Section 7.1). -/
theorem armFm_sub_armFp (θ : ℝ) (K : Set ℝ²) (t : ℝ) :
    armFm θ K t - armFp θ K t = edgeLength K (al θ t) := by
  rw [armFm, armFp, ← inner_sub_left]
  have : outerC θ K t - vtxM K (al θ t) - (outerC θ K t - vtxP K (al θ t)) =
      vtxP K (al θ t) - vtxM K (al θ t) := by abel
  rw [this, vtxP_sub_vtxM, inner_smul_left, real_inner_self_eq_norm_sq, norm_v]
  simp

/-- `g⁺(t) − g⁻(t) = σ_K({β(t)})` (Section 7.1). -/
theorem armGp_sub_armGm (θ : ℝ) (K : Set ℝ²) (t : ℝ) :
    armGp θ K t - armGm θ K t = edgeLength K (be t) := by
  rw [armGp, armGm, ← inner_sub_left]
  have : vtxP K (be t) - outerC θ K t - (vtxM K (be t) - outerC θ K t) =
      vtxP K (be t) - vtxM K (be t) := by abel
  rw [this, vtxP_sub_vtxM, inner_smul_left, real_inner_self_eq_norm_sq, norm_v]
  simp

theorem armFp_eq (θ : ℝ) (K : Set ℝ²) (t : ℝ) :
    armFp θ K t = ⟪outerC θ K t, v (al θ t)⟫ - edgeMax K (al θ t) := by
  rw [armFp, inner_sub_left, inner_vtxP_v]

theorem armGp_eq (θ : ℝ) (K : Set ℝ²) (t : ℝ) :
    armGp θ K t = edgeMax K (be t) - ⟪outerC θ K t, v (be t)⟫ := by
  rw [armGp, inner_sub_left, inner_vtxP_v]

/-! ## Reduction to sofa-formal at `θ = π/2` -/

theorem armFp_pi_div_two (K : Set ℝ²) (t : ℝ) : armFp (π / 2) K t = Sofa.armFp K t := by
  rw [armFp, Sofa.armFp, outerC_pi_div_two, al_pi_div_two]

theorem armFm_pi_div_two (K : Set ℝ²) (t : ℝ) : armFm (π / 2) K t = Sofa.armFm K t := by
  rw [armFm, Sofa.armFm, outerC_pi_div_two, al_pi_div_two]

theorem armGp_pi_div_two (K : Set ℝ²) (t : ℝ) : armGp (π / 2) K t = Sofa.armGp K t := by
  rw [armGp, Sofa.armGp, outerC_pi_div_two, be, v_add_pi_div_two, inner_neg_right,
    ← inner_neg_left, neg_sub]

theorem armGm_pi_div_two (K : Set ℝ²) (t : ℝ) : armGm (π / 2) K t = Sofa.armGm K t := by
  rw [armGm, Sofa.armGm, outerC_pi_div_two, be, v_add_pi_div_two, inner_neg_right,
    ← inner_neg_left, neg_sub]

theorem armFp_fun_pi_div_two (K : Set ℝ²) : armFp (π / 2) K = Sofa.armFp K :=
  funext (armFp_pi_div_two K)

theorem armFm_fun_pi_div_two (K : Set ℝ²) : armFm (π / 2) K = Sofa.armFm K :=
  funext (armFm_pi_div_two K)

theorem armGp_fun_pi_div_two (K : Set ℝ²) : armGp (π / 2) K = Sofa.armGp K :=
  funext (armGp_pi_div_two K)

theorem armGm_fun_pi_div_two (K : Set ℝ²) : armGm (π / 2) K = Sofa.armGm K :=
  funext (armGm_pi_div_two K)

/-! ## Proposition 7.3.2 and Theorem 7.4.3 -/

/-- **The conclusions of Proposition 7.3.2** for an ω-cap `K`, with `f = f⁻` and `g = g⁺`:

* `dσ^α_K = ρ_α dt` with `0 ≤ ρ_α ≤ k_θ(g⁺)` on `[0, ω)`, i.e. `σ_K` restricted to
  `α([0, ω)) = [π/2 − θ, α(ω))` is at most `k_θ(g⁺(φ − (π/2 − θ))) dφ`;
* `dσ^β_K = ρ_β dt` with `0 ≤ ρ_β ≤ k_θ(f⁻)` on `(0, ω]`, i.e. `σ_K` restricted to
  `β((0, ω]) = (π/2, β(ω)]` is at most `k_θ(f⁻(φ − π/2)) dφ`;
* `f` and `g` are absolutely continuous on `[0, ω]`, with `f(0) = g(ω) = 1/s`;
* `f' ≥ k f + m_θ(g)` and `−g' ≥ k g + m_θ(f)` almost everywhere on `(0, ω)`, `k = c/s`;
* `y_K` is `C¹` with the derivative `(g v_α + f v_β)/s` of Lemma 7.1.1. -/
structure DensityBounds (θ ω : ℝ) (K : Set ℝ²) : Prop where
  isCap : IsCapθ θ ω K
  sigma_al_le : (sigmaK K).restrict (Ico (π / 2 - θ) (al θ ω)) ≤
    (volume.restrict (Ico (π / 2 - θ) (al θ ω))).withDensity
      fun φ => ENNReal.ofReal (kθ θ (armGp θ K (φ - (π / 2 - θ))))
  sigma_be_le : (sigmaK K).restrict (Ioc (π / 2) (be ω)) ≤
    (volume.restrict (Ioc (π / 2) (be ω))).withDensity
      fun φ => ENNReal.ofReal (kθ θ (armFm θ K (φ - π / 2)))
  absCont_f : AbsolutelyContinuousOnInterval (armFm θ K) 0 ω
  absCont_g : AbsolutelyContinuousOnInterval (armGp θ K) 0 ω
  f_zero : armFm θ K 0 = 1 / sin θ
  g_end : armGp θ K ω = 1 / sin θ
  deriv_f : ∀ᵐ t ∂volume, t ∈ Ioo 0 ω →
    cos θ / sin θ * armFm θ K t + mθ θ (armGp θ K t) ≤ deriv (armFm θ K) t
  deriv_g : ∀ᵐ t ∂volume, t ∈ Ioo 0 ω →
    cos θ / sin θ * armGp θ K t + mθ θ (armFm θ K t) ≤ -deriv (armGp θ K) t
  hasDerivWithinAt_outerC : ∀ t ∈ Icc 0 ω, HasDerivWithinAt (outerC θ K)
    ((sin θ)⁻¹ • (armGp θ K t • v (al θ t) + armFm θ K t • v (be t))) (Icc 0 ω) t

/-- **The conclusions of Proposition 7.3.2 and Theorem 7.4.3** (injectivity): in addition to
`DensityBounds`, `f, g ≥ 1/s` on `[0, ω]`, `f > 1/s` on `(0, ω]` and `g > 1/s` on `[0, ω)`. -/
structure CurvBounds (θ ω : ℝ) (K : Set ℝ²) : Prop extends DensityBounds θ ω K where
  f_ge : ∀ t ∈ Icc 0 ω, 1 / sin θ ≤ armFm θ K t
  g_ge : ∀ t ∈ Icc 0 ω, 1 / sin θ ≤ armGp θ K t
  f_gt : ∀ t ∈ Ioc 0 ω, 1 / sin θ < armFm θ K t
  g_gt : ∀ t ∈ Ico 0 ω, 1 / sin θ < armGp θ K t

namespace DensityBounds

theorem sigma_al_ac (h : DensityBounds θ ω K) :
    (sigmaK K).restrict (Ico (π / 2 - θ) (al θ ω)) ≪ volume :=
  (Measure.absolutelyContinuous_of_le h.sigma_al_le).trans
    ((withDensity_absolutelyContinuous _ _).trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))

theorem sigma_be_ac (h : DensityBounds θ ω K) :
    (sigmaK K).restrict (Ioc (π / 2) (be ω)) ≪ volume :=
  (Measure.absolutelyContinuous_of_le h.sigma_be_le).trans
    ((withDensity_absolutelyContinuous _ _).trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))

/-- No atoms of `σ_K` on `α([0, ω))`: the α-contact is unique there. -/
theorem edgeLength_al (h : DensityBounds θ ω K) {t : ℝ} (ht : t ∈ Ico 0 ω) :
    edgeLength K (al θ t) = 0 := by
  have hmem : al θ t ∈ Ico (π / 2 - θ) (al θ ω) := by
    simp only [al, mem_Ico]; constructor <;> linarith [ht.1, ht.2]
  have h0 : (sigmaK K).restrict (Ico (π / 2 - θ) (al θ ω)) {al θ t} = 0 :=
    h.sigma_al_ac (Real.volume_singleton)
  rw [Measure.restrict_apply (measurableSet_singleton _),
    singleton_inter_of_mem hmem, sigmaK_singleton h.isCap.isCompact h.isCap.nonempty] at h0
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 h0)
    (edgeLength_nonneg h.isCap.isCompact h.isCap.nonempty _)

/-- No atoms of `σ_K` on `β((0, ω])`: the β-contact is unique there. -/
theorem edgeLength_be (h : DensityBounds θ ω K) {t : ℝ} (ht : t ∈ Ioc 0 ω) :
    edgeLength K (be t) = 0 := by
  have hmem : be t ∈ Ioc (π / 2) (be ω) := by
    simp only [be, mem_Ioc]; constructor <;> linarith [ht.1, ht.2]
  have h0 : (sigmaK K).restrict (Ioc (π / 2) (be ω)) {be t} = 0 :=
    h.sigma_be_ac (Real.volume_singleton)
  rw [Measure.restrict_apply (measurableSet_singleton _),
    singleton_inter_of_mem hmem, sigmaK_singleton h.isCap.isCompact h.isCap.nonempty] at h0
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 h0)
    (edgeLength_nonneg h.isCap.isCompact h.isCap.nonempty _)

theorem armFp_eq_armFm (h : DensityBounds θ ω K) {t : ℝ} (ht : t ∈ Ico 0 ω) :
    armFp θ K t = armFm θ K t := by
  have := armFm_sub_armFp θ K t
  rw [h.edgeLength_al ht] at this; linarith

theorem armGm_eq_armGp (h : DensityBounds θ ω K) {t : ℝ} (ht : t ∈ Ioc 0 ω) :
    armGm θ K t = armGp θ K t := by
  have := armGp_sub_armGm θ K t
  rw [h.edgeLength_be ht] at this; linarith

theorem continuousOn_f (h : DensityBounds θ ω K) (hω : 0 ≤ ω) :
    ContinuousOn (armFm θ K) (Icc 0 ω) := by
  simpa [uIcc_of_le hω] using h.absCont_f.continuousOn

theorem continuousOn_g (h : DensityBounds θ ω K) (hω : 0 ≤ ω) :
    ContinuousOn (armGp θ K) (Icc 0 ω) := by
  simpa [uIcc_of_le hω] using h.absCont_g.continuousOn

end DensityBounds

/-- **Sanity check at `θ = ω = π/2`.** The conclusions `CurvBounds` imply Baek's injectivity
condition (Baek's Definition 6.1.2), which sofa-formal proves for balanced maximum caps
(Baek's Theorem 6.1.1). -/
theorem CurvBounds.isInjectiveCap (h : CurvBounds (π / 2) (π / 2) K) : IsInjectiveCap K where
  isCap := isCapθ_pi_div_two_iff.1 h.isCap
  ac_left := by
    have := h.sigma_al_ac
    rwa [sub_self, al_pi_div_two] at this
  ac_right := by
    have := h.sigma_be_ac
    rwa [be, add_halves] at this
  continuousOn_armFm := by
    rw [← armFm_fun_pi_div_two]; exact h.continuousOn_f pi_div_two_pos.le
  continuousOn_armGp := by
    rw [← armGp_fun_pi_div_two]; exact h.continuousOn_g pi_div_two_pos.le
  one_lt_arm := fun t ht => by
    have hf := h.f_gt t ⟨ht.1, ht.2.le⟩
    have hg := h.g_gt t ⟨ht.1.le, ht.2⟩
    rw [sin_pi_div_two, div_one] at hf hg
    rw [← armFp_pi_div_two, ← armGp_pi_div_two,
      h.armFp_eq_armFm ⟨ht.1.le, ht.2⟩]
    exact ⟨hf, hg⟩

end AngledSofa.Acute
