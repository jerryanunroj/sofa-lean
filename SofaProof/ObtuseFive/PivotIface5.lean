import SofaProof.ObtuseFive.PivotIface4
import SofaProof.ObtuseFive.PivotIfaceO

/-!
# Regularity at the switch (Section 16.4.3)

At a root `p₀ = (θ₀, c₀)` on the interface `ψ = θ₀/2`, the Jacobian of the Gerver system is
the Jacobian of the obtuse system followed by the triangular map
`B(x, y, z) = ((e₀/s₀) x, y + (K_I/s₀²) x, z + (K_R/s₀²) x)` with `e₀ = e^{k₀(ψ₀ - φ₀)} > 0`
(`fderiv_PhiG_apply`). Hence the partial Jacobian of the Gerver system is invertible, and the two
implicit curves have the same `ψ`-slope (`interfaceTransversal'_of_slope`). The remaining
inequality, that this slope exceeds `1/2`, is the named hypothesis `InterfaceSlopeO`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology AngledSofa.FivePhase

local notation "P" => ℝ × ℝ × ℝ × ℝ
local notation "E3" => ℝ × ℝ × ℝ

/-- The triangular map relating the two Jacobians at an interface root. -/
def Bif (p0 : P) (x : E3) : E3 :=
  (exp (cos p0.1 / sin p0.1 * (p0.2.2.1 - p0.2.1)) / sin p0.1 * x.1,
    x.2.1 + KW (wS p0.2.1) p0 / sin p0.1 / sin p0.1 * x.1,
    x.2.2 + KW (wC p0.2.1) p0 / sin p0.1 / sin p0.1 * x.1)

theorem Bif_injective {p0 : P} (hW : p0.1 ∈ AngW) : Function.Injective (Bif p0) := by
  intro x y h
  simp only [Bif, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hc : exp (cos p0.1 / sin p0.1 * (p0.2.2.1 - p0.2.1)) / sin p0.1 ≠ 0 :=
    div_ne_zero (exp_pos _).ne' (sin_pos_W hW).ne'
  have e1 : x.1 = y.1 := mul_left_cancel₀ hc h1
  rw [e1] at h2 h3
  exact Prod.ext e1 (Prod.ext (by linarith) (by linarith))

/-- **The first variations at an interface root**: `dΦ_G = B ∘ dΦ_O`. -/
theorem fderiv_PhiG_apply {p0 : P} (hW : p0.1 ∈ AngW) (hψ : p0.2.2.1 = p0.1 / 2)
    (h0 : DeltaI p0 = 0) (v : P) :
    fderiv ℝ PhiG p0 v = Bif p0 (fderiv ℝ PhiO p0 v) := by
  have hG : HasFDerivAt PhiG _ p0 :=
    (hasFDerivAt_JG hW h0).prodMk ((hasFDerivAt_MIG hW hψ h0).prodMk (hasFDerivAt_MRG hW hψ h0))
  have hO : HasFDerivAt PhiO _ p0 :=
    (hasFDerivAt_JOf hW hψ h0).prodMk
      ((diffAt_of_SP contDiffOn_MIO hW).hasFDerivAt.prodMk
        (diffAt_of_SP contDiffOn_MRO hW).hasFDerivAt)
  rw [hG.fderiv, hO.fderiv]
  have hs := (sin_pos_W hW).ne'
  simp only [Bif, ContinuousLinearMap.prod_apply, add_apply, smul_apply, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> field_simp

/-- At a root on the interface, `Δ(p₀) = 0`. -/
theorem deltaI_of_interface {θ : ℝ} {c : E3} (hθ : θ ∈ Ico (π / 2) θ₂)
    (h : ObtuseTypeRoot θ c.1 c.2.1 c.2.2) (he : c.2.1 = θ / 2) : DeltaI (θ, c) = 0 := by
  have hG := congrArg Prod.fst (phiG_of_interface hθ h he)
  simp only [PhiG, Prod.fst_zero] at hG
  rw [JG_eq] at hG
  exact (mul_eq_zero.mp hG).resolve_left (exp_pos _).ne'

/-- **Regularity at the switch, the inequality** (Section 16.4.3: "`d(L - M)/dk < 0`"): at every
root on the interface `ψ = θ/2` over `[π/2, θ₂)`, the `ψ`-slope of the implicit curve of the
obtuse system exceeds the slope `1/2` of the interface. This is the last conjunct of
`InterfaceTransversal'`, kept open here. -/
def InterfaceSlopeO : Prop :=
  ∀ θ₀ ∈ Ico (π / 2) θ₂, ∀ c₀ : E3, ObtuseTypeRoot θ₀ c₀.1 c₀.2.1 c₀.2.2 → c₀.2.1 = θ₀ / 2 →
    1 / 2 < psiSlope PhiO (θ₀, c₀)

/-- The first three conjuncts of `InterfaceTransversal'`, proved. -/
theorem interface_regular {θ₀ : ℝ} (hθ : θ₀ ∈ Ico (π / 2) θ₂) {c₀ : E3}
    (hr : ObtuseTypeRoot θ₀ c₀.1 c₀.2.1 c₀.2.2) (he : c₀.2.1 = θ₀ / 2) :
    LinearMap.det (partialC PhiG (θ₀, c₀) : E3 →ₗ[ℝ] E3) ≠ 0 ∧
    LinearMap.det (partialC PhiO (θ₀, c₀) : E3 →ₗ[ℝ] E3) ≠ 0 ∧
    psiSlope PhiG (θ₀, c₀) = psiSlope PhiO (θ₀, c₀) := by
  have hW := Ico_sub_W hθ
  have h0 := deltaI_of_interface hθ hr he
  have hO := obtuseDet_root hθ hr
  have hOi := isInvertible_of_det_ne hO
  have key : ∀ v : P, fderiv ℝ PhiG (θ₀, c₀) v = Bif (θ₀, c₀) (fderiv ℝ PhiO (θ₀, c₀) v) :=
    fderiv_PhiG_apply (p0 := (θ₀, c₀)) hW he h0
  have keyC : ∀ y : E3, partialC PhiG (θ₀, c₀) y = Bif (θ₀, c₀) (partialC PhiO (θ₀, c₀) y) :=
    fun y => key _
  have hinj : Function.Injective (partialC PhiG (θ₀, c₀)) := by
    intro y1 y2 h
    rw [keyC, keyC] at h
    have h' := Bif_injective (p0 := (θ₀, c₀)) hW h
    rw [← hOi.inverse_apply_self y1, h', hOi.inverse_apply_self]
  have hGd := det_ne_zero_of_injective hinj
  have hGi := isInvertible_of_det_ne hGd
  refine ⟨hGd, hO, ?_⟩
  unfold psiSlope
  set w := (fderiv ℝ PhiO (θ₀, c₀) ∘L ContinuousLinearMap.inl ℝ ℝ E3) 1
  set y := (partialC PhiO (θ₀, c₀)).inverse w
  have hy : partialC PhiG (θ₀, c₀) y =
      (fderiv ℝ PhiG (θ₀, c₀) ∘L ContinuousLinearMap.inl ℝ ℝ E3) 1 := by
    rw [keyC, hOi.self_apply_inverse]
    exact (key _).symm
  rw [← hy, hGi.inverse_apply_self]

/-- **`InterfaceTransversal'` from the slope inequality**: everything except
`1/2 < ψ'` is proved (`interface_regular`). -/
theorem interfaceTransversal'_of_slope (h : InterfaceSlopeO) : InterfaceTransversal' :=
  fun θ₀ hθ c₀ hr he =>
    let ⟨h1, h2, h3⟩ := interface_regular hθ hr he
    ⟨h1, h2, h3, h θ₀ hθ c₀ hr he⟩

end AngledSofa.ObtuseFive
