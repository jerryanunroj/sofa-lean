import SofaProof.ObtuseFive.InterfaceRed

/-!
# The two systems agree on the interface (Section 16.4.3)

Section 16.4.3, "Regularity at the switch": "Both residuals restrict to `Δ_*` on `L = M`".
We prove that every root on the interface `ψ = θ / 2` is a zero of the Gerver system `PhiG`
(`phiG_of_interface`). On the interface, the reflected phase-IV arm and the phase-II arm solve the
same linear equation, and they have the same value at `θ / 2` by the obtuse junction. This removes
the first conjunct of `InterfaceTransversal`. What remains is `InterfaceTransversal'`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology AngledSofa.FivePhase

local notation "E3" => ℝ × ℝ × ℝ

/-- A solution of `D' = c D` that vanishes at one point vanishes everywhere. -/
theorem eq_zero_of_hasDerivAt_mul {D : ℝ → ℝ} {c t₀ : ℝ} (hD : ∀ t, HasDerivAt D (c * D t) t)
    (h0 : D t₀ = 0) (t : ℝ) : D t = 0 := by
  have hE : ∀ t, HasDerivAt (fun t => exp (-(c * t)) * D t) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t => -(c * t)) (-(c * 1)) t := ((hasDerivAt_id t).const_mul c).neg
    have h2 := (h1.exp).mul (hD t)
    exact h2.congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun t => (hE t).differentiableAt)
    (fun t => (hE t).deriv) t t₀
  simp only [h0, mul_zero] at hc
  exact (mul_eq_zero.mp hc).resolve_left (exp_pos _).ne'

/-- On the interface `ψ = θ / 2`, the reflected phase-IV arm equals the phase-II arm, provided
the middle arms agree at `θ / 2`. -/
theorem fIV_refl_eq_gII {θ φ lam : ℝ} (h : fMid θ φ lam (θ / 2) = gII θ φ lam (θ / 2))
    (t : ℝ) : fIV θ φ (θ / 2) lam (θ - t) = gII θ φ lam t := by
  have hD : ∀ t, HasDerivAt (fun t => fIV θ φ (θ / 2) lam (θ - t) - gII θ φ lam t)
      (-(cos θ / sin θ) * (fIV θ φ (θ / 2) lam (θ - t) - gII θ φ lam t)) t := by
    intro t
    have h1 := HasDerivAt.comp t (hasDerivAt_fIV θ φ (θ / 2) lam (θ - t))
      ((hasDerivAt_id t).const_sub θ)
    have h2 := h1.sub (hasDerivAt_gII θ φ lam t)
    refine h2.congr_deriv ?_
    simp only [sub_sub_cancel]
    ring
  have h0 : fIV θ φ (θ / 2) lam (θ - θ / 2) - gII θ φ lam (θ / 2) = 0 := by
    rw [fIV_self, show θ - θ / 2 = θ / 2 by ring, h, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_hasDerivAt_mul hD h0 t)

/-- **Every root on the interface is a zero of the Gerver system** (Section 16.4.3: "Both
residuals restrict to `Δ_*` on `L = M`"). -/
theorem phiG_of_interface {θ : ℝ} {c : E3} (hθ : θ ∈ Ico (π / 2) θ₂)
    (h : ObtuseTypeRoot θ c.1 c.2.1 c.2.2) (he : c.2.1 = θ / 2) : PhiG (θ, c) = 0 := by
  have hO := phiO_of_root hθ h
  obtain ⟨φ, ψ, lam⟩ := c
  simp only at he
  subst he
  obtain ⟨hJ, hI, hR⟩ := phiO_eq_zero_iff.mp hO
  have e : θ - θ / 2 = θ / 2 := by ring
  have hs : sin θ ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, hθ.1]) (hθ.2.trans θ₂_lt_pi')).ne'
  simp only [JOf, sub_self, C₀_zero, S₁_zero, mul_one, zero_mul, add_zero, e] at hJ
  have hmid : fMid θ φ lam (θ / 2) = gII θ φ lam (θ / 2) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hJ).resolve_right hs)
  have hfun := fIV_refl_eq_gII hmid
  refine phiG_eq_zero_iff.mpr ⟨?_, ?_, ?_⟩
  · simp only [JG]
    rw [hfun, gII_self, sub_self]
  · simp only [momentIO, e] at hI
    simp only [MIG, yIV, hfun, e, intervalIntegral.integral_same, add_zero]
    exact hI
  · simp only [momentRO, e] at hR
    simp only [MRG, yIV, hfun, e, intervalIntegral.integral_same, add_zero]
    exact hR

/-- **"Regularity at the switch"** (Section 16.4.3), without the agreement of the two
systems (proved as `phiG_of_interface`): at every root on the interface `ψ = θ / 2` over
`[π/2, θ₂)`, both partial Jacobians are invertible, and the two implicit curves have the same
`ψ`-slope. That slope exceeds the slope `1/2` of the interface (`d(L - M)/dk < 0`). -/
def InterfaceTransversal' : Prop :=
  ∀ θ₀ ∈ Ico (π / 2) θ₂, ∀ c₀ : E3, ObtuseTypeRoot θ₀ c₀.1 c₀.2.1 c₀.2.2 → c₀.2.1 = θ₀ / 2 →
    LinearMap.det (partialC PhiG (θ₀, c₀) : E3 →ₗ[ℝ] E3) ≠ 0 ∧
    LinearMap.det (partialC PhiO (θ₀, c₀) : E3 →ₗ[ℝ] E3) ≠ 0 ∧
    psiSlope PhiG (θ₀, c₀) = psiSlope PhiO (θ₀, c₀) ∧ 1 / 2 < psiSlope PhiO (θ₀, c₀)

theorem interfaceTransversal_of (h : InterfaceTransversal') : InterfaceTransversal :=
  fun θ₀ hθ₀ c₀ hr he => ⟨phiG_of_interface hθ₀ hr he, h θ₀ hθ₀ c₀ hr he⟩

end AngledSofa.ObtuseFive
