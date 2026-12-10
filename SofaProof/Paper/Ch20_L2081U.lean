import SofaProof.Obtuse.PatternI.C2087L1
import SofaProof.Obtuse.PatternI.C2076ArmsMain

/-!
# Lemma 20.8.1 (Corner height), unconditional

Printed: "For a regular cap and `0 ≤ t ≤ θ`,
`q₂(t) = ∫₀ᵗ sin r (1 − ρ_β(r)) dr + sG(t) sin t = ∫ₜ^θ sin(θ − r)(1 − ρ_α(r)) dr + sF(t) sin(θ − t)`,
and `q₂′ = G sin(θ − t) − F sin t`."

`C2087L.lem2081_G` and `C2087L.lem2081_F` derive the two formulas from the kinematics (19.5),
which they take as hypotheses (continuity of the arms, integrability of the radii of curvature
and (19.5) in integrated form). These hypotheses hold for every regular cap by `C2076.kin195`
(the kinematic equations (19.5), Lemmas 7.1.1 and 7.1.4), as the callers in `P2086Main.lean`
and `C2087V2.lean` already use. Here we discharge them once and state the lemma for every
regular cap, for `π/2 < θ < π` (the range of Chapter 20, and the range of `kin195`). The
derivative is `C2087L.hasDerivWithinAt_cornerH` (a derivative within `[0, θ]`, one-sided at the
endpoints).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.L2081U

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse

/-- **Lemma 20.8.1 (Corner height)**, as printed (`π/2 < θ < π`): for a regular cap `K` and
`0 ≤ t ≤ θ`,
`q₂(t) = ∫₀ᵗ sin r (1 − ρ_β(r)) dr + sG(t) sin t`,
`q₂(t) = ∫ₜ^θ sin(θ − r)(1 − ρ_α(r)) dr + sF(t) sin(θ − t)`,
and `q₂′(t) = G(t) sin(θ − t) − F(t) sin t` (within `[0, θ]`). -/
theorem lem2081 {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {K : Set ℝ²} (hK : IsRegularCapI θ K) :
    ∀ t ∈ Icc 0 θ,
      cornerH θ K t =
          (∫ r in (0 : ℝ)..t, sin r * (1 - rhoBe K r)) + sin θ * armG θ K t * sin t ∧
        cornerH θ K t =
          (∫ r in t..θ, sin (θ - r) * (1 - rhoAl θ K r)) + sin θ * armF θ K t * sin (θ - t) ∧
        HasDerivWithinAt (cornerH θ K) (armG θ K t * sin (θ - t) - armF θ K t * sin t)
          (Icc 0 θ) t := by
  have hθ : 0 < θ := by linarith [pi_pos]
  obtain ⟨hFc, hGc, hraI, hrbI, hFk, hGk⟩ := C2076.kin195 θ h0 h1 K hK
  intro t ht
  exact ⟨C2087L.lem2081_G hθ h1 hK hFc hGc hrbI hGk t ht,
    C2087L.lem2081_F hθ h1 hK hFc hGc hraI hFk t ht,
    C2087L.hasDerivWithinAt_cornerH hθ h1 hK ht⟩

end AngledSofa.Obtuse.PatternI.L2081U
