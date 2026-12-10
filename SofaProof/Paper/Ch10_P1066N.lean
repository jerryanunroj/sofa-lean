import SofaProof.Paper.Ch10_P1066
import SofaProof.Acute.Thm1041Value

/-!
# Proposition 10.6.6 (iii) as the printed set equality

**Proposition 10.6.6 (iii).** At the solution of Theorem 10.5.1,
`N(K) = {(x, y) : x_L < x < x_R, 0 ≤ y < Y(x)}`, where `K` is the five-phase cap,
`x_L = c_β(0)₁` and `x_R = c_α(θ)₁`.

`Paper.prop1066_iii` (in `Ch10_P1066.lean`) gives the region as the set of points of the cap
that lie in an open wedge at some time `t ∈ [0, θ]`. This file restates it literally:
`prop1066_iii_niche` is the equality of sets
`Acute.nicheθ θ θ (Acute.fiveCap θ φ ψ lam) = {p | x_L < p₁ < x_R, 0 ≤ p₂ < Y(p₁)}`,
where `N(K) = Acute.nicheθ θ θ K` is the niche of Definition 5.3.5 (the fan `{0 ≤ p₂}` cut with the
union of the open wedges `W_K(t)` over the open interval `t ∈ (0, θ)`).

## Frame

`Acute.fiveCap θ φ ψ lam` is by definition `FiveSofa.cap θ f` with `f = fivePhaseArm θ φ ψ lam`
(`RA.Setup.mem_fiveCap` is `Iff.rfl`), the cap used in `Ch10_P1066.lean`, with outer corner
`y(0) = (tan(θ/2), 1)`. So both sides are in the same frame and no translation is needed. The
niche itself is insensitive to horizontal translations: the fan `fanθ θ θ` is the upper
half-plane `{0 ≤ p₂}` (since `α(θ) = π/2`), and the wedges are defined through support values.

## Endpoints

The two descriptions differ in the time interval: `nicheθ` uses `t ∈ (0, θ)`, while
`prop1066_iii` uses `t ∈ [0, θ]` together with membership in `K`. They agree because the
wedges at `t = 0` and `t = θ` are below the floor `{y < 0}` (`RA.Setup.fivePhaseSofa_eq`, which
gives `G_θ = K ∖ N(K)`), and because `N(K) ⊆ K` (Theorem 10.4.1 (S3), `RA.Setup.niche_subset`,
from Proposition A.5.1 via `RA.fiveHeight_of_root`).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa FivePhase AngledSofa.FiveSofa

section Five

variable {θ φ ψ lam : ℝ} (S : FiveSofa.RA.Setup θ φ ψ lam)
include S

local notation "𝔣" => fivePhaseArm θ φ ψ lam

/-- **Proposition 10.6.6 (iii)**, as printed: at the solution of Theorem 10.5.1 (`φ* < θ`), the
niche of the five-phase cap is `N(K) = {(x, y) : x_L < x < x_R, 0 ≤ y < Y(x)}` with
`x_L = c_β(0)₁`, `x_R = c_α(θ)₁` and `Y = RA.Setup.sigH θ φ ψ lam`. -/
theorem prop1066_iii_niche (hθ : φStar < θ) :
    Acute.nicheθ θ θ (Acute.fiveCap θ φ ψ lam) =
      {p : ℝ² | p 0 ∈ Ioo (Cb1 θ 𝔣 0) (Ca1 θ 𝔣 θ) ∧
        p 1 ∈ Ico 0 (RA.Setup.sigH θ φ ψ lam (p 0))} := by
  have hH := RA.fiveHeight_of_root hθ S.h1 S.spec
  ext p
  rw [mem_ofPred_eq, ← prop1066_iii S hθ]
  constructor
  · intro hp
    obtain ⟨hy0, t, ht, hw⟩ := (S.mem_niche p).mp hp
    exact ⟨S.inCap_of_inWedge hH hy0 (Ioo_subset_Icc_self ht) hw,
      fun ⟨_, h⟩ => h t (Ioo_subset_Icc_self ht) hw⟩
  · rintro ⟨hc, hn⟩
    by_contra hN
    have hG : p ∈ fivePhaseSofa θ φ ψ lam := by
      rw [S.fivePhaseSofa_eq]
      exact ⟨hc, hN⟩
    exact hn ((S.mem_sofa_iff p).mp hG)

end Five

end AngledSofa.Paper
