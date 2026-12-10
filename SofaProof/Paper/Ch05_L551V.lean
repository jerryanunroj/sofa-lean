import SofaProof.Paper.Ch05_L551
import SofaProof.Paper.Ch05_L532

/-!
# Lemma 5.5.1 with the vertex `V_L = v⁻_K(3π/2 − ε)` of Lemma 5.3.2(d)

`lemma551` (`Paper/Ch05_L551.lean`) is stated with the corner `cornerL θ ω K` of
`Acute/CapNiche.lean`, defined as the reflection `R V_R(RK)` of the right corner of the mirror
cap. Lemma 5.3.2(d) defines `V_L = v⁻_K(3π/2 − ε)` directly. Here we prove that the two agree
for every ω-cap (`cornerL_eq_vtxM`), and restate Lemma 5.5.1 with `V_R = v⁺_K(3π/2)` and
`V_L = v⁻_K(3π/2 − ε)` (`lemma551_vtx`).

Standing range of Chapter 5: `Setup θ ω` (`0 < ω ≤ θ ≤ π/2`), `ε = θ − ω`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {K : Set ℝ²}

/-- `V_L = R V_R(RK)` (the corner `cornerL`) is the vertex `v⁻_K(3π/2 − ε)` of
Lemma 5.3.2(d), for every ω-cap `K`. -/
theorem cornerL_eq_vtxM (hs : Setup θ ω) (hK : IsCapθ θ ω K) :
    cornerL θ ω K = vtxM K (3 * π / 2 - (θ - ω)) := by
  have hR := (lem532d hs hK.image_mirrorθ).2.2
  rw [cornerL, ← hR, mirrorθ, vtxP_mirror, ← mirrorθ, mirrorθ_mirrorθ,
    show al θ ω + π / 2 - 3 * π / 2 = 3 * π / 2 - (θ - ω) - 2 * π by simp only [al]; ring]
  have := vtxM_add_two_pi' K (3 * π / 2 - (θ - ω) - 2 * π)
  rw [sub_add_cancel] at this
  exact this.symm

/-- `V_R = v⁺_K(3π/2)` is the corner `cornerR θ K` (Lemma 5.3.2(d), `lem532d`). -/
theorem cornerR_eq_vtxP (hs : Setup θ ω) (hK : IsCapθ θ ω K) :
    cornerR θ K = vtxP K (3 * π / 2) :=
  (lem532d hs hK).2.2.symm

/-- **Lemma 5.5.1** (Wedge ends), as printed, for `0 < ω ≤ θ ≤ π/2`, with the vertices
`V_R = v⁺_K(3π/2)` and `V_L = v⁻_K(3π/2 − ε)` of Lemma 5.3.2(d): for every `t ∈ [0, ω]` for
which `X_α(t)` is defined (`t < θ`), `(V_R)₁ − X_α(t)₁ ≥ tan((θ − t)/2)`; for a partial turn
`Z_β(t)` lies on the ray from `V_L` through `O`; for a full turn `X_β(t)` (`t > 0`) lies on the
floor with `X_β(t)₁ ≥ (V_L)₁`. -/
theorem lemma551_vtx (hs : Setup θ ω) (hK : IsCapθ θ ω K) :
    (∀ t ∈ Icc 0 ω, t < θ →
      tan ((θ - t) / 2) ≤ vtxP K (3 * π / 2) 0 - floorXal θ K t 0) ∧
    (ω < θ → ∀ t ∈ Icc 0 ω, ∃ l : ℝ, 0 ≤ l ∧
      lineZbe θ ω K t = vtxM K (3 * π / 2 - (θ - ω)) +
        l • ((0 : ℝ²) - vtxM K (3 * π / 2 - (θ - ω)))) ∧
    (ω = θ → ∀ t ∈ Ioc 0 ω,
      lineZbe θ ω K t 1 = 0 ∧ vtxM K (3 * π / 2 - (θ - ω)) 0 ≤ lineZbe θ ω K t 0) := by
  rw [← cornerL_eq_vtxM hs hK, ← cornerR_eq_vtxP hs hK]
  exact lemma551 hs hK

end AngledSofa.Paper
