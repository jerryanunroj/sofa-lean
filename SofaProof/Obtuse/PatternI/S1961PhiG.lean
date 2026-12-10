import SofaProof.Obtuse.PatternI.S1961Ref

/-!
# The reference cut `φ_G` and the facts on `G_θ` (Section 19.3.1)

This file decomposes `∃ φ, RefCut θ φ` (the input of `thm1961_of` and `thm1962_of`) into
statements of the paper, cited by number:

* `phiG θ = φ_G`: the first cut of the datum of `G_θ` (the first five-phase constant for
  `θ < θ₂`, the switching angle of the three-phase sofa otherwise).
* `Prop1932 θ ψ`: **Proposition 19.3.2** with `ψ = ψ_G`: the bounds on the datum
  `(φ_G, ψ_G)` and the fact **(G1)** (regularity, the reflection symmetry and the two density
  identities), together with `A(K*) = G(θ)` from **(G4)**. The remaining parts of (G2)–(G4)
  are statements about the tail curves `E_B`, `E_D`, the points `V_R`, `V_L` and the niche
  `N(K*)` of Chapter 13. They are used only in the proof of Lemma 19.3.3, whose conclusions
  are recorded in `Lem1933`, so they are not restated here.
* `Lem1933 θ ψ B D`: **Lemma 19.3.3** (a) and (c) for a triple `(K*, B, D)` (in the paper
  `B = B*`, `D = D*`, the convex hulls of the tails). Part (b) is a statement about `E_B` and
  is only used inside the proof of (c).
* `Lem1934 θ B D`: **Lemma 19.3.4** (the first variation at the reference triple).

From these we build the reference triple (`refTriple_of`) and prove `RefCut θ φ_G`
(`refCut_phiG`) and the hypothesis of `thm1961_of` (`exists_refCut_of`), for
`π/2 < θ ≤ θ_c` under `θ_c < π`, given Proposition 19.5.9 at `φ_G` (`Prop1959`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.Acute.Conc96
open scoped RealInnerProductSpace Interval

/-- `φ_G`: the first cut of the datum of `G_θ` (Proposition 19.3.2). For `θ < θ₂`, `G_θ` is
the five-phase sofa with constants `obtuseFivePhaseConstants θ = (φ, ψ, λ)`, and `φ_G = φ`;
for `θ ≥ θ₂` it is the three-phase sofa with switching angle `t₁`, and `φ_G = t₁`. -/
def phiG (θ : ℝ) : ℝ :=
  if θ < θ₂ then (obtuseFivePhaseConstants θ).1 else threePhaseAngle θ

/-- **Proposition 19.3.2** (facts on `G_θ`) with `ψ = ψ_G`, as far as it is used outside the
proof of Lemma 19.3.3: the datum bounds `0 < φ_G < θ/2` and `φ_G ≤ θ − ψ_G ≤ θ − φ_G`;
**(G1)**: `K*` is a regular cap, symmetric under the reflection in a vertical line (so that
`ρ_α(t) = ρ_β(θ − t)` and `F*(t) = G*(θ − t)`), and a.e. on `[0, θ]`
`ρ_α = G* 1_{I_G} + (1 − ρ_α) 1_{[θ−ψ_G, θ]}`, `ρ_β = F* 1_{I_G} + (1 − ρ_β) 1_{[0, ψ_G]}`,
with `I_G = [φ_G, θ − φ_G]`; and the area identity `A(K*) = G(θ)` of **(G4)**. -/
structure Prop1932 (θ ψ : ℝ) : Prop where
  phi_pos : 0 < phiG θ
  phi_lt : phiG θ < θ / 2
  psi_lb : phiG θ ≤ θ - ψ
  psi_ub : θ - ψ ≤ θ - phiG θ
  regular : IsRegularCapI θ (Kstar θ)
  reflect : ∃ c : ℝ, ∀ p : ℝ², p ∈ Kstar θ ↔ (!₂[2 * c - p 0, p 1] : ℝ²) ∈ Kstar θ
  symm_rho : ∀ᵐ t ∂(volume.restrict (Icc 0 θ)), rhoAl θ (Kstar θ) t = rhoBe (Kstar θ) (θ - t)
  symm_arm : ∀ t ∈ Icc 0 θ, armF θ (Kstar θ) t = armG θ (Kstar θ) (θ - t)
  dens_al : ∀ᵐ t ∂(volume.restrict (Icc 0 θ)),
    rhoAl θ (Kstar θ) t =
      (if t ∈ Icc (phiG θ) (θ - phiG θ) then armG θ (Kstar θ) t else 0) +
        (if t ∈ Icc (θ - ψ) θ then 1 - rhoAl θ (Kstar θ) t else 0)
  dens_be : ∀ᵐ t ∂(volume.restrict (Icc 0 θ)),
    rhoBe (Kstar θ) t =
      (if t ∈ Icc (phiG θ) (θ - phiG θ) then armF θ (Kstar θ) t else 0) +
        (if t ∈ Icc 0 ψ then 1 - rhoBe (Kstar θ) t else 0)
  area : areaI θ (Kstar θ) = ENNReal.ofReal (Gval θ)

/-- **Lemma 19.3.3** (the tail body of `G_θ`), parts (a) and (c), at the cuts `φ = φ_G`,
`χ = θ − φ_G`, with `T = θ − ψ` and the triple `(K*, B, D)`:
(a) both arms are nonnegative on `I_G` and positive in its interior, and `ρ_α ≤ 1` a.e. on
`[T, θ]`; (c) `(K*, B, D) ∈ L_θ`, `Y_B = q(φ)`, `Y_D = q(χ)` and `Q_θ(K*, B, D) = G(θ)`. -/
structure Lem1933 (θ ψ : ℝ) (B D : Set ℝ²) : Prop where
  armF_nonneg : ∀ t ∈ Icc (phiG θ) (θ - phiG θ), 0 ≤ armF θ (Kstar θ) t
  armG_nonneg : ∀ t ∈ Icc (phiG θ) (θ - phiG θ), 0 ≤ armG θ (Kstar θ) t
  armF_pos : ∀ t ∈ Ioo (phiG θ) (θ - phiG θ), 0 < armF θ (Kstar θ) t
  armG_pos : ∀ t ∈ Ioo (phiG θ) (θ - phiG θ), 0 < armG θ (Kstar θ) t
  rho_le : ∀ᵐ t ∂(volume.restrict (Icc (θ - ψ) θ)), rhoAl θ (Kstar θ) t ≤ 1
  mem : InTriplesI θ (phiG θ) (θ - phiG θ) (Kstar θ) B D
  yB : vtxP B (al θ (phiG θ) + π) = innerC θ (Kstar θ) (phiG θ)
  yD : vtxM D (be (θ - phiG θ) + π) = innerC θ (Kstar θ) (θ - phiG θ)
  value : QθI θ (phiG θ) (θ - phiG θ) (Kstar θ) B D = Gval θ

/-- **Lemma 19.3.4** (first variation at the reference triple): the right derivative of `Q_θ`
along the Minkowski segment from `(K*, B, D)` toward any triple of `L_θ(φ_G, θ − φ_G)` is
nonpositive. -/
def Lem1934 (θ : ℝ) (B D : Set ℝ²) : Prop :=
  ∀ K B' D' : Set ℝ², InTriplesI θ (phiG θ) (θ - phiG θ) K B' D' → ∀ d : ℝ,
    HasDerivWithinAt
      (fun l => QθI θ (phiG θ) (θ - phiG θ) (mix l (Kstar θ) K) (mix l B B') (mix l D D')) d
      (Icc 0 1) 0 → d ≤ 0

/-- The reference triple of Section 19.3.1 from Lemmas 19.3.3 and 19.3.4. -/
theorem refTriple_of {θ ψ : ℝ} {B D : Set ℝ²} (h33 : Lem1933 θ ψ B D) (h34 : Lem1934 θ B D) :
    RefTriple θ (phiG θ) B D where
  mem := h33.mem
  value := h33.value
  armF_pos := h33.armF_pos
  armG_pos := h33.armG_pos
  firstVar := h34

/-- `RefCut θ φ_G` for `π/2 < θ < π` from Proposition 19.3.2, Proposition 19.5.9 at `φ_G`, and
Lemmas 19.3.3 and 19.3.4 at a common triple `(K*, B, D)`. -/
theorem refCut_phiG {θ ψ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (h32 : Prop1932 θ ψ)
    (h59 : Prop1959 θ (phiG θ)) (hR : ∃ B D, Lem1933 θ ψ B D ∧ Lem1934 θ B D) :
    RefCut θ (phiG θ) := by
  obtain ⟨B, D, h33, h34⟩ := hR
  exact refCut_of hθ1 hθ2 h32.phi_pos h32.phi_lt h59 ⟨B, D, refTriple_of h33 h34⟩

/-- The hypothesis of `thm1961_of` and `thm1962_of`: for `π/2 < θ ≤ θ_c` there is a reference
cut, given `θ_c < π`, Proposition 19.3.2, Proposition 19.5.9 at `φ_G`, and Lemmas 19.3.3 and
19.3.4. -/
theorem exists_refCut_of (hc1 : θc < π)
    (h32 : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∃ ψ, Prop1932 θ ψ ∧
      ∃ B D, Lem1933 θ ψ B D ∧ Lem1934 θ B D)
    (h59 : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → Prop1959 θ (phiG θ)) :
    ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∃ φ, RefCut θ φ := by
  intro θ hθ1 hθc
  obtain ⟨ψ, h32', hR⟩ := h32 θ hθ1 hθc
  exact ⟨phiG θ, refCut_phiG hθ1 (lt_of_le_of_lt hθc hc1) h32' (h59 θ hθ1 hθc) hR⟩

end AngledSofa.Obtuse.PatternI
