import SofaProof.Obtuse.PatternI.W2092GRegAbs
import SofaProof.Obtuse.PatternI.W2092GStrictFive
import SofaProof.Acute.Uniq2RegTools

/-!
# Proposition 20.9.1 on the five-phase range `(π/2, θ₂)`

For `π/2 < θ < θ₂`, `G_θ = sofaOfArm θ f` with the five-phase arm `f = armO θ` is regularly
closed. We apply `regClosed_of_niche` (`W2092GRegAbs.lean`) to the following data.

* `K` is the cap (Lemma 13.3.3), a closed convex set (`FiveSofa.convex_cap`,
  `FiveSofa.isClosed_cap`). It contains the rectangle `[x₀ − ℓ, x₀ + ℓ] × [0, 1]`, where
  `x₀ − ℓ = E_D₁(0)` (`FiveSofa.OSetup.inCap_rect`).
* `σ = σ_L` is the abscissa of the left half of `Σ` at height `y`: the `D`-tail below
  `E_D₂(ψ)` and the left half of the core above (`FiveSofa.SigmaData.σL`). It is continuous,
  because both pieces are inverses of strictly monotone continuous functions and they agree at
  the junction.
* The niche is the union of the wedges. Its slice at height `y < H = q₂(θ/2)` is
  `(σ_L(y), M − σ_L(y))` (Lemma 8.5.5, `ObtuseMono.SliceHyp.wedgeSlice_eq_Ioo`), and it is
  empty from `H` on (Lemma 13.2.6). So `G_θ = K ∖ N`.
* (N1): `E_D₁(0) < σ_L(y) < x₀` for `0 < y < H`, from the strict bounds `E_D₁(y) > E_D₁(0)`
  on the `D`-tail and `q₁ > E_D₁(0)` on the core in the proof of Theorem 13.5.4
  (`OSetup.ED1_gt`, `OSetup.Q1_gt`, using (P4)).

## Main statements

* `FiveSofa.SigmaData.continuousOn_σL`.
* `ObtuseMono.SliceHyp.sofa_eq_cap_sdiff`: `sofaOfArm θ f = K ∖ N`.
* `closure_interior_sofa_five`, `five_reg2091`.
-/

noncomputable section

namespace AngledSofa.FiveSofa.SigmaData

open Real Set

variable {θ : ℝ} {f : ℝ → ℝ} {φ ψ a b : ℝ} (D : SigmaData θ f φ ψ a b)
include D

/-- The time on the `D`-tail at height `y` depends continuously on `y`. -/
theorem continuousOn_xD : ContinuousOn (xD θ f ψ) (Icc 0 (ED2 θ f ψ)) := by
  have him : ED2 θ f '' Icc 0 ψ = Icc 0 (ED2 θ f ψ) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact D.ED2_mem hx
    · intro hy; exact ⟨_, (D.xD_spec hy).1, (D.xD_spec hy).2⟩
  have := Acute.continuousOn_invFunOn_image isCompact_Icc
    (continuous_ED2 (θ := θ) D.hf).continuousOn D.ED2_mono.injOn
  rw [him] at this
  exact this

/-- The time on the left half of the core at height `y` depends continuously on `y`. -/
theorem continuousOn_xQ :
    ContinuousOn (xQ θ f φ) (Icc (ED2 θ f ψ) (Q2 θ f (θ / 2))) := by
  have him : Q2 θ f '' Icc (θ / 2) (θ - φ) = Icc (ED2 θ f ψ) (Q2 θ f (θ / 2)) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact D.Q2_core hx
    · intro hy; exact ⟨_, (D.xQ_spec hy).1, (D.xQ_spec hy).2⟩
  have := Acute.continuousOn_invFunOn_image isCompact_Icc
    (continuous_Q2 (θ := θ) D.hf).continuousOn
    (D.Q2_anti.injOn.mono fun x hx => D.mem_core hx)
  rw [him] at this
  exact this

/-- **The left half of `Σ` is a continuous graph over the height.** -/
theorem continuousOn_σL : ContinuousOn (σL θ f φ ψ) (Icc 0 (Q2 θ f (θ / 2))) := by
  have hE := D.ED2_pos
  have hEH := D.ED2_lt_top
  have h1 : ContinuousOn (σL θ f φ ψ) (Icc 0 (ED2 θ f ψ)) := by
    refine ((continuous_ED1 (θ := θ) D.hf).comp_continuousOn D.continuousOn_xD).congr ?_
    intro y hy
    simp only [σL, if_pos hy.2, Function.comp]
  have h2 : ContinuousOn (σL θ f φ ψ) (Icc (ED2 θ f ψ) (Q2 θ f (θ / 2))) := by
    refine ((continuous_Q1 (θ := θ) D.hf).comp_continuousOn D.continuousOn_xQ).congr ?_
    intro y hy
    simp only [σL, Function.comp]
    split_ifs with h
    · have hy' : y = ED2 θ f ψ := le_antisymm h hy.1
      subst hy'
      have hψ : ψ ∈ Icc 0 ψ := ⟨D.hψ.le, le_rfl⟩
      obtain ⟨hD1, hD2⟩ := D.xD_spec ⟨hE.le, le_rfl⟩
      have eD : xD θ f ψ (ED2 θ f ψ) = ψ := D.ED2_mono.injOn hD1 hψ hD2
      have hχ : θ - φ ∈ Icc (θ / 2) (θ - φ) := ⟨by linarith [D.hφm], le_rfl⟩
      obtain ⟨hQ1, hQ2⟩ := D.xQ_spec ⟨le_rfl, hEH.le⟩
      have eQ : xQ θ f φ (ED2 θ f ψ) = θ - φ :=
        D.Q2_anti.injOn (D.mem_core hQ1) (D.mem_core hχ) (hQ2.trans D.junction2)
      rw [eD, eQ, D.junction1]
    · rfl
  have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc hE.le hEH.le] at this

end AngledSofa.FiveSofa.SigmaData

namespace AngledSofa.ObtuseMono.SliceHyp

open Real Set FiveSofa AngledSofa.Obtuse.PatternI

variable {θ : ℝ} {f : ℝ → ℝ} {φ ψ a b : ℝ} {B : Set ℝ} (S : SliceHyp θ f φ ψ a b B)
include S

/-- **`G = K ∖ N`**: the sofa is the cap minus the niche between the two halves of `Σ`
(Lemma 8.5.5, Lemma 13.2.6). -/
theorem sofa_eq_cap_sdiff :
    sofaOfArm θ f = cap θ f \ nicheOf (SigmaData.σL θ f φ ψ) (Q2 θ f (θ / 2)) (Mid θ f) := by
  ext p
  rw [mem_sofaOfArm_iff' S.h0 S.hs.ne' S.hf p]
  constructor
  · rintro ⟨hc, hw⟩
    refine ⟨hc, fun hN => ?_⟩
    have hmem : p 0 ∈ wedgeSlice θ f (p 1) := by
      rw [S.wedgeSlice_eq_Ioo ⟨hN.1, hN.2.1⟩]; exact ⟨hN.2.2.1, hN.2.2.2⟩
    obtain ⟨t, ht, hwt⟩ := hmem
    exact hw t ht hwt
  · rintro ⟨hc, hN⟩
    refine ⟨hc, fun t ht hwt => ?_⟩
    have hmem : p 0 ∈ wedgeSlice θ f (p 1) := ⟨t, ht, hwt⟩
    rcases lt_or_ge (p 1) (Q2 θ f (θ / 2)) with h | h
    · rw [S.wedgeSlice_eq_Ioo ⟨hc.1, h⟩] at hmem
      exact hN ⟨hc.1, h, hmem.1, hmem.2⟩
    · rw [S.wedgeSlice_empty h] at hmem; exact hmem

/-- **Proposition 20.9.1** for a five-phase datum: `sofaOfArm θ f` is regularly closed. -/
theorem closure_interior_sofa_five (O : OSetup θ φ ψ f) (h23 : 3 * θ ≤ 2 * π)
    (hP2a : 1 / 2 ≤ Fa θ f ψ)
    (hP4 : Ga θ f φ * max (θ - φ - π / 2) 0 ^ 2 < sin φ) :
    closure (interior (sofaOfArm θ f)) = sofaOfArm θ f := by
  have D := S.D
  have hmid : ED1 θ f 0 < Mid θ f / 2 := D.sideD 0 ⟨le_rfl, D.hψ.le⟩
  have hrect : ∀ x ∈ Icc (ED1 θ f 0) (Mid θ f - ED1 θ f 0), ∀ y ∈ Icc (0 : ℝ) 1,
      pt x y ∈ cap θ f := by
    intro x hx y hy
    show InCap θ f (pt x y 0) (pt x y 1)
    rw [pt_zero, pt_one]
    exact O.inCap_rect h23 hP2a hx hy
  have ha : ∀ y ∈ Ioo 0 (Q2 θ f (θ / 2)),
      ED1 θ f 0 < SigmaData.σL θ f φ ψ y ∧ SigmaData.σL θ f φ ψ y < Mid θ f - ED1 θ f 0 := by
    intro y hy
    have hlt := D.σL_lt ⟨hy.1.le, hy.2⟩
    refine ⟨?_, by linarith⟩
    unfold SigmaData.σL
    split_ifs with h
    · obtain ⟨h1, h2⟩ := D.xD_spec ⟨hy.1.le, h⟩
      have hne : SigmaData.xD θ f ψ y ≠ 0 := fun e => by
        rw [e, ED2_zero_gen] at h2; linarith [hy.1]
      exact O.ED1_gt hP4 ⟨lt_of_le_of_ne h1.1 (Ne.symm hne), h1.2⟩
    · obtain ⟨h1, -⟩ := D.xQ_spec ⟨(not_le.mp h).le, hy.2.le⟩
      exact O.Q1_gt hP4 h1
  exact regClosed_of_niche (isClosed_cap θ f) (convex_cap θ f)
    (interior_nonempty_of_rect S.H_pos hrect ha) S.H_pos D.continuousOn_σL D.σL_top
    (beside_of_rect S.H_le_one hrect ha) S.sofa_eq_cap_sdiff (isClosed_sofaOfArm _ _)

end AngledSofa.ObtuseMono.SliceHyp

namespace AngledSofa.Obtuse.PatternI

open Real Set AngledSofa.Obtuse

/-- **Proposition 20.9.1 on `(π/2, θ₂)`**: `G_θ` is regularly closed. -/
theorem five_reg2091 (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity) {θ : ℝ}
    (h0 : π / 2 < θ) (h2 : θ < θ₂) (hσ : FiveSofa.ObtuseSigma θ) :
    closure (interior (Gobtuse θ)) = Gobtuse θ := by
  have hθ : θ ∈ Ioo (π / 2) θ₂ := ⟨h0, h2⟩
  obtain ⟨a, b, D⟩ := hσ
  have SH := ObtuseMono.sliceHyp_branch po hfv hθ D
  have OS := ObtuseMono.oSetup_branch po hfv hθ
  have hV := hfv θ hθ _ (ObtuseMono.obtuseTriple_branch po hθ)
  have h23 : 3 * θ ≤ 2 * π := by
    have := FiveSofa.lt_two_pi_div_three hθ; linarith
  rw [ObtuseMono.Gobtuse_eq_armO h2]
  exact SH.closure_interior_sofa_five OS h23 hV.P2a hV.P4

end AngledSofa.Obtuse.PatternI
