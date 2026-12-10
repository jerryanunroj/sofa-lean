import SofaProof.Paper.Ch10_L1061
import SofaProof.FivePhase.Crossing
import SofaProof.AcuteMono.RA.Clearance
import SofaProof.Assembly

/-!
# Proposition 10.5.2: uniqueness

**Proposition 10.5.2 (Uniqueness).** Let `φ* < θ ≤ π/2`. For every `(φ, ψ)` with
`0 < φ < ψ < θ/2` there is exactly one five-phase cap with parameters `(φ, ψ)` and
`y(0) = (0, 1)`. It has `f(φ) > τ`, `f(θ − φ) > τ`, and `f` strictly increasing on `[φ, θ − φ]`.
The matching equation (10.3) has exactly one solution `(φ, ψ)` with `0 < φ < ψ < θ/2`, namely the
solution of Theorem 10.5.1. At it, `det ∂(N, T)/∂(φ, ψ) > 0` and `F(ψ) < 1`.

## Formalization

The five-phase cap with parameters `(φ, ψ)` is the cap of the arm `f = fivePhaseArm θ φ ψ lam` of
Proposition 10.2.2; the only free constant is `lam` (`λ`), and it is fixed by the continuity of `f`
at `θ − φ` (the other phase boundaries are continuous by construction). The repository's cap
`Acute.fiveCap θ φ ψ lam` has `y(0) = (τ, 1)`, the paper's normalization translated by `(τ, 0)`.
That *every* five-phase cap (every solution of the arm equations (10.1) with the table of
Definition 10.2.1) is of this form is Proposition 10.2.2, `Paper.prop1022` (`Ch10_P1022.lean`).

* `Paper.prop1052_fiveCap`: for every cut pair (at any `0 < θ ≤ π/2`) there is exactly one
  five-phase cap in the sense of Definition 10.2.1 (`Paper.FiveArms`, arms on `[0, θ]`), and every
  five-phase cap with these cuts has `f(φ) > τ`, `f(θ − φ) > τ` and `f` strictly increasing on
  `[φ, θ − φ]`. (The arms determine the cap up to the translation fixed by `y(0)`.)
* `Paper.prop1052_cap`: for every cut pair (at any `0 < θ ≤ π/2`), there is exactly one `lam` with
  a continuous arm, namely `FivePhase.lamOf θ φ ψ`; for it `f(φ) > τ`, `f(θ − φ) > τ`, and `f` is
  strictly increasing on `[φ, θ − φ]` (even on `[0, θ]`, Lemma 10.6.1).
* `Paper.prop1052_matching`: for `φ* < θ ≤ π/2` the matching equation (with continuity) has
  exactly one solution `(φ, ψ, lam)` with `0 < φ < ψ < θ/2`, and it is `fivePhaseConstants θ`, the
  constants of `G_θ` (Theorem 10.5.1).
* `Paper.prop1052_det`: at every common zero of the rotated residuals `N = Nres θ`, `T = Tres θ`
  in the open triangle (in particular at the solution), `N` and `T` are differentiable and
  `det ∂(N, T)/∂(φ, ψ) = N_φ T_ψ − N_ψ T_φ > 0`.
* `Paper.prop1052_F`: at the solution, `F(ψ) < 1`.
* `Paper.prop1052`: everything together.

The residuals `Nres`, `Tres` are the paper's `N`, `T` of Section 10.5 with `κ` eliminated by (P)
(the offset `d = f(φ) − τ = s F(φ)` is `FivePhase.dOf`), and their common zeros in the open triangle
are exactly the solutions of the matching equation (`FivePhase.cutSystem_iff`,
`FivePhase.acuteTriple_iff`).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set FivePhase FiveSofa

/-- **Proposition 10.5.2, the cap with prescribed cuts**: for every cut pair there is exactly one
constant `lam` for which the five-phase arm is continuous (`lamOf θ φ ψ`), and for it
`τ < f(φ)`, `τ < f(θ − φ)` and `f` is strictly increasing on `[φ, θ − φ]`. -/
theorem prop1052_cap {θ φ ψ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ : 0 < φ) (hφψ : φ < ψ)
    (hψ : ψ < θ / 2) :
    (∃! lam : ℝ, fIV θ φ ψ lam (θ - φ) = gI θ lam φ) ∧
    tan (θ / 2) < fivePhaseArm θ φ ψ (lamOf θ φ ψ) φ ∧
    tan (θ / 2) < fivePhaseArm θ φ ψ (lamOf θ φ ψ) (θ - φ) ∧
    StrictMonoOn (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) (Icc φ (θ - φ)) := by
  have hJ : fIV θ φ ψ (lamOf θ φ ψ) (θ - φ) = gI θ (lamOf θ φ ψ) φ :=
    (junction_iff hθ0 hθ1 hφ hφψ hψ).2 rfl
  obtain ⟨h1, h2⟩ := tan_half_lt_of_junction hθ0 hθ1 hφ hφψ hψ hJ
  refine ⟨⟨lamOf θ φ ψ, hJ, fun lam hl => (junction_iff hθ0 hθ1 hφ hφψ hψ).1 hl⟩, ?_, ?_, ?_⟩
  · rw [fivePhaseArm_of_le le_rfl]; exact h1
  · rw [fivePhaseArm_of_IV (by linarith) (by linarith) le_rfl]; exact h2
  · exact (lemma1061_lamOf hθ0 hθ1 hφ hφψ hψ).mono
      (Icc_subset_Icc hφ.le (by linarith))

/-- **Proposition 10.5.2, the five-phase cap with prescribed cuts**, at the level of
Definition 10.2.1: for every cut pair there is exactly one five-phase cap (its arms on `[0, θ]`),
and every five-phase cap with these cuts has `τ < f(φ)`, `τ < f(θ − φ)` and `f` strictly
increasing on `[φ, θ − φ]`. Only `0 < θ ≤ π/2` is used. -/
theorem prop1052_fiveCap {θ φ ψ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ : 0 < φ)
    (hφψ : φ < ψ) (hψ : ψ < θ / 2) :
    (∃ f g : ℝ → ℝ, FiveArms θ φ ψ f g) ∧
    (∀ f g f' g' : ℝ → ℝ, FiveArms θ φ ψ f g → FiveArms θ φ ψ f' g' →
      ∀ t ∈ Icc 0 θ, f t = f' t ∧ g t = g' t) ∧
    (∀ f g : ℝ → ℝ, FiveArms θ φ ψ f g →
      tan (θ / 2) < f φ ∧ tan (θ / 2) < f (θ - φ) ∧ StrictMonoOn f (Icc φ (θ - φ))) := by
  obtain ⟨hex, huniq⟩ := prop1022_existsUnique hθ0 hθ1 hφ hφψ hψ
  refine ⟨⟨_, _, hex⟩, fun f g f' g' A A' t ht => ?_, fun f g A => ?_⟩
  · obtain ⟨h1, h2⟩ := huniq f g A t ht
    obtain ⟨h3, h4⟩ := huniq f' g' A' t ht
    exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  · obtain ⟨hmono, -, -, -, hlt, -⟩ := lemma1061_fiveArms A
    have hφθ : φ < θ - φ := by linarith
    exact ⟨(hlt φ ⟨hφ, by linarith⟩).1, (hlt (θ - φ) ⟨by linarith, by linarith⟩).1,
      hmono.mono (Icc_subset_Icc hφ.le (by linarith))⟩

/-- **Proposition 10.5.2, the matching equation**: for `φ* < θ ≤ π/2` it has exactly one solution
with `0 < φ < ψ < θ/2` (together with the continuity equation fixing `lam`), and this solution is
the triple `fivePhaseConstants θ` defining `G_θ` (Theorem 10.5.1). -/
theorem prop1052_matching {θ : ℝ} (h0 : φStar < θ) (h1 : θ ≤ π / 2) :
    (∃! c : ℝ × ℝ × ℝ, 0 < c.1 ∧ c.1 < c.2.1 ∧ c.2.1 < θ / 2 ∧
      gerverTypeMatch θ c.1 c.2.1 c.2.2) ∧
    acuteTriple θ (fivePhaseConstants θ) :=
  ⟨acuteParameters.fiveUnique θ h0 h1,
    Classical.epsilon_spec (acuteParameters.fiveUnique θ h0 h1).exists⟩

/-- **Proposition 10.5.2, the Jacobian**: at every common zero of `N` and `T` in the open triangle,
`N` and `T` are differentiable and `det ∂(N, T)/∂(φ, ψ) > 0`. Only `0 < θ ≤ π/2` is used. -/
theorem prop1052_det {θ φ₀ ψ₀ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hφ₀ : 0 < φ₀)
    (hφψ : φ₀ < ψ₀) (hψ : ψ₀ < θ / 2) (hT0 : Tres θ φ₀ ψ₀ = 0) (hN0 : Nres θ φ₀ ψ₀ = 0) :
    ∃ N' T' : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun q : ℝ × ℝ => Nres θ q.1 q.2) N' (φ₀, ψ₀) ∧
      HasFDerivAt (fun q : ℝ × ℝ => Tres θ q.1 q.2) T' (φ₀, ψ₀) ∧
      0 < N' (1, 0) * T' (0, 1) - N' (0, 1) * T' (1, 0) := by
  have h : Tri θ φ₀ ψ₀ := ⟨hθ₀, hθ, hφ₀, hφψ, hψ⟩
  have hs0 := h.hs.ne'
  have hm : 0 < slopeP θ φ₀ ψ₀ := h.hslope
  have hψψ : ψ₀ < θ - ψ₀ := by linarith
  have hTC0 : TC θ φ₀ ψ₀ (dOf θ φ₀ ψ₀) = 0 := by
    rw [← Tres_eq_TC hs0 hφψ.le hψψ.le]; exact hT0
  have hNC0 : NC θ φ₀ ψ₀ (dOf θ φ₀ ψ₀) = 0 := by
    rw [← Nres_eq_NC hs0 hφψ.le hψψ.le]; exact hN0
  obtain ⟨hhpos, hMpos, hTdneg, hVD, hBT, hσ0, hBD, hproj, hκ⟩ := crossing_signs h hT0 hN0
  have hb : 0 < bOf θ φ₀ ψ₀ := h.hb
  obtain ⟨-, hJ⟩ := crossing_algebra h.hs hb h.hd hhpos hm hMpos hTdneg hVD hBT hσ0 hBD
    hproj hκ
  have hU : ∀ᶠ q : ℝ × ℝ in nhds (φ₀, ψ₀), q.1 < q.2 ∧ q.2 < θ - q.2 := by
    have o1 : IsOpen {q : ℝ × ℝ | q.1 < q.2} := isOpen_lt continuous_fst continuous_snd
    have o2 : IsOpen {q : ℝ × ℝ | q.2 < θ - q.2} :=
      isOpen_lt continuous_snd (continuous_const.sub continuous_snd)
    filter_upwards [o1.mem_nhds (show ((φ₀, ψ₀) : ℝ × ℝ) ∈ {q : ℝ × ℝ | q.1 < q.2} from hφψ),
      o2.mem_nhds (show ((φ₀, ψ₀) : ℝ × ℝ) ∈ {q : ℝ × ℝ | q.2 < θ - q.2} from hψψ)] with q h1 h2
    exact ⟨h1, h2⟩
  have hTeq : (fun q : ℝ × ℝ => Tres θ q.1 q.2) =ᶠ[nhds (φ₀, ψ₀)]
      fun q => TC θ q.1 q.2 (dOf θ q.1 q.2) := by
    filter_upwards [hU] with q hq
    exact Tres_eq_TC hs0 hq.1.le hq.2.le
  have hNeq : (fun q : ℝ × ℝ => Nres θ q.1 q.2) =ᶠ[nhds (φ₀, ψ₀)]
      fun q => NC θ q.1 q.2 (dOf θ q.1 q.2) := by
    filter_upwards [hU] with q hq
    exact Nres_eq_NC hs0 hq.1.le hq.2.le
  have hTF := ((differentiableAt_TC (p₀ := (φ₀, ψ₀)) hm.ne').congr_of_eventuallyEq
    hTeq).hasFDerivAt
  have hNF := ((differentiableAt_NC (p₀ := (φ₀, ψ₀)) hm.ne').congr_of_eventuallyEq
    hNeq).hasFDerivAt
  have hφline : HasDerivAt (fun φ : ℝ => (φ, ψ₀)) ((1 : ℝ), (0 : ℝ)) φ₀ :=
    (hasDerivAt_id φ₀).prodMk (hasDerivAt_const φ₀ ψ₀)
  have hψline : HasDerivAt (fun ψ : ℝ => (φ₀, ψ)) ((0 : ℝ), (1 : ℝ)) ψ₀ :=
    (hasDerivAt_const ψ₀ φ₀).prodMk (hasDerivAt_id ψ₀)
  have cTφ : HasDerivAt (fun φ => Tres θ φ ψ₀)
      (fderiv ℝ (fun q : ℝ × ℝ => Tres θ q.1 q.2) (φ₀, ψ₀) (1, 0)) φ₀ :=
    by have := hTF.comp_hasDerivAt φ₀ hφline; exact this
  have cNφ : HasDerivAt (fun φ => Nres θ φ ψ₀)
      (fderiv ℝ (fun q : ℝ × ℝ => Nres θ q.1 q.2) (φ₀, ψ₀) (1, 0)) φ₀ :=
    by have := hNF.comp_hasDerivAt φ₀ hφline; exact this
  have cTψ : HasDerivAt (fun ψ => Tres θ φ₀ ψ)
      (fderiv ℝ (fun q : ℝ × ℝ => Tres θ q.1 q.2) (φ₀, ψ₀) (0, 1)) ψ₀ :=
    by have := hTF.comp_hasDerivAt ψ₀ hψline; exact this
  have cNψ : HasDerivAt (fun ψ => Nres θ φ₀ ψ)
      (fderiv ℝ (fun q : ℝ × ℝ => Nres θ q.1 q.2) (φ₀, ψ₀) (0, 1)) ψ₀ :=
    by have := hNF.comp_hasDerivAt ψ₀ hψline; exact this
  have pTφ := cTφ.unique (hasDerivAt_Tres_phi hs0 hm.ne' hφψ hψψ.le)
  have pNφ := cNφ.unique (hasDerivAt_Nres_phi hs0 hm.ne' hφψ hψψ.le)
  have pTψ := cTψ.unique (hasDerivAt_Tres_psi hs0 hm.ne' hφψ hψψ)
  have pNψ := cNψ.unique (hasDerivAt_Nres_psi hs0 hm.ne' hφψ hψψ)
  rw [hNC0] at pTφ
  rw [hTC0] at pNφ
  have hTφ : fderiv ℝ (fun q : ℝ × ℝ => Tres θ q.1 q.2) (φ₀, ψ₀) (1, 0) =
      -bOf θ φ₀ ψ₀ + TdOf θ φ₀ ψ₀ * Mf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀ := by rw [pTφ]; ring
  have hNφ : fderiv ℝ (fun q : ℝ × ℝ => Nres θ q.1 q.2) (φ₀, ψ₀) (1, 0) =
      -(dOf θ φ₀ ψ₀ + bOf θ φ₀ ψ₀ * cos θ) / sin θ +
        NdOf θ φ₀ ψ₀ * Mf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀ := by
    rw [pNφ]; ring
  have hTψ : fderiv ℝ (fun q : ℝ × ℝ => Tres θ q.1 q.2) (φ₀, ψ₀) (0, 1) =
      hf θ φ₀ ψ₀ * (BTf φ₀ ψ₀ - TdOf θ φ₀ ψ₀ * nf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀) := by
    rw [pTψ]; ring
  have hNψ : fderiv ℝ (fun q : ℝ × ℝ => Nres θ q.1 q.2) (φ₀, ψ₀) (0, 1) =
      hf θ φ₀ ψ₀ * (BNf θ φ₀ ψ₀ - NdOf θ φ₀ ψ₀ * nf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀) := by
    rw [pNψ]; ring
  -- `T_φ < 0`
  have ha : -bOf θ φ₀ ψ₀ + TdOf θ φ₀ ψ₀ * Mf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀ < 0 := by
    have : TdOf θ φ₀ ψ₀ * Mf θ φ₀ ψ₀ / slopeP θ φ₀ ψ₀ < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hTdneg hMpos) hm
    linarith
  refine ⟨_, _, hNF, hTF, ?_⟩
  rw [hTφ, hNφ, hTψ, hNψ]
  rw [← hTφ, ← hNφ, ← hTψ, ← hNψ] at hJ ⊢
  rw [← hTφ] at ha
  set a := fderiv ℝ (fun q : ℝ × ℝ => Tres θ q.1 q.2) (φ₀, ψ₀) (1, 0)
  set J := fderiv ℝ (fun q : ℝ × ℝ => Nres θ q.1 q.2) (φ₀, ψ₀) (0, 1) * a -
    fderiv ℝ (fun q : ℝ × ℝ => Nres θ q.1 q.2) (φ₀, ψ₀) (1, 0) *
      fderiv ℝ (fun q : ℝ × ℝ => Tres θ q.1 q.2) (φ₀, ψ₀) (0, 1) with hJdef
  have : J < 0 := by
    by_contra hc
    push Not at hc
    have : J / a ≤ 0 := div_nonpos_of_nonneg_of_nonpos hc ha.le
    linarith
  linarith

/-- **Proposition 10.5.2, `F(ψ) < 1` at the solution.** -/
theorem prop1052_F {θ : ℝ} (h0 : φStar < θ) (h1 : θ ≤ π / 2) :
    Fa θ (fivePhaseArm θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
      (fivePhaseConstants θ).2.2) (fivePhaseConstants θ).2.1 < 1 := by
  have hc := (prop1052_matching h0 h1).2
  have hpos : 0 < φStar := φStar_pos acuteParameters
  have S : RA.Setup θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
      (fivePhaseConstants θ).2.2 :=
    ⟨by linarith, h1, acuteParameters.admissible θ h0 h1 _ _ _ hc⟩
  exact S.Fa_psi_lt_one

/-- **Proposition 10.5.2** (Uniqueness), collected. Range `φ* < θ ≤ π/2`. -/
theorem prop1052 {θ : ℝ} (h0 : φStar < θ) (h1 : θ ≤ π / 2) :
    (∀ φ ψ, 0 < φ → φ < ψ → ψ < θ / 2 →
      ((∃ f g : ℝ → ℝ, FiveArms θ φ ψ f g) ∧
        (∀ f g f' g' : ℝ → ℝ, FiveArms θ φ ψ f g → FiveArms θ φ ψ f' g' →
          ∀ t ∈ Icc 0 θ, f t = f' t ∧ g t = g' t) ∧
        (∀ f g : ℝ → ℝ, FiveArms θ φ ψ f g →
          tan (θ / 2) < f φ ∧ tan (θ / 2) < f (θ - φ) ∧ StrictMonoOn f (Icc φ (θ - φ)))) ∧
      (∃! lam : ℝ, fIV θ φ ψ lam (θ - φ) = gI θ lam φ) ∧
      tan (θ / 2) < fivePhaseArm θ φ ψ (lamOf θ φ ψ) φ ∧
      tan (θ / 2) < fivePhaseArm θ φ ψ (lamOf θ φ ψ) (θ - φ) ∧
      StrictMonoOn (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) (Icc φ (θ - φ))) ∧
    (∃! c : ℝ × ℝ × ℝ, 0 < c.1 ∧ c.1 < c.2.1 ∧ c.2.1 < θ / 2 ∧
      gerverTypeMatch θ c.1 c.2.1 c.2.2) ∧
    acuteTriple θ (fivePhaseConstants θ) ∧
    (∃ N' T' : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun q : ℝ × ℝ => Nres θ q.1 q.2) N'
        ((fivePhaseConstants θ).1, (fivePhaseConstants θ).2.1) ∧
      HasFDerivAt (fun q : ℝ × ℝ => Tres θ q.1 q.2) T'
        ((fivePhaseConstants θ).1, (fivePhaseConstants θ).2.1) ∧
      0 < N' (1, 0) * T' (0, 1) - N' (0, 1) * T' (1, 0)) ∧
    Fa θ (fivePhaseArm θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
      (fivePhaseConstants θ).2.2) (fivePhaseConstants θ).2.1 < 1 := by
  have hpos : 0 < φStar := φStar_pos acuteParameters
  have hθ0 : 0 < θ := by linarith
  obtain ⟨hu, hc⟩ := prop1052_matching h0 h1
  have hcs := ((acuteTriple_iff h1 _).1 hc).1
  obtain ⟨hφ, hφψ, hψ, hN, hT⟩ := (cutSystem_iff hθ0 h1 _ _).1 hcs
  exact ⟨fun φ ψ hφ hφψ hψ => ⟨prop1052_fiveCap hθ0 h1 hφ hφψ hψ, prop1052_cap hθ0 h1 hφ hφψ hψ⟩,
    hu, hc,
    prop1052_det hθ0 h1 hφ hφψ hψ hT hN, prop1052_F h0 h1⟩

end AngledSofa.Paper
