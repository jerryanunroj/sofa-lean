import SofaProof.Obtuse.PatternI.S1931Var
import SofaProof.Obtuse.PatternI.R2093CThree

/-!
# The reference triple of Section 19.3.1: Lemmas 19.3.3 and 19.3.4

For `π/2 < θ ≤ θ_c` and the cap `K* = Kstar θ` of `G_θ` with its datum `(φ_G, ψ_G)`:

* `lem1933a_of_density`, `lem1933a_holds`: **Lemma 19.3.3(a)**: both arms are nonnegative on
  `I_G = [φ_G, θ − φ_G]` and positive in its interior, and `ρ_α ≤ 1` a.e. on `[T, θ]`,
  `T = θ − ψ_G`. In the five-phase case the arms are `F > 0` on the core, and `ρ_β ≤ 1` on
  `[0, ψ]` comes from `F < 1` on `[φ, ψ]` (`OSetup.Fa_lt_one_tail`). In the three-phase case
  `0 ≤ F ≤ 1` on the core and `F > 0` inside (`ThreeSofa.Hyp.FF_core`,
  `R2093.Three.FF_pos_core`).
* `RefTails`, `RefValue`: the remaining parts of Lemma 19.3.3(c) for the tail bodies
  `B_{K*} = Bcut θ φ_G K*`, `D_{K*} = Dcut θ φ_G K*` of Definition 9.4.6 (named statements):
  the membership `(K*, B, D) ∈ L_θ`, the joins `Y_B = q(φ)`, `Y_D = q(χ)`, the tail length
  measures and contacts used in the proof of Lemma 19.3.4 (`TailLength`), and the value
  `Q_θ(K*, B, D) = G(θ)`.
* `refTriple_holds_of`: the field `refTriple` of `Thm2094Inputs` from `RefTails` and
  `RefValue`, with Lemma 19.3.4 proved from them by Proposition 9.6.5 and Corollary 9.6.6
  (`lem1934_of`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.Acute.Conc96
open AngledSofa.FiveSofa (aval bval InCap InWedge Y1 Y2 Q1 Q2 Ca1 Ca2 Cb1 Cb2 Mid Fa Ga ED1 ED2)
open scoped RealInnerProductSpace Interval

/-! ## Lemma 19.3.3(a) -/

/-- **Lemma 19.3.3(a)** for a cap `K* = capOf θ (sofaOfArm θ f)` with contact density `ρ`. -/
theorem lem1933a_of_density {θ ψ : ℝ} {f ρ : ℝ → ℝ} {B : Set ℝ} (D : BetaDensity θ f ρ B)
    (hG : Gobtuse θ = sofaOfArm θ f) (hφ0 : 0 ≤ phiG θ) (hψθ : ψ ≤ θ)
    (hnn : ∀ t ∈ Icc (phiG θ) (θ - phiG θ), 0 ≤ Fa θ f t)
    (hpos : ∀ t ∈ Ioo (phiG θ) (θ - phiG θ), 0 < Fa θ f t)
    (hρ1 : ∀ s ∈ Icc 0 ψ, ρ s ≤ 1) :
    (∀ t ∈ Icc (phiG θ) (θ - phiG θ), 0 ≤ armF θ (Kstar θ) t) ∧
    (∀ t ∈ Icc (phiG θ) (θ - phiG θ), 0 ≤ armG θ (Kstar θ) t) ∧
    (∀ t ∈ Ioo (phiG θ) (θ - phiG θ), 0 < armF θ (Kstar θ) t) ∧
    (∀ t ∈ Ioo (phiG θ) (θ - phiG θ), 0 < armG θ (Kstar θ) t) ∧
    (∀ᵐ t ∂(volume.restrict (Icc (θ - ψ) θ)), rhoAl θ (Kstar θ) t ≤ 1) := by
  have A := D.arm
  have hK : Kstar θ = capOf θ (sofaOfArm θ f) := by rw [Kstar, hG]
  have hI : ∀ t ∈ Icc (phiG θ) (θ - phiG θ), t ∈ Icc 0 θ := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hR : ∀ t ∈ Icc (phiG θ) (θ - phiG θ), θ - t ∈ Icc (phiG θ) (θ - phiG θ) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hR' : ∀ t ∈ Ioo (phiG θ) (θ - phiG θ), θ - t ∈ Ioo (phiG θ) (θ - phiG θ) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [hK]
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [A.armF_eq_Fa (hI t ht)]; exact hnn t ht
  · rw [A.armG_eq_Ga (hI t ht)]; exact hnn _ (hR t ht)
  · rw [A.armF_eq_Fa (hI t (Ioo_subset_Icc_self ht))]; exact hpos t ht
  · rw [A.armG_eq_Ga (hI t (Ioo_subset_Icc_self ht))]; exact hpos _ (hR' t ht)
  · have h := ae_restrict_of_ae_restrict_of_subset
      (Icc_subset_Icc (by linarith) le_rfl : Icc (θ - ψ) θ ⊆ Icc 0 θ) D.rhoAl_ae
    filter_upwards [h, ae_restrict_mem measurableSet_Icc] with t h1 h2
    rw [h1]
    exact hρ1 _ ⟨by linarith [h2.2], by linarith [h2.1]⟩

/-- **Lemma 19.3.3(a)** on the five-phase range `(π/2, θ₂)`. -/
theorem lem1933a_five (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity) {θ : ℝ}
    (h0 : π / 2 < θ) (h2 : θ < θ₂) (hσ : FiveSofa.ObtuseSigma θ) :
    θ < π ∧
    (∀ t ∈ Icc (phiG θ) (θ - phiG θ), 0 ≤ armF θ (Kstar θ) t) ∧
    (∀ t ∈ Icc (phiG θ) (θ - phiG θ), 0 ≤ armG θ (Kstar θ) t) ∧
    (∀ t ∈ Ioo (phiG θ) (θ - phiG θ), 0 < armF θ (Kstar θ) t) ∧
    (∀ t ∈ Ioo (phiG θ) (θ - phiG θ), 0 < armG θ (Kstar θ) t) ∧
    (∀ᵐ t ∂(volume.restrict (Icc (θ - psiG θ) θ)), rhoAl θ (Kstar θ) t ≤ 1) := by
  obtain ⟨a, b, D⟩ := hσ
  have S := ObtuseMono.sliceHyp_branch po hfv ⟨h0, h2⟩ D
  have OS := ObtuseMono.oSetup_branch po hfv ⟨h0, h2⟩
  have hφ := phiG_of_lt h2
  rw [psiG_of_lt h2]
  refine ⟨S.hπ, lem1933a_of_density (SliceHyp.betaDensity S) (ObtuseMono.Gobtuse_eq_armO h2)
    (hφ ▸ S.hφ.le) (by linarith [S.hψχ, S.hφ]) (fun t ht => (S.hF t (hφ ▸ ht)).le)
    (fun t ht => S.hF t (hφ ▸ Ioo_subset_Icc_self ht)) fun s hs => ?_⟩
  rcases lt_or_ge s (obtuseFivePhaseConstants θ).1 with h | h
  · rw [S.rho_I h]; norm_num
  · rw [S.rho_II h hs.2]
    have := OS.Fa_lt_one_tail ⟨h, hs.2⟩
    linarith

/-- **Lemma 19.3.3(a)** on the three-phase range `[θ₂, θ_c]`. -/
theorem lem1933a_three {θ : ℝ} (h2 : θ₂ ≤ θ) (hc : θ ≤ θc) :
    θ < π ∧
    (∀ t ∈ Icc (phiG θ) (θ - phiG θ), 0 ≤ armF θ (Kstar θ) t) ∧
    (∀ t ∈ Icc (phiG θ) (θ - phiG θ), 0 ≤ armG θ (Kstar θ) t) ∧
    (∀ t ∈ Ioo (phiG θ) (θ - phiG θ), 0 < armF θ (Kstar θ) t) ∧
    (∀ t ∈ Ioo (phiG θ) (θ - phiG θ), 0 < armG θ (Kstar θ) t) ∧
    (∀ᵐ t ∂(volume.restrict (Icc (θ - psiG θ) θ)), rhoAl θ (Kstar θ) t ≤ 1) := by
  obtain ⟨H, h1, h1', hT2, hN, hW, hG0⟩ := three_hyp h2 hc
  have hφ := phiG_of_le h2
  have hp := H.t1_pos
  have hl := H.t1_lt
  rw [psiG_of_le h2]
  refine ⟨H.lt, lem1933a_of_density (three_betaDensity h2 hc) (Gobtuse_of_le h2) (hφ ▸ hp.le)
    (by linarith) (fun t ht => ?_) (fun t ht => ?_) fun s hs => ?_⟩
  · rw [hφ] at ht
    exact (H.FF_core h1 h1' hT2 ht.1 ht.2).1
  · rw [hφ] at ht
    exact R2093.Three.FF_pos_core H h1 h1' hT2 hW hN hG0 ht
  · unfold rho3
    rw [if_pos hs.2]
    exact H.rho_le_one h1 h1' hT2 hs.2

/-- **Lemma 19.3.3(a)** for `π/2 < θ ≤ θ_c` (with `θ < π`). -/
theorem lem1933a_holds (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
    (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ) {θ : ℝ} (h0 : π / 2 < θ)
    (hc : θ ≤ θc) :
    θ < π ∧
    (∀ t ∈ Icc (phiG θ) (θ - phiG θ), 0 ≤ armF θ (Kstar θ) t) ∧
    (∀ t ∈ Icc (phiG θ) (θ - phiG θ), 0 ≤ armG θ (Kstar θ) t) ∧
    (∀ t ∈ Ioo (phiG θ) (θ - phiG θ), 0 < armF θ (Kstar θ) t) ∧
    (∀ t ∈ Ioo (phiG θ) (θ - phiG θ), 0 < armG θ (Kstar θ) t) ∧
    (∀ᵐ t ∂(volume.restrict (Icc (θ - psiG θ) θ)), rhoAl θ (Kstar θ) t ≤ 1) := by
  rcases lt_or_ge θ θ₂ with h | h
  · exact lem1933a_five po hfv h0 h (hσ θ h0 h)
  · exact lem1933a_three h hc

/-! ## The tail bodies and the reference triple -/

/-- The tail bodies `B_{K*}`, `D_{K*}` of Definition 9.4.6 at the cut `φ_G`. -/
abbrev Bstar (θ : ℝ) : Set ℝ² := Bcut θ (phiG θ) (Kstar θ)

/-- See `Bstar`. -/
abbrev Dstar (θ : ℝ) : Set ℝ² := Dcut θ (phiG θ) (Kstar θ)

/-- **Lemma 19.3.3(c)** (except the value) for the tail bodies `B_{K*}`, `D_{K*}`, together with
the identification of the tails used in the proof of **Lemma 19.3.4**: `(K*, B, D) ∈ L_θ`,
`Y_B = q(φ_G)`, `Y_D = q(θ − φ_G)`, and the tails follow `E_B|_{[T, θ]}` and `E_D|_{[0, ψ_G]}`,
so that their length measures are `(1 − ρ_α) 1_{[T, θ]} dt` and `(1 − ρ_β) 1_{[0, ψ_G]} dt` and
the wall constraints are tight along them (`TailLength`). In the paper this rests on
Lemma 19.3.3(b) (`A_{E_B(t)}(r) ≥ 0`, with Lemma 10.6.2(i) on the gap `[φ, T]` in the
five-phase case) and on (G2), (G3) of Proposition 19.3.2. -/
structure RefTails (θ : ℝ) : Prop where
  mem : InTriplesI θ (phiG θ) (θ - phiG θ) (Kstar θ) (Bstar θ) (Dstar θ)
  yB : vtxP (Bstar θ) (al θ (phiG θ) + π) = innerC θ (Kstar θ) (phiG θ)
  yD : vtxM (Dstar θ) (be (θ - phiG θ) + π) = innerC θ (Kstar θ) (θ - phiG θ)
  tails : TailLength θ (psiG θ) (Bstar θ) (Dstar θ)

/-- **Lemma 19.3.3(c)**, the value: `Q_θ(K*, B_{K*}, D_{K*}) = G(θ)`. In the paper: the two
junction segments of `Q_θ` are points, and `d_D · q|_I · b_B`, closed along the floor, bounds
`N(K*) ∩ {p₂ > 0}` (G4), so `Q_θ = |K*| − |N(K*) ∩ K*| = A(K*) = G(θ)`. -/
def RefValue (θ : ℝ) : Prop :=
  QθI θ (phiG θ) (θ - phiG θ) (Kstar θ) (Bstar θ) (Dstar θ) = Gval θ

/-- **The reference triple** (field `refTriple` of `Thm2094Inputs`) for `π/2 < θ ≤ θ_c`, from
the tail identification `RefTails` and the value `RefValue`: Lemma 19.3.3(a) is proved
(`lem1933a_holds`), and Lemma 19.3.4 follows by Proposition 9.6.5 and Corollary 9.6.6
(`lem1934_of`) with Proposition 19.3.2 (`prop1932_holds`). -/
theorem refTriple_holds_of
    (hT : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → RefTails θ)
    (hV : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → RefValue θ)
    (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
    (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ) :
    ∀ θ : ℝ, π / 2 < θ → θ ≤ θc →
      ∃ B D, Lem1933 θ (psiG θ) B D ∧ Lem1934 θ B D := by
  intro θ h0 hc
  obtain ⟨hπ, aF, aG, pF, pG, hle⟩ := lem1933a_holds po hfv hσ h0 hc
  have h32 := prop1932_holds po hfv hσ θ h0 hc
  have T := hT θ h0 hc
  refine ⟨Bstar θ, Dstar θ, ⟨aF, aG, pF, pG, hle, T.mem, T.yB, T.yD, hV θ h0 hc⟩, ?_⟩
  exact lem1934_of h0 hπ h32 T.mem T.yB T.yD hle T.tails

end AngledSofa.Obtuse.PatternI
