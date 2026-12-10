import SofaProof.ObtuseMono.AreaDeriv2Cap

/-!
# `ObtuseGreenArea` and `ObtuseFiveAreaDeriv` along the obtuse branch

The cap and the `D`-tail are assembled from their pieces (`pieceO`): the cap
`A = m - ∑_{[0,φ],[φ,ψ],[ψ,θ-φ]}`, the tail `B = m E_{D,2}(ψ) - ∑_{[0,φ],[φ,ψ]}`
(`SliceHyp.capO_split`, `SliceHyp.tailO_split`).  The interior end terms telescope; the outer
ones vanish because `c_{β,2}(0) = 1`, `c_{β,2}(θ - φ) = 0` and `E_{D,2}(0) = 0` along the branch
(Lemma 13.2.4(d), Lemma 13.3.2), except the end term `(m - E_{D,1}(ψ)) d/dθ E_{D,2}(ψ)` of the
tail, which `ObtuseTailGreen` keeps.  The function `θ ↦ E_{D,2}(θ, ψ(θ))` is differentiable since
it equals `q₂(θ, θ - φ(θ))` along the branch (the junction of Theorem 13.5.4).

Together with `obtuseCoreGreen` this proves `ObtuseCapGreen`, `ObtuseTailGreen`, hence
`ObtuseGreenArea` (Lemma 9.6.7 with (9.6) along the branch) and, with `obtuseCornerVariation`,
`ObtuseFiveAreaDeriv` (proof of Theorem 13.6.5(a), Section 16.5.2), under the hypotheses
`GerverSimple` and `ObtuseSimple` of `ObtuseMono.obtuseConstDiff` and the niche-boundary data
`hσ` of Theorem 13.5.4.
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology MeasureTheory ObtuseFive FiveSofa
open AcuteMono (dotA dotB)

section Green

variable (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity) (hG : GerverSimple)
  (hO : ObtuseSimple)
include po hfv hG hO

/-- **Green's formula for the cap integral** along the branch (`ObtuseCapGreen`). -/
theorem obtuseCapGreen (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → ObtuseSigma θ) :
    ObtuseCapGreen := by
  intro θ₀ hθ hne _ Y₁ Y₂ hY
  have OS := oSetup_branch po hfv hθ
  obtain ⟨A0, B0, S₀⟩ := sliceO po hfv hσ hθ
  have hSd := hasStrictFDerivAt_obtuseConst po hG hO hθ hne
  have hφd := hSd.differentiableAt.fst.hasDerivAt
  have hψd := hSd.differentiableAt.snd.fst.hasDerivAt
  have hnear : Ioo (π / 2) θ₂ ∈ 𝓝 θ₀ := Ioo_mem_nhds hθ.1 hθ.2
  have p1 := pieceO po hfv hG hO hσ hθ hne hY (a := fun _ => 0)
    (b := fun θ => (obtuseFivePhaseConstants θ).1) (P := 1 / 2) (Q := 0) (c := 0) (σ := -1)
    (by norm_num) (by norm_num) (hasDerivAt_const θ₀ 0) hφd OS.hφ (by
      filter_upwards [hnear] with θ hθ'
      have OS' := oSetup_branch po hfv hθ'
      refine ⟨le_rfl, by linarith [OS'.φ_lt_θφ, OS'.hφ], fun t ht => ?_⟩
      rw [rhoB, if_pos ht.2]; ring)
  have p2 := pieceO po hfv hG hO hσ hθ hne hY (a := fun θ => (obtuseFivePhaseConstants θ).1)
    (b := fun θ => (obtuseFivePhaseConstants θ).2.1) (P := 1 / 2) (Q := 1 / 2) (c := 0)
    (σ := -1) (by norm_num) (by norm_num) hφd hψd OS.hφψ (by
      filter_upwards [hnear] with θ hθ'
      have OS' := oSetup_branch po hfv hθ'
      refine ⟨OS'.hφ.le, by linarith [OS'.hψχ, OS'.hφ], fun t ht => ?_⟩
      rw [rhoB, if_neg (not_lt.2 ht.1.le), if_pos ht.2.le]; ring)
  have p3 := pieceO po hfv hG hO hσ hθ hne hY (a := fun θ => (obtuseFivePhaseConstants θ).2.1)
    (b := fun θ => θ - (obtuseFivePhaseConstants θ).1) (P := 0) (Q := 1) (c := 0)
    (σ := -1) (by norm_num) (by norm_num) hψd ((hasDerivAt_id' θ₀).sub hφd) OS.hψχ (by
      filter_upwards [hnear] with θ hθ'
      have OS' := oSetup_branch po hfv hθ'
      refine ⟨by linarith [OS'.hφ, OS'.hφψ], by linarith [OS'.hφ], fun t ht => ?_⟩
      rw [rhoB, if_neg (not_lt.2 (by linarith [OS'.hφψ, ht.1])), if_neg (not_le.2 ht.1),
        if_pos ht.2.le]; ring)
  have heq : capO =ᶠ[𝓝 θ₀] fun θ => Mid θ (armO θ) / 2 -
      ((∫ t in (0 : ℝ)..(obtuseFivePhaseConstants θ).1,
          (Cb1 θ (armO θ) t + 0 * sin t) * ((1 / 2 + 0 * Fa θ (armO θ) t) * sin t)) +
        (∫ t in (obtuseFivePhaseConstants θ).1..(obtuseFivePhaseConstants θ).2.1,
          (Cb1 θ (armO θ) t + 0 * sin t) * ((1 / 2 + 1 / 2 * Fa θ (armO θ) t) * sin t)) +
        ∫ t in (obtuseFivePhaseConstants θ).2.1..θ - (obtuseFivePhaseConstants θ).1,
          (Cb1 θ (armO θ) t + 0 * sin t) * ((0 + 1 * Fa θ (armO θ) t) * sin t)) := by
    filter_upwards [hnear] with θ hθ'
    obtain ⟨a', b', S'⟩ := sliceO po hfv hσ hθ'
    exact S'.capO_split _
  have hM := (hasDerivAt_MidO po hfv hθ hY).div_const 2
  refine ((hM.sub ((p1.add p2).add p3)).congr_of_eventuallyEq heq).congr_deriv ?_
  -- the outer end terms vanish
  have dE0 : deriv (fun θ => -1 * Cb2 θ (armO θ) 0 - 0 * cos 0) θ₀ = 0 := by
    have : (fun θ => -1 * Cb2 θ (armO θ) 0 - 0 * cos 0) = fun _ => (-1 : ℝ) :=
      funext fun θ => by simp [Cb2, Y2_zero]
    rw [this, deriv_const]
  have dEχ : deriv (fun θ => -1 * Cb2 θ (armO θ) (θ - (obtuseFivePhaseConstants θ).1) -
      0 * cos (θ - (obtuseFivePhaseConstants θ).1)) θ₀ = 0 := by
    have : (fun θ => -1 * Cb2 θ (armO θ) (θ - (obtuseFivePhaseConstants θ).1) -
        0 * cos (θ - (obtuseFivePhaseConstants θ).1)) =ᶠ[𝓝 θ₀] fun _ => (0 : ℝ) := by
      filter_upwards [hnear] with θ hθ'
      obtain ⟨a', b', S'⟩ := sliceO po hfv hσ hθ'
      rw [S'.Cb2_χ]; ring
    rw [this.deriv_eq, deriv_const]
  have hQ : Continuous (dotB Y₁ Y₂) := by
    have := hY.1; have := hY.2.1; unfold dotB; fun_prop
  rw [S₀.capO_target hQ, dE0, dEχ]
  ring

/-- **Green's formula for the `D`-tail integral** along the branch (`ObtuseTailGreen`). -/
theorem obtuseTailGreen (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → ObtuseSigma θ) :
    ObtuseTailGreen := by
  intro θ₀ hθ hne _ Y₁ Y₂ hY
  have OS := oSetup_branch po hfv hθ
  obtain ⟨A0, B0, S₀⟩ := sliceO po hfv hσ hθ
  have hSd := hasStrictFDerivAt_obtuseConst po hG hO hθ hne
  have hφd := hSd.differentiableAt.fst.hasDerivAt
  have hψd := hSd.differentiableAt.snd.fst.hasDerivAt
  have hnear : Ioo (π / 2) θ₂ ∈ 𝓝 θ₀ := Ioo_mem_nhds hθ.1 hθ.2
  have p1 := pieceO po hfv hG hO hσ hθ hne hY (a := fun _ => 0)
    (b := fun θ => (obtuseFivePhaseConstants θ).1) (P := 1 / 2) (Q := 0) (c := 1) (σ := 1)
    (by norm_num) (by norm_num) (hasDerivAt_const θ₀ 0) hφd OS.hφ (by
      filter_upwards [hnear] with θ hθ'
      have OS' := oSetup_branch po hfv hθ'
      refine ⟨le_rfl, by linarith [OS'.φ_lt_θφ, OS'.hφ], fun t ht => ?_⟩
      rw [rhoB, if_pos ht.2]; ring)
  have p2 := pieceO po hfv hG hO hσ hθ hne hY (a := fun θ => (obtuseFivePhaseConstants θ).1)
    (b := fun θ => (obtuseFivePhaseConstants θ).2.1) (P := 1 / 2) (Q := -1 / 2) (c := 1)
    (σ := 1) (by norm_num) (by norm_num) hφd hψd OS.hφψ (by
      filter_upwards [hnear] with θ hθ'
      have OS' := oSetup_branch po hfv hθ'
      refine ⟨OS'.hφ.le, by linarith [OS'.hψχ, OS'.hφ], fun t ht => ?_⟩
      rw [rhoB, if_neg (not_lt.2 ht.1.le), if_pos ht.2.le]; ring)
  have heq : tailO =ᶠ[𝓝 θ₀] fun θ => Mid θ (armO θ) / 2 *
      ED2 θ (armO θ) (obtuseFivePhaseConstants θ).2.1 -
      ((∫ t in (0 : ℝ)..(obtuseFivePhaseConstants θ).1,
          (Cb1 θ (armO θ) t + 1 * sin t) * ((1 / 2 + 0 * Fa θ (armO θ) t) * sin t)) +
        ∫ t in (obtuseFivePhaseConstants θ).1..(obtuseFivePhaseConstants θ).2.1,
          (Cb1 θ (armO θ) t + 1 * sin t) * ((1 / 2 + -1 / 2 * Fa θ (armO θ) t) * sin t)) := by
    filter_upwards [hnear] with θ hθ'
    obtain ⟨a', b', S'⟩ := sliceO po hfv hσ hθ'
    exact S'.tailO_split _
  -- `θ ↦ E_{D,2}(θ, ψ(θ))` is differentiable, through the junction `E_D(ψ) = q(θ - φ)`
  have hjE : (fun θ => ED2 θ (armO θ) (obtuseFivePhaseConstants θ).2.1) =ᶠ[𝓝 θ₀]
      fun θ => Q2 θ (armO θ) (θ - (obtuseFivePhaseConstants θ).1) := by
    filter_upwards [hnear] with θ hθ'
    obtain ⟨a', b', D'⟩ := hσ θ hθ'.1 hθ'.2
    exact D'.junction2
  have hdQ := differentiableAt_Q2_along po hfv hθ hY
    (b := fun θ => θ - (obtuseFivePhaseConstants θ).1)
    (differentiableAt_id.sub hφd.differentiableAt) ⟨by linarith [OS.φ_lt_θφ, OS.hφ],
      by linarith [OS.hφ]⟩
  have hED := hdQ.congr_of_eventuallyEq hjE
  have hM := (hasDerivAt_MidO po hfv hθ hY).div_const 2
  refine (((hM.mul hED.hasDerivAt).sub (p1.add p2)).congr_of_eventuallyEq heq).congr_deriv ?_
  -- the end terms
  have dE0 : deriv (fun θ => 1 * Cb2 θ (armO θ) 0 - 1 * cos 0) θ₀ = 0 := by
    have : (fun θ => 1 * Cb2 θ (armO θ) 0 - 1 * cos 0) = fun _ => (0 : ℝ) :=
      funext fun θ => by simp [Cb2, Y2_zero]
    rw [this, deriv_const]
  have dEψ : deriv (fun θ => 1 * Cb2 θ (armO θ) (obtuseFivePhaseConstants θ).2.1 -
      1 * cos (obtuseFivePhaseConstants θ).2.1) θ₀ =
      deriv (fun θ => ED2 θ (armO θ) (obtuseFivePhaseConstants θ).2.1) θ₀ := by
    congr 1
    funext θ
    simp only [ED2]
    ring
  have hQ : Continuous (dotB Y₁ Y₂) := by
    have := hY.1; have := hY.2.1; unfold dotB; fun_prop
  rw [S₀.tailO_target hQ, dE0, dEψ]
  simp only [ED1]
  ring

/-- **`ObtuseGreenArea`** along the branch, from the Green formulas of the three slice
integrals. -/
theorem obtuseGreenArea_proved (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → ObtuseSigma θ) :
    ObtuseGreenArea :=
  obtuseGreenArea_of_pieces po hfv hσ (obtuseCapGreen po hfv hG hO hσ)
    (obtuseTailGreen po hfv hG hO hσ) (obtuseCoreGreen po hfv hG hO)

/-- **`ObtuseFiveAreaDeriv`** (proof of Theorem 13.6.5(a), Section 16.5.2): the variation of
the area (13.4) along the branch, from the corner variation and the Green formulas. -/
theorem obtuseFiveAreaDeriv_proved (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → ObtuseSigma θ) :
    ObtuseFiveAreaDeriv :=
  obtuseFiveAreaDeriv_of_pieces po hfv hσ (obtuseCornerVariation po hfv hG hO)
    (obtuseCapGreen po hfv hG hO hσ) (obtuseTailGreen po hfv hG hO hσ)
    (obtuseCoreGreen po hfv hG hO)

end Green

end AngledSofa.ObtuseMono
