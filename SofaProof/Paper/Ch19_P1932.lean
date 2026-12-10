import SofaProof.Obtuse.PatternI.S1931TailsFam
import SofaProof.Obtuse.PatternI.C2076Prop2052
import SofaProof.Paper.Ch21Lem2111

/-!
# Proposition 19.3.2 (facts on `G_θ`) and Lemma 19.3.3(b)

Let `π/2 < θ ≤ θ_c`, `K* = K_{G_θ}` (`Kstar θ`) with datum `(φ_G, ψ_G)` (`phiG θ`, `psiG θ`).
For a cap `K` the tail points of Section 19.1 are `E_B(t) = c_α(t) − u_α(t)` and
`E_D(t) = c_β(t) − u_β(t)`, with the contact points `c_α(t) = v⁻_K(α(t))` and
`c_β(t) = v⁺_K(β(t))` (`tailPtB`, `tailPtD`); the wall functions are `A_z(t) = (z − q(t)) · u_α(t)`
and `B_z(t) = (z − q(t)) · u_β(t)` (`wallAz`, `wallBz`).

## Main statements

* `proposition_19_3_2`: **Proposition 19.3.2**. The datum bounds, (G1) and the area identity
  `A(K*) = G(θ)` of (G4) are the existing `Prop1932` (`prop1932_holds`); here we add
  **(G2)** `E_B(θ − ψ_G) = q(φ_G)`, `E_D(ψ_G) = q(θ − φ_G)`, and
  **(G3)** `E_B([θ − ψ_G, θ]) ⊆ K*`, `V_R = E_B(θ) + (ℓ, 0)` with `ℓ ≥ 0`, and the mirror
  statements for `E_D` and `V_L`.
* `lemma_19_3_3_b`: **Lemma 19.3.3(b)**: `A_{E_B(t)}(r) ≥ 0` for `t ∈ [T, θ]`, `r ∈ [φ, θ]`,
  and `A_{E_B(t)}(φ) > 0` for `t ∈ (T, θ]` (`T = θ − ψ_G`, `φ = φ_G`), with the mirror statement
  for `E_D`.

## Proof

Both families of `G_θ` are sofas `sofaOfArm θ f` with the tail hypotheses `TailD` at the datum
(`tailD_five`, `tailD_three`, `S1931TailsFam.lean`). We add the strict bound `ρ < 1` on the open
`D`-tail (`ρ_β = 1/2` before the cut and `(1 + F)/2 < 1` on `[φ, ψ]` in the five-phase family;
`ThreeSofa.Hyp.rho_lt_one` in the three-phase family), giving `TailG`. For `K* = capOf θ
(sofaOfArm θ f)` the cap-level points are those of the construction: `E_B(t) = (EB1, EB2)(t)`,
`E_D(t) = (ED1, ED2)(t)`, `A_z(t) = aval(t, z) + 1` and `B_z(t) = bval(t, z) + 1`. Then (G2) is
the pair of joins, (G3) is `TailD.memB`, `TailD.mem` and the comparison of `E_B(θ)`, `E_D(0)` (on
the floor) with the ends of the floor edge, and the non-strict part of (b) is the clearance
`TailD.clearB`. For the strict part, `x ↦ B_{E_D(x)}(χ)` has derivative
`−(1 − ρ(x)) sin(χ − x) < 0` off a countable set and vanishes at `x = ψ` (the join), so it is
positive on `[0, ψ)`; the reflection `E_B(t) = σ E_D(θ − t)` gives the `B` side.

The region description in (G4) (`N(K*) ∩ {p₂ > 0}` lies in `K*` and is the open region bounded
by the tails, the core and the floor) is proved in `Ch19_P1932G4.lean`
(`Ch19P1932G4.proposition_19_3_2_G4`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch19P1932

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
open AngledSofa.FiveSofa (aval bval InCap Y1 Y2 Q1 Q2 Ca1 Ca2 Cb1 Cb2 Mid Fa ED1 ED2 EB1 EB2
  aval_EB_self bval_ED_self aval_Q_self bval_Q_self)
open AngledSofa.Obtuse.PatternI.C2076 (VR VL floorR floorL)
open scoped RealInnerProductSpace

/-! ## The tail points of a cap -/

/-- The tail point `E_B(t) = c_α(t) − u_α(t)` of a cap `K` (Section 19.1), with the contact point
`c_α(t) = v⁻_K(α(t))` (at `t = θ` this is the right end of the top edge). -/
def tailPtB (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ² := vtxM K (al θ t) - u (al θ t)

/-- The tail point `E_D(t) = c_β(t) − u_β(t)` of a cap `K` (Section 19.1), with the contact point
`c_β(t) = v⁺_K(β(t))` (at `t = 0` this is the left end of the top edge). -/
def tailPtD (K : Set ℝ²) (t : ℝ) : ℝ² := vtxP K (be t) - u (be t)

namespace TailD

variable {θ φ ψ : ℝ} {f ρ : ℝ → ℝ} {E : Set ℝ} (H : TailD θ φ ψ f ρ E)
include H

set_option linter.unusedSectionVars false

local notation "𝒦" => capOf θ (sofaOfArm θ f)

theorem vtxM_al_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    vtxM 𝒦 (al θ t) = !₂[Ca1 θ f t, Ca2 θ f t] := by
  have hc := H.A.Ca_mem_edge ht
  have hv := vtxM_mem_edge H.A.isCompact_K H.A.nonempty_K (al θ t)
  refine eq_of_inner_u_v_eq (t := al θ t) ?_ ?_
  · rw [hv.2, hc.2]
  · rw [inner_vtxM_v, H.A.edgeMin_al ht]

theorem vtxP_be_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    vtxP 𝒦 (be t) = !₂[Cb1 θ f t, Cb2 θ f t] := by
  have hc := H.A.Cb_mem_edge ht
  have hv := vtxP_mem_edge H.A.isCompact_K H.A.nonempty_K (be t)
  refine eq_of_inner_u_v_eq (t := be t) ?_ ?_
  · rw [hv.2, hc.2]
  · rw [inner_vtxP_v, H.A.edgeMax_be ht]

theorem tailPtB_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    tailPtB θ 𝒦 t = !₂[EB1 θ f t, EB2 θ f t] := by
  rw [tailPtB, vtxM_al_eq H ht, u_al]
  ext i; fin_cases i <;> simp [EB1, EB2]

theorem tailPtD_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    tailPtD 𝒦 t = !₂[ED1 θ f t, ED2 θ f t] := by
  rw [tailPtD, vtxP_be_eq H ht, u_be]
  ext i; fin_cases i <;> simp [ED1, ED2]

theorem wallAz_eq {r : ℝ} (hr : r ∈ Icc 0 θ) (z : ℝ²) :
    wallAz θ 𝒦 z r = aval θ f r (z 0) (z 1) + 1 := by
  rw [wallAz, H.A.innerC_K hr, inner_sub_left, inner_u_al, inner_u_al, mk_zero, mk_one]
  have h := aval_Q_self H.hs.ne' f r
  unfold aval at h ⊢
  linarith

theorem wallBz_eq {r : ℝ} (hr : r ∈ Icc 0 θ) (z : ℝ²) :
    wallBz θ 𝒦 z r = bval θ f r (z 0) (z 1) + 1 := by
  rw [wallBz, H.A.innerC_K hr, inner_sub_left, inner_u_be, inner_u_be, mk_zero, mk_one]
  have h := bval_Q_self θ f r
  unfold bval at h ⊢
  linarith

theorem EB2_self : EB2 θ f θ = 0 := by
  rw [H.EB2_eq, sub_self]; simp [ED2, Cb2, FiveSofa.Y2_zero]

theorem ED2_zero : ED2 θ f 0 = 0 := by
  simp [ED2, Cb2, FiveSofa.Y2_zero]

/-- The strict clearance of the `D`-tail at the cut `χ = θ − φ`:
`B_{E_D(x)}(χ) > 0` for `0 ≤ x < ψ`. -/
theorem bval_ED_chi_gt {x : ℝ} (hx : x ∈ Ico 0 ψ) (hlt : ∀ y ∈ Ioo 0 ψ, ρ y < 1) :
    -1 < bval θ f (θ - φ) (ED1 θ f x) (ED2 θ f x) := by
  set χ := θ - φ
  set g : ℝ → ℝ := fun y => bval θ f χ (ED1 θ f y) (ED2 θ f y) with hgdef
  have hgψ : g ψ = -1 := by
    simp only [hgdef]; rw [H.join1, H.join2, bval_Q_self]
  have hc1 := FiveSofa.continuous_ED1 (θ := θ) H.hf
  have hc2 := FiveSofa.continuous_ED2 (θ := θ) H.hf
  have hgc : Continuous g := by simp only [hgdef, bval]; fun_prop
  set g' : ℝ → ℝ := fun y => (1 - ρ y) * sin (y - χ) with hg'def
  have hgd : ∀ y ∈ Ioo x ψ \ E, HasDerivAt g (g' y) y := fun y hy => by
    have hI : y ∈ Ioo 0 θ := ⟨hx.1.trans_lt hy.1.1, by linarith [hy.1.2, H.hψχ, H.hφ0]⟩
    have h1 := H.hasDerivAt_ED1 hI hy.2
    have h2 := H.hasDerivAt_ED2 hI hy.2
    have e : g = fun y => -((ED1 θ f y - Y1 θ f χ) * sin χ) + (ED2 θ f y - Y2 θ f χ) * cos χ := by
      funext y; simp only [hgdef, bval]
    rw [e]
    refine ((((h1.sub_const _).mul_const _).neg).add ((h2.sub_const _).mul_const _)).congr_deriv ?_
    simp only [hg'def, sin_sub]; ring
  have hρi : IntervalIntegrable ρ volume x ψ := H.dens.integ x ψ
  have hg'i : IntervalIntegrable g' volume x ψ := by
    simp only [hg'def]
    exact ((intervalIntegrable_const).sub hρi).mul_continuousOn
      (by fun_prop : Continuous fun y => sin (y - χ)).continuousOn
  have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le g g' hx.2.le H.dens.countable
    hgc.continuousOn hgd hg'i
  have hpos : 0 < ∫ y in x..ψ, -g' y := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hg'i.neg (fun y hy => ?_) hx.2
    have h1 : 0 < 1 - ρ y := by linarith [hlt y ⟨hx.1.trans_lt hy.1, hy.2⟩]
    have h2 : 0 < sin (χ - y) := sin_pos_of_pos_of_lt_pi (by linarith [hy.2, H.hψχ])
      (by linarith [H.hπ, H.hφ0, hx.1.trans_lt hy.1])
    simp only [hg'def, show sin (y - χ) = -sin (χ - y) by rw [← sin_neg]; ring_nf]
    nlinarith
  rw [intervalIntegral.integral_neg, hFTC, hgψ] at hpos
  simp only [hgdef] at hpos
  linarith

/-- The strict clearance of the `B`-tail at the cut `φ`: `A_{E_B(t)}(φ) > 0` for
`θ − ψ < t ≤ θ`. -/
theorem aval_EB_phi_gt {t : ℝ} (ht : t ∈ Ioc (θ - ψ) θ) (hlt : ∀ y ∈ Ioo 0 ψ, ρ y < 1) :
    -1 < aval θ f φ (EB1 θ f t) (EB2 θ f t) := by
  rw [FiveSofa.aval_eq_bval H.hf, H.EB1_eq, H.EB2_eq, sub_sub_cancel]
  exact bval_ED_chi_gt H ⟨by linarith [ht.2], by linarith [ht.1]⟩ hlt

end TailD

/-! ## The tail data of `G_θ` on `π/2 < θ ≤ θ_c` -/

/-- The tail hypotheses `TailD` at the datum `(φ_G, ψ_G)` of `G_θ = sofaOfArm θ f`, with the
strict bound `ρ < 1` on the open tail. -/
structure TailG (θ : ℝ) (f ρ : ℝ → ℝ) (E : Set ℝ) : Prop where
  tail : TailD θ (phiG θ) (psiG θ) f ρ E
  hG : Gobtuse θ = sofaOfArm θ f
  lt_one : ∀ x ∈ Ioo 0 (psiG θ), ρ x < 1

theorem tailG_five {θ : ℝ} (h0 : π / 2 < θ) (h2 : θ < θ₂) :
    ∃ f ρ E, TailG θ f ρ E := by
  have H := tailD_five Ch21.po Ch21.valid h0 h2 (Ch21.sigma θ h0 h2)
  obtain ⟨a, b, D⟩ := Ch21.sigma θ h0 h2
  have S := ObtuseMono.sliceHyp_branch Ch21.po Ch21.valid ⟨h0, h2⟩ D
  have OS := ObtuseMono.oSetup_branch Ch21.po Ch21.valid ⟨h0, h2⟩
  refine ⟨ObtuseMono.armO θ, ObtuseMono.rhoB θ (obtuseFivePhaseConstants θ).1
    (obtuseFivePhaseConstants θ).2.1 (ObtuseMono.armO θ),
    FiveSofa.OSetup.breaksD θ (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1,
    ⟨?_, ObtuseMono.Gobtuse_eq_armO h2, fun x hx => ?_⟩⟩
  · rw [phiG_of_lt h2, psiG_of_lt h2]; exact H
  · rw [psiG_of_lt h2] at hx
    rcases lt_or_ge x (obtuseFivePhaseConstants θ).1 with h | h
    · rw [S.rho_I h]; norm_num
    · rw [S.rho_II h hx.2.le]
      have := OS.Fa_lt_one_tail ⟨h, hx.2.le⟩
      linarith

theorem tailG_three {θ : ℝ} (h2 : θ₂ ≤ θ) (hc : θ ≤ θc) :
    ∃ f ρ E, TailG θ f ρ E := by
  obtain ⟨H, h1, h1', hT2, -, -, -⟩ := three_hyp h2 hc
  refine ⟨threePhaseArm θ (threePhaseAngle θ), rho3 θ (threePhaseAngle θ),
    {threePhaseAngle θ, θ - threePhaseAngle θ}, ⟨?_, Gobtuse_of_le h2, fun x hx => ?_⟩⟩
  · rw [phiG_of_le h2, psiG_of_le h2]; exact tailD_three h2 hc
  · rw [psiG_of_le h2] at hx
    unfold rho3
    rw [if_pos hx.2.le]
    exact H.rho_lt_one h1 h1' hT2 hx.2

theorem tailG_exists {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) : ∃ f ρ E, TailG θ f ρ E := by
  rcases lt_or_ge θ θ₂ with h | h
  · exact tailG_five h0 h
  · exact tailG_three h hc

theorem TailG.kstar {θ : ℝ} {f ρ : ℝ → ℝ} {E : Set ℝ} (G : TailG θ f ρ E) :
    Kstar θ = capOf θ (sofaOfArm θ f) := by
  rw [Kstar, G.hG]

/-! ## Proposition 19.3.2 -/

/-- **Proposition 19.3.2** (facts on `G_θ`). Let `π/2 < θ ≤ θ_c` and `K* = K_{G_θ}`, with datum
`(φ_G, ψ_G)`, `E_B(t) = c_α(t) − u_α(t)` and `E_D(t) = c_β(t) − u_β(t)` (`tailPtB`, `tailPtD`).

* The datum bounds, **(G1)** and the area identity `A(K*) = G(θ)` of **(G4)**: `Prop1932`.
* **(G2)** `E_B(θ − ψ_G) = q(φ_G)` and `E_D(ψ_G) = q(θ − φ_G)`.
* **(G3)** `E_B([θ − ψ_G, θ]) ⊆ K*` and `V_R = E_B(θ) + (ℓ, 0)` with `ℓ ≥ 0`; mirror:
  `E_D([0, ψ_G]) ⊆ K*` and `V_L = E_D(0) − (ℓ, 0)` with `ℓ ≥ 0`.

Not included: the region description in (G4), that `N(K*) ∩ {p₂ > 0}` lies in `K*` and is the
open region bounded by `E_D|_{[0, ψ_G]}`, `q|_{I_G}`, `E_B|_{[θ − ψ_G, θ]}` and the floor. -/
theorem proposition_19_3_2 {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) :
    Prop1932 θ (psiG θ) ∧
    (tailPtB θ (Kstar θ) (θ - psiG θ) = innerC θ (Kstar θ) (phiG θ) ∧
      tailPtD (Kstar θ) (psiG θ) = innerC θ (Kstar θ) (θ - phiG θ)) ∧
    ((∀ t ∈ Icc (θ - psiG θ) θ, tailPtB θ (Kstar θ) t ∈ Kstar θ) ∧
      (∃ ℓ : ℝ, 0 ≤ ℓ ∧ VR (Kstar θ) = tailPtB θ (Kstar θ) θ + !₂[ℓ, 0]) ∧
      (∀ t ∈ Icc 0 (psiG θ), tailPtD (Kstar θ) t ∈ Kstar θ) ∧
      (∃ ℓ : ℝ, 0 ≤ ℓ ∧ VL (Kstar θ) = tailPtD (Kstar θ) 0 - !₂[ℓ, 0])) := by
  obtain ⟨f, ρ, E, G⟩ := tailG_exists h0 hc
  have H := G.tail
  have hψ0 := H.hψ0
  have hψχ := H.hψχ
  have hφ0 := H.hφ0
  have hθ := H.hθ
  refine ⟨prop1932_holds Ch21.po Ch21.valid Ch21.sigma θ h0 hc, ?_, ?_⟩ <;> rw [G.kstar]
  · refine ⟨?_, ?_⟩
    · rw [TailD.tailPtB_eq H ⟨by linarith, by linarith⟩, H.A.innerC_K ⟨hφ0, by linarith⟩,
        H.joinB1, H.joinB2]
    · rw [TailD.tailPtD_eq H ⟨hψ0.le, by linarith⟩, H.A.innerC_K ⟨by linarith, by linarith⟩,
        H.join1, H.join2]
  have hEBθ : (!₂[EB1 θ f θ, 0] : ℝ²) ∈ capOf θ (sofaOfArm θ f) := by
    rw [H.A.mem_K_iff, mk_zero, mk_one, ← TailD.EB2_self H]
    exact H.memB ⟨by linarith, le_rfl⟩
  have hED0 : (!₂[ED1 θ f 0, 0] : ℝ²) ∈ capOf θ (sofaOfArm θ f) := by
    rw [H.A.mem_K_iff, mk_zero, mk_one]
    have h := H.mem 0 ⟨le_rfl, hψ0.le⟩
    rwa [TailD.ED2_zero H] at h
  refine ⟨fun t ht => ?_, ⟨floorR (capOf θ (sofaOfArm θ f)) - EB1 θ f θ, ?_, ?_⟩,
    fun t ht => ?_, ⟨ED1 θ f 0 - floorL (capOf θ (sofaOfArm θ f)), ?_, ?_⟩⟩
  · rw [TailD.tailPtB_eq H ⟨by linarith [ht.1], ht.2⟩, H.A.mem_K_iff, mk_zero, mk_one]
    exact H.memB ht
  · exact sub_nonneg.2 (C2076.P2052.le_sliceR H.A.isCompact_K hEBθ)
  · rw [TailD.tailPtB_eq H ⟨hθ.le, le_rfl⟩, VR, TailD.EB2_self H]
    ext i; fin_cases i <;> simp
  · rw [TailD.tailPtD_eq H ⟨ht.1, by linarith [ht.2]⟩, H.A.mem_K_iff, mk_zero, mk_one]
    exact H.mem t ht
  · exact sub_nonneg.2 (C2076.P2052.sliceL_le H.A.isCompact_K hED0)
  · rw [TailD.tailPtD_eq H ⟨le_rfl, hθ.le⟩, VL, TailD.ED2_zero H]
    ext i; fin_cases i <;> simp [floorL]

/-! ## Lemma 19.3.3(b) -/

/-- **Lemma 19.3.3(b)** (the tail body of `G_θ`). Let `π/2 < θ ≤ θ_c`, `φ = φ_G` and
`T = θ − ψ_G`. Then `A_{E_B(t)}(r) ≥ 0` for `t ∈ [T, θ]`, `r ∈ [φ, θ]`, and `A_{E_B(t)}(φ) > 0`
for `t ∈ (T, θ]`. The mirror statement for the `D`-tail, with `χ = θ − φ`: `B_{E_D(t)}(r) ≥ 0`
for `t ∈ [0, ψ_G]`, `r ∈ [0, χ]`, and `B_{E_D(t)}(χ) > 0` for `t ∈ [0, ψ_G)`. -/
theorem lemma_19_3_3_b {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) :
    ((∀ t ∈ Icc (θ - psiG θ) θ, ∀ r ∈ Icc (phiG θ) θ,
        0 ≤ wallAz θ (Kstar θ) (tailPtB θ (Kstar θ) t) r) ∧
      ∀ t ∈ Ioc (θ - psiG θ) θ, 0 < wallAz θ (Kstar θ) (tailPtB θ (Kstar θ) t) (phiG θ)) ∧
    ((∀ t ∈ Icc 0 (psiG θ), ∀ r ∈ Icc 0 (θ - phiG θ),
        0 ≤ wallBz θ (Kstar θ) (tailPtD (Kstar θ) t) r) ∧
      ∀ t ∈ Ico 0 (psiG θ), 0 < wallBz θ (Kstar θ) (tailPtD (Kstar θ) t) (θ - phiG θ)) := by
  obtain ⟨f, ρ, E, G⟩ := tailG_exists h0 hc
  have H := G.tail
  have hψ0 := H.hψ0
  have hψχ := H.hψχ
  have hφ0 := H.hφ0
  have hθ := H.hθ
  rw [G.kstar]
  refine ⟨⟨fun t ht r hr => ?_, fun t ht => ?_⟩, ⟨fun t ht r hr => ?_, fun t ht => ?_⟩⟩
  · rw [TailD.wallAz_eq H ⟨by linarith [hr.1], hr.2⟩, TailD.tailPtB_eq H
      ⟨by linarith [ht.1], ht.2⟩, mk_zero, mk_one]
    linarith [H.clearB hr ht]
  · rw [TailD.wallAz_eq H ⟨hφ0, by linarith⟩, TailD.tailPtB_eq H
      ⟨by linarith [ht.1], ht.2⟩, mk_zero, mk_one]
    linarith [TailD.aval_EB_phi_gt H ht G.lt_one]
  · rw [TailD.wallBz_eq H ⟨hr.1, by linarith [hr.2]⟩, TailD.tailPtD_eq H
      ⟨ht.1, by linarith [ht.2]⟩, mk_zero, mk_one]
    linarith [H.clear r hr t ht]
  · rw [TailD.wallBz_eq H ⟨by linarith, by linarith⟩, TailD.tailPtD_eq H
      ⟨ht.1, by linarith [ht.2]⟩, mk_zero, mk_one]
    linarith [TailD.bval_ED_chi_gt H ht G.lt_one]

end AngledSofa.Obtuse.PatternI.Ch19P1932
