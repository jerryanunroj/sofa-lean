import SofaProof.Obtuse.PatternI.W2092GRegAbs
import SofaProof.Obtuse.PatternI.W2092GThreeStrict
import SofaProof.Acute.Uniq2RegTools

/-!
# Proposition 20.9.1 on the three-phase range `[θ₂, θc]`

For `θ₂ ≤ θ ≤ θc`, `G_θ = threePhaseSofa θ t₁` (`t₁ = threePhaseAngle θ`) is regularly closed.
We apply `regClosed_of_niche` (`W2092GRegAbs.lean`) to the following data.

* `K` is the cap (Lemma 13.3.2), a closed convex set (`FiveSofa.convex_cap`). Its slice at
  height `y ∈ [0, 1]` is `[Lc(y), 2x₀ − Lc(y)]` (`ThreeSofa.Hyp.cap_iff`).
* `σ = Ln` is the left boundary of the niche: the tail `E_D` below `q₂(ψ)` and the right half of
  the core above (`ThreeSofa.Ln`). It is continuous, because both pieces are inverses of
  strictly monotone continuous functions and they agree at the junction `E_D(ψ) = q(ψ)`.
* By the swept niche calculation (Section 16.5.1, `ThreeSofa.sweptNiche_on'`), `G_θ = K ∖ N`.
* The points beside `Σ` are interior to `K`. The cap is strictly wider than the rectangle
  `[x₀ − ℓ, x₀ + ℓ] × [0, 1]` at every height `0 < y < 1`: `Lc(y) < c_β₁(0) = x₀ − ℓ ≤ Ln(y)`,
  because `∫₀^r ρ_β cos > 0` for `0 < r ≤ ψ` (the strict form of the bound in the proof of
  Lemma 13.3.6). The half-width `ℓ` is positive (`ThreeSofa.Hyp.halfWidth_pos`), so
  `(x₀, y)` is interior to `K`. A point of the open segment from an interior point to a point of
  `K` is interior.

## Main statements

* `ThreeSofa.Hyp.continuousOn_Ln`, `ThreeSofa.Hyp.Ln_top`.
* `ThreeSofa.Hyp.sofa_eq_cap_sdiff`: `threePhaseSofa θ t₁ = K ∖ N`.
* `ThreeSofa.Hyp.closure_interior_three`, `three_reg2091`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set
open AngledSofa.FiveSofa (pt pt_zero pt_one)

/-- A point between two points of a horizontal line lies in the open segment between them. -/
theorem pt_mem_openSegment {x₁ x x₂ y : ℝ} (h1 : x₁ < x) (h2 : x < x₂) :
    pt x y ∈ openSegment ℝ (pt x₁ y) (pt x₂ y) := by
  have hne : x₂ - x₁ ≠ 0 := by linarith
  refine ⟨(x₂ - x) / (x₂ - x₁), (x - x₁) / (x₂ - x₁), div_pos (by linarith) (by linarith),
    div_pos (by linarith) (by linarith), by field_simp; ring, ?_⟩
  ext i
  fin_cases i
  · simp [AngledSofa.FiveSofa.pt]
    field_simp
    ring
  · simp [AngledSofa.FiveSofa.pt]
    field_simp
    ring

end AngledSofa.Obtuse.PatternI

namespace AngledSofa.ThreeSofa.Hyp

open Real Set AngledSofa.Obtuse.PatternI
open AngledSofa.FiveSofa (pt pt_zero pt_one cap InCap)

variable {θ t₁ : ℝ} (H : Hyp θ t₁)
  (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁)
include H h1 h1' h2

set_option linter.unusedSectionVars false

/-- **The left boundary of the niche is continuous** in the height. -/
theorem continuousOn_Ln : ContinuousOn (Ln θ t₁) (Icc 0 (Hn θ t₁)) := by
  have hE := H.qy_psi_pos h1
  have hEH := H.qy_psi_le_Hn h1 h1' h2
  have hψ : θ - t₁ ∈ Icc 0 (θ - t₁) := ⟨H.psi_pos.le, le_rfl⟩
  have hψc : θ - t₁ ∈ Icc (θ / 2) (θ - t₁) := ⟨by linarith [H.t1_lt], le_rfl⟩
  have hD : ContinuousOn (Function.invFunOn (ey θ t₁) (Icc 0 (θ - t₁)))
      (Icc 0 (qy θ t₁ (θ - t₁))) := by
    have := Acute.continuousOn_invFunOn_image isCompact_Icc H.continuous_ey.continuousOn
      (H.ey_strictMono h1 h1' h2).injOn
    rw [H.image_ey h1 h1' h2] at this
    exact this
  have hQ : ContinuousOn (Function.invFunOn (qy θ t₁) (Icc (θ / 2) (θ - t₁)))
      (Icc (qy θ t₁ (θ - t₁)) (Hn θ t₁)) := by
    have := Acute.continuousOn_invFunOn_image isCompact_Icc H.continuous_qy.continuousOn
      (H.qy_strictAnti h1).injOn
    rw [H.image_qy h1 h1' h2] at this
    exact this
  have hc1 : ContinuousOn (Ln θ t₁) (Icc 0 (qy θ t₁ (θ - t₁))) := by
    refine (H.continuous_ex.comp_continuousOn hD).congr fun y hy => ?_
    simp only [Ln, if_pos hy.2, Function.comp]
  have hc2 : ContinuousOn (Ln θ t₁) (Icc (qy θ t₁ (θ - t₁)) (Hn θ t₁)) := by
    refine (H.continuous_qx.comp_continuousOn hQ).congr fun y hy => ?_
    simp only [Ln, Function.comp]
    split_ifs with h
    · have hy' : y = qy θ t₁ (θ - t₁) := le_antisymm h hy.1
      subst hy'
      have hmD : qy θ t₁ (θ - t₁) ∈ ey θ t₁ '' Icc 0 (θ - t₁) := by
        rw [H.image_ey h1 h1' h2]; exact ⟨hE.le, le_rfl⟩
      have hmQ : qy θ t₁ (θ - t₁) ∈ qy θ t₁ '' Icc (θ / 2) (θ - t₁) := ⟨_, hψc, rfl⟩
      obtain ⟨hD1, hD2⟩ := invFunOn_spec hmD
      obtain ⟨hQ1, hQ2⟩ := invFunOn_spec hmQ
      have eD := (H.ey_strictMono h1 h1' h2).injOn hD1 hψ (hD2.trans H.qy_psi)
      have eQ := (H.qy_strictAnti h1).injOn hQ1 hψc hQ2
      rw [eD, eQ, H.qx_psi]
    · rfl
  have := hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc hE.le hEH] at this

/-- The top of the left boundary of the niche is the apex `x₀`. -/
theorem Ln_top : Ln θ t₁ (Hn θ t₁) = x0 θ t₁ := by
  have hm : θ / 2 ∈ Icc (θ / 2) (θ - t₁) := ⟨le_rfl, by linarith [H.t1_lt]⟩
  have hlt : qy θ t₁ (θ - t₁) < Hn θ t₁ :=
    (H.qy_strictAnti h1) hm ⟨by linarith [H.t1_lt], le_rfl⟩ (by linarith [H.t1_lt])
  obtain ⟨κ, hκ, e1, e2⟩ := H.Ln_core h1 h1' h2 ⟨hlt, le_rfl⟩
  have : κ = θ / 2 := (H.qy_strictAnti h1).injOn hκ hm e1
  rw [e2, this, H.qx_half]

/-- **`G = K ∖ N`**, from the swept niche (Section 16.5.1). -/
theorem sofa_eq_cap_sdiff (hN : SweptNiche θ t₁) :
    threePhaseSofa θ t₁ =
      cap θ (threePhaseArm θ t₁) \ nicheOf (Ln θ t₁) (Hn θ t₁) (2 * x0 θ t₁) := by
  ext p
  rw [threePhaseSofa, FiveSofa.mem_sofaOfArm_iff' H.θ_pos H.sin_ne H.continuous_arm p]
  constructor
  · rintro ⟨hc, hw⟩
    refine ⟨hc, fun hn => ?_⟩
    obtain ⟨t, ht, hwt⟩ := (hN (p 0) (p 1) hc.1 hc.2.1).2 ⟨hn.2.1, hn.2.2.1, hn.2.2.2⟩
    exact hw t ht hwt
  · rintro ⟨hc, hn⟩
    refine ⟨hc, fun t ht hwt => ?_⟩
    have := (hN (p 0) (p 1) hc.1 hc.2.1).1 ⟨t, ht, hwt⟩
    exact hn ⟨hc.1, this⟩

variable (hW : 1 - sin (θ - t₁) ≤ sin t₁ / 2)
include hW

/-- `∫₀^r ρ_β cos > 0` for `0 < r ≤ ψ` (the strict form of `int_rho_cos_nonneg`). -/
theorem int_rho_cos_pos {r : ℝ} (h0 : 0 < r) (hr : r ≤ θ - t₁) :
    0 < ∫ u in (0 : ℝ)..r, rho θ t₁ u * cos u := by
  have hrc : Continuous fun r => rho θ t₁ r * cos r := H.continuous_rho.mul continuous_cos
  rcases le_total r (π / 2) with h | h
  · refine intervalIntegral.intervalIntegral_pos_of_pos_on (hrc.intervalIntegrable _ _)
      (fun u hu => ?_) h0
    have := H.rho_ge_half h1 h1' h2 (r := u) (by linarith [hu.2])
    have := cos_pos_of_mem_Ioo ⟨by linarith [hu.1, pi_pos], hu.2.trans_le h⟩
    nlinarith
  · rw [int_split hrc 0 (π / 2)]
    have hA : ∫ u in (0 : ℝ)..(π / 2), 1 / 2 * cos u ≤
        ∫ u in (0 : ℝ)..(π / 2), rho θ t₁ u * cos u :=
      int_le (by linarith [pi_pos]) (by fun_prop) hrc fun u hu => by
        have := H.rho_ge_half h1 h1' h2 (r := u) (by linarith [hu.2])
        have := cos_nonneg_of hu.1 hu.2
        nlinarith
    have hB : ∫ u in (π / 2)..r, cos u ≤ ∫ u in (π / 2)..r, rho θ t₁ u * cos u :=
      int_le h continuous_cos hrc fun u hu => by
        have := H.rho_le_one h1 h1' h2 (r := u) (hu.2.trans hr)
        have := cos_nonpos_of hu.1 (by linarith [hu.2, H.psi_lt_pi])
        nlinarith
    rw [intervalIntegral.integral_const_mul, int_cos, sin_zero, sin_pi_div_two] at hA
    rw [int_cos, sin_pi_div_two] at hB
    have := H.sin_ge_of h1 h1' h2 hW h hr
    have ht1 : t₁ < π / 2 := by linarith [H.t1_lt_delta h1, H.lt]
    have : sin t₁ < 1 := by
      rw [← sin_pi_div_two]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [H.t1_pos, pi_pos]) le_rfl ht1
    linarith

/-- **The cap is strictly wider than the rectangle**: `Lc(y) < c_β₁(0)` for `0 < y < 1`. -/
theorem Lc_lt_cx0 {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : Lc θ t₁ y < cx θ t₁ 0 := by
  obtain ⟨r, hr, e1, e2⟩ := H.Lc_spec h1 h1' h2 ⟨hy.1.le, hy.2.le⟩
  have hr0 : r ≠ 0 := fun e => by rw [e, H.cy_zero] at e1; linarith [hy.2]
  have := H.int_rho_cos_pos h1 h1' h2 hW (lt_of_le_of_ne hr.1 (Ne.symm hr0)) hr.2
  rw [e2, cx, cx, intervalIntegral.integral_same]
  linarith

/-- **Proposition 20.9.1** for a three-phase datum. -/
theorem closure_interior_three (hN : SweptNiche θ t₁) (h56 : θ ≤ 5 * π / 6) :
    closure (interior (threePhaseSofa θ t₁)) = threePhaseSofa θ t₁ := by
  set f := threePhaseArm θ t₁
  have hH0 : 0 < Hn θ t₁ := (H.qy_psi_pos h1).trans_le (H.qy_psi_le_Hn h1 h1' h2)
  have hH1 := H.Hn_le_one h1 h1' h2
  have hℓ : cx θ t₁ 0 < x0 θ t₁ := by
    have := H.x0_sub_cx0
    have := H.halfWidth_pos h1 h1' h2 h56
    linarith
  -- the cap through its slices
  have hcap : ∀ x y, y ∈ Icc (0 : ℝ) 1 → Lc θ t₁ y ≤ x → x ≤ 2 * x0 θ t₁ - Lc θ t₁ y →
      pt x y ∈ cap θ f := by
    intro x y hy hl hr
    have := (H.cap_iff hy h1 h1' h2).2 ⟨hl, hr⟩
    show InCap θ f (pt x y 0) (pt x y 1)
    rw [pt_zero, pt_one]
    exact ⟨hy.1, hy.2, this⟩
  have hrect : ∀ x ∈ Icc (cx θ t₁ 0) (2 * x0 θ t₁ - cx θ t₁ 0), ∀ y ∈ Icc (0 : ℝ) 1,
      pt x y ∈ cap θ f := by
    intro x hx y hy
    have := H.Lc_le_cx0 h1 h1' h2 hW hy
    exact hcap x y hy (by linarith [hx.1]) (by linarith [hx.2])
  have hmid : ∀ y ∈ Ioo (0 : ℝ) 1, pt (x0 θ t₁) y ∈ interior (cap θ f) := fun y hy =>
    mem_interior_of_rect hrect ⟨hℓ, by linarith⟩ hy
  have hne : (interior (cap θ f)).Nonempty :=
    ⟨_, hmid (1 / 2) (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)⟩
  have hint : ∀ y ∈ Ioo 0 (Hn θ t₁), ∃ ε > 0, ∀ δ ∈ Ioo 0 ε,
      pt (Ln θ t₁ y - δ) y ∈ interior (cap θ f) ∧
        pt (2 * x0 θ t₁ - Ln θ t₁ y + δ) y ∈ interior (cap θ f) := by
    intro y hy
    have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le hH1⟩
    have hyc : y ∈ Icc (0 : ℝ) 1 := ⟨hy1.1.le, hy1.2.le⟩
    have hL := H.Lc_lt_cx0 h1 h1' h2 hW hy1
    have hLn := H.cx0_le_Ln h1 h1' h2 hW ⟨hy.1.le, hy.2.le⟩
    have hLx := H.Ln_le_x0 h1 h1' h2 ⟨hy.1.le, hy.2.le⟩
    have hA : pt (Lc θ t₁ y) y ∈ cap θ f := hcap _ y hyc le_rfl (by linarith)
    have hA' : pt (2 * x0 θ t₁ - Lc θ t₁ y) y ∈ cap θ f := hcap _ y hyc (by linarith) le_rfl
    refine ⟨Ln θ t₁ y - Lc θ t₁ y, by linarith, fun δ hδ => ⟨?_, ?_⟩⟩
    · have hs := pt_mem_openSegment (y := y) (show Lc θ t₁ y < Ln θ t₁ y - δ by linarith [hδ.2])
        (show Ln θ t₁ y - δ < x0 θ t₁ by linarith [hδ.1])
      rw [openSegment_symm] at hs
      exact (FiveSofa.convex_cap θ f).openSegment_interior_closure_subset_interior (hmid y hy1)
        (subset_closure hA) hs
    · have hs := pt_mem_openSegment (y := y)
        (show x0 θ t₁ < 2 * x0 θ t₁ - Ln θ t₁ y + δ by linarith [hδ.1])
        (show 2 * x0 θ t₁ - Ln θ t₁ y + δ < 2 * x0 θ t₁ - Lc θ t₁ y by linarith [hδ.2])
      exact (FiveSofa.convex_cap θ f).openSegment_interior_closure_subset_interior (hmid y hy1)
        (subset_closure hA') hs
  refine regClosed_of_niche (FiveSofa.isClosed_cap θ f) (FiveSofa.convex_cap θ f) hne hH0
    (H.continuousOn_Ln h1 h1' h2) (by rw [H.Ln_top h1 h1' h2]; ring) hint
    (H.sofa_eq_cap_sdiff h1 h1' h2 hN) (isClosed_sofaOfArm _ _)

end AngledSofa.ThreeSofa.Hyp

namespace AngledSofa.Obtuse.PatternI

open Real Set AngledSofa.Obtuse

/-- **Proposition 20.9.1 on `[θ₂, θc]`**: `G_θ` is regularly closed. -/
theorem three_reg2091 {θ : ℝ} (h2 : θ₂ ≤ θ) (hc : θ ≤ θc) :
    closure (interior (Gobtuse θ)) = Gobtuse θ := by
  obtain ⟨H, h1, h1', hT2, hN, hW, -⟩ := three_hyp h2 hc
  have hβ : θ ≤ Theta3.β := hc.trans (Theta3.θc_lt_β' ThreePhaseMatch.g3StrictAnti).le
  have h56 : θ ≤ 5 * π / 6 := by linarith [Theta3.β_le, pi_lt_d2]
  rw [Gobtuse_of_le h2]
  exact H.closure_interior_three h1 h1' hT2 hW hN h56

end AngledSofa.Obtuse.PatternI
