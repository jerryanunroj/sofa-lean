import SofaProof.Paper.Ch13_SweptNicheNN
import SofaProof.Paper.Ch13L1337
import SofaProof.Paper.Ch15L1522
import SofaProof.Obtuse.PatternI.W2092GThreeStrict
import SofaProof.Obtuse.PatternI.Ch20ThetaPlusBounds

/-!
# Theorem 13.4.5 (three-phase validity) and Theorem 13.6.1(d) on `[θ₂, θ₃]`

## Theorem 13.4.5

Theorem 13.4.5 is stated for every `θ ∈ (π/2, π)` and every solution `t₁ ∈ (0, θ/2)` of
(13.11) with (T1)–(T3).  The repository's earlier route (`ThreeSofa.Hyp.three_of_assembly`)
needed the extra hypotheses `θ ≤ 5π/6`, `cos θ < -1/4` and `G(0) > 0`, and did not use (T3).
Here (T3) replaces the first two:

* (T3) and `ψ = θ - t₁ > π/2` (from (T1), `Hyp.psi_gt`) give the width estimate
  `1 - sin ψ ≤ (sin t₁)/2` (`Hyp.one_sub_sin_psi_le_of_T3`), since
  `1 - sin ψ = 1 - cos (ψ - π/2) ≤ (ψ - π/2)²/2`; that estimate is the hypothesis `hW` of the
  topology and area arguments (`Hyp.isPreconnected_sofa`, `Hyp.volume_eq`);
* the same estimate gives `sin ψ > 1/2`, which is what `θ ≤ 5π/6` was used for in the half-width
  bound `ℓ > 0` and in `E_D(0) ∈ G_θ` (`Hyp.halfWidth_pos_of_sin`, `Hyp.ED_mem_of_sin`).

`theorem_13_4_5` proves the printed conclusions: `ρ_β ≥ 0` in the form (13.13) (`1/2 ≤ ρ_β ≤ 1`
on `[0, ψ]` and `ρ_β = 0` after `ψ`), `ℓ > 0`, (N2) (the tails and the core miss every open
wedge), and that `S = G_θ` is a moving sofa of area `∫₀^θ ρ_β (1 + cos t) dt` ((13.4), the
specification's `threePhaseArea`).

**Departure.** One hypothesis is added: `G(0) ≥ 0`.  The swept-niche identity of
Section 16.5.1 (`ThreeSofa.SweptNiche`), through which this repository proves Proposition 13.3.5,
uses the strict rise of the inner-corner height `q₂` on phase I, and that needs `G ≥ 0` there.
The paper's Remark 13.4.6 says no sign of `G(0)` is needed; its argument goes through the Jordan
curve `Σ ∪ b` instead, which is not formalized.  On the three-phase range `[θ₂, θ₃]`, the only
range where the paper applies Theorem 13.4.5, `G(0) ≥ 0` holds (Theorem 13.6.1(c)), so
Theorem 13.6.1(d) is not affected.  Of (N1) only the parts used in this route are restated:
the tail `E_D` rises strictly, and the core lies strictly above the floor and below the top
of the cap.  The simple-arc and rectangle-width clauses of (N1) are not restated, since the
repository's assembly does not go through them.

## Theorem 13.6.1(d)

`theorem_13_6_1_d`: for every `θ ∈ [θ₂, θ₃]` and the solution `t₁` of (13.11), (T1), (T2) and
(T3) hold, and `G_θ` is a moving sofa with area (13.4).  This is the printed range.  Before this
file the repository had it on `[θ₂, θc]` only (`ThreeSofa.T1_on`, `T2_on`,
`assemblyConclusion_on`).  The new inputs:

* (T2) on `[β, θ₃]`, `β = arccos (-3/4)` (`Hyp.T2_of_cos_ge`): the existing proof
  (`Hyp.T2_of_ge`) uses `S₁(h) ≤ h C₀(h)` and stops at `β`.  The Padé bound
  `(15 + 6κ₃²h²) S₁ ≤ h (15 + κ₃²h²) C₀` (`Obtuse.PatternI.S₁_le_pade2`) with `κ₃² ≥ 5/7`
  gives `S₁ ≤ 0.695 C₀` and then `G₁ < 0.8983`, hence `2G₁ + G₁² < 3 - 4d²` up to
  `cos θ = -4/5`.  This is the inequality `U < U_* = 2√(1 - d²)` of (15.21).
* (T3) (`Hyp.T3_of_range`): Lemma 13.3.7 with `C = 1`, from `t₁ ≥ δ/2` (`Hyp.t1_ge_half_delta`,
  (15.20)) and `tan δ = -c/s ≤ 4/3 < 2`, as in the paper.
* `G(0) ≥ 0` (`G0_nonneg_of_le_θ₃`): `λs² - 1 = s² G(0)` is strictly decreasing with its zero at
  `θ₃` (Theorem 13.6.1(c), `Theta3.m₃_pos_of_lt_θ₃` with the proved
  `Theta3.L1522.matchedSpeedAntitone_uncond`).
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set MeasureTheory

set_option linter.unusedSectionVars false

namespace Hyp

variable {θ t₁ : ℝ} (H : Hyp θ t₁)
include H

/-! ## (T3) gives the width estimate -/

/-- **(T3) gives the width estimate `1 - sin ψ ≤ (sin t₁)/2`**, with `ψ = θ - t₁ > π/2`. -/
theorem one_sub_sin_psi_le_of_T3 (h1 : 0 < G1 θ t₁) (h3 : T3 θ t₁) :
    1 - sin (θ - t₁) ≤ sin t₁ / 2 := by
  have hψ := H.psi_gt h1
  unfold T3 at h3
  rw [max_eq_left (by linarith)] at h3
  have e : sin (θ - t₁) = cos (θ - t₁ - π / 2) := by
    rw [show θ - t₁ = (θ - t₁ - π / 2) + π / 2 by ring, sin_add_pi_div_two]; ring_nf
  have hc := one_sub_sq_div_two_le_cos (x := θ - t₁ - π / 2)
  rw [e]
  linarith

/-- `sin ψ > 1/2` under (T1) and (T3). -/
theorem half_lt_sin_psi_of_T3 (h1 : 0 < G1 θ t₁) (h3 : T3 θ t₁) : 1 / 2 < sin (θ - t₁) := by
  have hψ := H.psi_gt h1
  unfold T3 at h3
  rw [max_eq_left (by linarith)] at h3
  have e : sin (θ - t₁) = cos (θ - t₁ - π / 2) := by
    rw [show θ - t₁ = (θ - t₁ - π / 2) + π / 2 by ring, sin_add_pi_div_two]; ring_nf
  have hc := one_sub_sq_div_two_le_cos (x := θ - t₁ - π / 2)
  have := sin_le_one t₁
  rw [e]
  linarith

/-! ## The half-width and the base point, from `sin ψ > 1/2` -/

variable (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁)
include h1 h1' h2

/-- **The half-width is positive** (Lemma 13.3.2): `ℓ = ∫₀^ψ ρ_β cos > 0`, given
`sin ψ > 1/2`. -/
theorem halfWidth_pos_of_sin (hs : 1 / 2 < sin (θ - t₁)) :
    0 < ∫ r in (0 : ℝ)..(θ - t₁), rho θ t₁ r * cos r := by
  have hψ := H.psi_gt h1
  have hrc : Continuous fun r => rho θ t₁ r * cos r := H.continuous_rho.mul continuous_cos
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
    (hrc.intervalIntegrable _ _) (hrc.intervalIntegrable _ _)]
  have hA : ∫ r in (0 : ℝ)..(π / 2), 1 / 2 * cos r ≤
      ∫ r in (0 : ℝ)..(π / 2), rho θ t₁ r * cos r := by
    refine intervalIntegral.integral_mono_on (by linarith [pi_pos])
      ((continuous_const.mul continuous_cos).intervalIntegrable _ _)
      (hrc.intervalIntegrable _ _) fun r hr => ?_
    have := H.rho_ge_half h1 h1' h2 (hr.2.trans hψ.le)
    have : 0 ≤ cos r := cos_nonneg_of_mem_Icc ⟨by linarith [hr.1, pi_pos], hr.2⟩
    nlinarith
  have hB : ∫ r in (π / 2)..(θ - t₁), cos r ≤
      ∫ r in (π / 2)..(θ - t₁), rho θ t₁ r * cos r := by
    refine intervalIntegral.integral_mono_on hψ.le (continuous_cos.intervalIntegrable _ _)
      (hrc.intervalIntegrable _ _) fun r hr => ?_
    have := H.rho_le_one h1 h1' h2 hr.2
    have : cos r ≤ 0 :=
      cos_nonpos_of_pi_div_two_le_of_le hr.1 (by linarith [hr.2, H.lt, pi_pos, H.t1_pos])
    nlinarith
  rw [intervalIntegral.integral_const_mul, integral_cos, sin_pi_div_two, sin_zero] at hA
  rw [integral_cos, sin_pi_div_two] at hB
  linarith

/-- **`E_D(0)` lies inside the `β`-wall** (Lemma 13.3.3), given `ℓ ≥ 0`. -/
theorem bW_ED_le_of_hw (hℓ : 0 ≤ ∫ r in (0 : ℝ)..(θ - t₁), rho θ t₁ r * cos r) {t : ℝ}
    (ht : t ∈ Icc 0 θ) :
    bW θ (threePhaseArm θ t₁) t (Cb0 θ (threePhaseArm θ t₁) 0) 0 ≤ 0 := by
  set ψ := θ - t₁
  have hψ0 : 0 ≤ ψ := by simp only [ψ]; linarith [H.t1_lt, H.θ_pos]
  have hψ := H.integral_rho_sin_sub hψ0 le_rfl t
  rw [← H.Cb0_sub hψ0 le_rfl] at hℓ
  have hsin_t : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, H.lt])
  have hZ := H.Cb1_zero
  rw [bW_eq_Cb]
  have hCbψ := (H.Cb_const (t := θ) (by linarith [H.t1_pos])).2
  rw [H.Cb1_self] at hCbψ
  have hℓt := mul_nonneg hℓ hsin_t
  rcases le_total t ψ with h | h
  · have key := H.integral_rho_sin_sub ht.1 h t
    have hrs : Continuous fun r => rho θ t₁ r * sin (t - r) :=
      H.continuous_rho.mul (by fun_prop)
    have hneg : 0 ≤ ∫ r in t..ψ, -(rho θ t₁ r * sin (t - r)) := by
      refine intervalIntegral.integral_nonneg h fun r hr => ?_
      have := H.rho_ge_half h1 h1' h2 hr.2
      have : sin (t - r) ≤ 0 :=
        sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hr.1])
          (by have : ψ = θ - t₁ := rfl; linarith [hr.2, ht.1, H.lt, H.t1_pos])
      nlinarith
    rw [intervalIntegral.integral_neg] at hneg
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0)
      (b := t) (c := ψ) (hrs.intervalIntegrable _ _) (hrs.intervalIntegrable _ _)
    rw [← hCbψ, hZ] at hψ
    rw [hZ] at key
    linarith
  · obtain ⟨e0, e1⟩ := H.Cb_const h
    rw [e0, e1, ← hCbψ]
    nlinarith

/-- **`E_D(0)` lies inside the `α`-wall** (Lemma 13.3.3), by reflection, given `ℓ ≥ 0`. -/
theorem aW_ED_le_of_hw (hℓ : 0 ≤ ∫ r in (0 : ℝ)..(θ - t₁), rho θ t₁ r * cos r) {t : ℝ}
    (ht : t ∈ Icc 0 θ) :
    aW θ (threePhaseArm θ t₁) t (Cb0 θ (threePhaseArm θ t₁) 0) 0 ≤ 0 := by
  rw [aW_eq_reflect H.continuous_arm]
  have hb := H.bW_ED_le_of_hw h1 h1' h2 hℓ (t := θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hm := H.mid_sub_ED_nonneg h1 h1' h2
  have : 0 ≤ sin (θ - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2])
    (by linarith [ht.1, H.lt])
  nlinarith

/-- **The left end `E_D(0)` of the base lies in the three-phase sofa**, given `sin ψ > 1/2`. -/
theorem ED_mem_of_sin (hs : 1 / 2 < sin (θ - t₁)) :
    !₂[Cb0 θ (threePhaseArm θ t₁) 0, 0] ∈ threePhaseSofa θ t₁ := by
  have hℓ := (H.halfWidth_pos_of_sin h1 h1' h2 hs).le
  rw [threePhaseSofa, mem_sofaOfArm_iff' H.θ_pos.le H.sin_ne H.continuous_arm]
  exact ⟨⟨le_rfl, zero_le_one⟩, fun t ht => ⟨H.aW_ED_le_of_hw h1 h1' h2 hℓ ht,
    H.bW_ED_le_of_hw h1 h1' h2 hℓ ht, Or.inl (H.bW_ED_ge h1 h1' h2 ht)⟩⟩

/-- **The three-phase sofa is a moving sofa with area (13.4)**, from (T1), (T2), (T3) and
`G(0) ≥ 0`. -/
theorem three_of_T3 (h3 : T3 θ t₁) (hG0 : 0 ≤ GG θ t₁ 0) :
    (∃ m, IsMovingSofa θ (threePhaseSofa θ t₁) m) ∧
      volume (threePhaseSofa θ t₁) = ENNReal.ofReal (threePhaseArea θ t₁) := by
  have hW := H.one_sub_sin_psi_le_of_T3 h1 h3
  have hN := H.sweptNiche_nn h1 hG0 h1' h2
  refine ⟨isMovingSofa_sofaOfArm H.θ_pos.le
    (continuous_pathOfArm θ H.continuous_arm).continuousOn
    ⟨⟨_, H.ED_mem_of_sin h1 h1' h2 (H.half_lt_sin_psi_of_T3 h1 h3)⟩,
      H.isPreconnected_sofa h1 h1' h2 hW hN⟩, ?_⟩
  rw [H.threePhaseArea_eq]
  exact H.volume_eq h1 h1' h2 hW hN

end Hyp

/-! ## Theorem 13.4.5 -/

/-- **Theorem 13.4.5 (Three-phase validity)**, with the added hypothesis `G(0) ≥ 0` (see the
module docstring).  Let `π/2 < θ < π` and let `t₁ ∈ (0, θ/2)` solve (13.11)
(`ThreePhaseSpec θ t₁`).  Assume (T1), (T2), (T3).  Then, writing `ψ = θ - t₁`,
`f = threePhaseArm θ t₁`, `ρ_β = g' + (f + c g)/s`:

1. (13.13) `ρ_β ≥ 0`: `ρ_β = 1/2` on `(0, t₁)`, `1/2 ≤ ρ_β ≤ 1` on `(t₁, ψ)` and `ρ_β = 0` on
   `(ψ, θ)`; the continuous radius `rho θ t₁` of the area formula takes values in `[1/2, 1]`
   on `[0, ψ]`;
2. `ℓ = ∫₀^ψ ρ_β cos > 0`;
3. (N1), the parts used here: the tail height `E_D₂` rises strictly on `[0, ψ]`, and the inner
   corner satisfies `0 < q₂(t) ≤ q₂(θ/2) < 1` for `0 < t < θ`;
4. (N2): the D-tail `E_D([0, ψ])`, the core `q([t₁, ψ])` and the B-tail (their mirror images
   under `σ(x, y) = (2x₀ - x, y)`) miss every open wedge `W(t) = {A < 0, B < 0}`, `0 ≤ t ≤ θ`;
5. `S = G_θ` is a moving sofa with area `∫₀^θ ρ_β (1 + cos t) dt` ((13.4)). -/
theorem theorem_13_4_5 {θ t₁ : ℝ} (hθ : π / 2 < θ) (hθ' : θ < π) (hs : ThreePhaseSpec θ t₁)
    (hT1 : T1 θ t₁) (hT2 : T2 θ t₁) (hT3 : T3 θ t₁) (hG0 : 0 ≤ GG θ t₁ 0) :
    -- (13.13)
    (∀ r ∈ Ioo 0 θ, r ≠ t₁ → r ≠ θ - t₁ →
      ∃ g', HasDerivAt (fun t => threePhaseArm θ t₁ (θ - t)) g' r ∧
        0 ≤ g' + (threePhaseArm θ t₁ r + cos θ * threePhaseArm θ t₁ (θ - r)) / sin θ ∧
        g' + (threePhaseArm θ t₁ r + cos θ * threePhaseArm θ t₁ (θ - r)) / sin θ ≤ 1) ∧
    (∀ r ∈ Icc 0 (θ - t₁), 1 / 2 ≤ rho θ t₁ r ∧ rho θ t₁ r ≤ 1) ∧
    -- `ℓ > 0`
    0 < ∫ r in (0 : ℝ)..(θ - t₁), rho θ t₁ r * cos r ∧
    -- (N1), the parts used here
    StrictMonoOn (ey θ t₁) (Icc 0 (θ - t₁)) ∧
    (∀ t ∈ Ioo 0 θ, 0 < qy θ t₁ t ∧ qy θ t₁ t ≤ Hn θ t₁) ∧ Hn θ t₁ < 1 ∧
    -- (N2)
    (∀ x ∈ Icc 0 (θ - t₁), ∀ t ∈ Icc 0 θ,
      ¬ (aW θ (threePhaseArm θ t₁) t (ex θ t₁ x) (ey θ t₁ x) < -1 ∧
        bW θ (threePhaseArm θ t₁) t (ex θ t₁ x) (ey θ t₁ x) < -1) ∧
      ¬ (aW θ (threePhaseArm θ t₁) t (2 * x0 θ t₁ - ex θ t₁ x) (ey θ t₁ x) < -1 ∧
        bW θ (threePhaseArm θ t₁) t (2 * x0 θ t₁ - ex θ t₁ x) (ey θ t₁ x) < -1)) ∧
    (∀ κ ∈ Icc t₁ (θ - t₁), ∀ t ∈ Icc 0 θ,
      ¬ (aW θ (threePhaseArm θ t₁) t (qx θ t₁ κ) (qy θ t₁ κ) < -1 ∧
        bW θ (threePhaseArm θ t₁) t (qx θ t₁ κ) (qy θ t₁ κ) < -1)) ∧
    -- the sofa and its area
    (∃ m, IsMovingSofa θ (threePhaseSofa θ t₁) m) ∧
      volume (threePhaseSofa θ t₁) = ENNReal.ofReal (threePhaseArea θ t₁) := by
  have H : Hyp θ t₁ := ⟨hθ, hθ', hs⟩
  obtain ⟨h1, h1'⟩ := hT1
  have hsψ := H.half_lt_sin_psi_of_T3 h1 hT3
  refine ⟨?_, fun r hr => H.rho_mem h1 h1' hT2 hr.2, H.halfWidth_pos_of_sin h1 h1' hT2 hsψ,
    H.ey_strictMono h1 h1' hT2, fun t ht => ⟨H.qy_pos_nn h1 hG0 ht,
      H.qy_le_Hn_nn h1 hG0 (Ioo_subset_Icc_self ht)⟩, H.Hn_lt_one h1 h1' hT2, ?_,
    fun κ hκ t ht => H.not_wedge_q h1 h1' hT2 hκ ht, H.three_of_T3 h1 h1' hT2 hT3 hG0⟩
  · intro r hr hr1 hr2
    rcases lt_or_gt_of_ne hr1 with hlt | hgt
    · obtain ⟨g', hg, he⟩ := H.rhoβ_I hlt
      exact ⟨g', hg, by rw [he]; norm_num, by rw [he]; norm_num⟩
    rcases lt_or_gt_of_ne hr2 with hlt' | hgt'
    · obtain ⟨g', hg, he⟩ := H.rhoβ_mid hgt hlt'
      have hm := H.rho_mem h1 h1' hT2 hlt'.le
      exact ⟨g', hg, by rw [he]; linarith [hm.1], by rw [he]; exact hm.2⟩
    · obtain ⟨g', hg, he⟩ := H.rhoβ_V hgt'
      exact ⟨g', hg, by rw [he], by rw [he]; norm_num⟩
  · intro x hx t ht
    refine ⟨H.not_wedge_ED h1 h1' hT2 hx ht, fun h => ?_⟩
    have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have ea := aW_reflect H.continuous_arm (θ := θ) (θ - t) (ex θ t₁ x) (ey θ t₁ x)
    have eb := bW_reflect H.continuous_arm (θ := θ) (θ - t) (ex θ t₁ x) (ey θ t₁ x)
    rw [sub_sub_cancel] at ea eb
    rw [x0, ea, eb] at h
    exact H.not_wedge_ED h1 h1' hT2 hx ht' ⟨h.2, h.1⟩

/-! ## (T2) up to `cos θ = -4/5` -/

namespace Hyp

variable {θ t₁ : ℝ} (H : Hyp θ t₁)
include H

/-- **(T2) for `2π/3 ≤ θ` and `-4/5 ≤ cos θ ≤ -3/4`**, from `G₁ ≤ 1`: the inequality
`U < U_* = 2√(1 - d²)` of (15.21), proved with the Padé bound on `S₁/C₀` (see the module
docstring). -/
theorem T2_of_cos_ge (h1' : G1 θ t₁ ≤ 1) (hθa : 2 * π / 3 ≤ θ) (hc1 : -(4 / 5) ≤ cos θ)
    (hc2 : cos θ ≤ -(3 / 4)) : T2 θ t₁ := by
  have hs := H.sin_pos
  have hsc := sin_sq_add_cos_sq θ
  have hK57 : 5 / 7 ≤ kappa3Sq θ := by
    unfold kappa3Sq
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hK : 0 ≤ kappa3Sq θ := by linarith
  -- `h < π/4`, as in `Hyp.T2_of_ge`
  have hT : ThreePhaseMatch.tTwo θ ≤ t₁ := by
    by_contra hlt
    push Not at hlt
    have hb : 0 < ThreePhaseMatch.bb θ := by unfold ThreePhaseMatch.bb; linarith
    have h0 := ThreePhaseMatch.F₂_strictAntiOn hs hb
      ⟨H.t1_pos.le, by linarith [H.t1_lt, H.lt]⟩
      ⟨(ThreePhaseMatch.tTwo_pos H.gt H.lt).le, (ThreePhaseMatch.tTwo_lt_pi_div_two H.gt H.lt).le⟩ hlt
    rw [ThreePhaseMatch.F₂_tTwo H.gt H.lt] at h0
    have hG := H.G1_mul
    unfold ThreePhaseMatch.F₂ at h0
    have hσ := mul_pos hs H.sin_t1_pos
    nlinarith
  have hh2 : ThreePhaseMatch.hTwo θ ≤ ThreePhaseMatch.hTwo (2 * π / 3) := by
    rcases hθa.lt_or_eq with h | h
    · exact (ThreePhaseMatch.hTwo_strictAnti (by linarith [pi_pos]) h H.lt (by
        rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num)).le
    · rw [h]
  have hhq : hh θ t₁ < 0.7854 := by
    have h3 := ThreePhaseMatch.hTwo_two_pi_div_three_lt
    have h4 := pi_lt_d4
    unfold ThreePhaseMatch.hTwo at h3 hh2
    unfold hh
    norm_num at h4 ⊢
    linarith
  have hh0 := H.hh_pos
  -- the matching equation and the Padé bound
  have hm := H.G1_mul_Dm
  unfold ThreePhaseMatch.Dm ThreePhaseMatch.dd at hm
  have hC := ThreePhaseMatch.C₀_pos_of_nonneg (h := hh θ t₁) hK
  have hS0 := ThreePhaseMatch.S₁_nonneg (θ := θ) (ξ := hh θ t₁) H.sin_ne hh0.le
    (by linarith [pi_gt_three])
  have hP := Obtuse.PatternI.S₁_le_pade2 H.gt H.lt hK hh0.le (by linarith [pi_gt_three])
  have hG0 := H.G1_pos
  set G := G1 θ t₁
  set C := C₀ θ (hh θ t₁)
  set S := S₁ θ (hh θ t₁)
  set k := kappa3Sq θ
  set h := hh θ t₁
  -- `h (15 + k h²) ≤ 0.695 (15 + 6 k h²)`
  have hpoly : h * (15 + k * h ^ 2) ≤ 0.695 * (15 + 6 * k * h ^ 2) := by
    have hq : 0 ≤ h ^ 2 * (4.17 - h) := mul_nonneg (sq_nonneg h) (by linarith)
    have hk : 5 / 7 * (h ^ 2 * (4.17 - h)) ≤ k * (h ^ 2 * (4.17 - h)) :=
      mul_le_mul_of_nonneg_right hK57 hq
    nlinarith [mul_nonneg hh0.le (show (0 : ℝ) ≤ 0.7854 - h by linarith),
      mul_nonneg (mul_nonneg hh0.le hh0.le) (show (0 : ℝ) ≤ 0.7854 - h by linarith)]
  have hD : 0 < 15 + 6 * k * h ^ 2 := by positivity
  have hS : S ≤ 0.695 * C := by
    have : (15 + 6 * k * h ^ 2) * S ≤ (15 + 6 * k * h ^ 2) * (0.695 * C) := by
      calc (15 + 6 * k * h ^ 2) * S ≤ h * (15 + k * h ^ 2) * C := hP
        _ ≤ 0.695 * (15 + 6 * k * h ^ 2) * C := mul_le_mul_of_nonneg_right hpoly hC.le
        _ = (15 + 6 * k * h ^ 2) * (0.695 * C) := by ring
    exact le_of_mul_le_mul_left this hD
  -- `s ≥ 3/5`, `d ≥ 1/4`
  have hs35 : 3 / 5 ≤ sin θ := by nlinarith
  have hGb : G < 0.8983 := by
    by_contra hle
    push Not at hle
    have e1 : 0.8983 * (3 / 5 * C) ≤ G * (sin θ * C) := by
      have := mul_le_mul_of_nonneg_right hs35 hC.le
      nlinarith
    have e2 : 0.8983 * (1 / 4 * S) ≤ G * ((-cos θ - 1 / 2) * S) := by
      have h14 : 1 / 4 * S ≤ (-cos θ - 1 / 2) * S :=
        mul_le_mul_of_nonneg_right (by linarith) hS0
      nlinarith
    nlinarith
  refine Or.inr fun t ht => ?_
  rw [H.FF_mid (by linarith [ht.2]) (by linarith [ht.1])]
  refine H.Fm_lt_one_of (by nlinarith) ?_
  unfold hh; linarith [ht.2]

/-- **(T3) on the three-phase range**: Lemma 13.3.7 with `C = 1`, for `-4/5 ≤ cos θ < -1/4`. -/
theorem T3_of_range (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1) (hc4 : cos θ < -(1 / 4))
    (hc1 : -(4 / 5) ≤ cos θ) : T3 θ t₁ := by
  have hge := H.t1_ge_half_delta h1 h1' hc4
  have hs := H.sin_pos
  have hsc := sin_sq_add_cos_sq θ
  have hs35 : 3 / 5 ≤ sin θ := by nlinarith
  have hη0 : 0 < θ - π / 2 := by linarith [H.gt]
  have hη : θ - π / 2 < π / 2 := by linarith [H.lt]
  have htan : tan (θ - π / 2) < 2 := by
    rw [tan_eq_sin_div_cos, sin_sub_pi_div_two, cos_sub_pi_div_two, div_lt_iff₀ hs]
    linarith
  have h := Ch13.lemma_13_3_7 hη0 hη H.t1_pos H.t1_lt_pi_div_two
    (by rw [show (1 : ℝ) + 1 = 2 by norm_num]; exact hge) (by rw [one_pow, one_mul]; linarith) one_pos
  unfold T3
  simpa using h

end Hyp

/-! ## Theorem 13.6.1(d) on `[θ₂, θ₃]` -/

/-- `[θ₂, θ₃] ⊆ I₃`. -/
theorem mem_range_of_le_θ₃ {θ : ℝ} (h2 : θ₂ ≤ θ) (h3 : θ ≤ Theta3.θ₃) : θ ∈ threePhaseRange :=
  ⟨θ₂_mem.1.trans h2, h3.trans Theta3.θ₃_lt_θR.le⟩

/-- **`G(0) ≥ 0` on `[θ₂, θ₃]`** (Theorem 13.6.1(c)): `λs² - 1 = s² G(0)` is strictly decreasing
on `I₃` and vanishes at `θ₃`. -/
theorem G0_nonneg_of_le_θ₃ {θ t₁ : ℝ} (h2 : θ₂ ≤ θ) (h3 : θ ≤ Theta3.θ₃)
    (hs : ThreePhaseSpec θ t₁) : 0 ≤ GG θ t₁ 0 := by
  have hθ := mem_range_of_le_θ₃ h2 h3
  obtain ⟨hgt, hlt, -⟩ := mem_threePhaseRange_bounds hθ
  have H : Hyp θ t₁ := ⟨hgt, hlt, hs⟩
  have hm : 0 ≤ Theta3.m₃ θ := by
    rcases h3.lt_or_eq with h | h
    · exact (Theta3.m₃_pos_of_lt_θ₃ Theta3.L1522.matchedSpeedAntitone_uncond hθ h).le
    · rw [h]; exact Theta3.theta3Spec_θ₃.2.ge
  rw [← Theta3.m₃_eq_sq_mul_G0 hgt hlt, ← H.eq_angle, ← H.GG_zero] at hm
  have : 0 < sin θ ^ 2 := by have := H.sin_pos; positivity
  by_contra hneg
  push Not at hneg
  nlinarith

/-- **Theorem 13.6.1(d)** on the printed range `[θ₂, θ₃]`: for every `θ ∈ [θ₂, θ₃]` and the
solution `t₁` of (13.11), the conditions (T1)–(T3) of Theorem 13.4.5 hold, and the three-phase
set `G_θ = threePhaseSofa θ t₁` is a moving sofa with area (13.4). -/
theorem theorem_13_6_1_d :
    ∀ θ t₁ : ℝ, θ₂ ≤ θ → θ ≤ Theta3.θ₃ → ThreePhaseSpec θ t₁ →
      T1 θ t₁ ∧ T2 θ t₁ ∧ T3 θ t₁ ∧
        (∃ m, IsMovingSofa θ (threePhaseSofa θ t₁) m) ∧
        volume (threePhaseSofa θ t₁) = ENNReal.ofReal (threePhaseArea θ t₁) := by
  intro θ t₁ h2 h3 hs
  have hθ := mem_range_of_le_θ₃ h2 h3
  obtain ⟨hgt, hlt, -⟩ := mem_threePhaseRange_bounds hθ
  have H : Hyp θ t₁ := ⟨hgt, hlt, hs⟩
  have hT1 := T1_of_mem hθ h2 hs
  have hc1 : -(4 / 5) ≤ cos θ := by
    have := cos_le_cos_of_nonneg_of_le_pi H.θ_pos.le (arccos_le_pi _) hθ.2
    rwa [cos_arccos (by norm_num) (by norm_num)] at this
  have hc4 : cos θ < -(1 / 4) := by linarith [cos_lt_of_θ₂_le h2 hlt]
  have hT2 : T2 θ t₁ := by
    rcases le_total θ Theta3.β with hβ | hβ
    · exact T2_of_le_β h2 hβ hs
    · have hc2 : cos θ ≤ -(3 / 4) := by
        have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) hlt.le hβ
        rwa [cos_arccos (by norm_num) (by norm_num)] at this
      have hθa : 2 * π / 3 ≤ θ := by
        by_contra hlt'
        push Not at hlt'
        have := cos_lt_cos_of_nonneg_of_le_pi H.θ_pos.le (by linarith [pi_pos]) hlt'
        rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at this
        linarith
      exact H.T2_of_cos_ge hT1.2 hθa hc1 hc2
  have hT3 := H.T3_of_range hT1.1 hT1.2 hc4 hc1
  exact ⟨hT1, hT2, hT3, H.three_of_T3 hT1.1 hT1.2 hT2 hT3 (G0_nonneg_of_le_θ₃ h2 h3 hs)⟩

end AngledSofa.ThreeSofa
