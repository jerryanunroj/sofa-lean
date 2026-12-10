import SofaProof.Paper.Ch13_L1332
import SofaProof.ThreeSofa.NicheFacts

/-!
# Lemma 13.4.4 (The three-phase arm is a balanced datum)

If the matching equation (13.11) holds (`ThreePhaseSpec θ t₁`, with `π/2 < θ < π`), then
`(f; t₁, θ - t₁)` is a balanced datum (Definition 13.3.1, `Ch13.BalancedDatum`) for the
three-phase arm `f = threePhaseArm θ t₁`, with
`(ρ_α, ρ_β) = (0, 1/2)` on `[0, t₁)`, `((1 + G)/2, (1 + F)/2)` on `[t₁, θ - t₁]` and
`(1/2, 0)` on `(θ - t₁, θ]`, `F(t₁) = 0`, `G(t₁) = G₁`, and `D = G₁(c - 1/2)/(2 S₁(h))`.

The derivative `f'` is `armDeriv3` (piecewise, from (13.7) and the middle equations (13.8));
the breaks are `{t₁, θ - t₁}`.  The tables hold off the breaks.  At a break the paper reads the
densities through one-sided limits; on `[t₁, θ - t₁]` and at `t₁` the table `ObtuseMono.rhoB` already
holds as stated.
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set MeasureTheory FiveSofa ObtuseMono Filter Topology

/-- The derivative of the three-phase arm off the two switches: `f_I'` on phase I,
`s F' = (1 + G)/2 + c F` on the middle phase, and `-g_I'(θ - t)` on the last phase. -/
def armDeriv3 (θ t₁ t : ℝ) : ℝ :=
  if t < t₁ then -sin t / (2 * sin θ) + lam3 θ t₁ * cos t
  else if t < θ - t₁ then (1 + Gm θ t₁ (t - θ / 2)) / 2 + cos θ * Fm θ t₁ (t - θ / 2)
  else -(-cos (θ - t) / 2 + cos θ * sin (θ - t) / (2 * sin θ) - lam3 θ t₁ * cos (θ - (θ - t)))

namespace Hyp

variable {θ t₁ : ℝ} (H : Hyp θ t₁)
include H

set_option linter.unusedSectionVars false

theorem continuous_Fm : Continuous (Fm θ t₁) :=
  continuous_iff_continuousAt.2 fun ξ => (H.hasDerivAt_Fm ξ).continuousAt

theorem continuous_Gm : Continuous (Gm θ t₁) :=
  continuous_iff_continuousAt.2 fun ξ => (H.hasDerivAt_Gm ξ).continuousAt

theorem Am_eq (ξ : ℝ) : Am θ t₁ ξ = tan (θ / 2) + sin θ * Fm θ t₁ ξ := by
  rw [Fm]; field_simp [H.sin_ne]; ring

theorem Am_neg_eq (ξ : ℝ) : Am θ t₁ (-ξ) = tan (θ / 2) + sin θ * Gm θ t₁ ξ := by
  rw [Gm]; field_simp [H.sin_ne]; ring

theorem t1_lt_sub : t₁ < θ - t₁ := by linarith [H.t1_lt]

theorem armDeriv3_I {t : ℝ} (ht : t < t₁) :
    armDeriv3 θ t₁ t = -sin t / (2 * sin θ) + lam3 θ t₁ * cos t := by
  rw [armDeriv3, if_pos ht]

theorem armDeriv3_mid {t : ℝ} (h1 : t₁ < t) (h2 : t < θ - t₁) :
    armDeriv3 θ t₁ t = (1 + Gm θ t₁ (t - θ / 2)) / 2 + cos θ * Fm θ t₁ (t - θ / 2) := by
  rw [armDeriv3, if_neg (not_lt.2 h1.le), if_pos h2]

theorem armDeriv3_V {t : ℝ} (h : θ - t₁ < t) :
    armDeriv3 θ t₁ t =
      -(-cos (θ - t) / 2 + cos θ * sin (θ - t) / (2 * sin θ) - lam3 θ t₁ * cos (θ - (θ - t))) := by
  rw [armDeriv3, if_neg (not_lt.2 (H.t1_lt_sub.trans h).le), if_neg (not_lt.2 h.le)]

theorem hasDerivAt_arm3 {r : ℝ} (hr : r ∈ Ioo 0 θ \ ({t₁, θ - t₁} : Set ℝ)) :
    HasDerivAt (threePhaseArm θ t₁) (armDeriv3 θ t₁ r) r := by
  obtain ⟨⟨hr0, hrθ⟩, hn⟩ := hr
  have hn1 : r ≠ t₁ := fun h => hn (Or.inl h)
  have hn2 : r ≠ θ - t₁ := fun h => hn (Or.inr h)
  rcases lt_or_gt_of_ne hn1 with h1 | h1
  · rw [H.armDeriv3_I h1]
    refine (hasDerivAt_fI θ _ r).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h1] with t ht using H.arm_le ht.le
  rcases lt_or_gt_of_ne hn2 with h2 | h2
  · rw [H.armDeriv3_mid h1 h2]
    have hF := ((H.hasDerivAt_Fm (r - θ / 2)).comp_sub_const r (θ / 2)).const_mul (sin θ)
      |>.const_add (tan (θ / 2))
    have e : (fun t => tan (θ / 2) + sin θ * Fm θ t₁ (t - θ / 2)) =
        fun t => Am θ t₁ (t - θ / 2) := funext fun t => (H.Am_eq _).symm
    rw [e] at hF
    have hF' : HasDerivAt (fun t => Am θ t₁ (t - θ / 2))
        ((1 + Gm θ t₁ (r - θ / 2)) / 2 + cos θ * Fm θ t₁ (r - θ / 2)) r :=
      hF.congr_deriv (by rw [mul_div_cancel₀ _ H.sin_ne])
    refine hF'.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1 h2] with t ht using H.arm_mid ht.1.le ht.2.le
  · rw [H.armDeriv3_V h2]
    have hg := (hasDerivAt_gI θ (lam3 θ t₁) (θ - r)).comp_const_sub θ r
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h2] with t ht using H.arm_ge ht.le

theorem intervalIntegrable_armDeriv3 : IntervalIntegrable (armDeriv3 θ t₁) volume 0 θ := by
  have hF := H.continuous_Fm
  have hG := H.continuous_Gm
  have i1 : IntervalIntegrable (armDeriv3 θ t₁) volume 0 t₁ :=
    intervalIntegrable_of_eqOn_Ioo (k := fun t => -sin t / (2 * sin θ) + lam3 θ t₁ * cos t)
      H.t1_pos.le (Continuous.continuousOn (by fun_prop)) fun t ht => H.armDeriv3_I ht.2
  have i2 : IntervalIntegrable (armDeriv3 θ t₁) volume t₁ (θ - t₁) :=
    intervalIntegrable_of_eqOn_Ioo
      (k := fun t => (1 + Gm θ t₁ (t - θ / 2)) / 2 + cos θ * Fm θ t₁ (t - θ / 2))
      H.t1_lt_sub.le (Continuous.continuousOn (by fun_prop)) fun t ht => H.armDeriv3_mid ht.1 ht.2
  have i3 : IntervalIntegrable (armDeriv3 θ t₁) volume (θ - t₁) θ :=
    intervalIntegrable_of_eqOn_Ioo (k := fun t =>
      -(-cos (θ - t) / 2 + cos θ * sin (θ - t) / (2 * sin θ) - lam3 θ t₁ * cos (θ - (θ - t))))
      (by linarith [H.t1_pos]) (Continuous.continuousOn (by fun_prop)) fun t ht => H.armDeriv3_V ht.1
  exact (i1.trans i2).trans i3

theorem breaks_mirror {r : ℝ} (hr : r ∉ ({t₁, θ - t₁} : Set ℝ) ∪
    (fun r => θ - r) '' ({t₁, θ - t₁} : Set ℝ)) : r ≠ t₁ ∧ r ≠ θ - t₁ :=
  ⟨fun h => hr (Or.inl (Or.inl h)), fun h => hr (Or.inl (Or.inr h))⟩

/-- The `ρ_β` table of Lemma 13.4.4 off the breaks. -/
theorem rhoBeta_eq {r : ℝ} (_hr : r ∈ Ioo 0 θ) (h1 : r ≠ t₁) (h2 : r ≠ θ - t₁) :
    Ch13.rhoBeta θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) r = rhoB θ t₁ (θ - t₁) (threePhaseArm θ t₁) r := by
  have hs := H.sin_ne
  have hsc := sin_sq_add_cos_sq θ
  have hτ := H.tau_mul
  set l := lam3 θ t₁
  rcases lt_or_gt_of_ne h1 with ha | ha
  · -- phase I: `ρ_β = 1/2`
    have hV : θ - t₁ < θ - r := by linarith
    rw [show rhoB θ t₁ (θ - t₁) (threePhaseArm θ t₁) r = 1 / 2 by simp [rhoB, ha],
      Ch13.rhoBeta, H.armDeriv3_V hV, H.arm_le ha.le, H.arm_ge hV.le, sub_sub_cancel]
    simp only [fI, gI]
    rw [sin_sub θ r, cos_sub θ r]
    field_simp
    linear_combination (-(1 + cos r + 2 * lam3 θ t₁ * sin θ * sin r)) * hsc
  rcases lt_or_gt_of_ne h2 with hb | hb
  · -- middle phase: `ρ_β = (1 + F)/2`
    have hm1 : t₁ < θ - r := by linarith
    have hm2 : θ - r < θ - t₁ := by linarith
    have hR : rhoB θ t₁ (θ - t₁) (threePhaseArm θ t₁) r =
        (1 + Fa θ (threePhaseArm θ t₁) r) / 2 := by
      simp [rhoB, not_lt.2 ha.le, hb.le]
    rw [hR, Ch13.rhoBeta, H.armDeriv3_mid hm1 hm2, H.arm_mid ha.le hb.le,
      H.arm_mid hm1.le hm2.le, Fa, H.arm_mid ha.le hb.le]
    have e1 : θ - r - θ / 2 = -(r - θ / 2) := by ring
    rw [e1]
    have eG : Gm θ t₁ (-(r - θ / 2)) = Fm θ t₁ (r - θ / 2) := by simp [Gm, Fm]
    have eF : Fm θ t₁ (-(r - θ / 2)) = Gm θ t₁ (r - θ / 2) := by simp [Gm, Fm]
    rw [eG, eF, H.Am_neg_eq, H.Am_eq]
    field_simp
    linear_combination 2 * hτ
  · -- last phase: `ρ_β = 0`
    have hI : θ - r < t₁ := by linarith
    have hR : rhoB θ t₁ (θ - t₁) (threePhaseArm θ t₁) r = 0 := by
      simp [rhoB, not_lt.2 (H.t1_lt_sub.trans hb).le, not_le.2 hb]
    rw [hR, Ch13.rhoBeta, H.armDeriv3_I hI, H.arm_ge hb.le, H.arm_le hI.le]
    simp only [fI, gI, sub_sub_cancel]
    rw [show sin r = sin θ * cos (θ - r) - cos θ * sin (θ - r) by rw [← sin_sub, sub_sub_cancel]]
    field_simp
    ring

/-- **Lemma 13.4.4**: under the matching equation (13.11), `(f; t₁, θ - t₁)` is a balanced datum
for the three-phase arm. -/
theorem balancedDatum :
    Ch13.BalancedDatum θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) t₁ (θ - t₁) {t₁, θ - t₁} where
  hθ := H.θ_pos
  hθπ := H.lt
  hf := H.continuous_arm
  hS := (countable_singleton _).insert _
  hd := fun r hr => H.hasDerivAt_arm3 hr
  hi := H.intervalIntegrable_armDeriv3
  hf0 := by
    rw [H.arm_le H.t1_pos.le, fI, cos_zero, sin_zero]; field_simp [H.sin_ne]; norm_num
  hφ := H.t1_pos
  hφθ := H.t1_lt
  hφψ := H.t1_lt_sub
  hψ := le_rfl
  hrho := fun r hr => by
    obtain ⟨n1, n2⟩ := H.breaks_mirror hr.2
    exact H.rhoBeta_eq hr.1 n1 n2
  junction1 := by
    have := ((Ch13.lemma_13_2_4_c H.sin_ne H.continuous_arm).2.1 (θ - t₁)).1
    rw [this, Ga, sub_sub_cancel, H.arm_le le_rfl, H.fI_t1]
    simp
  junction2 := by
    have := ((Ch13.lemma_13_2_4_c H.sin_ne H.continuous_arm).2.1 (θ - t₁)).2
    rw [this, Ga, sub_sub_cancel, H.arm_le le_rfl, H.fI_t1]
    simp

/-- **Lemma 13.4.4**, in full: the balanced datum, the density tables for `(ρ_α, ρ_β)` off the
breaks, `F(t₁) = 0`, `G(t₁) = G₁` and `D = G₁(c - 1/2)/(2 S₁(h))`. -/
theorem lemma_13_4_4 :
    Ch13.BalancedDatum θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) t₁ (θ - t₁) {t₁, θ - t₁} ∧
    (∀ r ∈ Ioo 0 t₁, Ch13.rhoAlpha θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) r = 0 ∧
      Ch13.rhoBeta θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) r = 1 / 2) ∧
    (∀ r ∈ Ioo t₁ (θ - t₁),
      Ch13.rhoAlpha θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) r =
        (1 + Ga θ (threePhaseArm θ t₁) r) / 2 ∧
      Ch13.rhoBeta θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) r =
        (1 + Fa θ (threePhaseArm θ t₁) r) / 2) ∧
    (∀ r ∈ Ioo (θ - t₁) θ, Ch13.rhoAlpha θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) r = 1 / 2 ∧
      Ch13.rhoBeta θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) r = 0) ∧
    FF θ t₁ t₁ = 0 ∧ GG θ t₁ t₁ = G1 θ t₁ ∧
    D3 θ t₁ = G1 θ t₁ * (cos θ - 1 / 2) / (2 * S₁ θ (hh θ t₁)) := by
  have ht := H.t1_lt_sub
  have ht0 := H.t1_pos
  have hα : ∀ r ∈ Ioo 0 θ, r ≠ t₁ → r ≠ θ - t₁ →
      Ch13.rhoAlpha θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) r =
        rhoB θ t₁ (θ - t₁) (threePhaseArm θ t₁) (θ - r) := fun r hr h1 h2 => by
    have := Ch13.rhoBeta_eq_rhoAlpha θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) (θ - r)
    rw [sub_sub_cancel] at this
    rw [← this, H.rhoBeta_eq ⟨by linarith [hr.2], by linarith [hr.1]⟩
      (fun h => h2 (by linarith)) (fun h => h1 (by linarith))]
  refine ⟨H.balancedDatum, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, H.FF_t1, ?_, ?_⟩
  · have hr' : r ∈ Ioo 0 θ := ⟨hr.1, by linarith [hr.2]⟩
    refine ⟨?_, ?_⟩
    · rw [hα r hr' hr.2.ne (by linarith [hr.2])]
      simp [rhoB, not_lt.2 (show t₁ ≤ θ - r by linarith [hr.2]),
        not_le.2 (show θ - r > θ - t₁ by linarith [hr.2])]
    · rw [H.rhoBeta_eq hr' hr.2.ne (by linarith [hr.2])]
      simp [rhoB, hr.2]
  · have hr' : r ∈ Ioo 0 θ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    refine ⟨?_, ?_⟩
    · rw [hα r hr' hr.1.ne' hr.2.ne]
      simp [rhoB, not_lt.2 (show t₁ ≤ θ - r by linarith [hr.2]),
        show θ - r ≤ θ - t₁ by linarith [hr.1], Ga, Fa]
    · rw [H.rhoBeta_eq hr' hr.1.ne' hr.2.ne]
      simp [rhoB, not_lt.2 hr.1.le, hr.2.le]
  · have hr' : r ∈ Ioo 0 θ := ⟨by linarith [hr.1], hr.2⟩
    refine ⟨?_, ?_⟩
    · rw [hα r hr' (by linarith [hr.1]) hr.1.ne']
      simp [rhoB, show θ - r < t₁ by linarith [hr.1]]
    · rw [H.rhoBeta_eq hr' (by linarith [hr.1]) hr.1.ne']
      simp [rhoB, not_lt.2 (show t₁ ≤ r by linarith [hr.1]), not_le.2 hr.1]
  · rw [H.GG_I le_rfl, G1]
  · have hS := S₁_pos H.lt H.hh_pos H.hh_le
    rw [H.D3_eq, div_eq_div_iff H.sin_ne (by positivity)]
    have hE := H.E3_mul
    linear_combination (cos θ - 1 / 2) * hE

end Hyp

end AngledSofa.ThreeSofa
