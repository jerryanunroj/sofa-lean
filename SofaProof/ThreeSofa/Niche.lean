import SofaProof.ThreeSofa.NicheFacts
import SofaProof.ThreeSofa.Slices
import SofaProof.FiveSofa.SliceAssembly
import SofaProof.Theta3.Gap
import SofaProof.ThreePhase.G3Mono

/-!
# The swept niche of the three-phase sofa (Section 16.5.1)

We prove `SweptNiche θ t₁`: above the floor, the open wedges `W(t)` sweep out exactly the open
niche bounded by the tail `E_D`, the core `q` and their mirror images.  The argument is the
paper's (Lemma 8.5.5, "The region swept by the wedges", applied as in Section 16.5.1):

* at a height `0 ≤ y < H` the union `U_y` of the wedge slices is an open interval, because the
  times with apex above `y` form an interval (`q₂` rises strictly to `H` at `θ/2` and falls
  strictly afterward) and the slices `(L_t(y), R_t(y))` vary continuously
  (`FiveSofa.isPreconnected_wedgeSlice`);
* the left niche boundary point `(Ln(y), y)` lies on the tail or the core, which miss every open
  wedge (the clearances (N2)), so it is not in `U_y`; it is the left end of the slice of the wedge
  whose boundary ray passes through it, or a limit of such ends at an apex, so it is in the
  closure of `U_y`.  The right end follows by reflection;
* hence `U_y = (Ln(y), 2x₀ - Ln(y))` (`FiveSofa.eq_Ioo_of_mem_closure`), and no wedge reaches
  height `H`.

The only analytic input beyond (T1) and (T2) is `G(0) > 0`, i.e. `λ s² > 1`
(Theorem 13.6.1(c), `Theta3.G0_pos_of_θc_le`), which gives `G > 0` on phase I.
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set Filter Topology

set_option linter.unusedSectionVars false

/-- The union of the open wedges at height `y`. -/
abbrev wS (θ t₁ y : ℝ) : Set ℝ := FiveSofa.wedgeSlice θ (threePhaseArm θ t₁) y

theorem mem_wS_iff (θ t₁ x y : ℝ) :
    x ∈ wS θ t₁ y ↔ ∃ t ∈ Icc 0 θ, aW θ (threePhaseArm θ t₁) t x y < -1 ∧
      bW θ (threePhaseArm θ t₁) t x y < -1 := Iff.rfl

namespace Hyp

variable {θ t₁ : ℝ} (H : Hyp θ t₁)
include H

/-- The union of the wedges is symmetric about `x = x₀`. -/
theorem wS_reflect {x y : ℝ} (hx : x ∈ wS θ t₁ y) : 2 * x0 θ t₁ - x ∈ wS θ t₁ y := by
  obtain ⟨t, ht, ha, hb⟩ := (mem_wS_iff θ t₁ x y).1 hx
  refine (mem_wS_iff θ t₁ _ y).2 ⟨θ - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_, ?_⟩
  · have := aW_reflect H.continuous_arm (θ := θ) t x y
    rw [x0]; rw [this]; exact hb
  · have := bW_reflect H.continuous_arm (θ := θ) t x y
    rw [x0]; rw [this]; exact ha

/-- The axis point `x₀` is in the slice of `W(θ/2)` below `H`. -/
theorem x0_mem {y : ℝ} (hy : y < Hn θ t₁) : x0 θ t₁ ∈ wS θ t₁ y := by
  have hθ := H.θ_pos
  have hm : θ / 2 ∈ Ioo 0 θ := ⟨by linarith, by linarith⟩
  have hs : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi hm.1 (by linarith [H.lt])
  have hc : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [H.lt]⟩
  refine ⟨θ / 2, Ioo_subset_Icc_self hm,
    (FiveSofa.inWedge_iff_slice hθ H.lt hm (x0 θ t₁) y).2 ⟨?_, ?_⟩⟩
  · change qx θ t₁ (θ / 2) + (y - qy θ t₁ (θ / 2)) * cos (θ / 2) / sin (θ / 2) < x0 θ t₁
    rw [H.qx_half]
    have : (y - qy θ t₁ (θ / 2)) * cos (θ / 2) / sin (θ / 2) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by rw [Hn] at hy; linarith) hc) hs
    linarith
  · change x0 θ t₁ < qx θ t₁ (θ / 2) - (y - qy θ t₁ (θ / 2)) * cos (θ - θ / 2) / sin (θ - θ / 2)
    rw [H.qx_half, show θ - θ / 2 = θ / 2 by ring]
    have : (y - qy θ t₁ (θ / 2)) * cos (θ / 2) / sin (θ / 2) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by rw [Hn] at hy; linarith) hc) hs
    linarith

variable (h1 : 0 < G1 θ t₁) (hG0 : 0 < GG θ t₁ 0)
include h1 hG0

/-- The union of the wedges at a height `y ≥ 0` is preconnected (Lemma 8.5.5). -/
theorem isPreconnected_wS {y : ℝ} (hy : 0 ≤ y) : IsPreconnected (wS θ t₁ y) :=
  FiveSofa.isPreconnected_wedgeSlice H.θ_pos H.lt H.continuous_arm hy
    (FiveSofa.isPreconnected_times (Q := FiveSofa.Q2 θ (threePhaseArm θ t₁))
      (H.qy_strictMono h1 hG0).monotoneOn (fun t => H.qy_sym t) y)

/-- A point on the `β`-boundary line of `W(τ)` at a height `0 ≤ y ≤ q₂(τ)` is in the closure of
the union of the wedges, unless it is the top apex `q(θ/2)` (proof of Lemma 8.5.5). -/
theorem mem_closure_of_bline {τ p y : ℝ} (hτ : τ ∈ Ioo 0 θ)
    (hb : bW θ (threePhaseArm θ t₁) τ p y = -1) (hy0 : 0 ≤ y) (hyq : y ≤ qy θ t₁ τ)
    (hne : τ ≠ θ / 2 ∨ y < qy θ t₁ τ) : p ∈ closure (wS θ t₁ y) := by
  have h0 := H.θ_pos
  have hπ := H.lt
  have hf := H.continuous_arm
  have hL : FiveSofa.Lw θ (threePhaseArm θ t₁) τ y = p := by
    rw [FiveSofa.Lw_eq_of_bval h0 hπ hτ (x₀ := p) (y₀ := y) hb y]; ring
  rcases hyq.lt_or_eq with hlt | heq
  · rw [← hL]; exact FiveSofa.Lw_mem_closure h0 hπ hf hτ hy0 hlt
  · have hne' : τ ≠ θ / 2 := by
      rcases hne with h | h
      · exact h
      · exact absurd heq h.ne
    have hcont : ContinuousAt (fun t => FiveSofa.Lw θ (threePhaseArm θ t₁) t y) τ :=
      (FiveSofa.continuousOn_Lw h0 hπ hf y).continuousAt (Ioo_mem_nhds hτ.1 hτ.2)
    rcases lt_or_gt_of_ne hne' with hlt2 | hgt2
    · have ht : Tendsto (fun t => FiveSofa.Lw θ (threePhaseArm θ t₁) t y) (𝓝[>] τ) (𝓝 p) := by
        rw [← hL]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine FiveSofa.mem_closure_of_tendsto_Lw h0 hπ hf hy0 ht ?_
      filter_upwards [Ioo_mem_nhdsGT hlt2] with t ht
      refine ⟨⟨hτ.1.trans ht.1, by linarith [ht.2]⟩, ?_⟩
      change y < qy θ t₁ t
      rw [heq]
      exact H.qy_strictMono h1 hG0 ⟨hτ.1.le, hlt2.le⟩ ⟨(hτ.1.trans ht.1).le, ht.2.le⟩ ht.1
    · have ht : Tendsto (fun t => FiveSofa.Lw θ (threePhaseArm θ t₁) t y) (𝓝[<] τ) (𝓝 p) := by
        rw [← hL]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine FiveSofa.mem_closure_of_tendsto_Lw h0 hπ hf hy0 ht ?_
      filter_upwards [Ioo_mem_nhdsLT hgt2] with t ht
      refine ⟨⟨by linarith [ht.1], ht.2.trans hτ.2⟩, ?_⟩
      change y < qy θ t₁ t
      rw [heq]
      exact H.qy_strictAnti' h1 hG0 ⟨ht.1.le, (ht.2.trans hτ.2).le⟩ ⟨hgt2.le, hτ.2.le⟩ ht.2

/-- `E_D₂ = (1 - cos t)/2` on phase I, where `ρ_β = 1/2`. -/
theorem ey_I {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ t₁) : ey θ t₁ t = (1 - cos t) / 2 := by
  have e : ∫ r in (0 : ℝ)..t, rho θ t₁ r * sin r = ∫ r in (0 : ℝ)..t, 1 / 2 * sin r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le h0] at hr
    simp only [H.rho_I (hr.2.trans ht)]
  rw [ey, cy, e, intervalIntegral.integral_const_mul, integral_sin, cos_zero]
  ring

variable (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁)
include h1' h2

/-- The base point `E_D(0) = (Ln(0), 0)` is in the closure of the union of the wedges at the
floor: it is the limit of the ends `L_t(0)` as `t → 0⁺`. -/
theorem Ln_zero_mem_closure : Ln θ t₁ 0 ∈ closure (wS θ t₁ 0) := by
  have h0 := H.θ_pos
  have hπ := H.lt
  have hf := H.continuous_arm
  have hψ := H.psi_pos
  obtain ⟨τ, hτ, hey, hLn⟩ := H.Ln_tail h1 h1' h2 ⟨le_rfl, (H.qy_psi_pos h1).le⟩
  have hτ0 : τ = 0 := (H.ey_strictMono h1 h1' h2).injOn hτ ⟨le_rfl, hψ.le⟩
    (hey.trans H.ey_zero.symm)
  rw [hLn, hτ0]
  set g : ℝ → ℝ := fun t => ex θ t₁ t - sin t * cos t / (2 * (1 + cos t))
  have hgc : ContinuousAt g 0 := by
    have hd : (2 * (1 + cos (0 : ℝ))) ≠ 0 := by rw [cos_zero]; norm_num
    exact H.continuous_ex.continuousAt.sub
      ((continuous_sin.mul continuous_cos).continuousAt.div (by fun_prop) hd)
  have hg0 : g 0 = ex θ t₁ 0 := by simp [g]
  have hEq : g =ᶠ[𝓝[>] 0] fun t => FiveSofa.Lw θ (threePhaseArm θ t₁) t 0 := by
    filter_upwards [Ioo_mem_nhdsGT H.t1_pos] with t ht
    have htI : t ∈ Ioo 0 θ := ⟨ht.1, by linarith [ht.2, H.t1_lt]⟩
    have hb := H.bW_ED_self ht.1.le (by linarith [ht.2, H.t1_lt])
    rw [FiveSofa.Lw_eq_of_bval h0 hπ htI (x₀ := ex θ t₁ t) (y₀ := ey θ t₁ t) hb 0,
      H.ey_I h1 hG0 ht.1.le ht.2.le]
    have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1
      (by linarith [ht.2, H.t1_lt_pi_div_two, pi_pos])
    have hc : 0 < 1 + cos t := by
      have : 0 < cos t := cos_pos_of_mem_Ioo (by
        constructor <;> linarith [ht.1, ht.2, pi_pos, H.t1_lt_pi_div_two])
      linarith
    simp only [g]
    field_simp
    linear_combination (-(cos t)) * sin_sq_add_cos_sq t
  have ht : Tendsto (fun t => FiveSofa.Lw θ (threePhaseArm θ t₁) t 0) (𝓝[>] 0)
      (𝓝 (ex θ t₁ 0)) := by
    rw [← hg0]; exact (hgc.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq
  refine FiveSofa.mem_closure_of_tendsto_Lw h0 hπ hf le_rfl ht ?_
  filter_upwards [Ioo_mem_nhdsGT H.t1_pos] with t ht
  have htI : t ∈ Ioo 0 θ := ⟨ht.1, by linarith [ht.2, H.t1_lt]⟩
  exact ⟨htI, H.qy_pos h1 hG0 htI⟩

/-- The left niche boundary `(Ln(y), y)` is in the closure of the union of the wedges for
`0 ≤ y < H`. -/
theorem Ln_mem_closure {y : ℝ} (hy : y ∈ Ico 0 (Hn θ t₁)) :
    Ln θ t₁ y ∈ closure (wS θ t₁ y) := by
  have hψ := H.psi_pos
  rcases hy.1.eq_or_lt with h0 | hpos
  · subst h0; exact H.Ln_zero_mem_closure h1 hG0 h1' h2
  by_cases hq : y ≤ qy θ t₁ (θ - t₁)
  · obtain ⟨τ, hτ, hey, hLn⟩ := H.Ln_tail h1 h1' h2 ⟨hy.1, hq⟩
    have hτ0 : 0 < τ := by
      rcases hτ.1.eq_or_lt with h | h
      · rw [← h, H.ey_zero] at hey; linarith
      · exact h
    have hτI : τ ∈ Ioo 0 θ := ⟨hτ0, by linarith [hτ.2, H.t1_pos]⟩
    have hb := H.bW_ED_self hτ.1 hτ.2
    rw [hLn]
    subst hey
    have hyq : ey θ t₁ τ ≤ qy θ t₁ τ := by
      rw [H.qy_eq hτ.1 hτ.2]
      have := H.GG_nonneg h1 hG0 h1' h2 hτ.1 hτ.2
      have : 0 ≤ sin τ := sin_nonneg_of_nonneg_of_le_pi hτ.1 (hτ.2.trans H.psi_lt_pi.le)
      have := mul_nonneg (mul_nonneg H.sin_pos.le (H.GG_nonneg h1 hG0 h1' h2 hτ.1 hτ.2)) this
      linarith
    refine H.mem_closure_of_bline h1 hG0 hτI hb hy.1 hyq ?_
    by_cases h : τ = θ / 2
    · right; rw [h]; rw [h] at hy; exact hy.2
    · left; exact h
  · obtain ⟨κ, hκ, hqy, hLn⟩ := H.Ln_core h1 h1' h2 ⟨not_le.1 hq, hy.2.le⟩
    have hκI : κ ∈ Ioo 0 θ := ⟨by linarith [hκ.1, H.θ_pos], by linarith [hκ.2, H.t1_pos]⟩
    rw [hLn]
    subst hqy
    refine H.mem_closure_of_bline h1 hG0 hκI (H.bW_q_self κ) hy.1 le_rfl (Or.inl ?_)
    rintro rfl
    exact lt_irrefl _ hy.2

omit hG0 in
/-- The left niche boundary `(Ln(y), y)` lies on the tail or the core, so in no open wedge. -/
theorem Ln_not_mem {y : ℝ} (hy : y ∈ Icc 0 (Hn θ t₁)) : Ln θ t₁ y ∉ wS θ t₁ y := by
  intro hm
  obtain ⟨t, ht, ha, hb⟩ := (mem_wS_iff θ t₁ _ y).1 hm
  by_cases hq : y ≤ qy θ t₁ (θ - t₁)
  · obtain ⟨τ, hτ, hey, hLn⟩ := H.Ln_tail h1 h1' h2 ⟨hy.1, hq⟩
    rw [hLn] at ha hb
    subst hey
    exact H.not_wedge_ED h1 h1' h2 hτ ht ⟨ha, hb⟩
  · obtain ⟨κ, hκ, hqy, hLn⟩ := H.Ln_core h1 h1' h2 ⟨not_le.1 hq, hy.2⟩
    rw [hLn] at ha hb
    subst hqy
    exact H.not_wedge_q h1 h1' h2 ⟨by linarith [hκ.1, H.t1_lt], hκ.2⟩ ht ⟨ha, hb⟩

/-- **The swept niche** (Section 16.5.1) for a three-phase datum with (T1), (T2) and
`G(0) > 0`. -/
theorem sweptNiche : SweptNiche θ t₁ := by
  intro x y hy0 hy1
  change x ∈ wS θ t₁ y ↔ _
  by_cases hH : y < Hn θ t₁
  · have hl := H.Ln_not_mem h1 h1' h2 ⟨hy0, hH.le⟩
    have hx0 := H.x0_mem hH
    have hLx : Ln θ t₁ y < x0 θ t₁ :=
      lt_of_le_of_ne (H.Ln_le_x0 h1 h1' h2 ⟨hy0, hH.le⟩) fun e => hl (e ▸ hx0)
    have hr : 2 * x0 θ t₁ - Ln θ t₁ y ∉ wS θ t₁ y := fun h => hl (by
      have := H.wS_reflect h
      rwa [show 2 * x0 θ t₁ - (2 * x0 θ t₁ - Ln θ t₁ y) = Ln θ t₁ y by ring] at this)
    have hlc := H.Ln_mem_closure h1 hG0 h1' h2 ⟨hy0, hH⟩
    have hrc : 2 * x0 θ t₁ - Ln θ t₁ y ∈ closure (wS θ t₁ y) := by
      have hc : Continuous fun x : ℝ => 2 * x0 θ t₁ - x := by fun_prop
      have := image_closure_subset_closure_image hc ⟨_, hlc, rfl⟩
      exact closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact H.wS_reflect hz) this
    rw [FiveSofa.eq_Ioo_of_mem_closure (H.isPreconnected_wS h1 hG0 hy0) (by linarith) hl hr
      hlc hrc]
    simp only [mem_Ioo, hH, true_and]
  · constructor
    · rintro ⟨t, ht, hw⟩
      exact absurd ((FiveSofa.lt_Q2_of_inWedge H.θ_pos H.lt ht hw).trans_le
        (H.qy_le_Hn h1 hG0 ht)) hH
    · rintro ⟨h, -⟩
      exact absurd h hH

end Hyp

/-- `G(0) = (g_I(0) - τ)/s`. -/
theorem Hyp.GG_zero {θ t₁ : ℝ} (H : Hyp θ t₁) :
    GG θ t₁ 0 = (gI θ (lam3 θ t₁) 0 - tan (θ / 2)) / sin θ :=
  H.GG_I H.t1_pos.le

/-- **The swept niche on `[θ₂, θc]`** (Section 16.5.1), given `θc ≤ β`. -/
theorem sweptNiche_on (hθc : θc ≤ Theta3.β) :
    ∀ θ t₁ : ℝ, θ₂ ≤ θ → θ ≤ θc → ThreePhaseSpec θ t₁ → SweptNiche θ t₁ := by
  intro θ t₁ h2 hc hs
  have hθ := mem_range_of_le h2 (hc.trans hθc)
  obtain ⟨hgt, hlt, -⟩ := mem_threePhaseRange_bounds hθ
  have H : Hyp θ t₁ := ⟨hgt, hlt, hs⟩
  obtain ⟨hT1, hT1'⟩ := T1_on hθc θ t₁ h2 hc hs
  have hG0 := Theta3.G0_pos_of_θc_le hθc θ ⟨h2, hc⟩
  rw [← H.eq_angle, ← H.GG_zero] at hG0
  exact H.sweptNiche hT1 hG0 hT1' (T2_on hθc θ t₁ h2 hc hs)

/-- **The swept niche on `[θ₂, θc]`** (Section 16.5.1), unconditionally: `θc < β` is
`Theta3.θc_lt_β'` with Theorem 13.6.1(e) (`ThreePhaseMatch.g3StrictAnti`). -/
theorem sweptNiche_on' :
    ∀ θ t₁ : ℝ, θ₂ ≤ θ → θ ≤ θc → ThreePhaseSpec θ t₁ → SweptNiche θ t₁ :=
  sweptNiche_on (Theta3.θc_lt_β' ThreePhaseMatch.g3StrictAnti).le

end AngledSofa.ThreeSofa
