import SofaProof.ThreeSofa.Assembly3
import SofaProof.ThreeSofa.Niche

/-!
# The swept niche of the three-phase sofa when `G(0) ≥ 0`

`ThreeSofa.Hyp.sweptNiche` proves the swept-niche identity of Section 16.5.1 for a three-phase
datum with (T1), (T2) and `G(0) > 0`.  Here the same argument is run with `G(0) ≥ 0`, which is
what Theorem 13.6.1(d) needs at the endpoint `θ₃`, where `G(0) = 0` (Theorem 13.6.1(c)).

The only change is on phase I: `g_I` is concave on `[0, t₁]` (Lemma 13.4.1,
`Hyp.gI_concave`), `G(0) ≥ 0` and `G(t₁) = G₁ > 0`, so `G > 0` on `(0, t₁]`
(`Hyp.GG_I_pos_nn`, the strict part of Lemma 13.6.2).  That is enough for the strict rise of
`q₂` on `[0, t₁]`, since a derivative positive on the open interval suffices.  The remaining
declarations are those of `ThreeSofa/NicheFacts.lean` and `ThreeSofa/Niche.lean` with the
hypothesis `0 < G(0)` replaced by `0 ≤ G(0)`; they carry the suffix `_nn`.
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set Filter Topology

set_option linter.unusedSectionVars false

namespace Hyp

variable {θ t₁ : ℝ} (H : Hyp θ t₁)
include H

/-- `E_D₂ = (1 - cos t)/2` on phase I, where `ρ_β = 1/2`. -/
theorem ey_I_nn {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ t₁) :
    ey θ t₁ t = (1 - cos t) / 2 := by
  have e : ∫ r in (0 : ℝ)..t, rho θ t₁ r * sin r = ∫ r in (0 : ℝ)..t, 1 / 2 * sin r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le h0] at hr
    simp only [H.rho_I (hr.2.trans ht)]
  rw [ey, cy, e, intervalIntegral.integral_const_mul, integral_sin, cos_zero]
  ring

variable (h1 : 0 < G1 θ t₁) (hG0 : 0 ≤ GG θ t₁ 0)
include h1 hG0

/-- **`G > 0` on `(0, t₁]`** when `G(0) ≥ 0` (Lemma 13.6.2): `g_I` is concave on `[0, t₁]`,
`g_I(0) ≥ τ` and `g_I(t₁) > τ`. -/
theorem GG_I_pos_nn {t : ℝ} (h0 : 0 < t) (ht : t ≤ t₁) : 0 < GG θ t₁ t := by
  have hc := H.gI_concave h1
  have ht1 := H.t1_pos
  set a := t / t₁ with ha
  have ha0 : 0 < a := div_pos h0 ht1
  have ha1 : a ≤ 1 := (div_le_one ht1).2 ht
  have key := hc.2 (show (0 : ℝ) ∈ Icc 0 t₁ from ⟨le_rfl, ht1.le⟩)
    (show t₁ ∈ Icc 0 t₁ from ⟨ht1.le, le_rfl⟩) (show (0 : ℝ) ≤ 1 - a by linarith) ha0.le
    (show 1 - a + a = 1 by ring)
  have e : a * t₁ = t := div_mul_cancel₀ t ht1.ne'
  simp only [smul_eq_mul, mul_zero, zero_add, e] at key
  have e0 := H.GG_I (t := 0) H.t1_pos.le
  have e1 : GG θ t₁ t₁ = G1 θ t₁ := by rw [H.GG_I le_rfl, G1]
  rw [H.GG_I ht]
  rw [e0] at hG0
  rw [H.GG_I le_rfl] at e1
  have hs := H.sin_pos
  have a0 : 0 ≤ gI θ (lam3 θ t₁) 0 - tan (θ / 2) := by
    have := (le_div_iff₀ hs).1 hG0; linarith
  have a1 : 0 < gI θ (lam3 θ t₁) t₁ - tan (θ / 2) := by
    rw [← e1] at h1
    have := (lt_div_iff₀ hs).1 h1; linarith
  have : 0 < gI θ (lam3 θ t₁) t - tan (θ / 2) := by nlinarith
  exact div_pos this hs

/-- `G ≥ 0` on `[0, ψ]`. -/
theorem GG_nonneg_nn {t : ℝ} (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁) (h0 : 0 ≤ t)
    (ht2 : t ≤ θ - t₁) : 0 ≤ GG θ t₁ t := by
  rcases le_total t t₁ with h | h
  · rcases h0.eq_or_lt with e | hpos
    · rw [← e]; exact hG0
    · exact (H.GG_I_pos_nn h1 hG0 hpos h).le
  · exact H.GG_nonneg_core h1 h1' h2 h ht2

/-! ### The height profile of the inner corner -/

/-- `q₂` rises strictly on phase I. -/
theorem qy_strictMono_I_nn : StrictMonoOn (qy θ t₁) (Icc 0 t₁) :=
  strictMonoOn_of_hasDerivAt H.hasDerivAt_qy fun x hx => by
    have hG := H.GG_I_pos_nn h1 hG0 hx.1 hx.2.le
    have hF := H.FF_I_nonpos h1 hx.1.le hx.2.le
    have hs1 : 0 < sin (θ - x) := sin_pos_of_pos_of_lt_pi (by linarith [hx.2, H.t1_lt, H.θ_pos])
      (by linarith [hx.1, H.lt])
    have hs2 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1.le
      (by linarith [hx.2, H.t1_lt_pi_div_two, pi_pos])
    nlinarith [mul_pos hG hs1, mul_nonpos_of_nonpos_of_nonneg hF hs2]

/-- `q₂` rises strictly on `[0, θ/2]`. -/
theorem qy_strictMono_nn : StrictMonoOn (qy θ t₁) (Icc 0 (θ / 2)) := by
  have e : Icc 0 (θ / 2) = Icc 0 t₁ ∪ Icc t₁ (θ / 2) :=
    (Icc_union_Icc_eq_Icc H.t1_pos.le H.t1_lt.le).symm
  rw [e]
  exact (H.qy_strictMono_I_nn h1 hG0).union (H.qy_strictMono_mid h1)
    ⟨⟨H.t1_pos.le, le_rfl⟩, fun x hx => hx.2⟩ ⟨⟨le_rfl, H.t1_lt.le⟩, fun x hx => hx.1⟩

/-- `q₂` falls strictly on `[θ/2, θ]`. -/
theorem qy_strictAnti_nn : StrictAntiOn (qy θ t₁) (Icc (θ / 2) θ) := by
  intro a ha b hb hab
  have := (H.qy_strictMono_nn h1 hG0) (a := θ - b) (b := θ - a) ⟨by linarith [hb.2], by linarith [hb.1]⟩
    ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
  rwa [H.qy_sym, H.qy_sym] at this

/-- `q₂ ≤ H` on `[0, θ]`. -/
theorem qy_le_Hn_nn {t : ℝ} (ht : t ∈ Icc 0 θ) : qy θ t₁ t ≤ Hn θ t₁ := by
  have hθ := H.θ_pos
  rcases le_total t (θ / 2) with h | h
  · exact (H.qy_strictMono_nn h1 hG0).monotoneOn ⟨ht.1, h⟩ ⟨by linarith, le_rfl⟩ h
  · exact (H.qy_strictAnti_nn h1 hG0).antitoneOn ⟨le_rfl, by linarith⟩ ⟨h, ht.2⟩ h

/-- `q₂ > 0` on `(0, θ)`. -/
theorem qy_pos_nn {t : ℝ} (ht : t ∈ Ioo 0 θ) : 0 < qy θ t₁ t := by
  rcases le_total t (θ / 2) with h | h
  · have := (H.qy_strictMono_nn h1 hG0) ⟨le_rfl, by linarith [H.θ_pos]⟩ ⟨ht.1.le, h⟩ ht.1
    rwa [H.qy_zero] at this
  · have := (H.qy_strictAnti_nn h1 hG0) ⟨h, ht.2.le⟩ ⟨by linarith [H.θ_pos], le_rfl⟩ ht.2
    rw [← H.qy_sym, sub_self, H.qy_zero] at this
    exact this



/-- The union of the wedges at a height `y ≥ 0` is preconnected (Lemma 8.5.5). -/
theorem isPreconnected_wS_nn {y : ℝ} (hy : 0 ≤ y) : IsPreconnected (wS θ t₁ y) :=
  FiveSofa.isPreconnected_wedgeSlice H.θ_pos H.lt H.continuous_arm hy
    (FiveSofa.isPreconnected_times (Q := FiveSofa.Q2 θ (threePhaseArm θ t₁))
      (H.qy_strictMono_nn h1 hG0).monotoneOn (fun t => H.qy_sym t) y)

/-- A point on the `β`-boundary line of `W(τ)` at a height `0 ≤ y ≤ q₂(τ)` is in the closure of
the union of the wedges, unless it is the top apex `q(θ/2)` (proof of Lemma 8.5.5). -/
theorem mem_closure_of_bline_nn {τ p y : ℝ} (hτ : τ ∈ Ioo 0 θ)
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
      exact H.qy_strictMono_nn h1 hG0 ⟨hτ.1.le, hlt2.le⟩ ⟨(hτ.1.trans ht.1).le, ht.2.le⟩ ht.1
    · have ht : Tendsto (fun t => FiveSofa.Lw θ (threePhaseArm θ t₁) t y) (𝓝[<] τ) (𝓝 p) := by
        rw [← hL]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine FiveSofa.mem_closure_of_tendsto_Lw h0 hπ hf hy0 ht ?_
      filter_upwards [Ioo_mem_nhdsLT hgt2] with t ht
      refine ⟨⟨by linarith [ht.1], ht.2.trans hτ.2⟩, ?_⟩
      change y < qy θ t₁ t
      rw [heq]
      exact H.qy_strictAnti_nn h1 hG0 ⟨ht.1.le, (ht.2.trans hτ.2).le⟩ ⟨hgt2.le, hτ.2.le⟩ ht.2

variable (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁)
include h1' h2

/-- The base point `E_D(0) = (Ln(0), 0)` is in the closure of the union of the wedges at the
floor: it is the limit of the ends `L_t(0)` as `t → 0⁺`. -/
theorem Ln_zero_mem_closure_nn : Ln θ t₁ 0 ∈ closure (wS θ t₁ 0) := by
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
      H.ey_I_nn ht.1.le ht.2.le]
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
  exact ⟨htI, H.qy_pos_nn h1 hG0 htI⟩

/-- The left niche boundary `(Ln(y), y)` is in the closure of the union of the wedges for
`0 ≤ y < H`. -/
theorem Ln_mem_closure_nn {y : ℝ} (hy : y ∈ Ico 0 (Hn θ t₁)) :
    Ln θ t₁ y ∈ closure (wS θ t₁ y) := by
  have hψ := H.psi_pos
  rcases hy.1.eq_or_lt with h0 | hpos
  · subst h0; exact H.Ln_zero_mem_closure_nn h1 hG0 h1' h2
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
      have := H.GG_nonneg_nn h1 hG0 h1' h2 hτ.1 hτ.2
      have : 0 ≤ sin τ := sin_nonneg_of_nonneg_of_le_pi hτ.1 (hτ.2.trans H.psi_lt_pi.le)
      have := mul_nonneg (mul_nonneg H.sin_pos.le (H.GG_nonneg_nn h1 hG0 h1' h2 hτ.1 hτ.2)) this
      linarith
    refine H.mem_closure_of_bline_nn h1 hG0 hτI hb hy.1 hyq ?_
    by_cases h : τ = θ / 2
    · right; rw [h]; rw [h] at hy; exact hy.2
    · left; exact h
  · obtain ⟨κ, hκ, hqy, hLn⟩ := H.Ln_core h1 h1' h2 ⟨not_le.1 hq, hy.2.le⟩
    have hκI : κ ∈ Ioo 0 θ := ⟨by linarith [hκ.1, H.θ_pos], by linarith [hκ.2, H.t1_pos]⟩
    rw [hLn]
    subst hqy
    refine H.mem_closure_of_bline_nn h1 hG0 hκI (H.bW_q_self κ) hy.1 le_rfl (Or.inl ?_)
    rintro rfl
    exact lt_irrefl _ hy.2


/-- **The swept niche** (Section 16.5.1) for a three-phase datum with (T1), (T2) and
`G(0) > 0`. -/
theorem sweptNiche_nn : SweptNiche θ t₁ := by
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
    have hlc := H.Ln_mem_closure_nn h1 hG0 h1' h2 ⟨hy0, hH⟩
    have hrc : 2 * x0 θ t₁ - Ln θ t₁ y ∈ closure (wS θ t₁ y) := by
      have hc : Continuous fun x : ℝ => 2 * x0 θ t₁ - x := by fun_prop
      have := image_closure_subset_closure_image hc ⟨_, hlc, rfl⟩
      exact closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact H.wS_reflect hz) this
    rw [FiveSofa.eq_Ioo_of_mem_closure (H.isPreconnected_wS_nn h1 hG0 hy0) (by linarith) hl hr
      hlc hrc]
    simp only [mem_Ioo, hH, true_and]
  · constructor
    · rintro ⟨t, ht, hw⟩
      exact absurd ((FiveSofa.lt_Q2_of_inWedge H.θ_pos H.lt ht hw).trans_le
        (H.qy_le_Hn_nn h1 hG0 ht)) hH
    · rintro ⟨h, -⟩
      exact absurd h hH


end Hyp

end AngledSofa.ThreeSofa
