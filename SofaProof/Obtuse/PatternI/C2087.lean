import SofaProof.Obtuse.PatternI.C2087L2
import SofaProof.Obtuse.PatternI.C2076Props

/-!
# Corollary 20.8.7: lower corner height

**Corollary 20.8.7** (Lower corner height). For `π/2 < θ ≤ θc` we have `q₂ > 0` on
`(0, φ_F] ∪ [χ_G, θ)` and on `[φ_F, χ_G] ∖ [θ − π/2, π/2]`, and `q₂ ≥ 0` on `[0, θ]`.

## Proof

* On `(0, φ_F)` we have `F < 0 < G`, and at `φ_F` we have `F = 0 < G`. So
  `q₂' = G sin(θ − t) − F sin t > 0` there (Lemma 20.8.1), and `q₂` rises strictly from
  `q₂(0) = 0`. By reflection it descends strictly to `q₂(θ) = 0` on `[χ_G, θ]`.
* On the core `G ≥ 0`, so `q₂ = c_{β,2} − cos t + sG sin t ≥ −cos t > 0` for `t > π/2`. By
  reflection (`F ≥ 0`) the same holds for `t < θ − π/2`.
* `q₂ ≥ 0` on `[0, θ]`: an excursion below the floor would have to adjoin an endpoint
  (Lemma 20.8.2, `C2087L.cornerH_nonneg_of_ends`), but `q₂ > 0` near both ends.

The last step uses the integral formulas of Lemma 20.8.1, which follow from the kinematic
equations (19.5) (`C2076.Kin195`). That is the only hypothesis of `cor2087_of`.

## Main results

* `C2087.cornerH_pos_ends`, `C2087.cornerH_pos_core`: the two positivity statements. They need
  no kinematics.
* `C2087.cor2087_of : C2076.Kin195 → Cor2087`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

namespace C2087

open C2087L

variable {θ : ℝ} {K : Set ℝ²}

/-- `q₂ > 0` on `(0, φ_F] ∪ [χ_G, θ)` (first part of Corollary 20.8.7). -/
theorem cornerH_pos_ends (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {φF χG : ℝ} (hφ0 : 0 < φF) (hφ2 : φF < θ / 2) (hχ2 : θ / 2 < χG) (hχθ : χG < θ)
    (hFneg : ∀ t ∈ Icc 0 θ, armF θ K t < 0 ↔ t < φF)
    (hFz : ∀ t ∈ Icc 0 θ, armF θ K t = 0 ↔ t = φF)
    (hGneg : ∀ t ∈ Icc 0 θ, armG θ K t < 0 ↔ χG < t)
    (hGz : ∀ t ∈ Icc 0 θ, armG θ K t = 0 ↔ t = χG)
    (hGnn : ∀ t ∈ Icc 0 (θ / 2), 0 ≤ armG θ K t)
    (hFnn : ∀ t ∈ Icc (θ / 2) θ, 0 ≤ armF θ K t) :
    ∀ t ∈ Ioc 0 φF ∪ Ico χG θ, 0 < cornerH θ K t := by
  have h0 : 0 < θ := by linarith
  have hderiv : ∀ x ∈ Ioo 0 θ, HasDerivAt (cornerH θ K)
      (armG θ K x * sin (θ - x) - armF θ K x * sin x) x := fun x hx =>
    (hasDerivWithinAt_cornerH h0 hθπ hK (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  have hsp : ∀ x ∈ Ioo 0 θ, 0 < sin x ∧ 0 < sin (θ - x) := fun x hx =>
    ⟨sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2]),
      sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1])⟩
  have hcont := continuousOn_cornerH h0 hθπ hK
  rintro t (ht | ht)
  · -- the rise on `[0, φ_F]`
    have hmono : StrictMonoOn (cornerH θ K) (Icc 0 φF) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 φF)
        (hcont.mono (Icc_subset_Icc_right (by linarith))) ?_
      intro x hx
      rw [interior_Icc] at hx
      have hx0 : x ∈ Ioo 0 θ := ⟨hx.1, by linarith [hx.2]⟩
      have hxI : x ∈ Icc 0 θ := Ioo_subset_Icc_self hx0
      rw [(hderiv x hx0).deriv]
      have hF : armF θ K x < 0 := (hFneg x hxI).2 hx.2
      have hG : 0 < armG θ K x := by
        refine lt_of_le_of_ne (hGnn x ⟨hxI.1, by linarith [hx.2]⟩) (fun h => ?_)
        have := (hGz x hxI).1 h.symm
        linarith [hx.2]
      obtain ⟨hs1, hs2⟩ := hsp x hx0
      have := mul_pos hG hs2
      have := mul_pos (neg_pos.2 hF) hs1
      linarith
    have := hmono ⟨le_rfl, hφ0.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
    rwa [cornerH_zero h0 hθπ hK.isCap] at this
  · -- the descent on `[χ_G, θ]`
    have hanti : StrictAntiOn (cornerH θ K) (Icc χG θ) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc χG θ)
        (hcont.mono (Icc_subset_Icc_left (by linarith))) ?_
      intro x hx
      rw [interior_Icc] at hx
      have hx0 : x ∈ Ioo 0 θ := ⟨by linarith [hx.1], hx.2⟩
      have hxI : x ∈ Icc 0 θ := Ioo_subset_Icc_self hx0
      rw [(hderiv x hx0).deriv]
      have hG : armG θ K x < 0 := (hGneg x hxI).2 hx.1
      have hF : 0 < armF θ K x := by
        refine lt_of_le_of_ne (hFnn x ⟨by linarith [hx.1], hxI.2⟩) (fun h => ?_)
        have := (hFz x hxI).1 h.symm
        linarith [hx.1]
      obtain ⟨hs1, hs2⟩ := hsp x hx0
      have := mul_pos (neg_pos.2 hG) hs2
      have := mul_pos hF hs1
      linarith
    have := hanti ⟨ht.1, ht.2.le⟩ ⟨by linarith [ht.2], le_rfl⟩ ht.2
    rwa [cornerH_right h0 hθπ hK.isCap] at this

/-- `q₂ > 0` on `[φ_F, χ_G] ∖ [θ − π/2, π/2]` (second part of Corollary 20.8.7). -/
theorem cornerH_pos_core (hθ : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K)
    {φF χG : ℝ} (hφ0 : 0 < φF) (hχθ : χG < θ)
    (hFneg : ∀ t ∈ Icc 0 θ, armF θ K t < 0 ↔ t < φF)
    (hGneg : ∀ t ∈ Icc 0 θ, armG θ K t < 0 ↔ χG < t) :
    ∀ t ∈ Icc φF χG \ Icc (θ - π / 2) (π / 2), 0 < cornerH θ K t := by
  have h0 : 0 < θ := by linarith [pi_pos]
  have hs := sin_pos_of_pos_of_lt_pi h0 hθπ
  have hc := one_add_cos_ne hθπ h0.le
  rintro t ⟨⟨ht1, ht2⟩, hnot⟩
  have htI : t ∈ Icc 0 θ := ⟨by linarith, by linarith⟩
  rcases lt_or_ge t (θ - π / 2) with hl | hl
  · -- `t < θ − π/2`: use the `α` contact and `F ≥ 0`
    have hF : 0 ≤ armF θ K t := by
      by_contra h; push Not at h; have := (hFneg t htI).1 h; linarith
    have e := cornerH_eq_vtxM hs.ne' hc K t
    have hm := hK.subset (vtxM_mem hK.isCompact hK.nonempty (al θ t))
    have hsT : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hcT : cos (θ - t) < 0 :=
      cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [pi_pos])
    have := mul_nonneg (mul_nonneg hs.le hF) hsT.le
    have : (0 : ℝ) ≤ vtxM K (al θ t) 1 := hm.1
    linarith
  · have hr : π / 2 < t := by
      by_contra h; push Not at h; exact hnot ⟨hl, h⟩
    have hG : 0 ≤ armG θ K t := by
      by_contra h; push Not at h; have := (hGneg t htI).1 h; linarith
    have e := cornerH_eq_vtxP hs.ne' hc K t
    have hm := hK.subset (vtxP_mem hK.isCompact hK.nonempty (be t))
    have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hct : cos t < 0 := cos_neg_of_pi_div_two_lt_of_lt hr (by linarith [pi_pos])
    have := mul_nonneg (mul_nonneg hs.le hG) hst.le
    have : (0 : ℝ) ≤ vtxP K (be t) 1 := hm.1
    linarith

/-- **Corollary 20.8.7** (lower corner height), from the kinematic equations (19.5). -/
theorem cor2087_of (hkin : C2076.Kin195) : Cor2087 := by
  intro θ hθ hθc K hH φF χG hφ0 hφ2 hχ2 hχθ hFneg hFz hGneg hGz _hP0 hGnn hFnn _hρα0 _hρβ0
  have hθπ : θ < π := hθc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have h0 : 0 < θ := by linarith [pi_pos]
  have hK := hH.regular
  have hends := cornerH_pos_ends hθπ hK hφ0 hφ2 hχ2 hχθ hFneg hFz hGneg hGz hGnn hFnn
  refine ⟨hends, cornerH_pos_core hθ hθπ hK.isCap hφ0 hχθ hFneg hGneg, ?_⟩
  obtain ⟨hFc, hGc, hρα, hρβ, hFk, hGk⟩ := hkin θ hθ hθπ K hK
  exact cornerH_nonneg_of_ends h0 hθπ hK hρα hρβ
    (lem2081_G h0 hθπ hK hFc hGc hρβ hGk) (lem2081_F h0 hθπ hK hFc hGc hρα hFk) hH.eq206
    hφ0 hχθ (fun t ht => hends t (Or.inl ht)) (fun t ht => hends t (Or.inr ht))

end C2087

end AngledSofa.Obtuse.PatternI
