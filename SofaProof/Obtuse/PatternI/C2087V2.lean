import SofaProof.Obtuse.PatternI.C2087V1
import SofaProof.Obtuse.PatternI.P2086Main

/-!
# Lemma 20.8.2, the quantitative part: assembly

For a cap satisfying the hypotheses of Section 20.8 with `π/2 < θ ≤ θc`:

* `C2087V.heights_left`, `C2087V.heights_right`: on a component of `{q₂ < 0}` adjoining `0`
  (resp. `θ`), (20.6) and (20.13) fix the heights of both contacts (Lemma 20.8.1);
* `C2087V.component`: every point of `{q₂ < 0}` lies in a component adjoining `0` or `θ`, by
  the first statement of Lemma 20.8.2 (`C2087L.no_interior_excursion`), since `{q₂ < 0}` is not
  all of `(0, θ)`;
* `C2087V.left_core`, `C2087V.right_core`: `C2087V.comp_core` on such a component, directly
  and after the reflection `t ↦ θ − t`;
* `C2087V.lem2082V`: **Lemma 20.8.2**, the quantitative statement `C2087L.Lem2082V`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2087V

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse

variable {θ : ℝ} {K : Set ℝ²}

/-- The facts about a cap used in the proof of Lemma 20.8.2. -/
structure Ctx (θ : ℝ) (K : Set ℝ²) : Prop where
  θ_gt : π / 2 < θ
  θ_lt : θ < π
  h_lt : -cos θ < √3 - 1
  reg : IsRegularCapI θ K
  Fc : ContinuousOn (armF θ K) (Icc 0 θ)
  Gc : ContinuousOn (armG θ K) (Icc 0 θ)
  raI : IntervalIntegrable (rhoAl θ K) volume 0 θ
  rbI : IntervalIntegrable (rhoBe K) volume 0 θ
  qG : ∀ t ∈ Icc 0 θ, cornerH θ K t =
    (∫ r in (0 : ℝ)..t, sin r * (1 - rhoBe K r)) + sin θ * armG θ K t * sin t
  qF : ∀ t ∈ Icc 0 θ, cornerH θ K t =
    (∫ r in t..θ, sin (θ - r) * (1 - rhoAl θ K r)) + sin θ * armF θ K t * sin (θ - t)
  e206 : Eq206 θ K
  F0 : armF θ K 0 = cos θ / sin θ ^ 2
  Gθ : armG θ K θ = cos θ / sin θ ^ 2

namespace Ctx

variable (c : Ctx θ K)
include c

lemma θ_pos : 0 < θ := by linarith [c.θ_gt, pi_pos]

lemma sin_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi c.θ_pos c.θ_lt

lemma q0 : cornerH θ K 0 = 0 := C2087L.cornerH_zero c.θ_pos c.θ_lt c.reg.isCap

lemma qθ : cornerH θ K θ = 0 := C2087L.cornerH_right c.θ_pos c.θ_lt c.reg.isCap

lemma qc : ContinuousOn (cornerH θ K) (Icc 0 θ) :=
  C2087L.continuousOn_cornerH c.θ_pos c.θ_lt c.reg

lemma qD {t : ℝ} (ht : t ∈ Ioo 0 θ) :
    HasDerivAt (cornerH θ K) (armG θ K t * sin (θ - t) - armF θ K t * sin t) t :=
  (C2087L.hasDerivWithinAt_cornerH c.θ_pos c.θ_lt c.reg (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

lemma intβ : IntervalIntegrable (fun r => sin r * (1 - rhoBe K r)) volume 0 θ :=
  ((intervalIntegrable_const (c := (1 : ℝ))).sub c.rbI).continuousOn_mul
    continuous_sin.continuousOn

lemma intα : IntervalIntegrable (fun r => sin (θ - r) * (1 - rhoAl θ K r)) volume 0 θ :=
  ((intervalIntegrable_const (c := (1 : ℝ))).sub c.raI).continuousOn_mul
    (continuous_sin.comp (continuous_const.sub continuous_id)).continuousOn

end Ctx

lemma uIcc_sub {θ a b : ℝ} (h1 : 0 ≤ a) (h2 : a ≤ b) (h3 : b ≤ θ) : uIcc a b ⊆ uIcc 0 θ := by
  rw [uIcc_of_le h2, uIcc_of_le (h1.trans (h2.trans h3))]; exact Icc_subset_Icc h1 h3

/-- (20.6) on a component: the densities vanish a.e. on `[a, b]` if `q₂ < 0` on `(a, b)`. -/
lemma dens_zero (c : Ctx θ K) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ θ)
    (hneg : ∀ t ∈ Ioo a b, cornerH θ K t < 0) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc a b → rhoAl θ K x = 0 ∧ rhoBe K x = 0 := by
  filter_upwards [c.e206, C2087L.ae_ne_point a, C2087L.ae_ne_point b] with x hx hx1 hx2 hxI
  exact hx ⟨ha.trans hxI.1, hxI.2.trans hb⟩
    (hneg x ⟨lt_of_le_of_ne hxI.1 (Ne.symm hx1), lt_of_le_of_ne hxI.2 hx2⟩)

/-- **The heights on a component adjoining `0`** (Lemma 20.8.1 with (20.6) and (20.13)): the
`β` contact is at height `1` and the `α` contact at height `0`. -/
theorem heights_left (c : Ctx θ K) {r : ℝ} (hrθ : r ≤ θ)
    (hneg : ∀ t ∈ Ioo 0 r, cornerH θ K t < 0) :
    (∀ t ∈ Icc 0 r, sin θ * armG θ K t * sin t = cornerH θ K t - 1 + cos t) ∧
    (∀ t ∈ Icc 0 r, sin θ * armF θ K t * sin (θ - t) = cornerH θ K t + cos (θ - t)) := by
  have hρ0 := dens_zero c le_rfl hrθ hneg
  constructor
  · intro t ht
    have e := c.qG t ⟨ht.1, ht.2.trans hrθ⟩
    have hmid : ∫ x in (0 : ℝ)..t, sin x * (1 - rhoBe K x) = 1 - cos t := by
      have : ∫ x in (0 : ℝ)..t, sin x = 1 - cos t := by rw [integral_sin, cos_zero]
      rw [← this]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hρ0] with x hx hxI
      rw [uIoc_of_le ht.1] at hxI
      rw [(hx ⟨hxI.1.le, hxI.2.trans ht.2⟩).2]; ring
    linarith
  · intro t ht
    have e1 := c.qF t ⟨ht.1, ht.2.trans hrθ⟩
    have e0 := c.qF 0 ⟨le_rfl, c.θ_pos.le⟩
    rw [c.q0, sub_zero, c.F0] at e0
    have hs := c.sin_pos
    have e0' : sin θ * (cos θ / sin θ ^ 2) * sin θ = cos θ := by field_simp
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (c.intα.mono_set (uIcc_sub le_rfl ht.1 (ht.2.trans hrθ)))
      (c.intα.mono_set (uIcc_sub ht.1 (ht.2.trans hrθ) le_rfl))
    have hmid : ∫ x in (0 : ℝ)..t, sin (θ - x) * (1 - rhoAl θ K x) = cos (θ - t) - cos θ := by
      have : ∫ x in (0 : ℝ)..t, sin (θ - x) = cos (θ - t) - cos θ := by
        rw [intervalIntegral.integral_comp_sub_left (fun x => sin x) θ, integral_sin, sub_zero]
      rw [← this]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hρ0] with x hx hxI
      rw [uIoc_of_le ht.1] at hxI
      rw [(hx ⟨hxI.1.le, hxI.2.trans ht.2⟩).1]; ring
    linarith

/-- **The heights on a component adjoining `θ`** (Lemma 20.8.1 with (20.6) and (20.13)): the
`β` contact is at height `0` and the `α` contact at height `1`. -/
theorem heights_right (c : Ctx θ K) {u : ℝ} (hu0 : 0 ≤ u)
    (hneg : ∀ t ∈ Ioo u θ, cornerH θ K t < 0) :
    (∀ t ∈ Icc u θ, sin θ * armG θ K t * sin t = cornerH θ K t + cos t) ∧
    (∀ t ∈ Icc u θ, sin θ * armF θ K t * sin (θ - t) = cornerH θ K t - 1 + cos (θ - t)) := by
  have hρ0 := dens_zero c hu0 le_rfl hneg
  constructor
  · intro t ht
    have e1 := c.qG t ⟨hu0.trans ht.1, ht.2⟩
    have eθ := c.qG θ ⟨c.θ_pos.le, le_rfl⟩
    rw [c.qθ, c.Gθ] at eθ
    have hs := c.sin_pos
    have eθ' : sin θ * (cos θ / sin θ ^ 2) * sin θ = cos θ := by field_simp
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (c.intβ.mono_set (uIcc_sub le_rfl (hu0.trans ht.1) ht.2))
      (c.intβ.mono_set (uIcc_sub (hu0.trans ht.1) ht.2 le_rfl))
    have hmid : ∫ x in t..θ, sin x * (1 - rhoBe K x) = cos t - cos θ := by
      rw [← integral_sin]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hρ0] with x hx hxI
      rw [uIoc_of_le ht.2] at hxI
      rw [(hx ⟨ht.1.trans hxI.1.le, hxI.2⟩).2]; ring
    linarith
  · intro t ht
    have e := c.qF t ⟨hu0.trans ht.1, ht.2⟩
    have hmid : ∫ x in t..θ, sin (θ - x) * (1 - rhoAl θ K x) = 1 - cos (θ - t) := by
      have : ∫ x in t..θ, sin (θ - x) = 1 - cos (θ - t) := by
        rw [intervalIntegral.integral_comp_sub_left (fun x => sin x) θ, integral_sin, sub_self,
          cos_zero]
      rw [← this]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hρ0] with x hx hxI
      rw [uIoc_of_le ht.2] at hxI
      rw [(hx ⟨ht.1.trans hxI.1.le, hxI.2⟩).1]; ring
    linarith

/-- **Every component of `{q₂ < 0}` adjoins an endpoint** (Lemma 20.8.2, first statement),
and it is not all of `(0, θ)`. -/
theorem component (c : Ctx θ K) {t₀ : ℝ} (ht0 : t₀ ∈ Ioo 0 θ) (hq : cornerH θ K t₀ < 0) :
    (∃ r, t₀ < r ∧ r < θ ∧ (∀ t ∈ Ioo 0 r, cornerH θ K t < 0) ∧ cornerH θ K r = 0) ∨
    (∃ u, 0 < u ∧ u < t₀ ∧ (∀ t ∈ Ioo u θ, cornerH θ K t < 0) ∧ cornerH θ K u = 0) := by
  set q := cornerH θ K with hqdef
  have hqc := c.qc
  -- the last zero before `t₀`
  have hcl1 : IsClosed (Icc 0 t₀ ∩ q ⁻¹' Ici 0) :=
    (hqc.mono (Icc_subset_Icc_right ht0.2.le)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici
  obtain ⟨u₁, hu₁S, hu₁g⟩ := (isCompact_Icc.of_isClosed_subset hcl1 inter_subset_left).exists_isGreatest
    ⟨0, ⟨le_rfl, ht0.1.le⟩, le_of_eq c.q0.symm⟩
  -- the first zero after `t₀`
  have hcl2 : IsClosed (Icc t₀ θ ∩ q ⁻¹' Ici 0) :=
    (hqc.mono (Icc_subset_Icc_left ht0.1.le)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici
  obtain ⟨u₂, hu₂S, hu₂l⟩ := (isCompact_Icc.of_isClosed_subset hcl2 inter_subset_left).exists_isLeast
    ⟨θ, ⟨ht0.2.le, le_rfl⟩, le_of_eq c.qθ.symm⟩
  have hq1 : 0 ≤ q u₁ := hu₁S.2
  have hq2 : 0 ≤ q u₂ := hu₂S.2
  have hu₁t : u₁ < t₀ := lt_of_le_of_ne hu₁S.1.2 (fun h => by rw [h] at hq1; linarith)
  have htu₂ : t₀ < u₂ := lt_of_le_of_ne hu₂S.1.1 (fun h => by rw [← h] at hq2; linarith)
  have hneg : ∀ x ∈ Ioo u₁ u₂, q x < 0 := by
    intro x hx
    by_contra h
    rw [not_lt] at h
    rcases le_total x t₀ with hxt | hxt
    · have := hu₁g ⟨⟨by linarith [hu₁S.1.1, hx.1], hxt⟩, h⟩
      linarith [hx.1]
    · have := hu₂l ⟨⟨hxt, by linarith [hu₂S.1.2, hx.2]⟩, h⟩
      linarith [hx.2]
  -- `q₂` vanishes at both ends
  have hcl3 : IsClosed (Icc u₁ u₂ ∩ q ⁻¹' Iic 0) :=
    (hqc.mono (Icc_subset_Icc hu₁S.1.1 hu₂S.1.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  have hcl := closure_minimal (fun x hx => ⟨Ioo_subset_Icc_self hx, (hneg x hx).le⟩ :
    Ioo u₁ u₂ ⊆ Icc u₁ u₂ ∩ q ⁻¹' Iic 0) hcl3
  rw [closure_Ioo (by linarith : u₁ ≠ u₂)] at hcl
  have hz1 : q u₁ = 0 := le_antisymm (hcl ⟨le_rfl, by linarith⟩).2 hq1
  have hz2 : q u₂ = 0 := le_antisymm (hcl ⟨by linarith, le_rfl⟩).2 hq2
  rcases eq_or_lt_of_le hu₁S.1.1 with h1 | h1 <;> rcases eq_or_lt_of_le hu₂S.1.2 with h2 | h2
  · -- the whole of `(0, θ)`: impossible at `t = θ`
    exfalso
    rw [← h1, h2] at hneg
    have hA := (heights_left c le_rfl hneg).1 θ ⟨c.θ_pos.le, le_rfl⟩
    rw [c.Gθ, c.qθ] at hA
    have hs := c.sin_pos
    have : sin θ * (cos θ / sin θ ^ 2) * sin θ = cos θ := by field_simp
    linarith
  · left
    rw [← h1] at hneg
    exact ⟨u₂, htu₂, h2, hneg, hz2⟩
  · right
    rw [h2] at hneg
    exact ⟨u₁, h1, hu₁t, hneg, hz1⟩
  · exfalso
    exact C2087L.no_interior_excursion c.θ_pos c.θ_lt c.reg c.raI c.rbI c.qG c.qF c.e206 h1
      (by linarith) h2 hq1 hq2 hneg

/-- `C2087V.comp_core` on a component adjoining `0`. -/
theorem left_core (c : Ctx θ K) {r : ℝ} (hr0 : 0 < r) (hrθ : r < θ)
    (hneg : ∀ t ∈ Ioo 0 r, cornerH θ K t < 0) (hqr : cornerH θ K r = 0) :
    r ≤ θ - π / 2 - C2076.δstar ∧ ∀ t ∈ Icc 0 r, -armG θ K t < 1 - sin θ := by
  obtain ⟨hA, hB⟩ := heights_left c hrθ.le hneg
  exact comp_core c.θ_gt c.θ_lt c.h_lt hr0 hrθ hA hB
    (fun t ht => c.qD ⟨ht.1, ht.2.trans hrθ⟩) (c.qc.mono (Icc_subset_Icc_right hrθ.le))
    (c.Gc.mono (Icc_subset_Icc_right hrθ.le)) hneg hqr

/-- `C2087V.comp_core` on a component adjoining `θ`, after the reflection `t ↦ θ − t`, which
exchanges `F` and `G`. -/
theorem right_core (c : Ctx θ K) {u : ℝ} (hu0 : 0 < u) (huθ : u < θ)
    (hneg : ∀ t ∈ Ioo u θ, cornerH θ K t < 0) (hqu : cornerH θ K u = 0) :
    θ - u ≤ θ - π / 2 - C2076.δstar ∧ ∀ t ∈ Icc u θ, -armF θ K t < 1 - sin θ := by
  obtain ⟨hA, hB⟩ := heights_right c hu0.le hneg
  have hmem : ∀ t ∈ Icc 0 (θ - u), θ - t ∈ Icc u θ := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hmaps : MapsTo (fun t => θ - t) (Icc 0 (θ - u)) (Icc 0 θ) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsub : Continuous (fun t : ℝ => θ - t) := continuous_const.sub continuous_id
  have key := comp_core (θ := θ) (r := θ - u) (F := fun t => armG θ K (θ - t))
    (G := fun t => armF θ K (θ - t)) (q := fun t => cornerH θ K (θ - t))
    c.θ_gt c.θ_lt c.h_lt (by linarith) (by linarith)
    (fun t ht => by
      have := hB (θ - t) (hmem t ht)
      rw [sub_sub_cancel] at this
      exact this)
    (fun t ht => hA (θ - t) (hmem t ht))
    (fun t ht => by
      have hx : θ - t ∈ Ioo 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h := (c.qD hx).comp t ((hasDerivAt_id' t).const_sub θ)
      refine h.congr_deriv ?_
      rw [sub_sub_cancel]; ring)
    (c.qc.comp hsub.continuousOn hmaps) (c.Fc.comp hsub.continuousOn hmaps)
    (fun t ht => hneg (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (by simp only [sub_sub_cancel]; exact hqu)
  refine ⟨key.1, fun t ht => ?_⟩
  have := key.2 (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simp only [sub_sub_cancel] at this
  exact this

/-- The first half of Lemma 20.8.2's quantitative statement: `V < 1 − s` where `q₂ < 0` on
`[0, θ/2]`. -/
theorem startL (c : Ctx θ K) :
    ∀ t ∈ Icc 0 (θ / 2), cornerH θ K t < 0 → -armG θ K t < 1 - sin θ := by
  intro t ht hq
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h => by rw [← h, c.q0] at hq; exact lt_irrefl _ hq)
  have hθ := c.θ_pos
  rcases component c ⟨ht0, by linarith [ht.2]⟩ hq with ⟨r, htr, hrθ, hneg, hqr⟩ |
    ⟨u, hu0, hut, hneg, hqu⟩
  · exact (left_core c (by linarith) hrθ hneg hqr).2 t ⟨ht.1, htr.le⟩
  · exfalso
    have := (right_core c hu0 (by linarith [ht.2]) hneg hqu).1
    linarith [C2076.L2074.δstar_pos, ht.2, c.θ_lt]

/-- The second half of Lemma 20.8.2's quantitative statement: `U < 1 − s` where `q₂ < 0` on
`[θ/2, θ]`. -/
theorem startR (c : Ctx θ K) :
    ∀ t ∈ Icc (θ / 2) θ, cornerH θ K t < 0 → -armF θ K t < 1 - sin θ := by
  intro t ht hq
  have hθ := c.θ_pos
  have htθ : t < θ := lt_of_le_of_ne ht.2 (fun h => by rw [h, c.qθ] at hq; exact lt_irrefl _ hq)
  rcases component c ⟨by linarith [ht.1], htθ⟩ hq with ⟨r, htr, hrθ, hneg, hqr⟩ |
    ⟨u, hu0, hut, hneg, hqu⟩
  · exfalso
    have := (left_core c (by linarith [ht.1]) hrθ hneg hqr).1
    linarith [C2076.L2074.δstar_pos, ht.1, c.θ_lt]
  · exact (right_core c hu0 (by linarith) hneg hqu).2 t ⟨hut.le, ht.2⟩

/-- The hypotheses of Section 20.8 with `π/2 < θ ≤ θc` give `Ctx`, through the kinematics (19.5)
(`C2076.kin195`), Lemma 20.8.1 and (15.27). -/
theorem ctx_of {θ : ℝ} (hθ : π / 2 < θ) (hc : θ ≤ θc) {K : Set ℝ²} (hK : Sec208Hyp θ K) :
    Ctx θ K := by
  have hπ : θ < π := hc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have h0 : 0 < θ := by linarith [pi_pos]
  obtain ⟨hFc, hGc, hraI, hrbI, hFk, hGk⟩ := C2076.kin195 θ hθ hπ K hK.regular
  exact
    { θ_gt := hθ
      θ_lt := hπ
      h_lt := P2086.neg_cos_lt_of_le_θc hθ hc
      reg := hK.regular
      Fc := hFc
      Gc := hGc
      raI := hraI
      rbI := hrbI
      qG := C2087L.lem2081_G h0 hπ hK.regular hFc hGc hrbI hGk
      qF := C2087L.lem2081_F h0 hπ hK.regular hFc hGc hraI hFk
      e206 := hK.eq206
      F0 := hK.F0
      Gθ := hK.Gθ }

/-- **Lemma 20.8.2** (Excursions below the floor), the quantitative statement: for
`π/2 < θ ≤ θc` and a cap satisfying the hypotheses of Section 20.8, `V < 1 − s` wherever
`q₂ < 0` on `[0, θ/2]`, and `U < 1 − s` wherever `q₂ < 0` on `[θ/2, θ]`. -/
theorem lem2082V : C2087L.Lem2082V := fun _ hθ hc _ hK =>
  ⟨startL (ctx_of hθ hc hK), startR (ctx_of hθ hc hK)⟩

end AngledSofa.Obtuse.PatternI.C2087V
