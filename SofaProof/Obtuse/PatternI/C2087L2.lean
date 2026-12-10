import SofaProof.Obtuse.PatternI.C2087L1
import SofaProof.Obtuse.PatternI.S2088Defs

/-!
# Lemma 20.8.2: excursions below the floor

**Lemma 20.8.2** (Excursions below the floor). Every component of `{q₂ < 0}` adjoins an
endpoint. Let `π/2 < θ ≤ θc` and `δ = θ − π/2`. A component adjoining `0` lies in `[0, δ/2)`
and satisfies `V < 1 − s` on its closure, and the reflected statement holds at `θ` with `U` in
place of `V`.

## Main results

* `C2087L.cornerH_eq_vtxP`, `C2087L.cornerH_eq_vtxM`: `q₂ = c_{β,2} − cos t + sG sin t` and
  `q₂ = c_{α,2} − cos(θ − t) + sF sin(θ − t)`, with the contacts `c_β = v⁺_K(β(t))` and
  `c_α = v⁻_K(α(t))`.
* `C2087L.no_interior_excursion`: the first statement of Lemma 20.8.2. On an interval
  `(u₁, u₂) ⊂ (0, θ)` with `q₂ < 0` inside and `q₂ ≥ 0` at both ends, (20.6) fixes the heights
  of both contacts, and the gap `s q₂/(sin t sin(θ − t))` is then concave by Proposition 19.1.2.
  This is a contradiction.
* `C2087L.cornerH_nonneg_of_ends`: hence `q₂ ≥ 0` on `[0, θ]` once `q₂ > 0` near both ends.
* `C2087L.Lem2082V`: the quantitative statement of Lemma 20.8.2 (`V < 1 − s`, and the
  reflection), as a named `Prop`. It is not proved here: its proof uses Lemma 20.7.4, (20.10)
  and the floor-width step of Theorem 20.7.5.

The integral formulas of Lemma 20.8.1 enter as hypotheses (see `C2087L.lem2081_G` and
`C2087L.lem2081_F`, which derive them from the kinematics (19.5)).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

namespace C2087L

variable {θ : ℝ} {K : Set ℝ²}

/-! ## The quantitative part, as a named `Prop` -/

/-- **Lemma 20.8.2** (quantitative part): below the floor, `V = G⁻ < 1 − s` on `[0, θ/2]` and
`U = F⁻ < 1 − s` on `[θ/2, θ]`. By the first part of Lemma 20.8.2 every point of `[0, θ/2]` with
`q₂ < 0` lies in a component adjoining `0`, and the bound holds on the closure of such a
component. -/
def Lem2082V : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², Sec208Hyp θ K →
    (∀ t ∈ Icc 0 (θ / 2), cornerH θ K t < 0 → -armG θ K t < 1 - sin θ) ∧
    (∀ t ∈ Icc (θ / 2) θ, cornerH θ K t < 0 → -armF θ K t < 1 - sin θ)

/-! ## The heights of the two contacts -/

/-- `q₂ = c_{β,2} − cos t + sG sin t`, with `c_β = v⁺_K(β(t))` (proof of Lemma 20.8.1). -/
theorem cornerH_eq_vtxP (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    cornerH θ K t = vtxP K (be t) 1 - cos t + sin θ * armG θ K t * sin t := by
  have hB := inner_innerC_u_be hs hc K t
  rw [C2071.inner_u_be_coord] at hB
  unfold cornerH armG
  rw [inner_v_be_coord]
  have hu : u (be t) 1 = cos t := by rw [u_coord_one, be, sin_add_pi_div_two]
  have hv : v (be t) 1 = -sin t := by rw [v_coord_one, be, cos_add_pi_div_two]
  simp only [vtxP, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu, hv]
  field_simp
  linear_combination (cos t) * hB - (innerC θ K t 1) * sin_sq_add_cos_sq t

/-- `q₂ = c_{α,2} − cos(θ − t) + sF sin(θ − t)`, with `c_α = v⁻_K(α(t))`. -/
theorem cornerH_eq_vtxM (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0) (K : Set ℝ²) (t : ℝ) :
    cornerH θ K t =
      vtxM K (al θ t) 1 - cos (θ - t) + sin θ * armF θ K t * sin (θ - t) := by
  have hA := inner_innerC_u_al hs hc K t
  rw [C2071.inner_u_al_coord] at hA
  unfold cornerH armF
  rw [inner_v_al_coord]
  have hal : al θ t = π / 2 - (θ - t) := by simp only [al]; ring
  have hu : u (al θ t) 1 = cos (θ - t) := by rw [u_coord_one, hal, sin_pi_div_two_sub]
  have hv : v (al θ t) 1 = sin (θ - t) := by rw [v_coord_one, hal, cos_pi_div_two_sub]
  simp only [vtxM, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu, hv]
  field_simp
  linear_combination (cos (θ - t)) * hA - (innerC θ K t 1) * sin_sq_add_cos_sq (θ - t)

/-! ## Concavity of the gap -/

/-- `ψ_k(x) = (cos x − k)/sin² x`, the derivative of `φ_k` (`C2071.phiK`). -/
def psiK (k x : ℝ) : ℝ := (cos x - k) / sin x ^ 2

theorem hasDerivAt_psiK (k x : ℝ) (hx : sin x ≠ 0) :
    HasDerivAt (psiK k)
      (-(sin x * (1 + cos x ^ 2 - 2 * k * cos x)) / (sin x ^ 2) ^ 2) x := by
  have h1 : HasDerivAt (fun y => cos y - k) (-sin x) x := (hasDerivAt_cos x).sub_const k
  have h2 : HasDerivAt (fun y => sin y ^ 2) (↑2 * sin x ^ (2 - 1) * cos x) x :=
    (hasDerivAt_sin x).pow 2
  have h3 := h1.div h2 (pow_ne_zero 2 hx)
  refine h3.congr_deriv ?_
  congr 1
  norm_num
  linear_combination (-(sin x)) * sin_sq_add_cos_sq x

theorem psiD_nonpos {k x : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) (hx : 0 < sin x) :
    -(sin x * (1 + cos x ^ 2 - 2 * k * cos x)) / (sin x ^ 2) ^ 2 ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have hb : 0 ≤ 1 + cos x ^ 2 - 2 * k * cos x := by
    have hc1 := cos_le_one x
    have hc2 := neg_one_le_cos x
    rcases le_total 0 (cos x) with h | h
    · nlinarith [mul_le_mul_of_nonneg_right hk.2 h, sq_nonneg (1 - cos x)]
    · nlinarith [mul_nonneg hk.1 (neg_nonneg.2 h)]
  nlinarith [mul_nonneg hx.le hb]

/-- The derivative of the gap with both contact heights fixed: `−ψ_{yα}(θ − x) + ψ_{yβ}(x)`. -/
def gapD (θ ya yb x : ℝ) : ℝ := -psiK ya (θ - x) + psiK yb x

theorem gapD_antitoneOn (hθπ : θ < π) {ya yb a b : ℝ} (hya : ya ∈ Icc (0 : ℝ) 1)
    (hyb : yb ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : b < θ) :
    AntitoneOn (gapD θ ya yb) (Icc a b) := by
  have hpos : ∀ x ∈ Icc a b, 0 < sin x ∧ 0 < sin (θ - x) := fun x hx =>
    ⟨sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2]),
      sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1])⟩
  have hd : ∀ x ∈ Icc a b, HasDerivAt (gapD θ ya yb)
      (-(-(sin (θ - x) * (1 + cos (θ - x) ^ 2 - 2 * ya * cos (θ - x))) /
          (sin (θ - x) ^ 2) ^ 2 * -1) +
        -(sin x * (1 + cos x ^ 2 - 2 * yb * cos x)) / (sin x ^ 2) ^ 2) x := by
    intro x hx
    have h1 := (hasDerivAt_psiK ya (θ - x) (hpos x hx).2.ne').comp x
      ((hasDerivAt_id' x).const_sub θ)
    have h2 := hasDerivAt_psiK yb x (hpos x hx).1.ne'
    exact h1.neg.add h2
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx' := Ioo_subset_Icc_self hx
    rw [(hd x hx').deriv]
    have e1 := psiD_nonpos hya (hpos x hx').2
    have e2 := psiD_nonpos hyb (hpos x hx').1
    have : -(-(sin (θ - x) * (1 + cos (θ - x) ^ 2 - 2 * ya * cos (θ - x))) /
        (sin (θ - x) ^ 2) ^ 2 * -1) =
        -(sin (θ - x) * (1 + cos (θ - x) ^ 2 - 2 * ya * cos (θ - x))) /
          (sin (θ - x) ^ 2) ^ 2 := by ring
    linarith

/-- The algebra behind the derivative of the gap (Proposition 19.1.2 with fixed contacts). -/
theorem gap_alg (S A G F sx cx sT cT ya yb : ℝ) (hS : S = sx * cT + cx * sT)
    (hG : S * G * sx = A - yb + cx) (hF : S * F * sT = A - ya + cT)
    (ex : sx ^ 2 + cx ^ 2 = 1) (eT : sT ^ 2 + cT ^ 2 = 1) :
    (S * (G * sT - F * sx) * (sx * sT) - S * A * (cx * sT + sx * (cT * -1))) *
        (sx ^ 2 * sT ^ 2) =
      ((ya - cT) * sx ^ 2 + (cx - yb) * sT ^ 2) * (sx * sT) ^ 2 := by
  linear_combination (sT ^ 2 * sx ^ 2) * (sT ^ 2 * hG - sx ^ 2 * hF - (A * sT ^ 2) * ex +
    (A * sx ^ 2) * eT - A * (cx * sT - sx * cT) * hS)

/-! ## No interior excursion -/

theorem ae_ne_point (a : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a := by
  simp [ae_iff, measure_singleton]

/-- **Lemma 20.8.2** (first statement): no component of `{q₂ < 0}` lies inside `(0, θ)`. If
`0 < u₁ < u₂ < θ`, `q₂ ≥ 0` at `u₁` and `u₂`, and (20.6) holds, then `q₂ < 0` cannot hold on
all of `(u₁, u₂)`. The integral formulas of Lemma 20.8.1 are hypotheses. -/
theorem no_interior_excursion (hθ : 0 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    (hρα : IntervalIntegrable (rhoAl θ K) volume 0 θ)
    (hρβ : IntervalIntegrable (rhoBe K) volume 0 θ)
    (hqG : ∀ t ∈ Icc 0 θ, cornerH θ K t =
      (∫ r in (0 : ℝ)..t, sin r * (1 - rhoBe K r)) + sin θ * armG θ K t * sin t)
    (hqF : ∀ t ∈ Icc 0 θ, cornerH θ K t =
      (∫ r in t..θ, sin (θ - r) * (1 - rhoAl θ K r)) + sin θ * armF θ K t * sin (θ - t))
    (h206 : Eq206 θ K) {u₁ u₂ : ℝ} (h1 : 0 < u₁) (h12 : u₁ < u₂) (h2 : u₂ < θ)
    (hq1 : 0 ≤ cornerH θ K u₁) (hq2 : 0 ≤ cornerH θ K u₂)
    (hneg : ∀ t ∈ Ioo u₁ u₂, cornerH θ K t < 0) : False := by
  have hs := sin_pos_of_pos_of_lt_pi hθ hθπ
  have hc := one_add_cos_ne hθπ hθ.le
  set q := cornerH θ K with hqdef
  have hsub' : ∀ a b, 0 ≤ a → a ≤ b → b ≤ θ → uIcc a b ⊆ uIcc 0 θ := fun a b h1 h2 h3 => by
    rw [uIcc_of_le h2, uIcc_of_le hθ.le]; exact Icc_subset_Icc h1 h3
  -- the densities vanish on the excursion
  have hρ0 : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc u₁ u₂ →
      rhoAl θ K x = 0 ∧ rhoBe K x = 0 := by
    filter_upwards [h206, ae_ne_point u₁, ae_ne_point u₂] with x hx hx1 hx2 hxI
    have hxo : x ∈ Ioo u₁ u₂ := ⟨lt_of_le_of_ne hxI.1 (Ne.symm hx1),
      lt_of_le_of_ne hxI.2 hx2⟩
    exact hx ⟨by linarith [hxo.1], by linarith [hxo.2]⟩ (hneg x hxo)
  -- the height `y_β` of the `β` contact is constant on `[u₁, u₂]`
  set yb := q u₁ + cos u₁ - sin θ * armG θ K u₁ * sin u₁ with hyb
  have hβc : ∀ t ∈ Icc u₁ u₂, sin θ * armG θ K t * sin t = q t - yb + cos t := by
    intro t ht
    have hi : IntervalIntegrable (fun r => sin r * (1 - rhoBe K r)) volume 0 θ :=
      ((intervalIntegrable_const (c := (1 : ℝ))).sub hρβ).continuousOn_mul
        continuous_sin.continuousOn
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (hsub' 0 u₁ le_rfl h1.le (by linarith)))
      (hi.mono_set (hsub' u₁ t h1.le ht.1 (by linarith [ht.2])))
    have hmid : ∫ r in u₁..t, sin r * (1 - rhoBe K r) = cos u₁ - cos t := by
      rw [← integral_sin]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hρ0] with x hx hxI
      rw [uIoc_of_le ht.1] at hxI
      rw [(hx ⟨hxI.1.le, hxI.2.trans ht.2⟩).2]; ring
    have e1 := hqG t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have e2 := hqG u₁ ⟨h1.le, by linarith⟩
    rw [hyb]
    linarith
  -- the height `y_α` of the `α` contact is constant on `[u₁, u₂]`
  set ya := q u₂ + cos (θ - u₂) - sin θ * armF θ K u₂ * sin (θ - u₂) with hya
  have hαc : ∀ t ∈ Icc u₁ u₂, sin θ * armF θ K t * sin (θ - t) = q t - ya + cos (θ - t) := by
    intro t ht
    have hi : IntervalIntegrable (fun r => sin (θ - r) * (1 - rhoAl θ K r)) volume 0 θ :=
      ((intervalIntegrable_const (c := (1 : ℝ))).sub hρα).continuousOn_mul
        (continuous_sin.comp (continuous_const.sub continuous_id)).continuousOn
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (hsub' t u₂ (by linarith [ht.1]) ht.2 h2.le))
      (hi.mono_set (hsub' u₂ θ (by linarith) h2.le le_rfl))
    have hmid : ∫ r in t..u₂, sin (θ - r) * (1 - rhoAl θ K r) = cos (θ - u₂) - cos (θ - t) := by
      have : ∫ r in t..u₂, sin (θ - r) = cos (θ - u₂) - cos (θ - t) := by
        rw [intervalIntegral.integral_comp_sub_left (fun x => sin x) θ, integral_sin]
      rw [← this]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hρ0] with x hx hxI
      rw [uIoc_of_le ht.2] at hxI
      rw [(hx ⟨ht.1.trans hxI.1.le, hxI.2⟩).1]; ring
    have e1 := hqF t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have e2 := hqF u₂ ⟨by linarith, h2.le⟩
    rw [hya]
    linarith
  -- both heights lie in `[0, 1]`
  have hybI : yb ∈ Icc (0 : ℝ) 1 := by
    have e := cornerH_eq_vtxP hs.ne' hc K u₁
    have hm := hK.isCap.subset (vtxP_mem hK.isCap.isCompact hK.isCap.nonempty (be u₁))
    have : yb = vtxP K (be u₁) 1 := by rw [hyb]; linarith
    rw [this]; exact ⟨hm.1, hm.2⟩
  have hyaI : ya ∈ Icc (0 : ℝ) 1 := by
    have e := cornerH_eq_vtxM hs.ne' hc K u₂
    have hm := hK.isCap.subset (vtxM_mem hK.isCap.isCompact hK.isCap.nonempty (al θ u₂))
    have : ya = vtxM K (al θ u₂) 1 := by rw [hya]; linarith
    rw [this]; exact ⟨hm.1, hm.2⟩
  -- the gap `γ = s q₂ / (sin t sin(θ − t))`
  have hpos : ∀ x ∈ Icc u₁ u₂, 0 < sin x ∧ 0 < sin (θ - x) := fun x hx =>
    ⟨sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2]),
      sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1])⟩
  set γ : ℝ → ℝ := fun x => sin θ * q x / (sin x * sin (θ - x)) with hγ
  have hγc : ContinuousOn γ (Icc u₁ u₂) := by
    have hqc : ContinuousOn q (Icc u₁ u₂) :=
      (continuousOn_cornerH hθ hθπ hK).mono (Icc_subset_Icc h1.le h2.le)
    refine (hqc.const_smul (sin θ)).div ?_ ?_
    · exact (continuous_sin.mul (continuous_sin.comp
        (continuous_const.sub continuous_id))).continuousOn
    · intro x hx; exact (mul_pos (hpos x hx).1 (hpos x hx).2).ne'
  have hγd : ∀ x ∈ Ioo u₁ u₂, HasDerivAt γ (gapD θ ya yb x) x := by
    intro x hx
    have hxI := Ioo_subset_Icc_self hx
    obtain ⟨hsx, hsT⟩ := hpos x hxI
    have hx0 : x ∈ Ioo 0 θ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hq : HasDerivAt q (armG θ K x * sin (θ - x) - armF θ K x * sin x) x :=
      (hasDerivWithinAt_cornerH hθ hθπ hK (Ioo_subset_Icc_self hx0)).hasDerivAt
        (Icc_mem_nhds hx0.1 hx0.2)
    have hsT' : HasDerivAt (fun y => sin (θ - y)) (cos (θ - x) * -1) x :=
      (hasDerivAt_sin (θ - x)).comp x ((hasDerivAt_id' x).const_sub θ)
    have hden := (hasDerivAt_sin x).mul hsT'
    have hall := (hq.const_mul (sin θ)).div hden (mul_pos hsx hsT).ne'
    refine hall.congr_deriv ?_
    simp only [Pi.mul_apply]
    have key := gap_alg (sin θ) (q x) (armG θ K x) (armF θ K x) (sin x) (cos x)
      (sin (θ - x)) (cos (θ - x)) ya yb (C2071.sin_eq_split θ x)
      (by have := hβc x hxI; linarith) (by have := hαc x hxI; linarith)
      (sin_sq_add_cos_sq x) (sin_sq_add_cos_sq (θ - x))
    have hrhs : gapD θ ya yb x =
        ((ya - cos (θ - x)) * sin x ^ 2 + (cos x - yb) * sin (θ - x) ^ 2) /
          (sin x ^ 2 * sin (θ - x) ^ 2) := by
      unfold gapD psiK
      field_simp
      ring
    rw [hrhs, div_eq_div_iff (pow_pos (mul_pos hsx hsT) 2).ne'
      (mul_pos (pow_pos hsx 2) (pow_pos hsT 2)).ne']
    linear_combination key
  -- two slopes of opposite signs
  set t₀ := (u₁ + u₂) / 2 with ht₀
  have ht₀I : t₀ ∈ Ioo u₁ u₂ := ⟨by linarith, by linarith⟩
  have hγ0 : γ t₀ < 0 := by
    obtain ⟨hsx, hsT⟩ := hpos t₀ (Ioo_subset_Icc_self ht₀I)
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs (hneg t₀ ht₀I)) (mul_pos hsx hsT)
  have hγ1 : 0 ≤ γ u₁ := by
    obtain ⟨hsx, hsT⟩ := hpos u₁ ⟨le_rfl, h12.le⟩
    exact div_nonneg (mul_nonneg hs.le hq1) (mul_pos hsx hsT).le
  have hγ2 : 0 ≤ γ u₂ := by
    obtain ⟨hsx, hsT⟩ := hpos u₂ ⟨h12.le, le_rfl⟩
    exact div_nonneg (mul_nonneg hs.le hq2) (mul_pos hsx hsT).le
  obtain ⟨ξ₁, hξ₁, hd₁⟩ := exists_hasDerivAt_eq_slope γ (gapD θ ya yb) ht₀I.1
    (hγc.mono (Icc_subset_Icc le_rfl ht₀I.2.le))
    (fun x hx => hγd x ⟨hx.1, hx.2.trans ht₀I.2⟩)
  obtain ⟨ξ₂, hξ₂, hd₂⟩ := exists_hasDerivAt_eq_slope γ (gapD θ ya yb) ht₀I.2
    (hγc.mono (Icc_subset_Icc ht₀I.1.le le_rfl))
    (fun x hx => hγd x ⟨ht₀I.1.trans hx.1, hx.2⟩)
  have hs1 : gapD θ ya yb ξ₁ < 0 := by
    rw [hd₁]; exact div_neg_of_neg_of_pos (by linarith) (by linarith [ht₀I.1])
  have hs2 : 0 < gapD θ ya yb ξ₂ := by
    rw [hd₂]; exact div_pos (by linarith) (by linarith [ht₀I.2])
  have hanti := gapD_antitoneOn hθπ hyaI hybI (a := ξ₁) (b := ξ₂)
    (by linarith [hξ₁.1]) (by linarith [hξ₂.2])
  have := hanti ⟨le_rfl, by linarith [hξ₁.2, hξ₂.1]⟩ ⟨by linarith [hξ₁.2, hξ₂.1], le_rfl⟩
    (by linarith [hξ₁.2, hξ₂.1])
  linarith

/-- **Lemma 20.8.2** (consequence): if `q₂ > 0` on `(0, a]` and on `[b, θ)` with
`0 < a` and `b < θ`, then `q₂ ≥ 0` on `[0, θ]`, since an excursion below the floor would have to
adjoin an endpoint. -/
theorem cornerH_nonneg_of_ends (hθ : 0 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    (hρα : IntervalIntegrable (rhoAl θ K) volume 0 θ)
    (hρβ : IntervalIntegrable (rhoBe K) volume 0 θ)
    (hqG : ∀ t ∈ Icc 0 θ, cornerH θ K t =
      (∫ r in (0 : ℝ)..t, sin r * (1 - rhoBe K r)) + sin θ * armG θ K t * sin t)
    (hqF : ∀ t ∈ Icc 0 θ, cornerH θ K t =
      (∫ r in t..θ, sin (θ - r) * (1 - rhoAl θ K r)) + sin θ * armF θ K t * sin (θ - t))
    (h206 : Eq206 θ K) {a b : ℝ} (ha : 0 < a) (hb : b < θ)
    (hpa : ∀ t ∈ Ioc 0 a, 0 < cornerH θ K t) (hpb : ∀ t ∈ Ico b θ, 0 < cornerH θ K t) :
    ∀ t ∈ Icc 0 θ, 0 ≤ cornerH θ K t := by
  intro t ht
  by_contra hcon
  push Not at hcon
  have hc := continuousOn_cornerH hθ hθπ hK
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, cornerH_zero hθ hθπ hK.isCap] at hcon; exact lt_irrefl _ hcon
  rcases ht.2.eq_or_lt with hθ' | hθ'
  · rw [hθ', cornerH_right hθ hθπ hK.isCap] at hcon; exact lt_irrefl _ hcon
  have hta : a < t := by
    by_contra h; push Not at h; exact absurd (hpa t ⟨h0, h⟩) (not_lt.2 hcon.le)
  have htb : t < b := by
    by_contra h; push Not at h; exact absurd (hpb t ⟨h, hθ'⟩) (not_lt.2 hcon.le)
  -- the last nonnegative point before `t`
  set S₁ := Icc a t ∩ cornerH θ K ⁻¹' Ici 0 with hS₁
  have hS₁c : IsClosed S₁ :=
    (hc.mono (Icc_subset_Icc ha.le hθ'.le)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici
  have haS₁ : a ∈ S₁ := ⟨⟨le_rfl, hta.le⟩, (hpa a ⟨ha, le_rfl⟩).le⟩
  have hbdd₁ : BddAbove S₁ := ⟨t, fun x hx => hx.1.2⟩
  set u₁ := sSup S₁ with hu₁
  have hu₁S : u₁ ∈ S₁ := hS₁c.csSup_mem ⟨a, haS₁⟩ hbdd₁
  have hu₁t : u₁ < t := lt_of_le_of_ne hu₁S.1.2 (fun h => by
    have := hu₁S.2; rw [h] at this; exact absurd this (not_le.2 hcon))
  -- the first nonnegative point after `t`
  set S₂ := Icc t b ∩ cornerH θ K ⁻¹' Ici 0 with hS₂
  have hS₂c : IsClosed S₂ :=
    (hc.mono (Icc_subset_Icc h0.le hb.le)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici
  have hbS₂ : b ∈ S₂ := ⟨⟨htb.le, le_rfl⟩, (hpb b ⟨le_rfl, hb⟩).le⟩
  have hbdd₂ : BddBelow S₂ := ⟨t, fun x hx => hx.1.1⟩
  set u₂ := sInf S₂ with hu₂
  have hu₂S : u₂ ∈ S₂ := hS₂c.csInf_mem ⟨b, hbS₂⟩ hbdd₂
  have htu₂ : t < u₂ := lt_of_le_of_ne hu₂S.1.1 (fun h => by
    have := hu₂S.2; rw [← h] at this; exact absurd this (not_le.2 hcon))
  refine no_interior_excursion hθ hθπ hK hρα hρβ hqG hqF h206
    (lt_of_lt_of_le ha hu₁S.1.1) (hu₁t.trans htu₂) (lt_of_le_of_lt hu₂S.1.2 hb)
    hu₁S.2 hu₂S.2 ?_
  intro x hx
  by_contra hx'
  push Not at hx'
  rcases le_total x t with hxt | hxt
  · have : x ∈ S₁ := ⟨⟨hu₁S.1.1.trans hx.1.le, hxt⟩, hx'⟩
    exact absurd (le_csSup hbdd₁ this) (not_le.2 hx.1)
  · have : x ∈ S₂ := ⟨⟨hxt, hx.2.le.trans hu₂S.1.2⟩, hx'⟩
    exact absurd (csInf_le hbdd₂ this) (not_le.2 hx.2)

end C2087L

end AngledSofa.Obtuse.PatternI
