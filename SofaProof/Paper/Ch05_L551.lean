import SofaProof.Acute.CapNiche
import SofaProof.Acute.PolyMax

/-!
# Lemma 5.5.1 (Wedge ends), as printed

For `t ∈ [0, ω]` with `t < θ`, let `X_α(t)` be the point of the inner α-line on `{y = 0}`. For
`ω < θ` let `Z_β(t)` be the point of the inner β-line on `ℓ_ε`; for `ω = θ` let
`Z_β(t) = X_β(t)` be the point of the inner β-line on `{y = 0}` (`t > 0`).

**Lemma 5.5.1** (Wedge ends). For every `t ∈ [0, ω]` for which `X_α(t)` is defined,
`(V_R)₁ − X_α(t)₁ ≥ tan((θ − t)/2)`. The reflected assertion places `Z_β(t)` on the ray from
`V_L` through `O` for a partial turn, and gives `X_β(t)₁ ≥ (V_L)₁` for a full turn whenever the
point is defined.

## Formalization

`V_R` and `V_L` are `Acute.cornerR θ K` and `Acute.cornerL θ ω K` (`Acute/CapNiche.lean`).
`X_α(t)` is `floorXal θ K t`, characterized by `floorXal_spec`; `Z_β(t)` is `lineZbe θ ω K t`,
characterized by `lineZbe_spec` (for a full turn `ℓ_ε` is the floor, so it is `X_β(t)`). The
repository's `Acute.IsCapθ.floor_le_cornerR` is the weaker consequence `X_α(t)₁ ≤ (V_R)₁`.

* `lemma551_al`: `(V_R)₁ − X_α(t)₁ ≥ tan((θ − t)/2)`;
* `lemma551_be_partial`: for `ω < θ`, `Z_β(t) = V_L + λ(O − V_L)` with `λ ≥ 0`;
* `lemma551_be_full`: for `ω = θ` and `t ∈ (0, θ]`, `X_β(t)₁ − (V_L)₁ ≥ tan(t/2)`;
* `lemma551`: all three.

## Proof (as printed)

The cap lies to the left of `V_R`, and below `y = 1`, so `a(t) ≤ (V_R)₁ sin γ + cos γ` with
`γ = θ − t` (`Acute.IsCapθ.supportFn_al_le`). Hence `X_α(t)₁ sin γ = a(t) − 1 ≤
(V_R)₁ sin γ + cos γ − 1`, and `(1 − cos γ)/ sin γ = tan(γ/2)`. Apply this to `RK` at `ω − t`
and reflect back. For a partial turn `V_R(RK)` is strictly right of `O` (the corner `C` lies in
`RK`), so the floor point `X^{RK}_α(ω − t)` lies on the ray from `V_R(RK)` through `O`, and `R`
maps it to the ray from `V_L` through `O`. For a full turn `R` is `x ↦ −x`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {K : Set ℝ²}

/-- `X_α(t)` (Section 5.5): the point of the inner α-line `ℓ(α(t), a(t) − 1)` on `{y = 0}`
(defined for `t < θ`, `floorXal_spec`). -/
def floorXal (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ² :=
  !₂[(supportFn K (al θ t) - 1) / sin (θ - t), 0]

@[simp] theorem floorXal_zero (θ : ℝ) (K : Set ℝ²) (t : ℝ) :
    floorXal θ K t 0 = (supportFn K (al θ t) - 1) / sin (θ - t) := by simp [floorXal]

@[simp] theorem floorXal_one (θ : ℝ) (K : Set ℝ²) (t : ℝ) : floorXal θ K t 1 = 0 := by
  simp [floorXal]

/-- `X_α(t)` is the unique point of the inner α-line on the floor (when `sin(θ − t) ≠ 0`). -/
theorem floorXal_spec {t : ℝ} (hγ : sin (θ - t) ≠ 0) {p : ℝ²} :
    (p 1 = 0 ∧ ⟪p, u (al θ t)⟫ = supportFn K (al θ t) - 1) ↔ p = floorXal θ K t := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [inner_u_al, h1, zero_mul, add_zero] at h2
    refine ext_two ?_ (by rw [h1, floorXal_one])
    rw [floorXal_zero, ← h2]; field_simp
  · rintro rfl
    refine ⟨floorXal_one _ _ _, ?_⟩
    rw [inner_u_al, floorXal_zero, floorXal_one, zero_mul, add_zero]; field_simp

theorem l551_tan_half_mul_sin {γ : ℝ} (hc : cos (γ / 2) ≠ 0) :
    tan (γ / 2) * sin γ = 1 - cos γ := by
  have e1 : sin γ = 2 * sin (γ / 2) * cos (γ / 2) := by
    rw [← sin_two_mul]; ring_nf
  have e2 : cos γ = 1 - 2 * sin (γ / 2) ^ 2 := by
    have := cos_sq (γ / 2)
    rw [show 2 * (γ / 2) = γ by ring] at this
    nlinarith [sin_sq_add_cos_sq (γ / 2)]
  rw [tan_eq_sin_div_cos, e1, e2]
  field_simp
  ring

/-- **Lemma 5.5.1** (Wedge ends): for every `t ∈ [0, ω]` with `t < θ`,
`(V_R)₁ − X_α(t)₁ ≥ tan((θ − t)/2)`. -/
theorem lemma551_al (hs : Setup θ ω) (hK : IsCapθ θ ω K) {t : ℝ} (ht : t ∈ Icc 0 ω)
    (htθ : t < θ) : tan ((θ - t) / 2) ≤ cornerR θ K 0 - floorXal θ K t 0 := by
  have hpi := pi_pos
  have hγ0 : 0 < θ - t := by linarith
  have hγ1 : θ - t ≤ π / 2 := by linarith [ht.1, hs.θ_le]
  have hsγ : 0 < sin (θ - t) := Real.sin_pos_of_pos_of_lt_pi hγ0 (by linarith)
  have hc2 : 0 < cos ((θ - t) / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h := hK.supportFn_al_le hs ht
  have hT := l551_tan_half_mul_sin hc2.ne'
  have key : tan ((θ - t) / 2) * sin (θ - t) ≤
      (cornerR θ K 0 - floorXal θ K t 0) * sin (θ - t) := by
    rw [hT, sub_mul, floorXal_zero, div_mul_cancel₀ _ hsγ.ne']
    linarith
  exact le_of_mul_le_mul_right key hsγ

/-- `Z_β(t)` (Section 5.5): the point of the inner β-line `ℓ(β(t), b(t) − 1)` on `ℓ_ε`
(`lineZbe_spec`); for a full turn `ℓ_ε` is the floor and this is `X_β(t)`. It is defined as the
reflection `R X^{RK}_α(ω − t)` of the corresponding point of the mirror cap. -/
def lineZbe (θ ω : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ² :=
  mirrorθ θ ω (floorXal θ (mirrorθ θ ω '' K) (ω - t))

theorem l551_al_sub (θ ω t : ℝ) : al θ ω + π / 2 - al θ (ω - t) = be t := by
  simp only [al, be]; ring

/-- `Z_β(t)` is the unique point of `ℓ_ε` on the inner β-line (when `sin(θ − ω + t) ≠ 0`). -/
theorem lineZbe_spec {t : ℝ} (hγ : sin (θ - ω + t) ≠ 0) {p : ℝ²} :
    (⟪p, u (al θ ω)⟫ = 0 ∧ ⟪p, u (be t)⟫ = supportFn K (be t) - 1) ↔ p = lineZbe θ ω K t := by
  have hγ' : sin (θ - (ω - t)) ≠ 0 := by rwa [show θ - (ω - t) = θ - ω + t by ring]
  have e1 : ∀ q : ℝ², (mirrorθ θ ω q) 1 = ⟪q, u (al θ ω)⟫ := fun q => by
    rw [← inner_u_pi_div_two, inner_mirrorθ_u', show al θ ω + π / 2 - π / 2 = al θ ω by ring]
  have e2 : ∀ q : ℝ², ⟪mirrorθ θ ω q, u (al θ (ω - t))⟫ = ⟪q, u (be t)⟫ := fun q => by
    rw [inner_mirrorθ_u', l551_al_sub]
  have e3 : supportFn (mirrorθ θ ω '' K) (al θ (ω - t)) = supportFn K (be t) := by
    rw [supportFn_mirrorθ, l551_al_sub]
  constructor
  · rintro ⟨h1, h2⟩
    have := (floorXal_spec (K := mirrorθ θ ω '' K) hγ' (p := mirrorθ θ ω p)).1
      ⟨by rw [e1]; exact h1, by rw [e2, e3]; exact h2⟩
    rw [lineZbe, ← this, mirrorθ_mirrorθ]
  · rintro rfl
    have h := (floorXal_spec (K := mirrorθ θ ω '' K) hγ'
      (p := floorXal θ (mirrorθ θ ω '' K) (ω - t))).2 rfl
    refine ⟨?_, ?_⟩
    · rw [lineZbe, ← e1, mirrorθ_mirrorθ]; exact h.1
    · rw [lineZbe, ← e2, mirrorθ_mirrorθ, ← e3]; exact h.2

/-- **Lemma 5.5.1**, reflected assertion for a partial turn (`ω < θ`): for every `t ∈ [0, ω]`,
`Z_β(t)` lies on the ray from `V_L` through `O`. -/
theorem lemma551_be_partial (hs : Setup θ ω) (hK : IsCapθ θ ω K) (hlt : ω < θ) {t : ℝ}
    (ht : t ∈ Icc 0 ω) :
    ∃ l : ℝ, 0 ≤ l ∧ lineZbe θ ω K t = cornerL θ ω K + l • ((0 : ℝ²) - cornerL θ ω K) := by
  have hpi := pi_pos
  set K' := mirrorθ θ ω '' K
  have hK' : IsCapθ θ ω K' := hK.image_mirrorθ
  have ht' : ω - t ∈ Icc 0 ω := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd := lemma551_al hs hK' ht' (by linarith [ht.1])
  have hε0 : 0 < (θ - (ω - t)) / 2 := by linarith [ht.1]
  have hε1 : (θ - (ω - t)) / 2 < π / 2 := by linarith [ht.2, hs.θ_le, hs.ω_pos]
  have htan : 0 < tan ((θ - (ω - t)) / 2) := tan_pos_of_pos_of_lt_pi_div_two hε0 hε1
  set c := cornerR θ K' 0
  set d := c - floorXal θ K' (ω - t) 0
  -- `V_R(RK)` is strictly right of `O`
  have hc : 0 < c := by
    have hC := le_supportFn hK'.isCompact (topC_mem hs hK' hlt) (al θ 0)
    rw [inner_u_al, sub_zero] at hC
    have hT0 : 0 < topC θ ω 0 := by
      simp only [topC]
      exact tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith [hs.θ_le, hs.ω_pos])
    have hT1 : topC θ ω 1 = 1 := by simp [topC]
    have hsθ := hs.sin_pos
    have hcθ := hs.cos_nonneg
    simp only [c, cornerR_zero]
    apply div_pos _ hsθ
    nlinarith [mul_pos hT0 hsθ]
  have hX : floorXal θ K' (ω - t) = (1 - d / c) • cornerR θ K' := by
    refine ext_two ?_ ?_
    · simp only [PiLp.smul_apply, smul_eq_mul, d]
      field_simp
      ring
    · simp
  refine ⟨d / c, div_nonneg (by linarith) hc.le, ?_⟩
  rw [lineZbe, hX, mirrorθ, mirror_smul, ← mirrorθ, ← cornerL]
  module

/-- **Lemma 5.5.1**, reflected assertion for a full turn (`ω = θ`): for every `t ∈ (0, θ]`,
`X_β(t) = Z_β(t)` lies on the floor and `X_β(t)₁ − (V_L)₁ ≥ tan(t/2)`; in particular
`X_β(t)₁ ≥ (V_L)₁`. -/
theorem lemma551_be_full (hs : Setup θ θ) (hK : IsCapθ θ θ K) {t : ℝ} (ht : t ∈ Ioc 0 θ) :
    lineZbe θ θ K t 1 = 0 ∧ tan (t / 2) ≤ lineZbe θ θ K t 0 - cornerL θ θ K 0 := by
  set K' := mirrorθ θ θ '' K
  have hK' : IsCapθ θ θ K' := hK.image_mirrorθ
  have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd := lemma551_al hs hK' ht' (by linarith [ht.1])
  rw [show θ - (θ - t) = t by ring] at hd
  have hal : al θ θ = π / 2 := by simp [al]
  have e0 : ∀ q : ℝ², (mirrorθ θ θ q) 0 = -(q 0) := fun q => by
    rw [← inner_u_zero, inner_mirrorθ_u', hal, show π / 2 + π / 2 - 0 = 0 + π by ring,
      inner_u_add_pi, inner_u_zero]
  have e1 : ∀ q : ℝ², (mirrorθ θ θ q) 1 = q 1 := fun q => by
    rw [← inner_u_pi_div_two, inner_mirrorθ_u', hal, show π / 2 + π / 2 - π / 2 = π / 2 by ring,
      inner_u_pi_div_two]
  refine ⟨by rw [lineZbe, e1, floorXal_one], ?_⟩
  rw [lineZbe, cornerL, e0, e0]
  linarith

/-- **Lemma 5.5.1** (Wedge ends), as printed, for `0 < ω ≤ θ ≤ π/2`: for every `t ∈ [0, ω]`
for which `X_α(t)` is defined (`t < θ`), `(V_R)₁ − X_α(t)₁ ≥ tan((θ − t)/2)`; the reflected
assertion places `Z_β(t)` on the ray from `V_L` through `O` for a partial turn, and gives
`X_β(t)₁ ≥ (V_L)₁` for a full turn whenever the point is defined (`t > 0`). -/
theorem lemma551 (hs : Setup θ ω) (hK : IsCapθ θ ω K) :
    (∀ t ∈ Icc 0 ω, t < θ → tan ((θ - t) / 2) ≤ cornerR θ K 0 - floorXal θ K t 0) ∧
    (ω < θ → ∀ t ∈ Icc 0 ω,
      ∃ l : ℝ, 0 ≤ l ∧ lineZbe θ ω K t = cornerL θ ω K + l • ((0 : ℝ²) - cornerL θ ω K)) ∧
    (ω = θ → ∀ t ∈ Ioc 0 ω, lineZbe θ ω K t 1 = 0 ∧ cornerL θ ω K 0 ≤ lineZbe θ ω K t 0) := by
  refine ⟨fun t ht htθ => lemma551_al hs hK ht htθ, fun hlt t ht => lemma551_be_partial hs hK hlt ht,
    ?_⟩
  rintro rfl t ht
  obtain ⟨h1, h2⟩ := lemma551_be_full hs hK ht
  have : 0 ≤ tan (t / 2) :=
    (tan_pos_of_pos_of_lt_pi_div_two (by linarith [ht.1]) (by linarith [ht.2, hs.θ_le, pi_pos])).le
  exact ⟨h1, by linarith⟩

end AngledSofa.Paper
