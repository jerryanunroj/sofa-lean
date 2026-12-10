import SofaProof.Obtuse.PatternI.Thm1974Cut
import SofaProof.Obtuse.PatternI.Thm1974Geom
import SofaProof.Paper.Ch03Strips

/-!
# Proposition 3.3.4(c) (Corner cut), as printed

**Proposition 3.3.4(c)** (Corner cut). Let `π/2 < θ < π`, `θ − π < ω < θ` and `S ∈ S_ω`. If
`ε := θ − ω < π/2`, there is a compact `S′ ⊂ S` with `S′ ∈ S_I` and
`|S \ S′| ≤ ∆(ε) = tan(ε/2) − ε/2`. If `ε := ω − (θ − π) < π/2`, the same holds with `S_II` in
place of `S_I`.

Here `S_ω`, `S_I`, `S_II` are `Obtuse.classOmega θ ω`, `Obtuse.classI θ`, `Obtuse.classII θ`
(Definition 3.1.2). Membership in `S_I` and `S_II` includes compactness.

## Main statements

* `prop334c_cut`: the corner cut in the rhombus `P_ε = {0 ≤ p · n₀ ≤ 1, 0 ≤ p · n_ε ≤ 1}`. For a
  compact set `S` carried into `P_ε` by a rigid motion `q`, the remainder
  `S′ = {p ∈ S : (C − q p) · n_γ ≤ 1 for all 0 ≤ γ ≤ ε}` is compact, lies in every strip
  `C · n_γ − 1 ≤ q p · n_γ ≤ C · n_γ`, and `|S \ S′| ≤ ∆(ε)`. The area is
  `Obtuse.PatternI.T1974.cutArea`.
* `prop334c_I`: the first case (`q` a horizontal translation).
* `prop334c_II`: the second case (`q` the reflection about the vertical axis followed by a
  horizontal translation).

## Proof (as printed)

Every intermediate normal `n_γ` is a nonnegative combination of `n₀` and `n_ε`, so `C` maximizes
all these projections on `P_ε` (`T1974.le_Cpt`). Keeping one side of each strip through `C`
discards exactly `U = {p ∈ P_ε : (C − p) · n_γ > 1 for some γ}` (`T1974.Rcut`), of area
`∆(ε)`. Undo the coordinate changes and intersect the remainder with `S` to obtain `S′`. It
inherits every hallway available to `S`. By Lemma 3.3.1 (`lem331_al`) each intermediate strip
supplies a hallway as well. If `ε = θ − ω`, then `u_α(θ − γ) = n_γ` and the new strips cover
`[ω, θ]`. If `ε = ω − (θ − π)`, then `u_α(θ − π + γ) = −n_{−γ}` and the new strips cover
`[θ − π, ω]`; for `ω < 0`, `S′` inherits `[ω, 0]` from `S`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
  AngledSofa.Obtuse.PatternI.T1974
open scoped RealInnerProductSpace ENNReal

variable {θ ω : ℝ}

/-! ## The corner cut in the rhombus -/

/-- The remainder `S′ = {p ∈ S : (C − q p) · n_γ ≤ 1 for all γ ∈ [0, ε]}` of the corner cut, in
the coordinates `q`. -/
def prop334c_rem (ε : ℝ) (q : ℝ² → ℝ²) (S : Set ℝ²) : Set ℝ² :=
  {p | p ∈ S ∧ ∀ γ ∈ Icc 0 ε, ⟪Cpt ε - q p, nv γ⟫ ≤ 1}

/-- **Proposition 3.3.4(c)**, the corner cut in the rhombus `P_ε`. -/
theorem prop334c_cut {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) {S : Set ℝ²} (hS : IsCompact S)
    (q : E(2)) (hq : ∀ p ∈ S, q p ∈ Rhomb ε) :
    prop334c_rem ε q S ⊆ S ∧ IsCompact (prop334c_rem ε q S) ∧
      volume (S \ prop334c_rem ε q S) ≤ ENNReal.ofReal (tan (ε / 2) - ε / 2) ∧
      ∀ p ∈ prop334c_rem ε q S, ∀ γ ∈ Icc 0 ε,
        ⟪Cpt ε, nv γ⟫ - 1 ≤ ⟪q p, nv γ⟫ ∧ ⟪q p, nv γ⟫ ≤ ⟪Cpt ε, nv γ⟫ := by
  refine ⟨fun p hp => hp.1, ?_, ?_, ?_⟩
  · have : prop334c_rem ε q S = S ∩ ⋂ γ ∈ Icc 0 ε, {p | ⟪Cpt ε - q p, nv γ⟫ ≤ 1} := by
      ext p; simp [prop334c_rem]
    rw [this]
    refine hS.inter_right (isClosed_biInter fun γ _ => isClosed_le ?_ continuous_const)
    exact (continuous_const.sub q.continuous).inner continuous_const
  · have hsub : S \ prop334c_rem ε q S ⊆ q.symm '' Rcut ε := by
      rintro p ⟨hp, hnot⟩
      refine ⟨q p, ⟨hq p hp, ?_⟩, q.symm_apply_apply p⟩
      by_contra hall
      push Not at hall
      exact hnot ⟨hp, hall⟩
    have hD : Delta ε = tan (ε / 2) - ε / 2 := by
      rw [Delta, arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])]
    calc volume (S \ prop334c_rem ε q S) ≤ volume (q.symm '' Rcut ε) := measure_mono hsub
      _ = volume (Rcut ε) := volume_image_E2 _ _
      _ ≤ ENNReal.ofReal (Delta ε) := cutArea ε h0 h1
      _ = ENNReal.ofReal (tan (ε / 2) - ε / 2) := by rw [hD]
  · rintro p ⟨hp, hall⟩ γ hγ
    have h := hall γ hγ
    rw [inner_sub_left] at h
    exact ⟨by linarith, le_Cpt h0 h1 (hq p hp) hγ⟩

/-! ## The first case: `ε = θ − ω` -/

/-- **Proposition 3.3.4(c)**, first case. Let `π/2 < θ < π`, `θ − π < ω < θ`, `S ∈ S_ω` and
`ε = θ − ω < π/2`. Then some compact `S′ ⊆ S` lies in `S_I` and `|S \ S′| ≤ tan(ε/2) − ε/2`. -/
theorem prop334c_I (hθ0 : π / 2 < θ) (hθ1 : θ < π) (_hω0 : θ - π < ω) (hω1 : ω < θ)
    (hε : θ - ω < π / 2) {S : Set ℝ²} (hS : S ∈ classOmega θ ω) :
    ∃ S' ⊆ S, IsCompact S' ∧ S' ∈ classI θ ∧
      volume (S \ S') ≤ ENNReal.ofReal (tan ((θ - ω) / 2) - (θ - ω) / 2) := by
  obtain ⟨⟨hSc, hSP, hfit⟩, h, hsub⟩ := hS
  set ε := θ - ω with hεd
  have hε0 : 0 < ε := by linarith
  have hω0 : 0 < ω := by linarith
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
  have hsθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ1).ne'
  set v : ℝ² := !₂[(1 - h) / sin ε, 0] with hv
  have hvn : ∀ γ, ⟪v, nv γ⟫ = (1 - h) / sin ε * sin γ := fun γ => by
    rw [inner_nv]; simp [hv]
  have hq : ∀ p ∈ S, translateE2 v p ∈ Rhomb ε := by
    intro p hp
    rw [translateE2_apply]
    have hP := hSP hp
    have hE := hsub hp
    simp only [exitStrip, mem_ofPred_eq, u_al_eq_nv, ← hεd] at hE
    have e1 : (p + v) 1 = p 1 := by simp [hv]
    have e2 : ⟪p + v, nv ε⟫ = ⟪p, nv ε⟫ + (1 - h) := by
      rw [inner_add_left, hvn]; field_simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1]; exact hP.1
    · rw [e1]; exact hP.2
    · rw [e2]; linarith [hE.1]
    · rw [e2]; linarith [hE.2]
  obtain ⟨hsub', hcpt, hvol, hstrip⟩ := prop334c_cut hε0 hε hSc (translateE2 v) hq
  refine ⟨_, hsub', hcpt, ⟨hcpt, hsub'.trans hSP, fun t ht => ?_⟩, hvol⟩
  by_cases htω : t ≤ ω
  · obtain ⟨y, hy⟩ := hfit t (by rw [uIcc_of_le hω0.le]; exact ⟨ht.1, htω⟩)
    exact ⟨y, hsub'.trans hy⟩
  push Not at htω
  refine lem331_al (h := ⟪Cpt ε, nv (θ - t)⟫ - ⟪v, nv (θ - t)⟫) hsθ hcpt fun p hp => ?_
  have hγ : θ - t ∈ Icc 0 ε := ⟨by linarith [ht.2], by linarith⟩
  have h2 := hstrip p hp (θ - t) hγ
  rw [translateE2_apply, inner_add_left] at h2
  rw [u_al_eq_nv]
  constructor <;> linarith [h2.1, h2.2]

/-! ## The second case: `ε = ω − (θ − π)` -/

/-- The reflection `(z₁, z₂) ↦ (−z₁, z₂)` about the vertical axis. -/
def prop334c_refl : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun z := !₂[-z 0, z 1]
  invFun z := !₂[-z 0, z 1]
  map_add' z w := by ext i; fin_cases i <;> simp; ring
  map_smul' r z := by ext i; fin_cases i <;> simp
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp
  norm_map' z := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    simp

theorem prop334c_refl_apply (z : ℝ²) : prop334c_refl z = !₂[-z 0, z 1] := rfl

/-- `ϱ p · n_γ = p · n_{−γ}`, and `p · n_{π − γ} = −(ϱ p · n_γ)`. -/
theorem prop334c_inner_refl (p : ℝ²) (γ : ℝ) :
    ⟪p, nv (π - γ)⟫ = -⟪prop334c_refl p, nv γ⟫ := by
  rw [inner_nv, inner_nv, prop334c_refl_apply, sin_pi_sub, cos_pi_sub]
  simp
  ring

/-- **Proposition 3.3.4(c)**, second case. Let `π/2 < θ < π`, `θ − π < ω < θ`, `S ∈ S_ω` and
`ε = ω − (θ − π) < π/2`. Then some compact `S′ ⊆ S` lies in `S_II` and
`|S \ S′| ≤ tan(ε/2) − ε/2`. -/
theorem prop334c_II (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hω0 : θ - π < ω) (_hω1 : ω < θ)
    (hε : ω - (θ - π) < π / 2) {S : Set ℝ²} (hS : S ∈ classOmega θ ω) :
    ∃ S' ⊆ S, IsCompact S' ∧ S' ∈ classII θ ∧
      volume (S \ S') ≤ ENNReal.ofReal (tan ((ω - (θ - π)) / 2) - (ω - (θ - π)) / 2) := by
  obtain ⟨⟨hSc, hSP, hfit⟩, h, hsub⟩ := hS
  set ε := ω - (θ - π) with hεd
  have hε0 : 0 < ε := by linarith
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
  have hsθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ1).ne'
  set v : ℝ² := !₂[h / sin ε, 0] with hv
  have hvn : ∀ γ, ⟪v, nv γ⟫ = h / sin ε * sin γ := fun γ => by
    rw [inner_nv]; simp [hv]
  set q : E(2) := prop334c_refl.toAffineIsometryEquiv.trans (translateE2 v) with hqd
  have hqa : ∀ p, q p = prop334c_refl p + v := fun p => rfl
  -- `u_α(θ − π + γ) = −n_{−γ}`, in reflected coordinates
  have hual : ∀ p γ, ⟪p, u (al θ (θ - π + γ))⟫ = -⟪prop334c_refl p, nv γ⟫ := by
    intro p γ
    rw [u_al_eq_nv, show θ - (θ - π + γ) = π - γ by ring, prop334c_inner_refl]
  have hq : ∀ p ∈ S, q p ∈ Rhomb ε := by
    intro p hp
    rw [hqa]
    have hP := hSP hp
    have hE := hsub hp
    simp only [exitStrip, mem_ofPred_eq] at hE
    rw [show ω = θ - π + ε by rw [hεd]; ring, hual] at hE
    have e1 : (prop334c_refl p + v) 1 = p 1 := by simp [hv, prop334c_refl_apply]
    have e2 : ⟪prop334c_refl p + v, nv ε⟫ = ⟪prop334c_refl p, nv ε⟫ + h := by
      rw [inner_add_left, hvn]; field_simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1]; exact hP.1
    · rw [e1]; exact hP.2
    · rw [e2]; linarith [hE.2]
    · rw [e2]; linarith [hE.1]
  obtain ⟨hsub', hcpt, hvol, hstrip⟩ := prop334c_cut hε0 hε hSc q hq
  refine ⟨_, hsub', hcpt, ⟨hcpt, hsub'.trans hSP, fun t ht => ?_⟩, hvol⟩
  by_cases htω : t ≤ ω
  · refine lem331_al (h := ⟪v, nv (t - (θ - π))⟫ - ⟪Cpt ε, nv (t - (θ - π))⟫ + 1) hsθ hcpt
      fun p hp => ?_
    have hγ : t - (θ - π) ∈ Icc 0 ε := ⟨by linarith [ht.1], by linarith⟩
    have h2 := hstrip p hp _ hγ
    rw [hqa, inner_add_left] at h2
    rw [show t = θ - π + (t - (θ - π)) by ring, hual]
    simp only [show θ - π + (t - (θ - π)) - (θ - π) = t - (θ - π) by ring]
    constructor <;> linarith [h2.1, h2.2]
  · push Not at htω
    have hω : ω < 0 := htω.trans_le ht.2
    obtain ⟨y, hy⟩ := hfit t (by rw [uIcc_of_ge hω.le]; exact ⟨htω.le, ht.2⟩)
    exact ⟨y, hsub'.trans hy⟩

/-- **Proposition 3.3.4(c)**, both cases. -/
theorem prop334c (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hω0 : θ - π < ω) (hω1 : ω < θ)
    {S : Set ℝ²} (hS : S ∈ classOmega θ ω) :
    (θ - ω < π / 2 → ∃ S' ⊆ S, IsCompact S' ∧ S' ∈ classI θ ∧
      volume (S \ S') ≤ ENNReal.ofReal (tan ((θ - ω) / 2) - (θ - ω) / 2)) ∧
    (ω - (θ - π) < π / 2 → ∃ S' ⊆ S, IsCompact S' ∧ S' ∈ classII θ ∧
      volume (S \ S') ≤ ENNReal.ofReal (tan ((ω - (θ - π)) / 2) - (ω - (θ - π)) / 2)) :=
  ⟨fun hε => prop334c_I hθ0 hθ1 hω0 hω1 hε hS, fun hε => prop334c_II hθ0 hθ1 hω0 hω1 hε hS⟩

end AngledSofa.Paper
