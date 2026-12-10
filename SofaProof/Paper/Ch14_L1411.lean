import SofaProof.Teardrop.Moves
import SofaProof.Obtuse.PatternII.Frame
import SofaProof.Paper.Ch03_D311

/-!
# Lemma 14.1.1 (Motion against the corner)

**Lemma 14.1.1.** Suppose `q : [0, γ] → ℝ²` is continuous, `q(0)_y = 1/2` and
`q(γ)_y = −1/2`. If a nonempty compact connected set `S` lies in `H ∩ ⋂_t L(t, q(t))`, then
`S + (0, 1/2) ∈ S_II` and `S` has a motion of net rotation `θ − π`.

Notation (Section 14.1.1): `γ = π − θ`; `H = {|y| ≤ 1/2}` is `Obtuse.Hc`; the hallway copy
`L(t, q)` with outer-wall normals `e₁(t) = u_{π/2 − γ + t}`, `e₂(t) = u_{−π/2 + t}` and inner
corner `q` is `Obtuse.LII θ t q`; `S_II` is `Obtuse.classII θ` (Definition 3.1.2); the shift
`(0, 1/2)` is `Obtuse.cH`. A motion (Definition 3.1.1) is `Paper.IsMotion`, with net rotation
`ϑ(0) − ϑ(1)`. We also give the motion as a moving sofa of the specification
(`IsMovingSofa`, which fixes the start, so it is stated for a translate of `S`) with net rotation
`θ − π` in the sense of `Obtuse.PatternI.HasNetRotation`.

The statement is proved for every `0 < θ < π` (Section 14.1 assumes `π/2 ≤ θ < π`); the
function `q` is any function `ℝ → ℝ²` continuous on `[0, γ]` (only its values on `[0, γ]`
matter). Nonemptiness of `S` is part of `IsConnected` and is not otherwise needed.

## Proof

As printed: the sofa point `z` of `S` is sent at parameter `t` to `R_{γ − t}(z − q(t))`, which
carries `L(t, q(t))` onto the specification's hallway. The parameter runs from `t = γ` (where
`e₁ = (0, 1)` and `L(γ, q(γ)) ∩ H` lies in the first arm, by `q(γ)_y = −1/2`) down to `t = 0`
(where `e₂ = (0, −1)` and `L(0, q(0)) ∩ H` lies in the second arm, by `q(0)_y = 1/2`). The
sofa angle is `γ − t`, from `0` to `γ`, so the net rotation is `−γ = θ − π`. The strict end
conditions of Definition 3.1.1 are then supplied by `Paper.motion_of_movingSofa` (the slides at
both ends).
-/

noncomputable section

namespace AngledSofa.Paper.L1411

open Real Set Sofa MeasureTheory AngledSofa.Obtuse
open scoped RealInnerProductSpace unitInterval

/-- The motion of Lemma 14.1.1: the point `p` goes to `R_{γ − T}(p + q(γ) − q(T))`, where
`T = Teardrop.Tm θ τ` runs from `γ` (for `τ ≤ 1/2`) down to `0`. Applied to `p = z − q(γ)`
this is `R_{γ − T}(z − q(T))`. -/
def cornerMotion (θ : ℝ) (q : ℝ → ℝ²) (τ : I) : E(2) :=
  rotateTranslate (↑(π - θ - Teardrop.Tm θ τ)) (q (π - θ) - q (Teardrop.Tm θ τ))

/-- The rotation `R_{γ − t}` carries the two wall coordinates `e₁(t) · u`, `e₂(t) · u` to the
coordinates `w₂` and `w · u_θ` of the specification's hallway. -/
theorem rotation_coords (θ t : ℝ) (u : ℝ²) :
    let w := EuclideanGeometry.o.rotation (↑(π - θ - t) : Real.Angle) u
    w 1 = ⟪u, e1 θ t⟫ ∧ w 0 * sin θ + w 1 * cos θ = ⟪u, e2 t⟫ := by
  intro w
  have hu : u = !₂[u 0, u 1] := by ext i; fin_cases i <;> rfl
  have hw : w = !₂[u 0 * cos (π - θ - t) - u 1 * sin (π - θ - t),
      u 0 * sin (π - θ - t) + u 1 * cos (π - θ - t)] := by
    simp only [w]
    rw [hu, rotation_apply_coord, Real.Angle.cos_coe, Real.Angle.sin_coe]
    simp
  have e1' : sin (π - θ - t) = sin (θ + t) := by
    rw [show π - θ - t = π - (θ + t) by ring, sin_pi_sub]
  have e2' : cos (π - θ - t) = -cos (θ + t) := by
    rw [show π - θ - t = π - (θ + t) by ring, cos_pi_sub]
  have e3 : cos (π - θ - t) * sin θ + sin (π - θ - t) * cos θ = sin t := by
    rw [show cos (π - θ - t) * sin θ + sin (π - θ - t) * cos θ = sin (π - θ - t + θ) by
      rw [sin_add]; ring, show π - θ - t + θ = π - t by ring, sin_pi_sub]
  have e4 : -sin (π - θ - t) * sin θ + cos (π - θ - t) * cos θ = -cos t := by
    rw [show -sin (π - θ - t) * sin θ + cos (π - θ - t) * cos θ = cos (π - θ - t + θ) by
      rw [cos_add]; ring, show π - θ - t + θ = π - t by ring, cos_pi_sub]
  rw [hw, inner_eq, inner_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    e1_zero, e1_one, e2_zero, e2_one]
  constructor
  · rw [e1', e2']
  · linear_combination u 0 * e3 + u 1 * e4

/-- The point `z` of `S`, placed as `z − q(γ)`, is moved to `R_{γ − T}(z − q(T))`. -/
theorem cornerMotion_apply (θ : ℝ) (q : ℝ → ℝ²) (τ : I) (z : ℝ²) :
    cornerMotion θ q τ (z - q (π - θ)) =
      EuclideanGeometry.o.rotation (↑(π - θ - Teardrop.Tm θ τ) : Real.Angle)
        (z - q (Teardrop.Tm θ τ)) := by
  rw [cornerMotion, rotateTranslate_apply]
  congr 1
  abel

theorem continuous_cornerMotion {θ : ℝ} {q : ℝ → ℝ²} (hθ : 0 ≤ π - θ)
    (hq : ContinuousOn q (Icc 0 (π - θ))) : Continuous (cornerMotion θ q) := by
  have hT : Continuous fun τ : I => Teardrop.Tm θ τ := by unfold Teardrop.Tm; fun_prop
  have hQ : Continuous fun τ : I => q (Teardrop.Tm θ τ) :=
    hq.comp_continuous hT (Teardrop.Tm_mem hθ)
  refine continuous_E2 fun x => ?_
  simp only [cornerMotion, rotateTranslate_apply, map_add, map_sub, Orientation.rotation_apply,
    Real.Angle.cos_coe, Real.Angle.sin_coe]
  generalize hW : (fun τ : I => q (Teardrop.Tm θ τ)) = W at hQ
  have hW' : ∀ τ : I, q (Teardrop.Tm θ τ) = W τ := fun τ => by rw [← hW]
  simp only [hW']
  fun_prop

theorem Tm_zero (θ : ℝ) : Teardrop.Tm θ ((0 : I) : ℝ) = π - θ := by simp [Teardrop.Tm]

theorem Tm_one (θ : ℝ) : Teardrop.Tm θ ((1 : I) : ℝ) = 0 := by simp [Teardrop.Tm]

/-- **Lemma 14.1.1, the moving-sofa part.** Under the hypotheses of Lemma 14.1.1, the translate
`S − q(γ)` is a moving sofa (the specification's `IsMovingSofa`) whose motion has net rotation
`θ − π`. -/
theorem hasNetRotation_corner {θ : ℝ} (h₁ : θ < π) {q : ℝ → ℝ²}
    (hq : ContinuousOn q (Icc 0 (π - θ))) (hq0 : q 0 1 = 1 / 2) (hqγ : q (π - θ) 1 = -(1 / 2))
    {S : Set ℝ²} (hc : IsCompact S) (hconn : IsConnected S) (hH : S ⊆ Hc)
    (hL : ∀ t ∈ Icc 0 (π - θ), S ⊆ LII θ t (q t)) :
    PatternI.HasNetRotation θ ((· + -q (π - θ)) '' S) (cornerMotion θ q) (θ - π) := by
  have hγ : 0 ≤ π - θ := by linarith
  have hγmem : π - θ ∈ Icc 0 (π - θ) := ⟨hγ, le_rfl⟩
  have h0mem : (0 : ℝ) ∈ Icc 0 (π - θ) := ⟨le_rfl, hγ⟩
  have hpt : ∀ z, z + -q (π - θ) = z - q (π - θ) := fun z => by abel
  -- The placed point `z − q(γ)` at parameter `τ`, in the specification's coordinates.
  have key : ∀ (τ : I) (z : ℝ²),
      let w := cornerMotion θ q τ (z - q (π - θ))
      w 1 = ⟪z - q (Teardrop.Tm θ τ), e1 θ (Teardrop.Tm θ τ)⟫ ∧
        w 0 * sin θ + w 1 * cos θ = ⟪z - q (Teardrop.Tm θ τ), e2 (Teardrop.Tm θ τ)⟫ := by
    intro τ z
    simp only [cornerMotion_apply]
    exact rotation_coords θ _ _
  have hm0 : cornerMotion θ q 0 = .refl ℝ ℝ² := by
    rw [cornerMotion, Tm_zero, sub_self, sub_self, Real.Angle.coe_zero, rotateTranslate_zero_zero]
  -- The `y`-coordinate of a point of `S` relative to `q(γ)` and `q(0)`.
  have hy : ∀ z ∈ S, -(1 / 2) ≤ z 1 ∧ z 1 ≤ 1 / 2 := fun z hz => hH hz
  have he1γ : e1 θ (π - θ) = !₂[0, 1] := by
    ext i; fin_cases i <;> simp [show θ + (π - θ) = π by ring]
  have he20 : e2 0 = !₂[0, -1] := by
    ext i; fin_cases i <;> simp
  refine ⟨⟨?_, ?_, continuous_cornerMotion hγ hq, hm0, ?_, ?_, ?_⟩,
    fun τ => π - θ - Teardrop.Tm θ τ, ?_, ?_, ?_, ?_⟩
  · exact hconn.image _ (continuous_add_const _).continuousOn
  · exact (hc.image (continuous_add_const _)).isClosed
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨k1, k2⟩ := key 0 z
    rw [hm0] at k1 k2
    simp only [AffineIsometryEquiv.coe_refl, id_eq, Tm_zero] at k1 k2
    obtain ⟨l1, l2, -⟩ := mem_LII_iff.1 (hL _ hγmem hz)
    rw [mem_firstArm]; simp only [hpt]
    have e : ⟪z - q (π - θ), e1 θ (π - θ)⟫ = z 1 + 1 / 2 := by
      rw [he1γ, inner_eq]; simp [hqγ]
    rw [e] at k1
    obtain ⟨y1, y2⟩ := hy z hz
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro τ _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨k1, k2⟩ := key τ z
    simp only [hpt]; rw [mem_hallway, k2, k1]
    have hT := Teardrop.Tm_mem hγ τ
    obtain ⟨l1, l2, l3⟩ := mem_LII_iff.1 (hL _ hT hz)
    refine ⟨l2, l1, l3⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨k1, k2⟩ := key 1 z
    simp only [Tm_one] at k1 k2
    simp only [hpt]; rw [mem_secondArm, k2, k1]
    obtain ⟨l1, l2, -⟩ := mem_LII_iff.1 (hL _ h0mem hz)
    have e : ⟪z - q 0, e2 0⟫ = 1 / 2 - z 1 := by
      rw [he20, inner_eq]; simp [hq0]
    obtain ⟨y1, y2⟩ := hy z hz
    exact ⟨by rw [e]; linarith, l2, l1⟩
  · unfold Teardrop.Tm; fun_prop
  · show π - θ - Teardrop.Tm θ ((0 : I) : ℝ) = 0
    rw [Tm_zero, sub_self]
  · intro τ p
    simp only [cornerMotion, rotateTranslate_apply, zero_add, map_add, rot_eq_rotation]
  · show -(π - θ - Teardrop.Tm θ ((1 : I) : ℝ)) = θ - π
    rw [Tm_one]; ring

/-- **Lemma 14.1.1** (Motion against the corner). Let `0 < θ < π`, `γ = π − θ`, and let
`q : [0, γ] → ℝ²` be continuous with `q(0)_y = 1/2` and `q(γ)_y = −1/2`. If a nonempty compact
connected set `S` lies in `H ∩ ⋂_{t ∈ [0, γ]} L(t, q(t))`, then

* `S + (0, 1/2) ∈ S_II` (Definition 3.1.2), and
* `S` has a motion (Definition 3.1.1) of net rotation `ϑ(0) − ϑ(1) = θ − π`;
* moreover a translate of `S` (here `S − q(γ)`) is a moving sofa of the specification
  (`IsMovingSofa`) along a path of net rotation `θ − π` (`PatternI.HasNetRotation`). -/
theorem lemma_14_1_1 {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π) {q : ℝ → ℝ²}
    (hq : ContinuousOn q (Icc 0 (π - θ))) (hq0 : q 0 1 = 1 / 2) (hqγ : q (π - θ) 1 = -(1 / 2))
    {S : Set ℝ²} (_hne : S.Nonempty) (hc : IsCompact S) (hconn : IsConnected S) (hH : S ⊆ Hc)
    (hL : ∀ t ∈ Icc 0 (π - θ), S ⊆ LII θ t (q t)) :
    (· + cH) '' S ∈ classII θ ∧
    (∃ (ϑ : ℝ → ℝ) (b : ℝ → ℝ²), IsMotion θ S ϑ b ∧ ϑ 0 - ϑ 1 = θ - π) ∧
    (∃ (v : ℝ²) (m : I → E(2)), PatternI.HasNetRotation θ ((· + v) '' S) m (θ - π)) := by
  have hnet := hasNetRotation_corner h₁ hq hq0 hqγ hc hconn hH hL
  refine ⟨?_, ?_, ⟨_, _, hnet⟩⟩
  · rw [mem_classII_iff h₀.le h₁]
    refine ⟨hc.image (continuous_add_const _), ?_, fun t ht => ⟨q t, ?_⟩⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [add_sub_cancel_right]
      exact hH hz
    · rintro _ ⟨z, hz, rfl⟩
      rw [add_sub_cancel_right]
      exact hL t ht hz
  · have hrot : rot 0 '' S = S := by
      ext z; simp [rot_zero]
    rw [← hrot] at hnet
    obtain ⟨ϑ, b, hm, hω, -, -⟩ :=
      motion_of_movingSofa (sin_pos_of_pos_of_lt_pi h₀ h₁) hnet
    exact ⟨ϑ, b, hm, hω⟩

end AngledSofa.Paper.L1411
