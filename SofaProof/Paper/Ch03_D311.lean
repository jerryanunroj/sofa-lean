import SofaProof.Paper.Ch05_T525
import SofaProof.Paper.Ch19_C1976
import SofaStatement.Normalization
import Sofa.RotateSofa
import Sofa.Thm152

/-!
# The paragraph after Definition 3.1.1: motions and moving sofas

**Definition 3.1.1** (`AngledSofa.Paper.IsMotion`, `Paper/Ch05_T525.lean`). A motion of a compact
set `S` is a family `g_σ(p) = R_{ϑ(σ)} p + b(σ)`, `σ ∈ [0, 1]`, with `ϑ`, `b` continuous, such that
`g_σ(S) ⊂ L` for all `σ`, `g_0(S) ⊂ L_β` and `g_1(S) ⊂ L_α`. Its net rotation is
`ω = ϑ(0) − ϑ(1)`.

The paragraph after the definition reads:

> A nonempty compact connected set `S` has a motion if and only if some rotation of `S` is a
> moving sofa in the sense of Definition 1.1.2. In one direction we take that rotation to be
> `R_{ϑ(0)}`, since the definition in the introduction allows only a translation when placing
> the sofa in the first arm. To pass from the arms of Definition 1.1.2 to these strict end
> conditions, slide the initial copy far enough along the first arm and the final copy far
> enough along the second. Compactness gives a finite slide at each end. Reversing the first
> slide and appending the last one leaves the net rotation unchanged. Since rotations preserve
> area, the supremum over sets admitting a motion is again `µ(θ)` when we require
> connectedness.

## Conventions and how they match

* `L = hallL θ` is the specification's `hallway θ` (Definition 1.1.1, `H_θ ∪ V_θ`) translated by
  `−(tan(θ/2), 1)`, so that the outer corner is at the origin; `L_β = hallLβ θ` and
  `L_α = hallLα θ` are the printed sets. A point `x` of `L_β` (resp. `L_α`) gives the point
  `x + (tan(θ/2), 1)` of the first arm `H_θ = firstArm θ` (resp. the second arm
  `V_θ = secondArm θ`) of the specification (`add_y0_mem_firstArm`, `add_y0_mem_secondArm`).
* `R_t = Sofa.rot t` is the counterclockwise rotation, as in the paper and as in the
  specification's orientation (`Sofa.rot_eq_rotation`). "Some rotation of `S`" is read as
  `R_t(S)` for some `t ∈ ℝ`; a rotation about another center differs from it by a translation,
  which Definition 1.1.2 allows anyway.
* "A moving sofa in the sense of Definition 1.1.2" is the specification's `IsPaperSofa θ`
  (`SofaStatement/MainTheorem.lean`): a nonempty compact connected set, some translate of which
  is an `IsMovingSofa` for a continuous path `m : I → E(2)` with `m 0 = id`. `µ(θ)` is
  `paperConstant θ`, the supremum of `volume` over `IsPaperSofa θ`; by the specification's own
  `paperConstant_eq_sofaConstant` it is also `sofaConstant θ`.
* The net rotation of a path `m` is that of `Obtuse.PatternI.HasNetRotation θ s m ω`
  (`Paper/Ch19_C1976.lean`): `m σ p = R_{φ(σ)} p + m σ 0` for a continuous `φ` with `φ(0) = 0`,
  and `ω = −φ(1) = φ(0) − φ(1)`. `rotationAngle_unique` shows that `φ` is unique, so the net
  rotation is well defined (`hasNetRotation_unique`); every motion has one
  (`Obtuse.PatternI.exists_hasNetRotation`).
* The hallway is that of Definition 1.1.1, so `0 < θ < π` throughout.

## Departures from the printed text

* None in the statements. In the proof, the slides have the fixed length `2 / sin θ`: the first
  arm satisfies `p · n_θ ≤ 1` and the second `p₂ ≤ 1`, so this length always suffices, and the
  direction from a moving sofa to a motion (`motion_of_movingSofa`) needs no compactness.
  `IsMotion` asks for `ϑ`, `b` continuous on `[0, 1]`; the motion built here is continuous on
  all of `ℝ`.
* The printed sentence about the supremum is formalized as: the supremum of `|S|` over compact
  connected `S` that have a motion is `µ(θ)` (`iSup_volume_hasMotion_eq_paperConstant`). Here
  "connected" includes "nonempty" (Mathlib's `IsConnected`), which does not affect a supremum
  of areas.

## Main statements

* `movingSofa_of_motion`: a motion `(ϑ, b)` of a compact connected `S` makes `R_{ϑ(0)}(S)` a
  moving sofa (after a translation), along a path with net rotation `ϑ(0) − ϑ(1)`.
* `motion_of_movingSofa`: if a translate of `R_t(S)` moves along a path of net rotation `ω`, then
  `S` has a motion with `ϑ(0) − ϑ(1) = ω` (slide in, follow the path, slide out).
* `hasMotion_iff_hasNetRotation`: the equivalence with the net rotation kept.
* `hasMotion_iff_isPaperSofa_rot`: **the paragraph after Definition 3.1.1**, first sentence.
* `iSup_volume_hasMotion_eq_paperConstant`, `iSup_volume_hasMotion_eq_sofaConstant`: the last
  sentence.
* `rotationAngle_unique`, `hasNetRotation_unique`: the net rotation of a path is well defined.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace unitInterval ENNReal

variable {θ : ℝ}

/-! ## The arms of `L` -/

/-- `L + (tan(θ/2), 1)` is the specification's hallway. -/
theorem add_y0_mem_hallway {x : ℝ²} (hx : x ∈ hallL θ) : x + y0 θ ∈ hallway θ := by
  obtain ⟨h, hh, rfl⟩ := hx
  simpa using hh

/-- The specification's hallway, translated by `−(tan(θ/2), 1)`, lies in `L`. -/
theorem sub_y0_mem_hallL {h : ℝ²} (hh : h ∈ hallway θ) : h - y0 θ ∈ hallL θ := ⟨h, hh, rfl⟩

/-- `L_β + (tan(θ/2), 1)` lies in the first arm `H_θ` of Definition 1.1.1. -/
theorem add_y0_mem_firstArm (hθ : sin θ ≠ 0) {x : ℝ²} (hx : x ∈ hallLβ θ) :
    x + y0 θ ∈ firstArm θ := by
  obtain ⟨hL, hlt⟩ := hx
  rw [mem_hallL_iff hθ] at hL
  obtain ⟨h1, h2, h3⟩ := hL
  rw [firstArm_eq hθ, mem_firstArmAt_iff_sub, add_sub_cancel_right]
  exact ⟨h3.resolve_left (by linarith), h2, h1⟩

/-- `L_α + (tan(θ/2), 1)` lies in the second arm `V_θ` of Definition 1.1.1. -/
theorem add_y0_mem_secondArm (hθ : sin θ ≠ 0) {x : ℝ²} (hx : x ∈ hallLα θ) :
    x + y0 θ ∈ secondArm θ := by
  obtain ⟨hL, hlt⟩ := hx
  rw [mem_hallL_iff hθ] at hL
  obtain ⟨h1, h2, h3⟩ := hL
  have : ⟪x, u (be 0)⟫ = x 1 := by rw [be_zero, inner_u_pi_div_two]
  rw [secondArm_eq hθ, mem_secondArmAt_iff_sub, add_sub_cancel_right]
  exact ⟨h3.resolve_right (by linarith), h1, h2⟩

/-- A slide along the first arm (direction `u_π`) moves the wall coordinate `p · u_α(0)` by
`−s₁ sin θ`; a slide along the second arm (direction `u_{−θ}`) does not move it. -/
theorem inner_slide_al (θ s₁ s₂ : ℝ) (x : ℝ²) :
    ⟪x + s₁ • u π + s₂ • u (-θ), u (al θ 0)⟫ = ⟪x, u (al θ 0)⟫ - s₁ * sin θ := by
  have e2 : cos (π - al θ 0) = -sin θ := by
    rw [show π - al θ 0 = θ + π / 2 by simp only [al]; ring, cos_add_pi_div_two]
  have e3 : cos (-θ - al θ 0) = 0 := by
    rw [show -θ - al θ 0 = -(π / 2) by simp only [al]; ring, cos_neg, cos_pi_div_two]
  simp only [inner_add_left, real_inner_smul_left, inner_u_u_eq_cos, e2, e3]
  ring

/-- A slide along the second arm (direction `u_{−θ}`) moves `p₂ = p · u_β(0)` by `−s₂ sin θ`;
a slide along the first arm (direction `u_π`) does not move it. -/
theorem inner_slide_be (θ s₁ s₂ : ℝ) (x : ℝ²) :
    ⟪x + s₁ • u π + s₂ • u (-θ), u (be 0)⟫ = ⟪x, u (be 0)⟫ - s₂ * sin θ := by
  have e2 : cos (π - be 0) = 0 := by
    rw [show π - be 0 = π / 2 by simp only [be]; ring, cos_pi_div_two]
  have e3 : cos (-θ - be 0) = -sin θ := by
    rw [show -θ - be 0 = -(θ + π / 2) by simp only [be]; ring, cos_neg, cos_add_pi_div_two]
  simp only [inner_add_left, real_inner_smul_left, inner_u_u_eq_cos, e2, e3]
  ring

/-! ## From a motion to a moving sofa -/

/-- **The paragraph after Definition 3.1.1, one direction.** If `(ϑ, b)` is a motion of a
compact connected set `S`, then a translate of the rotation `R_{ϑ(0)}(S)` is a moving sofa
(Definition 1.1.2, the specification's `IsMovingSofa`), along a path whose net rotation is the
net rotation `ϑ(0) − ϑ(1)` of the motion. -/
theorem movingSofa_of_motion (hθ : sin θ ≠ 0) {S : Set ℝ²} (hc : IsCompact S)
    (hconn : IsConnected S) {ϑ : ℝ → ℝ} {b : ℝ → ℝ²} (h : IsMotion θ S ϑ b) :
    ∃ (v : ℝ²) (m : I → E(2)),
      Obtuse.PatternI.HasNetRotation θ ((· + v) '' (rot (ϑ 0) '' S)) m (ϑ 0 - ϑ 1) := by
  set v : ℝ² := b 0 + y0 θ with hv
  have hϑc : Continuous fun r : I => ϑ r :=
    h.continuousOn_angle.comp_continuous continuous_subtype_val fun r => r.2
  have hbc : Continuous fun r : I => b r :=
    h.continuousOn_shift.comp_continuous continuous_subtype_val fun r => r.2
  set m : I → E(2) := fun r => rigid (ϑ r - ϑ 0) v (b r + y0 θ) with hm
  have happ : ∀ (r : I) (p : ℝ²), m r (rot (ϑ 0) p + v) = (rot (ϑ r) p + b r) + y0 θ := by
    intro r p
    simp only [hm, rigid_apply, add_sub_cancel_right, rot_rot, sub_add_cancel, add_assoc]
  have hS' : IsCompact ((· + v) '' (rot (ϑ 0) '' S)) :=
    (hc.image (continuous_rot _)).image (continuous_add_const v)
  refine ⟨v, m, ⟨?_, hS'.isClosed, ?_, ?_, ?_, ?_, ?_⟩, fun r => ϑ r - ϑ 0,
    hϑc.sub continuous_const,
    by simp, fun r p => rigid_apply_eq _ _ _ _, by simp⟩
  · exact (hconn.image _ (continuous_rot _).continuousOn).image _
      (continuous_add_const v).continuousOn
  · exact continuous_rigid v (hϑc.sub continuous_const) (hbc.add continuous_const)
  · simp only [hm, Set.Icc.coe_zero, sub_self, hv]
    exact rigid_refl _
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have := add_y0_mem_firstArm hθ (h.start ⟨p, hp, rfl⟩)
    simp only [hv, ← add_assoc]
    exact this
  · rintro r _ ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    rw [happ]
    exact add_y0_mem_hallway (h.subset r r.2 ⟨p, hp, rfl⟩)
  · rintro _ ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    rw [happ]
    have := add_y0_mem_secondArm hθ (h.finish ⟨p, hp, rfl⟩)
    simpa using this

/-! ## From a moving sofa to a motion -/

/-- **The paragraph after Definition 3.1.1, other direction.** If a translate of `R_t(S)` is a
moving sofa along a path `m` of net rotation `ω`, then `S` has a motion (Definition 3.1.1) of net
rotation `ω`. It slides the initial copy in along the first arm from distance `2 / sin θ`
(the reversed first slide), follows `m`, and slides the final copy out along the second arm by
`2 / sin θ`. Its angle and shift are continuous on `ℝ`. -/
theorem motion_of_movingSofa (hθ : 0 < sin θ) {S : Set ℝ²} {t : ℝ} {v : ℝ²} {m : I → E(2)}
    {ω : ℝ} (h : Obtuse.PatternI.HasNetRotation θ ((· + v) '' (rot t '' S)) m ω) :
    ∃ (ϑ : ℝ → ℝ) (b : ℝ → ℝ²), IsMotion θ S ϑ b ∧ ϑ 0 - ϑ 1 = ω ∧
      Continuous ϑ ∧ Continuous b := by
  obtain ⟨hm, φ, hφc, hφ0, hφ, hω⟩ := h
  have hθ' := hθ.ne'
  set M : ℝ := 2 / sin θ with hM
  have hMs : M * sin θ = 2 := div_mul_cancel₀ _ hθ'
  have hM0 : 0 ≤ M := by positivity
  set r : ℝ → I := fun x => projIcc 0 1 zero_le_one (3 * x - 1) with hr
  have hrc : Continuous r := continuous_projIcc.comp (by fun_prop)
  have hr0 : ∀ x : ℝ, x ≤ 1 / 3 → r x = 0 := fun x hx =>
    Set.projIcc_of_le_left _ (by linarith)
  have hr1 : ∀ x : ℝ, 2 / 3 ≤ x → r x = 1 := fun x hx =>
    Set.projIcc_of_right_le _ (by linarith)
  set s₁ : ℝ → ℝ := fun x => M * max 0 (1 - 3 * x) with hs₁
  set s₂ : ℝ → ℝ := fun x => M * max 0 (3 * x - 2) with hs₂
  have hs₁c : Continuous s₁ := by rw [hs₁]; fun_prop
  have hs₂c : Continuous s₂ := by rw [hs₂]; fun_prop
  have hs₁0 : ∀ x, 0 ≤ s₁ x := fun x => mul_nonneg hM0 (le_max_left _ _)
  have hs₂0 : ∀ x, 0 ≤ s₂ x := fun x => mul_nonneg hM0 (le_max_left _ _)
  have hs₁z : ∀ x : ℝ, 1 / 3 ≤ x → s₁ x = 0 := fun x hx => by
    simp only [hs₁]; rw [max_eq_left (by linarith), mul_zero]
  have hs₂z : ∀ x : ℝ, x ≤ 2 / 3 → s₂ x = 0 := fun x hx => by
    simp only [hs₂]; rw [max_eq_left (by linarith), mul_zero]
  set ϑ : ℝ → ℝ := fun x => φ (r x) + t with hϑ
  set b : ℝ → ℝ² := fun x => m (r x) v - y0 θ + s₁ x • u π + s₂ x • u (-θ) with hb
  have hϑc : Continuous ϑ := (hφc.comp hrc).add continuous_const
  have hbc : Continuous b :=
    ((((MovingSofa.continuous_eval v).comp (hm.continuous.comp hrc)).sub continuous_const).add
      (hs₁c.smul continuous_const)).add (hs₂c.smul continuous_const)
  -- the moved point
  have hpt : ∀ x p, rot (ϑ x) p + b x =
      (m (r x) (rot t p + v) - y0 θ) + s₁ x • u π + s₂ x • u (-θ) := by
    intro x p
    simp only [hϑ, hb]
    rw [hφ (r x) (rot t p + v), hφ (r x) v, rot_add, rot_rot]
    abel
  have hmem : ∀ p ∈ S, rot t p + v ∈ (· + v) '' (rot t '' S) := fun p hp => ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  -- the first arm and the second arm in offset form
  have hfirst : ∀ p ∈ S, -1 ≤ ⟪rot t p + v - y0 θ, u (be 0)⟫ ∧
      ⟪rot t p + v - y0 θ, u (be 0)⟫ ≤ 0 ∧ ⟪rot t p + v - y0 θ, u (al θ 0)⟫ ≤ 0 := by
    intro p hp
    have := hm.initial (hmem p hp)
    rwa [firstArm_eq hθ', mem_firstArmAt_iff_sub] at this
  have hsecond : ∀ p ∈ S, -1 ≤ ⟪m 1 (rot t p + v) - y0 θ, u (al θ 0)⟫ ∧
      ⟪m 1 (rot t p + v) - y0 θ, u (al θ 0)⟫ ≤ 0 ∧ ⟪m 1 (rot t p + v) - y0 θ, u (be 0)⟫ ≤ 0 := by
    intro p hp
    have := hm.final ⟨_, hmem p hp, rfl⟩
    rwa [secondArm_eq hθ', mem_secondArmAt_iff_sub] at this
  have hm0 : ∀ q, m 0 q = q := fun q => by rw [hm.zero]; rfl
  have hstart : ∀ p ∈ S, ∀ x : ℝ, x ≤ 1 / 3 → rot (ϑ x) p + b x ∈ hallL θ ∧
      ⟪rot (ϑ x) p + b x, u (al θ 0)⟫ ≤ ⟪rot t p + v - y0 θ, u (al θ 0)⟫ - s₁ x * sin θ := by
    intro p hp x hx
    obtain ⟨h1, h2, h3⟩ := hfirst p hp
    have e : rot (ϑ x) p + b x = (rot t p + v - y0 θ) + s₁ x • u π + s₂ x • u (-θ) := by
      rw [hpt, hr0 x hx, hm0]
    rw [e, mem_hallL_iff hθ', inner_slide_al, inner_slide_be, hs₂z x (by linarith), zero_mul,
      sub_zero]
    have := mul_nonneg (hs₁0 x) hθ.le
    exact ⟨⟨by linarith, h2, Or.inr h1⟩, le_rfl⟩
  have hfinish : ∀ p ∈ S, ∀ x : ℝ, 2 / 3 ≤ x → rot (ϑ x) p + b x ∈ hallL θ ∧
      ⟪rot (ϑ x) p + b x, u (be 0)⟫ ≤ ⟪m 1 (rot t p + v) - y0 θ, u (be 0)⟫ - s₂ x * sin θ := by
    intro p hp x hx
    obtain ⟨h1, h2, h3⟩ := hsecond p hp
    have e : rot (ϑ x) p + b x =
        (m 1 (rot t p + v) - y0 θ) + s₁ x • u π + s₂ x • u (-θ) := by
      rw [hpt, hr1 x hx]
    rw [e, mem_hallL_iff hθ', inner_slide_al, inner_slide_be, hs₁z x (by linarith), zero_mul,
      sub_zero]
    have := mul_nonneg (hs₂0 x) hθ.le
    exact ⟨⟨h2, by linarith, Or.inl h1⟩, le_rfl⟩
  refine ⟨ϑ, b, ⟨hϑc.continuousOn, hbc.continuousOn, ?_, ?_, ?_⟩, ?_, hϑc, hbc⟩
  · rintro x ⟨hx0, hx1⟩ _ ⟨p, hp, rfl⟩
    rcases le_or_gt x (1 / 3) with c1 | c1
    · exact (hstart p hp x c1).1
    rcases le_or_gt x (2 / 3) with c2 | c2
    · have e : rot (ϑ x) p + b x = m (r x) (rot t p + v) - y0 θ := by
        rw [hpt, hs₁z x c1.le, hs₂z x c2, zero_smul, zero_smul, add_zero, add_zero]
      show rot (ϑ x) p + b x ∈ hallL θ
      rw [e]
      exact sub_y0_mem_hallL (hm.subset_hallway (r x) ⟨_, hmem p hp, rfl⟩)
    · exact (hfinish p hp x c2.le).1
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hL, hle⟩ := hstart p hp 0 (by norm_num)
    have e : s₁ 0 = M := by simp only [hs₁]; norm_num
    rw [e, hMs] at hle
    exact ⟨hL, by linarith [(hfirst p hp).2.2]⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hL, hle⟩ := hfinish p hp 1 (by norm_num)
    have e : s₂ 1 = M := by simp only [hs₂]; norm_num
    have h3 := (hsecond p hp).2.2
    rw [e, hMs] at hle
    rw [be_zero] at hle h3
    rw [inner_u_pi_div_two] at hle
    exact ⟨hL, by linarith⟩
  · simp only [hϑ]
    rw [hr0 0 (by norm_num), hr1 1 (by norm_num), hφ0, ← hω]
    ring

/-! ## The net rotation of a motion is well defined -/

/-- The continuous rotation angle of a rigid motion `m : I → E(2)`, normalized by `φ(0) = 0`,
is unique (it is a lift through `t ↦ (cos t, sin t)`). -/
theorem rotationAngle_unique {m : I → E(2)} {φ ψ : I → ℝ} (hφc : Continuous φ)
    (hψc : Continuous ψ) (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0)
    (hφ : ∀ r p, m r p = rot (φ r) p + m r 0) (hψ : ∀ r p, m r p = rot (ψ r) p + m r 0) :
    φ = ψ := by
  set f : I → ℝ := fun r => φ r - ψ r with hf
  have hfc : Continuous f := hφc.sub hψc
  have hcos : ∀ r, cos (f r) = 1 := by
    intro r
    have e : rot (φ r) (u 0) = rot (ψ r) (u 0) := by
      have h1 := hφ r (u 0)
      rw [hψ r (u 0)] at h1
      exact (add_right_cancel h1).symm
    rw [rot_u, rot_u, add_zero, add_zero] at e
    have ec := congrArg (fun w : ℝ² => w 0) e
    have es := congrArg (fun w : ℝ² => w 1) e
    simp only [u_coord_zero, u_coord_one] at ec es
    simp only [hf, cos_sub, ec, es]
    nlinarith [sin_sq_add_cos_sq (ψ r)]
  have hf0 : f 0 = 0 := by simp only [hf, hφ0, hψ0, sub_zero]
  have key : ∀ r, f r = 0 := by
    intro r
    by_contra hne
    obtain ⟨n, hn⟩ := (cos_eq_one_iff (f r)).1 (hcos r)
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hn' : (n : ℝ) < 0 := by
        by_contra h; push Not at h; nlinarith [pi_pos]
      have hn1 : (n : ℝ) ≤ -1 := by
        have : n ≤ -1 := by exact_mod_cast (Int.cast_lt_zero.1 hn' : n < 0) |> Int.le_sub_one_of_lt
        exact_mod_cast this
      have hle : f r ≤ -π := by nlinarith [pi_pos]
      obtain ⟨s, hs⟩ := intermediate_value_univ r 0 hfc ⟨hle, by rw [hf0]; linarith [pi_pos]⟩
      have := hcos s
      rw [hs, cos_neg, cos_pi] at this
      norm_num at this
    · have hn' : (0 : ℝ) < n := by
        by_contra h; push Not at h; nlinarith [pi_pos]
      have hn1 : (1 : ℝ) ≤ n := by
        have : 1 ≤ n := Int.cast_pos.1 hn'
        exact_mod_cast this
      have hle : π ≤ f r := by nlinarith [pi_pos]
      obtain ⟨s, hs⟩ := intermediate_value_univ 0 r hfc ⟨by rw [hf0]; linarith [pi_pos], hle⟩
      have := hcos s
      rw [hs, cos_pi] at this
      norm_num at this
  funext r
  have := key r
  simp only [hf] at this
  linarith

/-- The net rotation of a path of a moving sofa is unique. -/
theorem hasNetRotation_unique {s : Set ℝ²} {m : I → E(2)} {ω ω' : ℝ}
    (h : Obtuse.PatternI.HasNetRotation θ s m ω)
    (h' : Obtuse.PatternI.HasNetRotation θ s m ω') : ω = ω' := by
  obtain ⟨-, φ, hφc, hφ0, hφ, hω⟩ := h
  obtain ⟨-, ψ, hψc, hψ0, hψ, hω'⟩ := h'
  rw [← hω, ← hω', rotationAngle_unique hφc hψc hφ0 hψ0 hφ hψ]

/-! ## The equivalence after Definition 3.1.1 -/

/-- **The paragraph after Definition 3.1.1, with the net rotation.** For `0 < θ < π` and a
compact connected `S`: `S` has a motion of net rotation `ω` if and only if some rotation `R_t(S)`
has a translate that is a moving sofa along a path of net rotation `ω`. -/
theorem hasMotion_iff_hasNetRotation (h₀ : 0 < θ) (h₁ : θ < π) {S : Set ℝ²} (hc : IsCompact S)
    (hconn : IsConnected S) (ω : ℝ) :
    (∃ (ϑ : ℝ → ℝ) (b : ℝ → ℝ²), IsMotion θ S ϑ b ∧ ϑ 0 - ϑ 1 = ω) ↔
      ∃ (t : ℝ) (v : ℝ²) (m : I → E(2)),
        Obtuse.PatternI.HasNetRotation θ ((· + v) '' (rot t '' S)) m ω := by
  have hθ := sin_pos_of_pos_of_lt_pi h₀ h₁
  constructor
  · rintro ⟨ϑ, b, hmot, rfl⟩
    obtain ⟨v, m, hm⟩ := movingSofa_of_motion hθ.ne' hc hconn hmot
    exact ⟨ϑ 0, v, m, hm⟩
  · rintro ⟨t, v, m, hm⟩
    obtain ⟨ϑ, b, hmot, hnet, -, -⟩ := motion_of_movingSofa hθ hm
    exact ⟨ϑ, b, hmot, hnet⟩

/-- **The paragraph after Definition 3.1.1**, first sentence. For `0 < θ < π`, a nonempty
compact connected set `S` has a motion (Definition 3.1.1) if and only if some rotation `R_t(S)`
is a moving sofa in the sense of Definition 1.1.2 (the specification's `IsPaperSofa θ`). -/
theorem hasMotion_iff_isPaperSofa_rot (h₀ : 0 < θ) (h₁ : θ < π) {S : Set ℝ²}
    (hc : IsCompact S) (hconn : IsConnected S) :
    (∃ (ϑ : ℝ → ℝ) (b : ℝ → ℝ²), IsMotion θ S ϑ b) ↔ ∃ t : ℝ, IsPaperSofa θ (rot t '' S) := by
  have hθ := sin_pos_of_pos_of_lt_pi h₀ h₁
  constructor
  · rintro ⟨ϑ, b, hmot⟩
    obtain ⟨v, m, hm, -⟩ := movingSofa_of_motion hθ.ne' hc hconn hmot
    exact ⟨ϑ 0, hconn.nonempty.image _, hc.image (continuous_rot _),
      hconn.image _ (continuous_rot _).continuousOn, v, m, hm⟩
  · rintro ⟨t, -, -, -, v, m, hm⟩
    obtain ⟨ω, hω⟩ := Obtuse.PatternI.exists_hasNetRotation hm
    obtain ⟨ϑ, b, hmot, -, -, -⟩ := motion_of_movingSofa hθ hω
    exact ⟨ϑ, b, hmot⟩

/-! ## The supremum -/

/-- **The paragraph after Definition 3.1.1**, last sentence. For `0 < θ < π`, the supremum of
the areas of the compact connected sets that have a motion is `µ(θ)`, the supremum of the areas
of the moving sofas of Definition 1.1.2 (the specification's `paperConstant θ`). -/
theorem iSup_volume_hasMotion_eq_paperConstant (h₀ : 0 < θ) (h₁ : θ < π) :
    (⨆ (S : Set ℝ²) (_ : IsCompact S ∧ IsConnected S ∧
      ∃ (ϑ : ℝ → ℝ) (b : ℝ → ℝ²), IsMotion θ S ϑ b), volume S) = paperConstant θ := by
  apply le_antisymm
  · refine iSup₂_le fun S ⟨hc, hconn, hmot⟩ => ?_
    obtain ⟨t, ht⟩ := (hasMotion_iff_isPaperSofa_rot h₀ h₁ hc hconn).1 hmot
    rw [← volume_rot_image t S]
    exact le_iSup₂ (f := fun (s : Set ℝ²) (_ : IsPaperSofa θ s) => volume s) _ ht
  · refine iSup₂_le fun s hs => ?_
    obtain ⟨-, hc, hconn, -⟩ := id hs
    have hmot : ∃ (ϑ : ℝ → ℝ) (b : ℝ → ℝ²), IsMotion θ s ϑ b := by
      refine (hasMotion_iff_isPaperSofa_rot h₀ h₁ hc hconn).2 ⟨0, ?_⟩
      have : rot 0 '' s = s := by simp [rot_zero]
      rwa [this]
    exact le_iSup₂ (f := fun (S : Set ℝ²) (_ : IsCompact S ∧ IsConnected S ∧
      ∃ (ϑ : ℝ → ℝ) (b : ℝ → ℝ²), IsMotion θ S ϑ b) => volume S) s ⟨hc, hconn, hmot⟩

/-- The same supremum is the specification's `sofaConstant θ`. -/
theorem iSup_volume_hasMotion_eq_sofaConstant (h₀ : 0 < θ) (h₁ : θ < π) :
    (⨆ (S : Set ℝ²) (_ : IsCompact S ∧ IsConnected S ∧
      ∃ (ϑ : ℝ → ℝ) (b : ℝ → ℝ²), IsMotion θ S ϑ b), volume S) = sofaConstant θ :=
  (iSup_volume_hasMotion_eq_paperConstant h₀ h₁).trans (paperConstant_eq_sofaConstant h₀ h₁)

end AngledSofa.Paper
