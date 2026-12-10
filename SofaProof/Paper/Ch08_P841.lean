import SofaProof.Paper.Ch11PartialFunctional
import Sofa.ArmLength

/-!
# Proposition 8.4.1 (Stationary cap): the boundary curve

Fix `0 < ω ≤ θ < π/2`, `ε = θ − ω`, `s = sin θ`, `c = cos θ`, `k = c/s`, `τ = (1 − c)/s`
(`= tan(θ/2)`). The stationary arms are `f = f_θ` and `g = f_θ(ω − ·)`, where
`f_θ(t) = (e^{kt} − 1 + c)/(sc)`. Put `Z = (tan(ε/2), 1)` for `ε > 0` and
`Z = (1/s − f_θ(θ), 1)` for `ε = 0` (`prop841Z`). **Proposition 8.4.1** says the outer corner
`y = Z + (f − 1/s) v_α − (g − 1/s) v_β` defines an `ω`-cap `K_{θ,ω}` with arms `f, g`, radii
`ρ_α = (g − τ)/s`, `ρ_β = (f − τ)/s` and no end edges. The two upper segments meet at `Z` and each
has length `1/s`. For a full turn they form a single top edge of length `2/s`, and
`K_θ = K_{θ,θ}` has `y(0) = (0, 1)` and `c_α(0) = (c/s, 0)`.

This file proves the statements about the boundary curve, for every `0 < ω ≤ θ < π/2`:

* `prop841_hasDerivAt_y`: `y' = (g v_α + f v_β)/s`;
* `prop841_hasDerivAt_cα`, `prop841_hasDerivAt_cβ`: the contacts `c_α = y − f v_α` and
  `c_β = y + g v_β` satisfy `c_α' = ρ_α v_α`, `c_β' = ρ_β v_β`;
* `prop841_radii_pos`: `f, g ≥ 1/s > τ` on `[0, ω]`, so both radii are positive;
* `prop841_arms`: the contacts lie on the moving support lines through `y`, at distances `f` and
  `g`;
* `prop841_cβ_zero`, `prop841_cα_end`, `prop841_cα_zero`: `c_β(0) = Z + v_{β(0)}/s`,
  `c_α(ω) = Z − v_{α(ω)}/s`, so each upper segment from `Z` has length `1/s`, and
  `c_α(0) = (Z₁ + g(0) − τ, 0)` lies on the floor; for a partial turn it lies to the right of
  the origin (`prop841_cα_zero_partial`);
* `prop841_reflect`: the reflection in the angle bisector through `Z` exchanges the contacts at
  `t` and `ω − t` and maps `y(t)` to `y(ω − t)`; at a full turn it is the reflection in `x = Z₁`;
* `prop841_full`: for a full turn, `y(0) = (0, 1)`, `c_α(0) = (c/s, 0)`, and the top edge runs
  from `Z − (1/s, 0)` to `Z + (1/s, 0)`;
* `prop841_support_partial`, `prop841_support_full`: the support values `y · u_α`, `y · u_β` are
  the stationary data `1 + a*`, `1 + b*` of `FnP.AsP`, `FnP.BsP` (partial turn) and `Fn.As`,
  `Fn.Bs` (full turn). The Euler–Lagrange equations and the natural boundary conditions are
  proved for these in `Ch11PartialFunctional.lean` and `Acute/Functional.lean`.

**Proved in `Ch08_P841Cap.lean`** (`prop841_cap`, `prop841_cap_full`): that the closed curve (the two moving contact arcs joined by the upper
segments through `Z` and by the lower joins) bounds a convex body that is an `ω`-cap whose
support data are `(a*, b*)` and which has no end edges. This is the convexity argument in the
last paragraph of the paper's proof. For a full turn the body is the set `OnePhase.cap θ`
(`SofaProof/OnePhase/Connected.lean`), whose convexity and area are proved there.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa
open AngledSofa.Acute
open scoped RealInnerProductSpace

/-- `f_θ(t) = (e^{kt} − 1 + c)/(sc)`, `k = c/s`. -/
def prop841f (θ t : ℝ) : ℝ := (exp (cos θ / sin θ * t) - 1 + cos θ) / (sin θ * cos θ)

/-- The fixed point `Z`: `(tan(ε/2), 1)` for a partial turn and `(1/s − f_θ(θ), 1)` for a full
turn. -/
def prop841Z (θ ω : ℝ) : ℝ² :=
  if ω < θ then !₂[tan ((θ - ω) / 2), 1] else !₂[1 / sin θ - prop841f θ θ, 1]

/-- The outer corner `y = Z + (f − 1/s) v_α − (g − 1/s) v_β`, for an arbitrary base point `Z`. -/
def prop841y (θ ω : ℝ) (Z : ℝ²) (t : ℝ) : ℝ² :=
  Z + (prop841f θ t - 1 / sin θ) • v (al θ t) - (prop841f θ (ω - t) - 1 / sin θ) • v (be t)

/-- The contact `c_α = y − f v_α`. -/
def prop841cα (θ ω : ℝ) (Z : ℝ²) (t : ℝ) : ℝ² := prop841y θ ω Z t - prop841f θ t • v (al θ t)

/-- The contact `c_β = y + g v_β`. -/
def prop841cβ (θ ω : ℝ) (Z : ℝ²) (t : ℝ) : ℝ² :=
  prop841y θ ω Z t + prop841f θ (ω - t) • v (be t)

/-- The reflection in the line through the origin at angle `(π − ε)/2`. -/
def prop841ρ (ε : ℝ) (p : ℝ²) : ℝ² :=
  !₂[-(cos ε * p 0) + sin ε * p 1, sin ε * p 0 + cos ε * p 1]

variable {θ ω : ℝ}

/-! ## Frame identities -/

/-- `s u_α = c v_α − v_β`. -/
theorem prop841_u_al (hs : sin θ ≠ 0) (t : ℝ) :
    u (al θ t) = (cos θ / sin θ) • v (al θ t) - (1 / sin θ) • v (be t) := by
  have h := sin_sq_add_cos_sq θ
  rw [u_al, v_al, v_be]
  refine ext_two ?_ ?_
  · simp [cos_sub, sin_sub]
    field_simp
    linear_combination (cos t) * h
  · simp [cos_sub, sin_sub]
    field_simp
    linear_combination (sin t) * h

/-- `s u_β = v_α − c v_β`. -/
theorem prop841_u_be (hs : sin θ ≠ 0) (t : ℝ) :
    u (be t) = (1 / sin θ) • v (al θ t) - (cos θ / sin θ) • v (be t) := by
  have h := sin_sq_add_cos_sq θ
  rw [u_be, v_al, v_be]
  refine ext_two ?_ ?_
  · simp [cos_sub, sin_sub]
    field_simp
    ring
  · simp [cos_sub, sin_sub]
    field_simp
    ring

/-! ## The arms -/

theorem prop841_hasDerivAt_f (t : ℝ) :
    HasDerivAt (prop841f θ)
      (cos θ / sin θ * exp (cos θ / sin θ * t) / (sin θ * cos θ)) t := by
  have h := (((hasDerivAt_id t).const_mul (cos θ / sin θ)).exp.sub_const 1).add_const (cos θ)
  have h2 := h.div_const (sin θ * cos θ)
  refine h2.congr_deriv ?_
  simp only [id]
  ring

theorem prop841_hasDerivAt_g (t : ℝ) :
    HasDerivAt (fun t => prop841f θ (ω - t))
      (-(cos θ / sin θ * exp (cos θ / sin θ * (ω - t)) / (sin θ * cos θ))) t := by
  have h := (prop841_hasDerivAt_f (θ := θ) (ω - t)).comp t ((hasDerivAt_id t).const_sub ω)
  refine h.congr_deriv ?_
  simp

/-- `f_θ(0) = 1/s`. -/
theorem prop841f_zero (hc : cos θ ≠ 0) : prop841f θ 0 = 1 / sin θ := by
  simp only [prop841f, mul_zero, exp_zero, sub_self, zero_add]
  field_simp

/-- `f_θ(t) − 1/s = (e^{kt} − 1)/(sc)`. -/
theorem prop841f_sub_inv (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    prop841f θ t - 1 / sin θ = (exp (cos θ / sin θ * t) - 1) / (sin θ * cos θ) := by
  simp only [prop841f]
  field_simp
  ring

/-- `f_θ(t) − τ = (e^{kt} − s²)/(sc)`. -/
theorem prop841f_sub_tau (hc : cos θ ≠ 0) (hs : sin θ ≠ 0) (t : ℝ) :
    prop841f θ t - (1 - cos θ) / sin θ = (exp (cos θ / sin θ * t) - sin θ ^ 2) / (sin θ * cos θ) := by
  simp only [prop841f]
  field_simp
  nlinarith [sin_sq_add_cos_sq θ]

/-- On `[0, ω]`: `f, g ≥ 1/s > τ`, so the radii `ρ_α = (g − τ)/s` and `ρ_β = (f − τ)/s` are
positive. -/
theorem prop841_radii_pos (hθ0 : 0 < θ) (hθ : θ < π / 2) {t : ℝ}
    (ht : t ∈ Icc 0 ω) :
    1 / sin θ ≤ prop841f θ t ∧ 1 / sin θ ≤ prop841f θ (ω - t) ∧
      (1 - cos θ) / sin θ < 1 / sin θ ∧
      0 < (prop841f θ (ω - t) - (1 - cos θ) / sin θ) / sin θ ∧
      0 < (prop841f θ t - (1 - cos θ) / sin θ) / sin θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
  have hk : 0 ≤ cos θ / sin θ := (div_pos hc hs).le
  have key : ∀ r, 0 ≤ r → 1 / sin θ ≤ prop841f θ r := fun r hr => by
    have := prop841f_sub_inv hs.ne' hc.ne' r
    have h1 : 1 ≤ exp (cos θ / sin θ * r) := one_le_exp (mul_nonneg hk hr)
    have : 0 ≤ (exp (cos θ / sin θ * r) - 1) / (sin θ * cos θ) :=
      div_nonneg (by linarith) (mul_pos hs hc).le
    linarith
  have hτ : (1 - cos θ) / sin θ < 1 / sin θ := div_lt_div_of_pos_right (by linarith) hs
  have h1 := key t ht.1
  have h2 := key (ω - t) (by linarith [ht.2])
  exact ⟨h1, h2, hτ, div_pos (by linarith) hs, div_pos (by linarith) hs⟩

/-! ## The boundary curve -/

/-- `y' = (g v_α + f v_β)/s`. -/
theorem prop841_hasDerivAt_y (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (Z : ℝ²) (t : ℝ) :
    HasDerivAt (prop841y θ ω Z)
      ((1 / sin θ) • (prop841f θ (ω - t) • v (al θ t) + prop841f θ t • v (be t))) t := by
  have hva : HasDerivAt (fun s => v (al θ s)) (-u (al θ t)) t :=
    (hasDerivAt_v (al θ t)).comp_add_const t (π / 2 - θ)
  have hvb : HasDerivAt (fun s => v (be s)) (-u (be t)) t :=
    (hasDerivAt_v (be t)).comp_add_const t (π / 2)
  have hf := (prop841_hasDerivAt_f (θ := θ) t).sub_const (1 / sin θ)
  have hg := (prop841_hasDerivAt_g (θ := θ) (ω := ω) t).sub_const (1 / sin θ)
  have h := ((hf.smul hva).sub (hg.smul hvb)).const_add Z
  have e : prop841y θ ω Z = fun x => Z + (((fun x => prop841f θ x - 1 / sin θ) •
      fun s => v (al θ s)) - (fun x => prop841f θ (ω - x) - 1 / sin θ) • fun s => v (be s)) x := by
    funext x; simp only [prop841y, Pi.sub_apply, Pi.smul_apply']; abel
  rw [e]
  refine h.congr_deriv ?_
  rw [prop841_u_al hs, prop841_u_be hs]
  simp only [prop841f]
  match_scalars <;> field_simp <;> ring

/-- `c_α' = ρ_α v_α` with `ρ_α = (g − τ)/s`. -/
theorem prop841_hasDerivAt_cα (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (Z : ℝ²) (t : ℝ) :
    HasDerivAt (prop841cα θ ω Z)
      (((prop841f θ (ω - t) - (1 - cos θ) / sin θ) / sin θ) • v (al θ t)) t := by
  have hva : HasDerivAt (fun s => v (al θ s)) (-u (al θ t)) t :=
    (hasDerivAt_v (al θ t)).comp_add_const t (π / 2 - θ)
  have h := (prop841_hasDerivAt_y (ω := ω) hs hc Z t).sub
    ((prop841_hasDerivAt_f (θ := θ) t).smul hva)
  have e : prop841cα θ ω Z = prop841y θ ω Z - (prop841f θ • fun s => v (al θ s)) := by
    funext x; simp only [prop841cα, Pi.sub_apply, Pi.smul_apply']
  rw [e]
  refine h.congr_deriv ?_
  rw [prop841_u_al hs]
  simp only [prop841f]
  match_scalars <;> field_simp <;> ring

/-- `c_β' = ρ_β v_β` with `ρ_β = (f − τ)/s`. -/
theorem prop841_hasDerivAt_cβ (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (Z : ℝ²) (t : ℝ) :
    HasDerivAt (prop841cβ θ ω Z)
      (((prop841f θ t - (1 - cos θ) / sin θ) / sin θ) • v (be t)) t := by
  have hvb : HasDerivAt (fun s => v (be s)) (-u (be t)) t :=
    (hasDerivAt_v (be t)).comp_add_const t (π / 2)
  have h := (prop841_hasDerivAt_y (ω := ω) hs hc Z t).add
    ((prop841_hasDerivAt_g (θ := θ) (ω := ω) t).smul hvb)
  have e : prop841cβ θ ω Z = prop841y θ ω Z + ((fun t => prop841f θ (ω - t)) • fun s => v (be s)) := by
    funext x; simp only [prop841cβ, Pi.add_apply, Pi.smul_apply']
  rw [e]
  refine h.congr_deriv ?_
  rw [prop841_u_be hs]
  simp only [prop841f]
  match_scalars <;> field_simp <;> ring

/-- The contacts lie on the moving support lines through `y`, and the arms are `f` and `g`:
`c_α · u_α = y · u_α`, `(y − c_α) · v_α = f`, `c_β · u_β = y · u_β`, `(c_β − y) · v_β = g`. -/
theorem prop841_arms (Z : ℝ²) (t : ℝ) :
    ⟪prop841cα θ ω Z t, u (al θ t)⟫ = ⟪prop841y θ ω Z t, u (al θ t)⟫ ∧
    ⟪prop841y θ ω Z t - prop841cα θ ω Z t, v (al θ t)⟫ = prop841f θ t ∧
    ⟪prop841cβ θ ω Z t, u (be t)⟫ = ⟪prop841y θ ω Z t, u (be t)⟫ ∧
    ⟪prop841cβ θ ω Z t - prop841y θ ω Z t, v (be t)⟫ = prop841f θ (ω - t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [prop841cα, inner_sub_left, inner_smul_left, inner_v_u, RCLike.conj_to_real,
      mul_zero, sub_zero]
  · simp only [prop841cα, sub_sub_cancel, inner_smul_left, inner_v_v, RCLike.conj_to_real,
      mul_one]
  · simp only [prop841cβ, inner_add_left, inner_smul_left, inner_v_u, RCLike.conj_to_real,
      mul_zero, add_zero]
  · simp only [prop841cβ, add_sub_cancel_left, inner_smul_left, inner_v_v, RCLike.conj_to_real,
      mul_one]

/-! ## The end contacts and the upper segments -/

/-- `c_β(0) = Z + v_{β(0)}/s`, and `y(0) = Z − (g(0) − 1/s) v_{β(0)}`. -/
theorem prop841_cβ_zero (hc : cos θ ≠ 0) (Z : ℝ²) :
    prop841cβ θ ω Z 0 = Z + (1 / sin θ) • v (be 0) ∧
      prop841y θ ω Z 0 = Z - (prop841f θ ω - 1 / sin θ) • v (be 0) := by
  have h0 := prop841f_zero (θ := θ) hc
  simp only [prop841cβ, prop841y, sub_zero, h0, sub_self, zero_smul, add_zero]
  constructor
  · module
  · trivial

/-- `c_α(ω) = Z − v_{α(ω)}/s`, and `y(ω) = Z + (f(ω) − 1/s) v_{α(ω)}`. -/
theorem prop841_cα_end (hc : cos θ ≠ 0) (Z : ℝ²) :
    prop841cα θ ω Z ω = Z - (1 / sin θ) • v (al θ ω) ∧
      prop841y θ ω Z ω = Z + (prop841f θ ω - 1 / sin θ) • v (al θ ω) := by
  have h0 := prop841f_zero (θ := θ) hc
  simp only [prop841cα, prop841y, sub_self, h0, zero_smul, sub_zero]
  constructor
  · module
  · trivial

/-- Each upper segment, from `Z` to `c_β(0)` and from `Z` to `c_α(ω)`, has length `1/s`. -/
theorem prop841_upper_length (hθ0 : 0 < θ) (hθ : θ < π) (hc : cos θ ≠ 0) (Z : ℝ²) :
    ‖prop841cβ θ ω Z 0 - Z‖ = 1 / sin θ ∧ ‖prop841cα θ ω Z ω - Z‖ = 1 / sin θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθ
  obtain ⟨h1, -⟩ := prop841_cβ_zero (ω := ω) hc Z
  obtain ⟨h2, -⟩ := prop841_cα_end (ω := ω) hc Z
  rw [h1, h2, add_sub_cancel_left, sub_sub_cancel_left, norm_neg, norm_smul, norm_smul,
    norm_v, norm_v, mul_one, Real.norm_of_nonneg (by positivity)]
  exact ⟨rfl, rfl⟩

/-- `c_α(0) = (Z₁ + g(0) − τ, Z₂ − 1)`. With `Z₂ = 1` it lies on the floor. -/
theorem prop841_cα_zero (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (Z : ℝ²) :
    prop841cα θ ω Z 0 = !₂[Z 0 + prop841f θ ω - (1 - cos θ) / sin θ, Z 1 - 1] := by
  have h0 := prop841f_zero (θ := θ) hc
  refine ext_two ?_ ?_
  · simp only [prop841cα, prop841y, sub_zero, h0, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, v_al_zero, v_be_zero]
    simp
    field_simp
    ring
  · simp only [prop841cα, prop841y, sub_zero, h0, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, v_al_one, v_be_one]
    simp
    field_simp

/-- For a partial turn the lower contact `c_α(0)` lies on the floor strictly to the right of the
origin, since `Z₁ + g(0) − τ > 0`. -/
theorem prop841_cα_zero_partial (hθ0 : 0 < θ) (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω < θ) :
    0 < prop841cα θ ω (prop841Z θ ω) 0 0 ∧ prop841cα θ ω (prop841Z θ ω) 0 1 = 0 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
  have hZ : prop841Z θ ω = !₂[tan ((θ - ω) / 2), 1] := by simp [prop841Z, hωθ]
  obtain ⟨-, h2, h3, -, -⟩ := prop841_radii_pos (ω := ω) hθ0 hθ ⟨le_rfl, hω0.le⟩
  have htan : 0 ≤ tan ((θ - ω) / 2) :=
    tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
  rw [prop841_cα_zero hs.ne' hc.ne', hZ]
  simp only [sub_zero] at h2
  constructor
  · simp; linarith
  · simp

/-! ## The reflection symmetry -/

theorem prop841ρ_add (ε : ℝ) (p q : ℝ²) : prop841ρ ε (p + q) = prop841ρ ε p + prop841ρ ε q := by
  refine ext_two ?_ ?_ <;> simp [prop841ρ] <;> ring

theorem prop841ρ_smul (ε r : ℝ) (p : ℝ²) : prop841ρ ε (r • p) = r • prop841ρ ε p := by
  refine ext_two ?_ ?_ <;> simp [prop841ρ] <;> ring

theorem prop841ρ_neg (ε : ℝ) (p : ℝ²) : prop841ρ ε (-p) = -prop841ρ ε p := by
  refine ext_two ?_ ?_ <;> simp [prop841ρ] <;> ring

theorem prop841ρ_sub (ε : ℝ) (p q : ℝ²) : prop841ρ ε (p - q) = prop841ρ ε p - prop841ρ ε q := by
  rw [sub_eq_add_neg, prop841ρ_add, prop841ρ_neg, ← sub_eq_add_neg]

/-- `ρ` is an involution. -/
theorem prop841ρ_ρ (ε : ℝ) (p : ℝ²) : prop841ρ ε (prop841ρ ε p) = p := by
  refine ext_two ?_ ?_
  · simp [prop841ρ]; linear_combination p 0 * sin_sq_add_cos_sq ε
  · simp [prop841ρ]; linear_combination p 1 * sin_sq_add_cos_sq ε

/-- `ρ(v_α(t)) = −v_β(ω − t)`. -/
theorem prop841ρ_v_al (t : ℝ) : prop841ρ (θ - ω) (v (al θ t)) = -v (be (ω - t)) := by
  rw [v_al, v_be, show ω - t = (θ - t) - (θ - ω) by ring]
  generalize θ - t = a
  generalize θ - ω = e
  refine ext_two ?_ ?_ <;> simp [prop841ρ, cos_sub, sin_sub] <;> ring

/-- `ρ(v_β(t)) = −v_α(ω − t)`. -/
theorem prop841ρ_v_be (t : ℝ) : prop841ρ (θ - ω) (v (be t)) = -v (al θ (ω - t)) := by
  rw [v_al, v_be, show θ - (ω - t) = t + (θ - ω) by ring]
  generalize θ - ω = e
  refine ext_two ?_ ?_ <;> simp [prop841ρ, cos_add, sin_add] <;> ring

/-- **The reflection symmetry.** The reflection `p ↦ Z + ρ(p − Z)` in the angle bisector through
`Z` maps `y(t)` to `y(ω − t)` and `c_α(t)` to `c_β(ω − t)`. -/
theorem prop841_reflect (Z : ℝ²) (t : ℝ) :
    prop841y θ ω Z (ω - t) = Z + prop841ρ (θ - ω) (prop841y θ ω Z t - Z) ∧
      prop841cβ θ ω Z (ω - t) = Z + prop841ρ (θ - ω) (prop841cα θ ω Z t - Z) := by
  constructor
  · simp only [prop841y, sub_sub_cancel]
    rw [show Z + (prop841f θ t - 1 / sin θ) • v (al θ t) -
        (prop841f θ (ω - t) - 1 / sin θ) • v (be t) - Z =
        (prop841f θ t - 1 / sin θ) • v (al θ t) - (prop841f θ (ω - t) - 1 / sin θ) • v (be t)
        by abel]
    rw [prop841ρ_sub, prop841ρ_smul, prop841ρ_smul, prop841ρ_v_al, prop841ρ_v_be]
    module
  · simp only [prop841cβ, prop841cα, prop841y, sub_sub_cancel]
    rw [show Z + (prop841f θ t - 1 / sin θ) • v (al θ t) -
        (prop841f θ (ω - t) - 1 / sin θ) • v (be t) - prop841f θ t • v (al θ t) - Z =
        (-(1 / sin θ)) • v (al θ t) - (prop841f θ (ω - t) - 1 / sin θ) • v (be t) by module]
    rw [prop841ρ_sub, prop841ρ_smul, prop841ρ_smul, prop841ρ_v_al, prop841ρ_v_be]
    module

/-- At a full turn (`ε = 0`) the reflection is `(x, y) ↦ (−x, y)`, so `p ↦ Z + ρ(p − Z)` is the
reflection in the line `x = Z₁`. -/
theorem prop841ρ_zero (p : ℝ²) : prop841ρ 0 p = !₂[-p 0, p 1] := by
  refine ext_two ?_ ?_ <;> simp [prop841ρ]

/-! ## The full turn -/

/-- **Proposition 8.4.1, full turn.** With `Z = (1/s − f_θ(θ), 1)`: `y(0) = (0, 1)`,
`c_α(0) = (c/s, 0)`, and the two upper segments form the single top edge from
`c_β(0) = Z − (1/s, 0)` to `c_α(θ) = Z + (1/s, 0)`, of length `2/s`. -/
theorem prop841_full (hθ0 : 0 < θ) (hθ : θ < π / 2) :
    prop841y θ θ (prop841Z θ θ) 0 = !₂[0, 1] ∧
    prop841cα θ θ (prop841Z θ θ) 0 = !₂[cos θ / sin θ, 0] ∧
    prop841cβ θ θ (prop841Z θ θ) 0 = prop841Z θ θ - !₂[1 / sin θ, 0] ∧
    prop841cα θ θ (prop841Z θ θ) θ = prop841Z θ θ + !₂[1 / sin θ, 0] ∧
    dist (prop841cβ θ θ (prop841Z θ θ) 0) (prop841cα θ θ (prop841Z θ θ) θ) = 2 / sin θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  have hc : cos θ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩).ne'
  have hZ : prop841Z θ θ = !₂[1 / sin θ - prop841f θ θ, 1] := by
    simp [prop841Z]
  obtain ⟨hb0, hy0⟩ := prop841_cβ_zero (ω := θ) hc (prop841Z θ θ)
  obtain ⟨ha1, -⟩ := prop841_cα_end (ω := θ) hc (prop841Z θ θ)
  have hvb0 : v (be 0) = !₂[-1, 0] := by rw [v_be]; simp
  have hva : v (al θ θ) = !₂[-1, 0] := by rw [v_al]; simp
  have e1 : prop841cβ θ θ (prop841Z θ θ) 0 = prop841Z θ θ - !₂[1 / sin θ, 0] := by
    rw [hb0, hvb0]
    refine ext_two ?_ ?_
    · simp; ring
    · simp
  have e2 : prop841cα θ θ (prop841Z θ θ) θ = prop841Z θ θ + !₂[1 / sin θ, 0] := by
    rw [ha1, hva]
    refine ext_two ?_ ?_
    · simp
    · simp
  refine ⟨?_, ?_, e1, e2, ?_⟩
  · rw [hy0, hvb0, hZ]
    refine ext_two ?_ ?_ <;> simp
  · rw [prop841_cα_zero hs.ne' hc, hZ]
    refine ext_two ?_ ?_
    · simp
      field_simp
      ring
    · simp
  · rw [e1, e2, dist_eq_norm,
      show prop841Z θ θ - !₂[1 / sin θ, 0] - (prop841Z θ θ + !₂[1 / sin θ, 0]) =
        !₂[-(2 / sin θ), 0] by
        refine ext_two ?_ ?_
        · simp; ring
        · simp,
      EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
    positivity

/-! ## The support data -/

theorem prop841_inner_y (Z : ℝ²) (t : ℝ) :
    ⟪prop841y θ ω Z t, u (al θ t)⟫ = ⟪Z, u (al θ t)⟫ + (prop841f θ (ω - t) - 1 / sin θ) * sin θ ∧
      ⟪prop841y θ ω Z t, u (be t)⟫ = ⟪Z, u (be t)⟫ + (prop841f θ t - 1 / sin θ) * sin θ := by
  constructor
  · simp only [prop841y, inner_sub_left, inner_add_left, inner_smul_left, inner_v_u,
      inner_v_be_u_al, RCLike.conj_to_real]
    ring
  · simp only [prop841y, inner_sub_left, inner_add_left, inner_smul_left, inner_v_u,
      inner_v_al_u_be, RCLike.conj_to_real]
    ring

/-- **Partial turn** (`ε > 0`): the support values of the curve are the stationary data of
`FnP`: `y · u_α = 1 + a*` and `y · u_β = 1 + b*` (`FnP.AsP`, `FnP.BsP`). -/
theorem prop841_support_partial (hωθ : ω < θ) (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    ⟪prop841y θ ω (prop841Z θ ω) t, u (al θ t)⟫ = 1 + FnP.AsP θ ω t ∧
      ⟪prop841y θ ω (prop841Z θ ω) t, u (be t)⟫ = 1 + FnP.BsP θ ω t := by
  have hZ : prop841Z θ ω = !₂[tan ((θ - ω) / 2), 1] := by simp [prop841Z, hωθ]
  obtain ⟨h1, h2⟩ := prop841_inner_y (ω := ω) (prop841Z θ ω) t
  rw [h1, h2, hZ, inner_u_al, inner_u_be]
  simp only [FnP.AsP, FnP.BsP, FnP.ZP, prop841f]
  constructor
  · simp
    field_simp
    ring
  · simp
    field_simp
    ring

/-- **Full turn** (`ε = 0`): `y · u_α = 1 + a*` and `y · u_β = 1 + b*` (`Fn.As`, `Fn.Bs`). -/
theorem prop841_support_full (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    ⟪prop841y θ θ (prop841Z θ θ) t, u (al θ t)⟫ = 1 + Fn.As θ t ∧
      ⟪prop841y θ θ (prop841Z θ θ) t, u (be t)⟫ = 1 + Fn.Bs θ t := by
  have hZ : prop841Z θ θ = !₂[1 / sin θ - prop841f θ θ, 1] := by simp [prop841Z]
  obtain ⟨h1, h2⟩ := prop841_inner_y (ω := θ) (prop841Z θ θ) t
  rw [h1, h2, hZ, inner_u_al, inner_u_be]
  simp only [Fn.As, Fn.Bs, Fn.Z0, prop841f]
  constructor
  · simp
    field_simp
    ring
  · simp
    field_simp
    ring

end AngledSofa.Paper
