import SofaProof.Obtuse.Interfaces
import SofaProof.Acute.RotationBounds
import SofaProof.Teardrop.AreaFormula
import SofaProof.Monotonicity.Teardrop

/-!
# Theorem 18.1.1 (partial rotations on the pattern-II side): statement level

This file sets up Chapter 18 ("Partial Rotations Next to Pattern II") and proves Theorem 18.1.1(c)
(`Thm1811c`) from the named steps of the chapter.

We work in the frame of `S_ω` (Definition 3.1.2), with `θ − π < ω < 0`, the deficit
`ε = ω − θ + π ∈ (0, γ)`, `γ = π − θ`, and the length of the turn `ϰ = γ − ε = −ω`. The paper
passes to the reduced frame `ϱ(S − (0, 1/2)) ∈ U_ϰ` (Lemma 18.2.2(a)); the named steps below are
stated in the original frame, so that the reduction is not needed for the assembly.

## Main definitions

* `QstarII θ ε`: the explicit maximum `Q*_II(θ, ε)` of (18.3), with its ingredients `X_ϰ = νϰ/2`,
  `Φ_± = cos X_ϰ ± χ sin X_ϰ`, `γ̄ = γ − ε/2`, `χN₂ = 2Φ₊ sin γ̄ + Φ₋ sin(ε/2)`,
  `m = 3 r₀ cos γ̄ / (s χN₂)`, `ϱ_A(0) = r₀ + mΦ₋`, `ℓ_ε = (tan(ε/2) + s ϱ_A(0))/2`.
* `IsFullOmega θ ω S`: `S` meets all four sides of its rhombus, i.e. it has width exactly one in
  the directions `u_β(0)` and `u_α(ω)` (the hypothesis of Theorem 18.1.1(a)).

## Named steps (each a `Prop`)

* `Thm1811a`: **Theorem 18.1.1(a)**, the bound `|S| ≤ Q*_II(θ, ε)` for full `S ∈ S_ω`
  (Theorems 18.3.4 and 18.5.2).
* `Lem1861`: **Lemma 18.6.1**, `∂_ε Q*_II = −¼ [s² ϱ_A(0)² − tan²(ε/2)]` on `[0, γ)`.
* `Lem1862`: **Lemma 18.6.2**, `s ϱ_A(0) > tan(ε/2)` on `[0, γ)`.
* `Lem1822c`: **Lemma 18.2.2(c)** (extension of the turn), in the frame of `S_ω`.

## Main statements

* `QstarII_zero`: `Q*_II(θ, 0) = T(θ)` (Proposition 18.5.1(g)).
* `one_div_sin_lt_Tarea`: `1/s < T(θ)` (the second half of Theorem 18.1.1(b)), proved directly
  from equation (14.1), `tan X ≥ X` and Jordan's inequality.
* `qstarIILt_of`: the first half of Theorem 18.1.1(b), `Q*_II(θ, ε) < T(θ)` for `0 < ε < γ`, from
  Lemmas 18.6.1 and 18.6.2.
* `classOmega_lt_of_nonneg`: the case `0 ≤ ω ≤ θ − π/2` of Theorem 18.1.1(c) (from
  Proposition 3.3.4(b) and `1/s < T`), proved.
* `thm1811c_of`: **Theorem 18.1.1(c)** from `Thm1811a`, `QstarIILt` and `Lem1822c`;
  `thm1811c_of_steps` from `Thm1811a`, `Lem1861`, `Lem1862` and `Lem1822c`.

`Lem1861` and `Lem1862` are proved in `PartialII/Deriv.lean` and `PartialII/EndRadius.lean`
(`lem1861`, `lem1862`, hence `qstarIILt` and `thm1811c_of'`), so Theorem 18.1.1(c) needs only
`Thm1811a` and `Lem1822c`.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

/-! ## The explicit maximum `Q*_II` (equation (18.3)) -/

/-- `X_ϰ = ν ϰ / 2` with `ϰ = γ − ε` (Section 18.5). -/
def XkII (θ ε : ℝ) : ℝ := Teardrop.ν θ * (π - θ - ε) / 2

/-- `Φ₊ = cos X_ϰ + χ sin X_ϰ` (Section 18.5). -/
def PhiPlusII (θ ε : ℝ) : ℝ := cos (XkII θ ε) + Teardrop.χ θ * sin (XkII θ ε)

/-- `Φ₋ = cos X_ϰ − χ sin X_ϰ` (Section 18.5). -/
def PhiMinusII (θ ε : ℝ) : ℝ := cos (XkII θ ε) - Teardrop.χ θ * sin (XkII θ ε)

/-- `γ̄ = γ − ε/2` (Section 18.5). -/
def gbarII (θ ε : ℝ) : ℝ := π - θ - ε / 2

/-- `χ N₂ = 2 Φ₊ sin γ̄ + Φ₋ sin(ε/2)` (Section 18.5). -/
def chiN2II (θ ε : ℝ) : ℝ := 2 * PhiPlusII θ ε * sin (gbarII θ ε) + PhiMinusII θ ε * sin (ε / 2)

/-- The amplitude `m = 3 r₀ cos γ̄ / (s χ N₂)`, `r₀ = 1/(2 + c)` (Section 18.5). -/
def mII (θ ε : ℝ) : ℝ := 3 * (1 / (2 + cos θ)) * cos (gbarII θ ε) / (sin θ * chiN2II θ ε)

/-- The end radius `ϱ_A(0) = r₀ + m Φ₋` (Section 18.5). -/
def rhoA0II (θ ε : ℝ) : ℝ := 1 / (2 + cos θ) + mII θ ε * PhiMinusII θ ε

/-- The common length `ℓ_ε = (tan(ε/2) + s ϱ_A(0))/2` of the four straight pieces
(Section 18.5). -/
def ellII (θ ε : ℝ) : ℝ := (tan (ε / 2) + sin θ * rhoA0II θ ε) / 2

/-- **Equation (18.3)**: `Q*_II(θ, ε) = ϰ/(2 + c) + (2m/ν) sin X_ϰ + ℓ_ε`. -/
def QstarII (θ ε : ℝ) : ℝ :=
  (π - θ - ε) / (2 + cos θ) + 2 * mII θ ε / Teardrop.ν θ * sin (XkII θ ε) + ellII θ ε

/-- **Proposition 18.5.1(g)** (value at zero deficit): `Q*_II(θ, 0) = T(θ)`. -/
theorem QstarII_zero {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) : QstarII θ 0 = Tarea θ := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hX : XkII θ 0 = Teardrop.X θ := by
    rw [XkII, ← h.ν_mul_half_gamma]; ring
  have hs := h.sin_pos
  have hΦ := h.Φ_pos
  have h2 := Teardrop.two_add_cos_pos θ
  have hm : mII θ 0 = Teardrop.m θ := by
    rw [mII, chiN2II, PhiPlusII, PhiMinusII, gbarII, hX, Teardrop.m]
    simp only [sub_zero, zero_div, sin_zero, mul_zero, add_zero, cos_pi_sub, sin_pi_sub]
    field_simp
  have hr : rhoA0II θ 0 = Teardrop.ρA θ 0 := by
    rw [rhoA0II, hm, PhiMinusII, hX, h.ρA_zero_eq]
  rw [h.Tarea_eq_integral, h.edge_length.1, h.integral_ρA, QstarII, ellII, hr, hm, hX]
  simp only [sub_zero, zero_div, tan_zero, zero_add]
  ring

/-! ## `1/s < T(θ)` (Theorem 18.1.1(b), second half) -/

/-- `X cos X ≤ sin X` for `0 < X ≤ π/2` (from `tan X > X`). -/
theorem mul_cos_le_sin {x : ℝ} (h0 : 0 < x) (h1 : x ≤ π / 2) : x * cos x ≤ sin x := by
  rcases h1.lt_or_eq with h1 | h1
  · have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    have ht := lt_tan h0 h1
    rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
    exact ht.le
  · rw [h1, cos_pi_div_two, mul_zero, sin_pi_div_two]; norm_num

/-- The polynomial inequality behind `one_div_sin_lt_Tarea`, with `a = −cos θ`, `s = sin θ`. -/
theorem poly_aux {a s : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hs : 0 < s) (hsa : s ^ 2 + a ^ 2 = 1) :
    4 * (2 - a) * (4 - a) < (1 + 2 * a) * (2 - a) * (4 - a) + 4 * 1.5707 * (1 - a) * s * (4 - a)
      + 6 * a ^ 2 := by
  nlinarith [mul_pos ha0 hs, mul_pos (sub_pos.2 ha1) hs, sq_nonneg (s - 0.8), sq_nonneg (a - 0.6),
    mul_pos (mul_pos ha0 hs) (sub_pos.2 ha1)]

/-- **Theorem 18.1.1(b)**, second half: `1/sin θ < T(θ)` for `π/2 < θ < π`. The proof uses the
form (14.1) of the area, `s T = (1 + 2a)/4 + γ s/(2 − a) + 3a²/(2(2 − a) n)` with `a = −c` and
`n = 2 − a + σ̂ cot X`. Since `tan X ≥ X` and `sin γ ≤ γ`, `σ̂ cot X ≤ 2 s/γ ≤ 2`, so `n ≤ 4 − a`;
Jordan's inequality gives `γ ≥ (π/2)(1 − a)`. The resulting inequality in `a` and `s` is
polynomial. (The paper obtains `1/s < T` as the limit of the decreasing function `Q*_II`,
Lemma 18.6.2.) -/
theorem one_div_sin_lt_Tarea {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) : 1 / sin θ < Tarea θ := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hs := h.sin_pos
  have hσ := h.sigmaHat_pos
  have hXp := h.X_pos
  have hsX := h.sin_X_pos
  have hcX := h.cos_X_nonneg
  have hpi := pi_gt_d4
  set a := -cos θ with ha
  set g := π - θ with hg
  have hg0 : 0 < g := by linarith
  have hg1 : g < π / 2 := by linarith
  have hcg : cos g = a := by rw [hg, cos_pi_sub]
  have hsg : sin g = sin θ := by rw [hg, sin_pi_sub]
  have ha0 : 0 < a := by rw [← hcg]; exact cos_pos_of_mem_Ioo ⟨by linarith, hg1⟩
  have ha1 : a < 1 := by
    rw [← hcg]
    exact lt_of_le_of_ne (cos_le_one g) fun e => by
      have := sin_sq_add_cos_sq g
      rw [e, hsg] at this
      nlinarith
  have hsa : sin θ ^ 2 + a ^ 2 = 1 := by rw [ha, neg_sq]; exact sin_sq_add_cos_sq θ
  -- `σ̂ cot X ≤ 2`
  have hXd : Teardrop.X θ = g * Teardrop.sigmaHat θ / (2 * sin θ) := rfl
  have hk : Teardrop.sigmaHat θ * (cos (Teardrop.X θ) / sin (Teardrop.X θ)) ≤ 2 := by
    have e1 := mul_cos_le_sin hXp h.X_le_pi_div_two
    have e2 : sin g ≤ g := sin_le hg0.le
    rw [hsg] at e2
    rw [mul_div_assoc', div_le_iff₀ hsX]
    have e3 : Teardrop.sigmaHat θ * cos (Teardrop.X θ) * g ≤ 2 * sin (Teardrop.X θ) * g := by
      have : Teardrop.X θ * (2 * sin θ) = g * Teardrop.sigmaHat θ := by
        rw [hXd]; field_simp
      nlinarith [mul_le_mul_of_nonneg_left e2 (mul_nonneg hσ.le hcX)]
    exact le_of_mul_le_mul_right e3 hg0
  -- Jordan: `g ≥ (π/2)(1 − a)`
  have hJ : 1.5707 * (1 - a) ≤ g := by
    have := mul_le_sin (x := π / 2 - g) (by linarith) (by linarith)
    rw [sin_pi_div_two_sub, hcg] at this
    have e : 2 / π * (π / 2 - g) = 1 - 2 / π * g := by field_simp
    rw [e] at this
    have e2 : 1 - a ≤ 2 / π * g := by linarith
    have e3 : (1 - a) * π ≤ 2 * g := by
      have := mul_le_mul_of_nonneg_right e2 pi_pos.le
      rwa [show 2 / π * g * π = 2 * g by field_simp] at this
    nlinarith
  have key := h.sin_mul_Tarea
  set n := 2 - -cos θ + Teardrop.sigmaHat θ * (cos (Teardrop.X θ) / sin (Teardrop.X θ)) with hn
  have hn0 : 0 < n := by
    have : 0 ≤ Teardrop.sigmaHat θ * (cos (Teardrop.X θ) / sin (Teardrop.X θ)) :=
      mul_nonneg hσ.le (div_nonneg hcX hsX.le)
    rw [hn]; linarith
  have hn4 : n ≤ 4 - a := by rw [hn, ha]; linarith
  rw [← ha] at key
  have h2a : 0 < 2 - a := by linarith
  have hT3 : 3 * a ^ 2 / (2 * (2 - a) * (4 - a)) ≤ 3 * a ^ 2 / (2 * (2 - a) * n) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hn4 (by positivity)
  have hT2 : 1.5707 * (1 - a) * sin θ / (2 - a) ≤ g * sin θ / (2 - a) := by
    apply div_le_div_of_nonneg_right _ h2a.le
    exact mul_le_mul_of_nonneg_right hJ hs.le
  have hpoly : 1 < (1 + 2 * a) / 4 + 1.5707 * (1 - a) * sin θ / (2 - a) +
      3 * a ^ 2 / (2 * (2 - a) * (4 - a)) := by
    have h4a : 0 < 4 - a := by linarith
    have hP := poly_aux ha0 ha1 hs hsa
    have e : (1 + 2 * a) / 4 + 1.5707 * (1 - a) * sin θ / (2 - a) +
        3 * a ^ 2 / (2 * (2 - a) * (4 - a)) =
        ((1 + 2 * a) * (2 - a) * (4 - a) + 4 * 1.5707 * (1 - a) * sin θ * (4 - a) + 6 * a ^ 2) /
          (4 * (2 - a) * (4 - a)) := by
      field_simp; ring
    rw [e, lt_div_iff₀ (by positivity)]
    linarith
  have hsT : 1 < sin θ * Tarea θ := by rw [key]; linarith
  rw [div_lt_iff₀ hs]
  linarith

/-! ## The elementary case `0 ≤ ω ≤ θ − π/2` -/

/-- **Theorem 18.1.1(c)** for `0 ≤ ω ≤ θ − π/2`: the two strips alone give
`|S| ≤ 1/sin(θ − ω) ≤ 1/s < T(θ)` (Proposition 3.3.4(b)). -/
theorem classOmega_lt_of_nonneg {θ ω : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hω0 : 0 ≤ ω)
    (hω1 : ω ≤ θ - π / 2) {S : Set ℝ²} (hS : S ∈ classOmega θ ω) :
    volume S < ENNReal.ofReal (Tarea θ) := by
  have hpi := pi_pos
  have hb := prop334b θ ω (by linarith) h1 (by linarith) (by linarith) S hS
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) h1
  have hle : sin θ ≤ sin (θ - ω) := by
    rw [← sin_pi_sub θ, ← sin_pi_sub (θ - ω)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h2 : 1 / sin (θ - ω) ≤ 1 / sin θ := one_div_le_one_div_of_le hs hle
  refine hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (Monotonicity.Tarea_pos h0.le h1)).2 ?_)
  exact h2.trans_lt (one_div_sin_lt_Tarea h0 h1)

/-! ## Named steps of Chapter 18 -/

/-- A set of `S_ω` is **full** if it meets all four sides of its rhombus: both edges of the
strip `P` and both lines of an exit strip containing it. Equivalently, its widths in the
directions `u_β(0)` and `u_α(ω)` are exactly one (the hypothesis of Theorem 18.1.1(a); in the
reduced frame of Lemma 18.2.2(a), the fullness of Definition 18.2.1). -/
def IsFullOmega (θ ω : ℝ) (S : Set ℝ²) : Prop :=
  (∃ p ∈ S, p 1 = 0) ∧ (∃ p ∈ S, p 1 = 1) ∧
    ∃ h, S ⊆ exitStrip θ ω h ∧ (∃ p ∈ S, ⟪p, u (al θ ω)⟫ = h) ∧ (∃ p ∈ S, ⟪p, u (al θ ω)⟫ = h - 1)

/-- **Theorem 18.1.1(a)** (the bound, from Theorems 18.3.4 and 18.5.2 through Lemma 18.2.2(a)):
for `π/2 < θ < π` and `θ − π < ω < 0`, every full `S ∈ S_ω` has `|S| ≤ Q*_II(θ, ε)` with
`ε = ω − θ + π`. (The value at `ε = 0` is `QstarII_zero`; the derivative is `Lem1861`.) -/
def Thm1811a : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ ω : ℝ, θ - π < ω → ω < 0 →
    ∀ S ∈ classOmega θ ω, IsFullOmega θ ω S → volume S ≤ ENNReal.ofReal (QstarII θ (ω - θ + π))

/-- **Lemma 18.6.1** (the loss from shortening the turn; the smoothness of
Proposition 18.5.1(g) is `Obtuse.P1851G.contDiffOn_QstarII`, `Paper/Ch18_P1851G.lean`): on `[0, γ)`, `∂_ε Q*_II = −¼ [s² ϱ_A(0)² − tan²(ε/2)]`. -/
def Lem1861 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ ε ∈ Ico 0 (π - θ),
    HasDerivAt (QstarII θ) (-(1 / 4) * ((sin θ * rhoA0II θ ε) ^ 2 - tan (ε / 2) ^ 2)) ε

/-- **Lemma 18.6.2** (the end radius): `s ϱ_A(0) > tan(ε/2)` for `0 ≤ ε < γ`. -/
def Lem1862 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ ε ∈ Ico 0 (π - θ), tan (ε / 2) < sin θ * rhoA0II θ ε

/-- **Theorem 18.1.1(b)**, first half: `Q*_II(θ, ε) < T(θ)` for `0 < ε < γ`. -/
def QstarIILt : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ ε : ℝ, 0 < ε → ε < π - θ → QstarII θ ε < Tarea θ

/-- **Lemma 18.2.2(c)** (extending a turn until four sides are touched), transported to the
frame of `S_ω` by Lemma 18.2.2(a). For `θ − π < ω < 0` and nonempty `S ∈ S_ω`, either the
extended turn is a full pattern-II turn, and then `|S| < T(θ)`, or a congruent copy of `S` is a
full set of `S_ω'` for some `θ − π < ω' ≤ ω` (a longer turn `ϰ' = −ω' ≥ ϰ`). -/
def Lem1822c : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ ω : ℝ, θ - π < ω → ω < 0 → ∀ S ∈ classOmega θ ω, S.Nonempty →
    volume S < ENNReal.ofReal (Tarea θ) ∨
      ∃ ω' : ℝ, θ - π < ω' ∧ ω' ≤ ω ∧
        ∃ g : E(2), g '' S ∈ classOmega θ ω' ∧ IsFullOmega θ ω' (g '' S)

/-! ## Assembly -/

/-- **Theorem 18.1.1(b)**, first half, from Lemmas 18.6.1 and 18.6.2: `Q*_II(θ, ·)` is strictly
decreasing on `[0, γ)` and starts at `T(θ)` (Proposition 18.5.1(g)). -/
theorem qstarIILt_of (h1861 : Lem1861) (h1862 : Lem1862) : QstarIILt := by
  intro θ h0 h1 ε hε0 hε1
  have hD := h1861 θ h0 h1
  have hcont : ContinuousOn (QstarII θ) (Ico 0 (π - θ)) := fun x hx =>
    (hD x hx).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (QstarII θ) (Ico 0 (π - θ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 (π - θ)) hcont fun x hx => ?_
    rw [interior_Ico] at hx
    have hxI : x ∈ Ico 0 (π - θ) := ⟨hx.1.le, hx.2⟩
    rw [(hD x hxI).deriv]
    have ht : 0 < tan (x / 2) :=
      tan_pos_of_pos_of_lt_pi_div_two (by linarith [hx.1]) (by linarith [hx.2, pi_pos])
    have hr := h1862 θ h0 h1 x hxI
    nlinarith
  have := hanti ⟨le_rfl, by linarith⟩ ⟨hε0.le, hε1⟩ hε0
  rwa [QstarII_zero h0 h1] at this

/-- **Theorem 18.1.1(c)** from Theorem 18.1.1(a), the first half of 18.1.1(b) and
Lemma 18.2.2(c). The case `0 ≤ ω ≤ θ − π/2` is `classOmega_lt_of_nonneg`. -/
theorem thm1811c_of (h1811a : Thm1811a) (hQ : QstarIILt) (h1822 : Lem1822c) : Thm1811c := by
  intro θ h0 h1 ω hω0 hω1 S hS
  rcases le_or_gt 0 ω with hω | hω
  · exact classOmega_lt_of_nonneg h0 h1 hω hω1 hS
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, measure_empty]
    exact ENNReal.ofReal_pos.2 (Monotonicity.Tarea_pos h0.le h1)
  rcases h1822 θ h0 h1 ω hω0 hω S hS hne with hlt | ⟨ω', hω'0, hω'1, g, hgS, hfull⟩
  · exact hlt
  rw [← volume_image_E2 g S]
  refine (h1811a θ h0 h1 ω' hω'0 (hω'1.trans_lt hω) _ hgS hfull).trans_lt ?_
  exact (ENNReal.ofReal_lt_ofReal_iff (Monotonicity.Tarea_pos h0.le h1)).2
    (hQ θ h0 h1 _ (by linarith) (by linarith))

/-- **Theorem 18.1.1(c)** from the named steps of Chapter 18. -/
theorem thm1811c_of_steps (h1811a : Thm1811a) (h1861 : Lem1861) (h1862 : Lem1862)
    (h1822 : Lem1822c) : Thm1811c :=
  thm1811c_of h1811a (qstarIILt_of h1861 h1862) h1822

end AngledSofa.Obtuse
