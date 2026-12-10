import SofaProof.Paper.Ch17Lem1752

/-!
# Lemma 17.5.1 (smooth caps)

Section 17.5.1 attaches to any data `d = (a, b)` on `[0, γ]`, `γ = π − θ`, the outer corner
`y = (a v₂ − b v₁)/s`, the inner corner `q = y − w`, the contacts `A = a e₁ + a′ v₁` and
`C = b e₂ + b′ v₂`, and the tip `V`, the intersection of the lines `{e₁(0) · z = a(0)}` and
`{e₂(γ) · z = b(γ)}`. The closed curve
`Γ_d : q (t : 0 → γ) → C(0) → C (t : 0 → γ) → V → A(0) → A (t : 0 → γ) → q(0)`
has signed area `Q(d) = J(Γ_d)` (17.13). A smooth cap is `d ∈ H₁` (`a(γ) = b(0) = 1/2`) with
`ρ₁ = a + a″ ≥ 0`, `ρ₂ = b + b″ ≥ 0`, such that `A(0) − V` is a nonnegative multiple of `v₁(0)`
and `V − C(γ)` a nonnegative multiple of `v₂(γ)`.

**Lemma 17.5.1.** For a smooth cap `d`, the curve consisting of the half-line
`{z₂ = −1/2, z₁ ≤ C(0)₁}`, the arc `C`, the segments `[C(γ), V]` and `[V, A(0)]`, the arc `A`,
and the half-line `{z₂ = 1/2, z₁ ≤ A(γ)₁}` bounds a cap `K_d` of full height with data `d`, and
`Q_II(K_d) = Q(d)`.

## Proof outline

* `K_d` is the intersection of `H` with the supporting half-planes at the points of the two
  arcs (`capD`). Along each piece of the curve the projection on `e₁(t)` or `e₂(t)` is monotone
  where the tangent turns toward or away from that normal; with `ρ₁, ρ₂ ≥ 0` and the two tip
  conditions this puts the whole curve in `K_d` (`halfplanes_of_mem_rightBdry`). Since
  `e₁(t) · A(t) = a(t)` and `e₂(t) · C(t) = b(t)`, the data of `K_d` are `d`.
* A point of the curve with a supporting line whose normal points to the right is the rightmost
  point of `K_d` at its height. At the two ends `C(0)` and `A(γ)` the normals are vertical, and
  the claim follows from the neighboring supporting lines by a limit.
* The heights along the curve are nondecreasing, so the change of variables `h = z₂` holds on
  each piece (`change_of_variables`) and `∫ x_K dh` is the sum of `∫ z₁ dz₂` over the pieces.
  On a closed curve `J = ∮ z₁ dz₂`, and the horizontal joins contribute zero (`QII_capD`).

## Conventions

* `π/2 < θ < π`, the range of Chapter 17. (At `θ = π/2` the formula for `V` divides by
  `c = cos θ = 0`.)
* As in Lemma 17.5.2 (`Ch17Lem1752.lean`), the data are `C²` on all of `ℝ` (`ContDiff ℝ 2`)
  rather than on `[0, γ]`. Every object in the statement depends only on the values of `a, b`
  and their first two derivatives on `[0, γ]`.
* "The curve bounds `K_d`" is stated in `lem1751` as: `K_d` is the part of `H` weakly to the
  left of its right boundary `x_{K_d}`; every height in `[−1/2, 1/2]` is the height of a point
  of the curve `C ∪ [C(γ), V] ∪ [V, A(0)] ∪ A`, and each such point is the rightmost point of
  `K_d` at its height; the bottom and top edges of `K_d` are the two half-lines; and the whole
  curve lies on the boundary of `K_d`.

## Main results

* `AngledSofa.Obtuse.Lem1751.lem1751`: **Lemma 17.5.1**.
* `AngledSofa.Obtuse.Lem1751.QII_capD`: `Q_II(K_d) = Q(d)`.
* `AngledSofa.Obtuse.Lem1751.isCapII_capD`, `isFullHeight_capD`, `dataA_capD`,
  `dataB_capD`: `K_d` is a cap of full height with data `d`.
* `AngledSofa.Obtuse.Lem1751.capD_eq`, `xK_rightBdry`, `exists_rightBdry`,
  `capD_inter_lower`, `capD_inter_upper`, `curve_subset_frontier`: the curve bounds `K_d`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AngledSofa.Obtuse.Lem1751

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace

/-! ## Definitions -/

variable (θ : ℝ) (a b : ℝ → ℝ)

/-- The inner corner `q = y − w` of data `d = (a, b)` (Section 17.5.1). -/
def qH (t : ℝ) : ℝ² := Tip.yH θ a b t - wII θ t

/-- The tip `V = ((a(0) + b(γ))/(2s), (b(γ) − a(0))/(2c))`, the intersection of the lines
`{e₁(0) · z = a(0)}` and `{e₂(γ) · z = b(γ)}` (Section 17.5.1). -/
def tipV : ℝ² := !₂[(a 0 + b (π - θ)) / (2 * sin θ), (b (π - θ) - a 0) / (2 * cos θ)]

/-- **The signed area `Q(d)`** (17.13): the signed area `J(Γ_d)` of the closed curve
`q (t : 0 → γ) → C(0) → C (t : 0 → γ) → V → A(0) → A (t : 0 → γ) → q(0)`, with straight
joins between the pieces. -/
def Qd : ℝ :=
  curveJ (qH θ a b) 0 (π - θ) + curveJ (Tip.CH b) 0 (π - θ) + curveJ (Tip.AH θ a) 0 (π - θ) +
    (1 / 2) * (cross (qH θ a b (π - θ)) (Tip.CH b 0) + cross (Tip.CH b (π - θ)) (tipV θ a b) +
      cross (tipV θ a b) (Tip.AH θ a 0) + cross (Tip.AH θ a (π - θ)) (qH θ a b 0))

/-- **A smooth cap** (Section 17.5.1): `d = (a, b) ∈ H₁` (so `a(γ) = b(0) = 1/2`) with
`ρ₁ = a + a″ ≥ 0`, `ρ₂ = b + b″ ≥ 0` on `[0, γ]`, such that `A(0) − V` is a nonnegative multiple
of `v₁(0)` and `V − C(γ)` a nonnegative multiple of `v₂(γ)`. The data are taken `C²` on all of
`ℝ`, as in Lemma 17.5.2. -/
structure IsSmoothCap : Prop where
  contDiff_a : ContDiff ℝ 2 a
  contDiff_b : ContDiff ℝ 2 b
  a_gamma : a (π - θ) = 1 / 2
  b_zero : b 0 = 1 / 2
  rho1 : ∀ t ∈ Icc 0 (π - θ), 0 ≤ a t + deriv (deriv a) t
  rho2 : ∀ t ∈ Icc 0 (π - θ), 0 ≤ b t + deriv (deriv b) t
  tipA : ∃ l : ℝ, 0 ≤ l ∧ Tip.AH θ a 0 - tipV θ a b = l • v1 θ 0
  tipC : ∃ m : ℝ, 0 ≤ m ∧ tipV θ a b - Tip.CH b (π - θ) = m • v2 (π - θ)

/-- The cap `K_d = H ∩ ⋂_t {e₁(t) · z ≤ a(t), e₂(t) · z ≤ b(t)}`: the intersection of `H` with
the supporting half-planes at the points of the two arcs (proof of Lemma 17.5.1). -/
def capD : Set ℝ² :=
  Hc ∩ ⋂ t ∈ Icc 0 (π - θ), {z | ⟪z, e1 θ t⟫ ≤ a t ∧ ⟪z, e2 t⟫ ≤ b t}

/-- The right boundary of `K_d`: the arc `C`, the segments `[C(γ), V]`, `[V, A(0)]` and the
arc `A`. -/
def rightBdry : Set ℝ² :=
  Tip.CH b '' Icc 0 (π - θ) ∪ segment ℝ (Tip.CH b (π - θ)) (tipV θ a b) ∪
    segment ℝ (tipV θ a b) (Tip.AH θ a 0) ∪ Tip.AH θ a '' Icc 0 (π - θ)

/-- The lower half-line `{z₂ = −1/2, z₁ ≤ C(0)₁}`. -/
def lowerRay : Set ℝ² := {z | z 1 = -(1 / 2) ∧ z 0 ≤ Tip.CH b 0 0}

/-- The upper half-line `{z₂ = 1/2, z₁ ≤ A(γ)₁}`. -/
def upperRay : Set ℝ² := {z | z 1 = 1 / 2 ∧ z 0 ≤ Tip.AH θ a (π - θ) 0}

/-! ## Trigonometry of the frame -/

theorem inner_v2_e2' (u t : ℝ) : ⟪v2 u, e2 t⟫ = sin (t - u) := by
  rw [inner_eq]; simp only [v2, u_coord_zero, u_coord_one, e2_zero, e2_one]; rw [sin_sub]; ring

theorem inner_v2_e1' (θ u t : ℝ) : ⟪v2 u, e1 θ t⟫ = sin (θ + t - u) := by
  rw [inner_eq]; simp only [v2, u_coord_zero, u_coord_one, e1_zero, e1_one]; rw [sin_sub]; ring

theorem inner_v1_e1' (θ u t : ℝ) : ⟪v1 θ u, e1 θ t⟫ = sin (t - u) := by
  rw [inner_eq]; simp only [v1, u_coord_zero, u_coord_one, e1_zero, e1_one]
  rw [show t - u = (θ + t) - (θ + u) by ring, sin_sub]; ring

theorem inner_v1_e2' (θ u t : ℝ) : ⟪v1 θ u, e2 t⟫ = -sin (θ + u - t) := by
  rw [inner_eq]; simp only [v1, u_coord_zero, u_coord_one, e2_zero, e2_one]; rw [sin_sub]; ring

theorem inner_e2_e2' (t : ℝ) : ⟪e2 t, e2 t⟫ = 1 := inner_e2_self t

theorem DCH_eq {b : ℝ → ℝ} (t : ℝ) :
    Tip.DCH b t = (b t + deriv (deriv b) t) • v2 t := by
  simp only [Tip.DCH, Tip.DCv]; module

theorem DAH_eq {θ : ℝ} {a : ℝ → ℝ} (t : ℝ) :
    Tip.DAH θ a t = (a t + deriv (deriv a) t) • v1 θ t := by
  simp only [Tip.DAH, Tip.DAv]; module


/-! ## Regularity of the arcs -/

section Arcs

variable {θ : ℝ} {a b : ℝ → ℝ}

theorem sin_sub_nonneg' {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ))
    (hθ : 0 < θ) (h : u ≤ t) : 0 ≤ sin (t - u) :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [ht.2, hu.1])

theorem sin_sub_nonpos' {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ))
    (hθ : 0 < θ) (h : t ≤ u) : sin (t - u) ≤ 0 := by
  rw [show t - u = -(u - t) by ring, sin_neg, neg_nonpos]
  exact sin_sub_nonneg' hu ht hθ h

theorem sin_theta_add_sub_nonneg {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ))
    (hθ : π / 2 < θ) : 0 ≤ sin (θ + t - u) :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, hu.2]) (by linarith [ht.2, hu.1])

theorem hasDerivAt_C (hb : ContDiff ℝ 2 b) (t : ℝ) :
    HasDerivAt (Tip.CH b) ((b t + deriv (deriv b) t) • v2 t) t := by
  have h := Tip.hasDerivAt_CH (hb.differentiable (by norm_num))
    ((show ContDiff ℝ 1 (deriv b) from hb.deriv').differentiable (by norm_num)) t
  rwa [DCH_eq] at h

theorem hasDerivAt_A (ha : ContDiff ℝ 2 a) (t : ℝ) :
    HasDerivAt (Tip.AH θ a) ((a t + deriv (deriv a) t) • v1 θ t) t := by
  have h := Tip.hasDerivAt_AH (θ := θ) (ha.differentiable (by norm_num))
    ((show ContDiff ℝ 1 (deriv a) from ha.deriv').differentiable (by norm_num)) t
  rwa [DAH_eq] at h

theorem continuous_C (hb : ContDiff ℝ 2 b) : Continuous (Tip.CH b) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_C hb t).continuousAt

theorem continuous_A (ha : ContDiff ℝ 2 a) : Continuous (Tip.AH θ a) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_A ha t).continuousAt

theorem hasDerivAt_inner_C (hb : ContDiff ℝ 2 b) (n : ℝ²) (t : ℝ) :
    HasDerivAt (fun u => ⟪Tip.CH b u, n⟫) ((b t + deriv (deriv b) t) * ⟪v2 t, n⟫) t := by
  have h := (hasDerivAt_C hb t).inner ℝ (hasDerivAt_const t n)
  simpa [real_inner_smul_left] using h

theorem hasDerivAt_inner_A (ha : ContDiff ℝ 2 a) (n : ℝ²) (t : ℝ) :
    HasDerivAt (fun u => ⟪Tip.AH θ a u, n⟫) ((a t + deriv (deriv a) t) * ⟪v1 θ t, n⟫) t := by
  have h := (hasDerivAt_A (θ := θ) ha t).inner ℝ (hasDerivAt_const t n)
  simpa [real_inner_smul_left] using h

/-- Along the arc `C`, the projection on `n` is monotone where `v₂ · n ≥ 0`. -/
theorem monotoneOn_inner_C (hb : ContDiff ℝ 2 b)
    (hρ : ∀ t ∈ Icc 0 (π - θ), 0 ≤ b t + deriv (deriv b) t) {n : ℝ²} {α β : ℝ}
    (hαβ : Icc α β ⊆ Icc 0 (π - θ)) (hn : ∀ u ∈ Ioo α β, 0 ≤ ⟪v2 u, n⟫) :
    MonotoneOn (fun u => ⟪Tip.CH b u, n⟫) (Icc α β) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc α β)
    (fun u _ => (hasDerivAt_inner_C hb n u).continuousAt.continuousWithinAt)
    (fun u _ => (hasDerivAt_inner_C hb n u).hasDerivWithinAt) ?_
  rw [interior_Icc]
  exact fun u hu => mul_nonneg (hρ u (hαβ (Ioo_subset_Icc_self hu))) (hn u hu)

theorem antitoneOn_inner_C (hb : ContDiff ℝ 2 b)
    (hρ : ∀ t ∈ Icc 0 (π - θ), 0 ≤ b t + deriv (deriv b) t) {n : ℝ²} {α β : ℝ}
    (hαβ : Icc α β ⊆ Icc 0 (π - θ)) (hn : ∀ u ∈ Ioo α β, ⟪v2 u, n⟫ ≤ 0) :
    AntitoneOn (fun u => ⟪Tip.CH b u, n⟫) (Icc α β) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc α β)
    (fun u _ => (hasDerivAt_inner_C hb n u).continuousAt.continuousWithinAt)
    (fun u _ => (hasDerivAt_inner_C hb n u).hasDerivWithinAt) ?_
  rw [interior_Icc]
  exact fun u hu => mul_nonpos_of_nonneg_of_nonpos (hρ u (hαβ (Ioo_subset_Icc_self hu))) (hn u hu)

theorem monotoneOn_inner_A (ha : ContDiff ℝ 2 a)
    (hρ : ∀ t ∈ Icc 0 (π - θ), 0 ≤ a t + deriv (deriv a) t) {n : ℝ²} {α β : ℝ}
    (hαβ : Icc α β ⊆ Icc 0 (π - θ)) (hn : ∀ u ∈ Ioo α β, 0 ≤ ⟪v1 θ u, n⟫) :
    MonotoneOn (fun u => ⟪Tip.AH θ a u, n⟫) (Icc α β) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc α β)
    (fun u _ => (hasDerivAt_inner_A ha n u).continuousAt.continuousWithinAt)
    (fun u _ => (hasDerivAt_inner_A ha n u).hasDerivWithinAt) ?_
  rw [interior_Icc]
  exact fun u hu => mul_nonneg (hρ u (hαβ (Ioo_subset_Icc_self hu))) (hn u hu)

theorem antitoneOn_inner_A (ha : ContDiff ℝ 2 a)
    (hρ : ∀ t ∈ Icc 0 (π - θ), 0 ≤ a t + deriv (deriv a) t) {n : ℝ²} {α β : ℝ}
    (hαβ : Icc α β ⊆ Icc 0 (π - θ)) (hn : ∀ u ∈ Ioo α β, ⟪v1 θ u, n⟫ ≤ 0) :
    AntitoneOn (fun u => ⟪Tip.AH θ a u, n⟫) (Icc α β) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc α β)
    (fun u _ => (hasDerivAt_inner_A ha n u).continuousAt.continuousWithinAt)
    (fun u _ => (hasDerivAt_inner_A ha n u).hasDerivWithinAt) ?_
  rw [interior_Icc]
  exact fun u hu => mul_nonpos_of_nonneg_of_nonpos (hρ u (hαβ (Ioo_subset_Icc_self hu))) (hn u hu)

/-- `e₂ · C = b`. -/
theorem inner_C_e2 (b : ℝ → ℝ) (t : ℝ) : ⟪Tip.CH b t, e2 t⟫ = b t := by
  simp only [Tip.CH, Tip.Cv, inner_add_left, real_inner_smul_left, inner_e2_self, inner_v2_e2]
  ring

/-- `e₁ · A = a`. -/
theorem inner_A_e1 (θ : ℝ) (a : ℝ → ℝ) (t : ℝ) : ⟪Tip.AH θ a t, e1 θ t⟫ = a t := by
  simp only [Tip.AH, Tip.Av, inner_add_left, real_inner_smul_left, inner_e1_self, inner_v1_e1]
  ring

end Arcs


/-! ## The support inequalities -/

theorem convex_inner_le (n : ℝ²) (c : ℝ) : Convex ℝ {z : ℝ² | ⟪z, n⟫ ≤ c} := by
  have : {z : ℝ² | ⟪z, n⟫ ≤ c} = {z | (innerSL ℝ n) z ≤ c} := by
    ext z; simp [real_inner_comm]
  rw [this]
  exact convex_halfSpace_le (innerSL ℝ n).toLinearMap.isLinear c

section Support

variable {θ : ℝ} {a b : ℝ → ℝ} (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hd : IsSmoothCap θ a b)
include hθ0 hθ1 hd

theorem inner_C_le_e2 {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    ⟪Tip.CH b u, e2 t⟫ ≤ b t := by
  have hθ : 0 < θ := by linarith [pi_pos]
  rw [← inner_C_e2 b t]
  rcases le_total u t with h | h
  · refine monotoneOn_inner_C hd.contDiff_b hd.rho2 (Icc_subset_Icc_right ht.2) (fun w hw => ?_)
      ⟨hu.1, h⟩ ⟨ht.1, le_rfl⟩ h
    rw [inner_v2_e2']
    exact sin_sub_nonneg' ht ⟨hw.1.le, hw.2.le.trans ht.2⟩ hθ hw.2.le
  · refine antitoneOn_inner_C hd.contDiff_b hd.rho2 (Icc_subset_Icc_left ht.1) (fun w hw => ?_)
      ⟨le_rfl, ht.2⟩ ⟨h, hu.2⟩ h
    rw [inner_v2_e2']
    exact sin_sub_nonpos' ht ⟨ht.1.trans hw.1.le, hw.2.le⟩ hθ hw.1.le

theorem inner_C_le_e1 {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    ⟪Tip.CH b u, e1 θ t⟫ ≤ ⟪Tip.CH b (π - θ), e1 θ t⟫ := by
  refine monotoneOn_inner_C hd.contDiff_b hd.rho2 subset_rfl (fun w hw => ?_)
    hu ⟨by linarith [ht.1, ht.2], le_rfl⟩ hu.2
  rw [inner_v2_e1']
  exact sin_theta_add_sub_nonneg ht (Ioo_subset_Icc_self hw) hθ0

theorem inner_A_le_e1 {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    ⟪Tip.AH θ a u, e1 θ t⟫ ≤ a t := by
  have hθ : 0 < θ := by linarith [pi_pos]
  rw [← inner_A_e1 θ a t]
  rcases le_total u t with h | h
  · refine monotoneOn_inner_A hd.contDiff_a hd.rho1 (Icc_subset_Icc_right ht.2) (fun w hw => ?_)
      ⟨hu.1, h⟩ ⟨ht.1, le_rfl⟩ h
    rw [inner_v1_e1']
    exact sin_sub_nonneg' ht ⟨hw.1.le, hw.2.le.trans ht.2⟩ hθ hw.2.le
  · refine antitoneOn_inner_A hd.contDiff_a hd.rho1 (Icc_subset_Icc_left ht.1) (fun w hw => ?_)
      ⟨le_rfl, ht.2⟩ ⟨h, hu.2⟩ h
    rw [inner_v1_e1']
    exact sin_sub_nonpos' ht ⟨ht.1.trans hw.1.le, hw.2.le⟩ hθ hw.1.le

theorem inner_A_le_e2 {t u : ℝ} (ht : t ∈ Icc 0 (π - θ)) (hu : u ∈ Icc 0 (π - θ)) :
    ⟪Tip.AH θ a u, e2 t⟫ ≤ ⟪Tip.AH θ a 0, e2 t⟫ := by
  refine antitoneOn_inner_A hd.contDiff_a hd.rho1 subset_rfl (fun w hw => ?_)
    ⟨le_rfl, by linarith [ht.1, ht.2]⟩ hu hu.1
  rw [inner_v1_e2', neg_nonpos]
  exact sin_theta_add_sub_nonneg (Ioo_subset_Icc_self hw) ht hθ0

theorem inner_V_le_e1 {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) : ⟪tipV θ a b, e1 θ t⟫ ≤ a t := by
  have hθ : 0 < θ := by linarith [pi_pos]
  obtain ⟨l, hl, hA⟩ := hd.tipA
  have e : tipV θ a b = Tip.AH θ a 0 - l • v1 θ 0 := by rw [← hA]; abel
  have h0 : (0 : ℝ) ∈ Icc 0 (π - θ) := ⟨le_rfl, by linarith⟩
  rw [e, inner_sub_left, real_inner_smul_left, inner_v1_e1']
  have := sin_sub_nonneg' ht h0 hθ ht.1
  have := inner_A_le_e1 hθ0 hθ1 hd ht h0
  nlinarith

theorem inner_V_le_e2 {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) : ⟪tipV θ a b, e2 t⟫ ≤ b t := by
  have hθ : 0 < θ := by linarith [pi_pos]
  obtain ⟨m, hm, hC⟩ := hd.tipC
  have e : tipV θ a b = Tip.CH b (π - θ) + m • v2 (π - θ) := by rw [← hC]; abel
  have hγ : π - θ ∈ Icc 0 (π - θ) := ⟨by linarith, le_rfl⟩
  rw [e, inner_add_left, real_inner_smul_left, inner_v2_e2']
  have := sin_sub_nonpos' ht hγ hθ ht.2
  have := inner_C_le_e2 hθ0 hθ1 hd ht hγ
  nlinarith

theorem inner_A0_le_e2 {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) : ⟪Tip.AH θ a 0, e2 t⟫ ≤ b t := by
  obtain ⟨l, hl, hA⟩ := hd.tipA
  have e : Tip.AH θ a 0 = tipV θ a b + l • v1 θ 0 := by rw [← hA]; abel
  have h0 : (0 : ℝ) ∈ Icc 0 (π - θ) := ⟨le_rfl, by linarith⟩
  rw [e, inner_add_left, real_inner_smul_left, inner_v1_e2']
  have := sin_theta_add_sub_nonneg h0 ht hθ0
  have := inner_V_le_e2 hθ0 hθ1 hd ht
  nlinarith

theorem inner_Cγ_le_e1 {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    ⟪Tip.CH b (π - θ), e1 θ t⟫ ≤ a t := by
  obtain ⟨m, hm, hC⟩ := hd.tipC
  have e : Tip.CH b (π - θ) = tipV θ a b - m • v2 (π - θ) := by rw [← hC]; abel
  have hγ : π - θ ∈ Icc 0 (π - θ) := ⟨by linarith, le_rfl⟩
  rw [e, inner_sub_left, real_inner_smul_left, inner_v2_e1']
  have := sin_theta_add_sub_nonneg ht hγ hθ0
  have := inner_V_le_e1 hθ0 hθ1 hd ht
  nlinarith

/-- Every point of the right boundary satisfies the defining inequalities of `K_d`. -/
theorem halfplanes_of_mem_rightBdry {z : ℝ²} (hz : z ∈ rightBdry θ a b) {t : ℝ}
    (ht : t ∈ Icc 0 (π - θ)) : ⟪z, e1 θ t⟫ ≤ a t ∧ ⟪z, e2 t⟫ ≤ b t := by
  have hγ : π - θ ∈ Icc 0 (π - θ) := ⟨by linarith, le_rfl⟩
  have hconv : Convex ℝ {z : ℝ² | ⟪z, e1 θ t⟫ ≤ a t ∧ ⟪z, e2 t⟫ ≤ b t} := by
    exact (convex_inner_le _ _).inter (convex_inner_le _ _)
  have hCγ : Tip.CH b (π - θ) ∈ {z : ℝ² | ⟪z, e1 θ t⟫ ≤ a t ∧ ⟪z, e2 t⟫ ≤ b t} :=
    ⟨inner_Cγ_le_e1 hθ0 hθ1 hd ht, inner_C_le_e2 hθ0 hθ1 hd ht hγ⟩
  have hV : tipV θ a b ∈ {z : ℝ² | ⟪z, e1 θ t⟫ ≤ a t ∧ ⟪z, e2 t⟫ ≤ b t} :=
    ⟨inner_V_le_e1 hθ0 hθ1 hd ht, inner_V_le_e2 hθ0 hθ1 hd ht⟩
  have hA0 : Tip.AH θ a 0 ∈ {z : ℝ² | ⟪z, e1 θ t⟫ ≤ a t ∧ ⟪z, e2 t⟫ ≤ b t} :=
    ⟨inner_A_le_e1 hθ0 hθ1 hd ht ⟨le_rfl, hγ.1⟩, inner_A0_le_e2 hθ0 hθ1 hd ht⟩
  rcases hz with ((⟨u, hu, rfl⟩ | hz) | hz) | ⟨u, hu, rfl⟩
  · exact ⟨(inner_C_le_e1 hθ0 hθ1 hd ht hu).trans hCγ.1, inner_C_le_e2 hθ0 hθ1 hd ht hu⟩
  · exact hconv.segment_subset hCγ hV hz
  · exact hconv.segment_subset hV hA0 hz
  · exact ⟨inner_A_le_e1 hθ0 hθ1 hd ht hu,
      (inner_A_le_e2 hθ0 hθ1 hd ht hu).trans (inner_A0_le_e2 hθ0 hθ1 hd ht)⟩

end Support


/-! ## The cap `K_d` -/

theorem isClosed_inner_le (n : ℝ²) (c : ℝ) : IsClosed {z : ℝ² | ⟪z, n⟫ ≤ c} :=
  isClosed_le (by fun_prop) continuous_const

theorem convex_Hc : Convex ℝ Hc := by
  rw [Hc_eq]; exact (convex_inner_le _ _).inter (convex_inner_le _ _)

theorem isClosed_Hc : IsClosed Hc := by
  rw [Hc_eq]; exact (isClosed_inner_le _ _).inter (isClosed_inner_le _ _)

theorem convex_capD (θ : ℝ) (a b : ℝ → ℝ) : Convex ℝ (capD θ a b) :=
  convex_Hc.inter (convex_iInter₂ fun t _ =>
    (convex_inner_le (e1 θ t) (a t)).inter (convex_inner_le (e2 t) (b t)))

theorem isClosed_capD (θ : ℝ) (a b : ℝ → ℝ) : IsClosed (capD θ a b) :=
  isClosed_Hc.inter (isClosed_biInter fun t _ =>
    (isClosed_inner_le (e1 θ t) (a t)).inter (isClosed_inner_le (e2 t) (b t)))

theorem capD_halfplanes {θ : ℝ} {a b : ℝ → ℝ} {z : ℝ²} (hz : z ∈ capD θ a b) {t : ℝ}
    (ht : t ∈ Icc 0 (π - θ)) : ⟪z, e1 θ t⟫ ≤ a t ∧ ⟪z, e2 t⟫ ≤ b t :=
  mem_iInter₂.1 hz.2 t ht

/-- The unit vector `(0, 1)`. -/
def ey : ℝ² := !₂[0, 1]

theorem inner_ey (z : ℝ²) : ⟪z, ey⟫ = z 1 := by simp [inner_eq, ey]

theorem inner_v2_ey (u : ℝ) : ⟪v2 u, ey⟫ = sin u := by
  rw [inner_ey]; simp [v2]

theorem inner_v1_ey (θ u : ℝ) : ⟪v1 θ u, ey⟫ = sin (θ + u) := by
  rw [inner_ey]; simp [v1]

section Heights

variable {θ : ℝ} {a b : ℝ → ℝ} (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hd : IsSmoothCap θ a b)
include hθ0 hθ1 hd

theorem C_zero_one : Tip.CH b 0 1 = -(1 / 2) := by
  simp [Tip.CH, Tip.Cv, v2, hd.b_zero]

theorem A_gamma_one : Tip.AH θ a (π - θ) 1 = 1 / 2 := by
  simp [Tip.AH, Tip.Av, v1, hd.a_gamma]

theorem C_one_le {u : ℝ} (hu : u ∈ Icc 0 (π - θ)) :
    -(1 / 2) ≤ Tip.CH b u 1 ∧ Tip.CH b u 1 ≤ Tip.CH b (π - θ) 1 := by
  have hm := monotoneOn_inner_C hd.contDiff_b hd.rho2 (n := ey) subset_rfl (fun w hw => by
    rw [inner_v2_ey]
    exact sin_nonneg_of_nonneg_of_le_pi hw.1.le (by linarith [hw.2, pi_pos]))
  have hγ : π - θ ∈ Icc 0 (π - θ) := ⟨by linarith, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc 0 (π - θ) := ⟨le_rfl, by linarith⟩
  have h1 := hm h0 hu hu.1
  have h2 := hm hu hγ hu.2
  simp only [inner_ey] at h1 h2
  rw [C_zero_one hθ0 hθ1 hd] at h1
  exact ⟨h1, h2⟩

theorem A_one_le {u : ℝ} (hu : u ∈ Icc 0 (π - θ)) :
    Tip.AH θ a 0 1 ≤ Tip.AH θ a u 1 ∧ Tip.AH θ a u 1 ≤ 1 / 2 := by
  have hm := monotoneOn_inner_A hd.contDiff_a hd.rho1 (n := ey) subset_rfl (fun w hw => by
    rw [inner_v1_ey]
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith [hw.1]) (by linarith [hw.2]))
  have hγ : π - θ ∈ Icc 0 (π - θ) := ⟨by linarith, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc 0 (π - θ) := ⟨le_rfl, by linarith⟩
  have h1 := hm h0 hu hu.1
  have h2 := hm hu hγ hu.2
  simp only [inner_ey] at h1 h2
  rw [A_gamma_one hθ0 hθ1 hd] at h2
  exact ⟨h1, h2⟩

theorem V_one_le :
    Tip.CH b (π - θ) 1 ≤ tipV θ a b 1 ∧ tipV θ a b 1 ≤ Tip.AH θ a 0 1 := by
  obtain ⟨l, hl, hA⟩ := hd.tipA
  obtain ⟨m, hm, hC⟩ := hd.tipC
  have eA : Tip.AH θ a 0 = tipV θ a b + l • v1 θ 0 := by rw [← hA]; abel
  have eV : tipV θ a b = Tip.CH b (π - θ) + m • v2 (π - θ) := by rw [← hC]; abel
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ1
  have hs' : 0 < sin (π - θ) := by rw [sin_pi_sub]; exact hs
  constructor
  · rw [eV]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v2, u_coord_one]
    nlinarith
  · rw [eA]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v1, u_coord_one, add_zero]
    nlinarith

theorem C_mem_capD {u : ℝ} (hu : u ∈ Icc 0 (π - θ)) : Tip.CH b u ∈ capD θ a b := by
  have h := C_one_le hθ0 hθ1 hd hu
  have hV := V_one_le hθ0 hθ1 hd
  have hA := A_one_le hθ0 hθ1 hd (u := 0) ⟨le_rfl, by linarith⟩
  refine ⟨⟨h.1, by linarith⟩, mem_iInter₂.2 fun t ht => ?_⟩
  exact halfplanes_of_mem_rightBdry hθ0 hθ1 hd (Or.inl (Or.inl (Or.inl ⟨u, hu, rfl⟩))) ht

theorem A_mem_capD {u : ℝ} (hu : u ∈ Icc 0 (π - θ)) : Tip.AH θ a u ∈ capD θ a b := by
  have h := A_one_le hθ0 hθ1 hd hu
  have hV := V_one_le hθ0 hθ1 hd
  have hC := C_one_le hθ0 hθ1 hd (u := π - θ) ⟨by linarith, le_rfl⟩
  refine ⟨⟨by linarith, h.2⟩, mem_iInter₂.2 fun t ht => ?_⟩
  exact halfplanes_of_mem_rightBdry hθ0 hθ1 hd (Or.inr ⟨u, hu, rfl⟩) ht

theorem V_mem_capD : tipV θ a b ∈ capD θ a b := by
  have hV := V_one_le hθ0 hθ1 hd
  have hA := A_one_le hθ0 hθ1 hd (u := 0) ⟨le_rfl, by linarith⟩
  have hC := C_one_le hθ0 hθ1 hd (u := π - θ) ⟨by linarith, le_rfl⟩
  refine ⟨⟨by linarith, by linarith⟩, mem_iInter₂.2 fun t ht => ?_⟩
  exact halfplanes_of_mem_rightBdry hθ0 hθ1 hd
    (Or.inl (Or.inl (Or.inr (right_mem_segment ℝ _ _)))) ht

/-- The curve lies in `K_d`. -/
theorem rightBdry_subset_capD : rightBdry θ a b ⊆ capD θ a b := by
  have hγ : π - θ ∈ Icc 0 (π - θ) := ⟨by linarith, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc 0 (π - θ) := ⟨le_rfl, by linarith⟩
  rintro z (((⟨u, hu, rfl⟩ | hz) | hz) | ⟨u, hu, rfl⟩)
  · exact C_mem_capD hθ0 hθ1 hd hu
  · exact (convex_capD θ a b).segment_subset (C_mem_capD hθ0 hθ1 hd hγ)
      (V_mem_capD hθ0 hθ1 hd) hz
  · exact (convex_capD θ a b).segment_subset (V_mem_capD hθ0 hθ1 hd)
      (A_mem_capD hθ0 hθ1 hd h0) hz
  · exact A_mem_capD hθ0 hθ1 hd hu

/-- The support values of `K_d` are `a`. -/
theorem dataA_capD {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) : dataA (capD θ a b) θ t = a t := by
  refine IsGreatest.csSup_eq ⟨⟨_, A_mem_capD hθ0 hθ1 hd ht, inner_A_e1 θ a t⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (capD_halfplanes hz ht).1

/-- The support values of `K_d` are `b`. -/
theorem dataB_capD {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) : dataB (capD θ a b) t = b t := by
  refine IsGreatest.csSup_eq ⟨⟨_, C_mem_capD hθ0 hθ1 hd ht, inner_C_e2 b t⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (capD_halfplanes hz ht).2

theorem capII_capD : capII θ (capD θ a b) = capD θ a b := by
  unfold capII
  conv_rhs => rw [capD]
  congr 1
  refine iInter₂_congr fun t ht => ?_
  rw [dataA_capD hθ0 hθ1 hd ht, dataB_capD hθ0 hθ1 hd ht]

/-- `K_d` is a cap (Definition 17.1.2). -/
theorem isCapII_capD : IsCapII θ (capD θ a b) where
  isClosed := isClosed_capD θ a b
  convex := convex_capD θ a b
  nonempty := ⟨_, V_mem_capD hθ0 hθ1 hd⟩
  subset := inter_subset_left
  bddAbove := by
    have := bddAbove_capII (θ := θ) (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ1)
      (by linarith) (capD θ a b)
    rwa [capII_capD hθ0 hθ1 hd] at this
  eq_capII := (capII_capD hθ0 hθ1 hd).symm

/-- `K_d` has full height. -/
theorem isFullHeight_capD : IsFullHeight (capD θ a b) :=
  ⟨⟨_, A_mem_capD hθ0 hθ1 hd ⟨by linarith, le_rfl⟩, A_gamma_one hθ0 hθ1 hd⟩,
    ⟨_, C_mem_capD hθ0 hθ1 hd ⟨le_rfl, by linarith⟩, C_zero_one hθ0 hθ1 hd⟩⟩

end Heights


/-! ## The right boundary -/

theorem eta2 (P : ℝ²) : !₂[P 0, P 1] = P := by
  ext i; fin_cases i <;> simp

theorem inner_mk (x h : ℝ) (n : ℝ²) : ⟪!₂[x, h], n⟫ = x * n 0 + h * n 1 := by
  simp [inner_eq]

/-- A point of `K` supported by a line whose normal points to the right is the rightmost point
of `K` at its height. -/
theorem isGreatest_of_normal {K : Set ℝ²} {P n : ℝ²} (hP : P ∈ K) (hn : 0 < n 0)
    (h : ∀ z ∈ K, ⟪z, n⟫ ≤ ⟪P, n⟫) : IsGreatest {x | !₂[x, P 1] ∈ K} (P 0) := by
  refine ⟨by simpa [eta2] using hP, fun x hx => ?_⟩
  have := h _ hx
  have e : ⟪P, n⟫ = P 0 * n 0 + P 1 * n 1 := inner_eq _ _
  rw [inner_mk, e] at this
  nlinarith

theorem inner_segment_eq {P Q n : ℝ²} {β : ℝ} (hP : ⟪P, n⟫ = β) (hQ : ⟪Q, n⟫ = β) {z : ℝ²}
    (hz : z ∈ segment ℝ P Q) : ⟪z, n⟫ = β := by
  rw [segment_eq_image'] at hz
  obtain ⟨r, -, rfl⟩ := hz
  rw [inner_add_left, real_inner_smul_left, inner_sub_left, hP, hQ]; ring

section Right

variable {θ : ℝ} {a b : ℝ → ℝ} (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hd : IsSmoothCap θ a b)
include hθ0 hθ1 hd

theorem inner_V_e1_zero : ⟪tipV θ a b, e1 θ 0⟫ = a 0 := by
  obtain ⟨l, hl, hA⟩ := hd.tipA
  have e : tipV θ a b = Tip.AH θ a 0 - l • v1 θ 0 := by rw [← hA]; abel
  rw [e, inner_sub_left, real_inner_smul_left, inner_v1_e1, inner_A_e1]; ring

theorem inner_V_e2_gamma : ⟪tipV θ a b, e2 (π - θ)⟫ = b (π - θ) := by
  obtain ⟨m, hm, hC⟩ := hd.tipC
  have e : tipV θ a b = Tip.CH b (π - θ) + m • v2 (π - θ) := by rw [← hC]; abel
  rw [e, inner_add_left, real_inner_smul_left, inner_v2_e2, inner_C_e2]; ring

/-- Every point of the right boundary is the rightmost point of `K_d` at its height. -/
theorem isGreatest_rightBdry {z : ℝ²} (hz : z ∈ rightBdry θ a b) :
    IsGreatest {x | !₂[x, z 1] ∈ capD θ a b} (z 0) := by
  have hγ0 : 0 < π - θ := by linarith
  have hγ : π - θ ∈ Icc 0 (π - θ) := ⟨hγ0.le, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc 0 (π - θ) := ⟨le_rfl, hγ0.le⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ1
  have hzK := rightBdry_subset_capD hθ0 hθ1 hd hz
  rcases hz with ((⟨u, hu, rfl⟩ | hz) | hz) | ⟨u, hu, rfl⟩
  · rcases hu.1.eq_or_lt with hu0 | hu0
    · -- the lower end `C(0)`: a limit of the supporting lines
      subst hu0
      refine ⟨by simpa [eta2] using hzK, fun x hx => ?_⟩
      have key : ∀ t ∈ Ioo 0 (π - θ), x ≤ Tip.CH b t 0 := by
        intro t ht
        have ht' := Ioo_subset_Icc_self ht
        have h1 := (capD_halfplanes hx ht').2
        rw [← inner_C_e2 b t, inner_mk, ← eta2 (Tip.CH b t), inner_mk] at h1
        simp only [e2_zero, e2_one, C_zero_one hθ0 hθ1 hd] at h1
        have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
        have hct : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos],
          by linarith [ht.2]⟩
        have := (C_one_le hθ0 hθ1 hd ht').1
        nlinarith
      have hT : Filter.Tendsto (fun t => Tip.CH b t 0) (nhdsWithin 0 (Ioi 0))
          (nhds (Tip.CH b 0 0)) :=
        ((Tip.continuous_coord (continuous_C hd.contDiff_b) 0).tendsto 0).mono_left
          nhdsWithin_le_nhds
      exact ge_of_tendsto hT (Filter.mem_of_superset (Ioo_mem_nhdsGT hγ0) key)
    · refine isGreatest_of_normal hzK (n := e2 u) (by
        rw [e2_zero]; exact sin_pos_of_pos_of_lt_pi hu0 (by linarith [hu.2])) fun z hz => ?_
      rw [inner_C_e2]; exact (capD_halfplanes hz hu).2
  · refine isGreatest_of_normal hzK (n := e2 (π - θ)) (by rw [e2_zero, sin_pi_sub]; exact hs)
      fun w hw => ?_
    rw [inner_segment_eq (inner_C_e2 b _) (inner_V_e2_gamma hθ0 hθ1 hd) hz]
    exact (capD_halfplanes hw hγ).2
  · refine isGreatest_of_normal hzK (n := e1 θ 0) (by rw [e1_zero, add_zero]; exact hs)
      fun w hw => ?_
    rw [inner_segment_eq (inner_V_e1_zero hθ0 hθ1 hd) (inner_A_e1 θ a 0) hz]
    exact (capD_halfplanes hw h0).1
  · rcases hu.2.eq_or_lt with hu1 | hu1
    · -- the upper end `A(γ)`: a limit of the supporting lines
      subst hu1
      refine ⟨by simpa [eta2] using hzK, fun x hx => ?_⟩
      have key : ∀ t ∈ Ioo 0 (π - θ), x ≤ Tip.AH θ a t 0 := by
        intro t ht
        have ht' := Ioo_subset_Icc_self ht
        have h1 := (capD_halfplanes hx ht').1
        rw [← inner_A_e1 θ a t, inner_mk, ← eta2 (Tip.AH θ a t), inner_mk] at h1
        simp only [e1_zero, e1_one, A_gamma_one hθ0 hθ1 hd] at h1
        have hst : 0 < sin (θ + t) := sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
          (by linarith [ht.2])
        have hct : cos (θ + t) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1])
          (by linarith [ht.2, pi_pos])
        have := (A_one_le hθ0 hθ1 hd ht').2
        nlinarith
      have hT : Filter.Tendsto (fun t => Tip.AH θ a t 0) (nhdsWithin (π - θ) (Iio (π - θ)))
          (nhds (Tip.AH θ a (π - θ) 0)) :=
        ((Tip.continuous_coord (continuous_A hd.contDiff_a) 0).tendsto _).mono_left
          nhdsWithin_le_nhds
      exact ge_of_tendsto hT (Filter.mem_of_superset (Ioo_mem_nhdsLT hγ0) key)
    · refine isGreatest_of_normal hzK (n := e1 θ u) (by
        rw [e1_zero]; exact sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith))
        fun z hz => ?_
      rw [inner_A_e1]; exact (capD_halfplanes hz hu).1

/-- On the right boundary, `x_{K_d}(z₂) = z₁`. -/
theorem xK_rightBdry {z : ℝ²} (hz : z ∈ rightBdry θ a b) : xK (capD θ a b) (z 1) = z 0 :=
  (isGreatest_rightBdry hθ0 hθ1 hd hz).csSup_eq

/-- The right boundary covers every height in `[−1/2, 1/2]`. -/
theorem exists_rightBdry {h : ℝ} (hh : h ∈ Icc (-(1 / 2)) (1 / 2)) :
    ∃ z ∈ rightBdry θ a b, z 1 = h := by
  have hγ0 : 0 < π - θ := by linarith
  have hV := V_one_le hθ0 hθ1 hd
  have cC := Tip.continuous_coord (continuous_C hd.contDiff_b) 1
  have cA := Tip.continuous_coord (continuous_A (θ := θ) hd.contDiff_a) 1
  have seg : ∀ P Q : ℝ², P 1 ≤ h → h ≤ Q 1 → ∃ z ∈ segment ℝ P Q, z 1 = h := by
    intro P Q h1 h2
    have hc : Continuous fun r : ℝ => (P + r • (Q - P)) 1 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; fun_prop
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
      (show h ∈ Icc ((P + (0 : ℝ) • (Q - P)) 1) ((P + (1 : ℝ) • (Q - P)) 1) by simp [h1, h2])
    exact ⟨_, by rw [segment_eq_image']; exact ⟨r, hr, rfl⟩, e⟩
  by_cases h1 : h ≤ Tip.CH b (π - θ) 1
  · obtain ⟨u, hu, e⟩ := intermediate_value_Icc hγ0.le cC.continuousOn
      (show h ∈ Icc (Tip.CH b 0 1) (Tip.CH b (π - θ) 1) by
        rw [C_zero_one hθ0 hθ1 hd]; exact ⟨hh.1, h1⟩)
    exact ⟨_, Or.inl (Or.inl (Or.inl ⟨u, hu, rfl⟩)), e⟩
  by_cases h2 : h ≤ tipV θ a b 1
  · obtain ⟨z, hz, e⟩ := seg _ _ (le_of_not_ge h1) h2
    exact ⟨z, Or.inl (Or.inl (Or.inr hz)), e⟩
  by_cases h3 : h ≤ Tip.AH θ a 0 1
  · obtain ⟨z, hz, e⟩ := seg _ _ (le_of_not_ge h2) h3
    exact ⟨z, Or.inl (Or.inr hz), e⟩
  · obtain ⟨u, hu, e⟩ := intermediate_value_Icc hγ0.le cA.continuousOn
      (show h ∈ Icc (Tip.AH θ a 0 1) (Tip.AH θ a (π - θ) 1) by
        rw [A_gamma_one hθ0 hθ1 hd]; exact ⟨le_of_not_ge h3, hh.2⟩)
    exact ⟨_, Or.inr ⟨u, hu, rfl⟩, e⟩

/-- `K_d` is the part of `H` weakly to the left of its right boundary. -/
theorem capD_eq : capD θ a b = {z | z ∈ Hc ∧ z 0 ≤ xK (capD θ a b) (z 1)} := by
  ext z
  constructor
  · intro hz
    obtain ⟨P, hP, e⟩ := exists_rightBdry hθ0 hθ1 hd ⟨hz.1.1, hz.1.2⟩
    have hG := isGreatest_rightBdry hθ0 hθ1 hd hP
    refine ⟨hz.1, ?_⟩
    rw [← e, xK_rightBdry hθ0 hθ1 hd hP]
    exact hG.2 (show !₂[z 0, P 1] ∈ capD θ a b by rw [e, eta2]; exact hz)
  · rintro ⟨hz, hx⟩
    obtain ⟨P, hP, e⟩ := exists_rightBdry hθ0 hθ1 hd ⟨hz.1, hz.2⟩
    rw [← e, xK_rightBdry hθ0 hθ1 hd hP] at hx
    have hPK := rightBdry_subset_capD hθ0 hθ1 hd hP
    refine ⟨hz, mem_iInter₂.2 fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := capD_halfplanes hPK ht
    have hs1 : 0 ≤ sin (θ + t) := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, pi_pos])
      (by linarith [ht.2])
    have hs2 : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
    show ⟪z, e1 θ t⟫ ≤ a t ∧ ⟪z, e2 t⟫ ≤ b t
    rw [inner_eq] at h1 h2 ⊢
    rw [inner_eq]
    simp only [e1_zero, e1_one, e2_zero, e2_one] at h1 h2 ⊢
    rw [e] at h1 h2
    constructor <;> nlinarith

/-- The bottom edge of `K_d` is the lower half-line. -/
theorem capD_inter_lower : capD θ a b ∩ {z | z 1 = -(1 / 2)} = lowerRay b := by
  have hC : Tip.CH b 0 ∈ rightBdry θ a b :=
    Or.inl (Or.inl (Or.inl ⟨0, ⟨le_rfl, by linarith⟩, rfl⟩))
  have hx := xK_rightBdry hθ0 hθ1 hd hC
  rw [C_zero_one hθ0 hθ1 hd] at hx
  ext z
  rw [capD_eq hθ0 hθ1 hd]
  simp only [mem_inter_iff, mem_ofPred_eq, lowerRay, Hc]
  constructor
  · rintro ⟨⟨-, h⟩, e⟩; rw [e, hx] at h; exact ⟨e, h⟩
  · rintro ⟨e, h⟩; rw [e, hx]; exact ⟨⟨⟨le_rfl, by norm_num⟩, h⟩, rfl⟩

/-- The top edge of `K_d` is the upper half-line. -/
theorem capD_inter_upper : capD θ a b ∩ {z | z 1 = 1 / 2} = upperRay θ a := by
  have hA : Tip.AH θ a (π - θ) ∈ rightBdry θ a b :=
    Or.inr ⟨π - θ, ⟨by linarith, le_rfl⟩, rfl⟩
  have hx := xK_rightBdry hθ0 hθ1 hd hA
  rw [A_gamma_one hθ0 hθ1 hd] at hx
  ext z
  rw [capD_eq hθ0 hθ1 hd]
  simp only [mem_inter_iff, mem_ofPred_eq, upperRay, Hc]
  constructor
  · rintro ⟨⟨-, h⟩, e⟩; rw [e, hx] at h; exact ⟨e, h⟩
  · rintro ⟨e, h⟩; rw [e, hx]; exact ⟨⟨⟨by norm_num, le_rfl⟩, h⟩, rfl⟩

end Right


/-! ## Signed areas along the pieces -/

/-- For a `C¹` curve, `J(p) = ∫ p₁ p₂′ dt − ½ [p₁ p₂]`. -/
theorem curveJ_eq {p p' : ℝ → ℝ²} {α β : ℝ} (hp : ∀ t, HasDerivAt p (p' t) t)
    (hp' : Continuous p') :
    curveJ p α β = (∫ t in α..β, p t 0 * p' t 1) - (1 / 2) * (p β 0 * p β 1 - p α 0 * p α 1) := by
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hp t).continuousAt
  have c0 := Tip.continuous_coord hpc 0
  have c1 := Tip.continuous_coord hpc 1
  have c0' := Tip.continuous_coord hp' 0
  have c1' := Tip.continuous_coord hp' 1
  have hF : ∀ t, HasDerivAt (fun t => p t 0 * p t 1) (p' t 0 * p t 1 + p t 0 * p' t 1) t :=
    fun t => (Tip.hasDerivAt_coord (hp t) 0).mul (Tip.hasDerivAt_coord (hp t) 1)
  have cF : Continuous fun t => p' t 0 * p t 1 + p t 0 * p' t 1 := (c0'.mul c1).add (c0.mul c1')
  have c01 : Continuous fun t => p t 0 * p' t 1 := c0.mul c1'
  have iF : ∫ t in α..β, (p' t 0 * p t 1 + p t 0 * p' t 1) =
      p β 0 * p β 1 - p α 0 * p α 1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) (cF.intervalIntegrable _ _)
  have e : curveJ p α β = (1 / 2) * ∫ t in α..β,
      (2 * (p t 0 * p' t 1) - (p' t 0 * p t 1 + p t 0 * p' t 1)) := by
    rw [curveJ]; congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [(hp t).deriv, cross]; ring
  have i1 : IntervalIntegrable (fun t => p t 0 * p' t 1) volume α β := c01.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => p' t 0 * p t 1 + p t 0 * p' t 1) volume α β :=
    cF.intervalIntegrable _ _
  rw [e, intervalIntegral.integral_sub (i1.const_mul 2) i2, intervalIntegral.integral_const_mul,
    iF]
  ring

/-- `∫₀¹ (P + r (Q − P))₁ (Q − P)₂ dr = ½ (P₁ + Q₁)(Q₂ − P₂)`. -/
theorem segment_integral (P Q : ℝ²) :
    ∫ r in (0 : ℝ)..1, (P + r • (Q - P)) 0 * (Q - P) 1 = (1 / 2) * (P 0 + Q 0) * (Q 1 - P 1) := by
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [intervalIntegral.integral_mul_const]
  have hF : ∀ r : ℝ, HasDerivAt (fun r => P 0 * r + r ^ 2 / 2 * (Q 0 - P 0))
      (P 0 + r * (Q 0 - P 0)) r := fun r => by
    have := ((hasDerivAt_id r).const_mul (P 0)).add
      (((hasDerivAt_pow 2 r).div_const 2).mul_const (Q 0 - P 0))
    exact this.congr_deriv (by norm_num)
  have hc : Continuous fun r : ℝ => P 0 + r * (Q 0 - P 0) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hF r) (hc.intervalIntegrable _ _)]
  ring

/-- Change of variables `h = p₂(t)` along a piece of the right boundary with nondecreasing
height, on which `g(p₂(t)) = p₁(t)`. -/
theorem change_of_variables {g : ℝ → ℝ} {p p' : ℝ → ℝ²} {α β : ℝ} (hαβ : α ≤ β)
    (hp : ∀ t, HasDerivAt p (p' t) t) (hp' : Continuous p') (hnn : ∀ t ∈ Ioo α β, 0 ≤ p' t 1)
    (hg : ∀ t ∈ Icc α β, g (p t 1) = p t 0) :
    (∫ h in (p α 1)..(p β 1), g h) = (∫ t in α..β, p t 0 * p' t 1) ∧
      IntervalIntegrable g volume (p α 1) (p β 1) := by
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hp t).continuousAt
  have c0 := Tip.continuous_coord hpc 0
  have c1 := Tip.continuous_coord hpc 1
  have c1' := Tip.continuous_coord hp' 1
  have hmin : min α β = α := min_eq_left hαβ
  have hmax : max α β = β := max_eq_right hαβ
  have hff' : ∀ x ∈ Ioo (min α β) (max α β), HasDerivAt (fun t => p t 1) (p' x 1) x :=
    fun x _ => Tip.hasDerivAt_coord (hp x) 1
  have hnn' : ∀ x ∈ Ioo (min α β) (max α β), 0 ≤ p' x 1 := by
    rw [hmin, hmax]; exact hnn
  have hEq : EqOn (fun t => p t 0 * p' t 1) (fun t => (g ∘ fun t => p t 1) t * p' t 1)
      (uIcc α β) := by
    intro t ht
    rw [uIcc_of_le hαβ] at ht
    simp only [Function.comp, hg t ht]
  have hcv := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g)
    c1.continuousOn hff' hnn'
  have hint := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (g := g)
    c1.continuousOn hff' hnn').1
    (((c0.mul c1').intervalIntegrable α β).congr (hEq.mono uIoc_subset_uIcc))
  refine ⟨?_, hint⟩
  rw [← hcv]
  exact (intervalIntegral.integral_congr hEq).symm


/-! ## The inner corner -/

theorem hasDerivAt_wII (θ t : ℝ) :
    HasDerivAt (wII θ) ((1 + cos θ)⁻¹ • (v1 θ t + v2 t)) t :=
  ((Tip.hasDerivAt_e1 θ t).add (Tip.hasDerivAt_e2 t)).const_smul (1 + cos θ)⁻¹

/-- The velocity `q′ = y′ − w′` of the inner corner. -/
def Dq (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ² :=
  Tip.DyH θ a b t - (1 + cos θ)⁻¹ • (v1 θ t + v2 t)

section Area

variable {θ : ℝ} {a b : ℝ → ℝ} (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hd : IsSmoothCap θ a b)
include hθ0 hθ1 hd

theorem hasDerivAt_qH (t : ℝ) : HasDerivAt (qH θ a b) (Dq θ a b t) t :=
  (Tip.hasDerivAt_yH (hd.contDiff_a.differentiable (by norm_num))
    (hd.contDiff_b.differentiable (by norm_num)) t).sub (hasDerivAt_wII θ t)

theorem continuous_Dq : Continuous (Dq θ a b) := by
  have ha1 : ContDiff ℝ 1 (deriv a) := hd.contDiff_a.deriv'
  have hb1 : ContDiff ℝ 1 (deriv b) := hd.contDiff_b.deriv'
  have hca := hd.contDiff_a.continuous
  have hcb := hd.contDiff_b.continuous
  have hca' := ha1.continuous
  have hcb' := hb1.continuous
  have he1 := Tip.continuous_e1 θ
  have hv1 := Tip.continuous_v1 θ
  have he2 := Tip.continuous_e2
  have hv2 := Tip.continuous_v2
  unfold Dq Tip.DyH Tip.Dyv
  fun_prop

theorem continuous_rho1 : Continuous fun t => a t + deriv (deriv a) t := by
  have ha1 : ContDiff ℝ 1 (deriv a) := hd.contDiff_a.deriv'
  exact hd.contDiff_a.continuous.add (ha1.continuous_deriv le_rfl)

theorem continuous_rho2 : Continuous fun t => b t + deriv (deriv b) t := by
  have hb1 : ContDiff ℝ 1 (deriv b) := hd.contDiff_b.deriv'
  exact hd.contDiff_b.continuous.add (hb1.continuous_deriv le_rfl)

theorem qII_capD {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) : qII (capD θ a b) θ t = qH θ a b t := by
  rw [qII, qH, yII, dataA_capD hθ0 hθ1 hd ht, dataB_capD hθ0 hθ1 hd ht]
  rfl

theorem qH_zero_one : qH θ a b 0 1 = 1 / 2 := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ1).ne'
  have hc : 1 + cos θ ≠ 0 := (one_add_cos_pos (by linarith [pi_pos]) hθ1).ne'
  simp only [qH, Tip.yH, Tip.yv, wII, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul, v1, v2, u_coord_one, e1_one, e2_one, hd.b_zero, add_zero, sin_zero, cos_zero]
  field_simp
  ring

theorem qH_gamma_one : qH θ a b (π - θ) 1 = -(1 / 2) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ1).ne'
  have hc : 1 + cos θ ≠ 0 := (one_add_cos_pos (by linarith [pi_pos]) hθ1).ne'
  simp only [qH, Tip.yH, Tip.yv, wII, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul, v1, v2, u_coord_one, e1_one, e2_one, hd.a_gamma,
    show θ + (π - θ) = π by ring, sin_pi, cos_pi, sin_pi_sub, cos_pi_sub]
  field_simp
  ring

/-- The corner-path integral of `Q_II(K_d)` is `∫ q₁ q₂′` for the inner corner of `d`. -/
theorem corner_integral :
    (∫ t in (0 : ℝ)..(π - θ), qII (capD θ a b) θ t 0 * deriv (fun t => qII (capD θ a b) θ t 1) t)
      = ∫ t in (0 : ℝ)..(π - θ), qH θ a b t 0 * Dq θ a b t 1 := by
  have hγ0 : 0 < π - θ := by linarith
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(Set.countable_singleton (π - θ)).ae_notMem volume] with x hx hxI
  rw [uIoc_of_le hγ0.le] at hxI
  have hxo : x ∈ Ioo 0 (π - θ) := ⟨hxI.1, lt_of_le_of_ne hxI.2 (by simpa using hx)⟩
  have hev : (fun t => qII (capD θ a b) θ t 1) =ᶠ[nhds x] fun t => qH θ a b t 1 :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hxo.1 hxo.2) fun t ht => by
      simp only [qII_capD hθ0 hθ1 hd (Ioo_subset_Icc_self ht)]
  rw [hev.deriv_eq, (Tip.hasDerivAt_coord (hasDerivAt_qH hθ0 hθ1 hd x) 1).deriv,
    qII_capD hθ0 hθ1 hd (Ioo_subset_Icc_self hxo)]

end Area


section Main

variable {θ : ℝ} {a b : ℝ → ℝ} (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hd : IsSmoothCap θ a b)
include hθ0 hθ1 hd

/-- The change of variables `h = z₂` along a segment of the right boundary. -/
theorem segment_piece {P Q : ℝ²} (hPQ : P 1 ≤ Q 1) (hsub : segment ℝ P Q ⊆ rightBdry θ a b) :
    (∫ h in (P 1)..(Q 1), xK (capD θ a b) h) = (1 / 2) * (P 0 + Q 0) * (Q 1 - P 1) ∧
      IntervalIntegrable (xK (capD θ a b)) volume (P 1) (Q 1) := by
  have hp : ∀ r : ℝ, HasDerivAt (fun r : ℝ => P + r • (Q - P)) (Q - P) r := fun r => by
    simpa using ((hasDerivAt_id' r).smul_const (Q - P)).const_add P
  have h := change_of_variables (g := xK (capD θ a b)) zero_le_one hp continuous_const
    (fun _ _ => by simp only [PiLp.sub_apply]; linarith) (fun r hr => by
      refine xK_rightBdry hθ0 hθ1 hd (hsub ?_)
      rw [segment_eq_image']; exact ⟨r, hr, rfl⟩)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h
  rw [segment_integral] at h
  exact h

/-- **The right-boundary integral** `∫ x_{K_d}(h) dh` as the sum of `∫ z₁ dz₂` over the arcs
and the segments. -/
theorem xK_integral :
    (∫ h in (-(1 / 2) : ℝ)..(1 / 2), xK (capD θ a b) h) =
      (∫ t in (0 : ℝ)..(π - θ), Tip.CH b t 0 * ((b t + deriv (deriv b) t) • v2 t) 1) +
      (1 / 2) * (Tip.CH b (π - θ) 0 + tipV θ a b 0) * (tipV θ a b 1 - Tip.CH b (π - θ) 1) +
      (1 / 2) * (tipV θ a b 0 + Tip.AH θ a 0 0) * (Tip.AH θ a 0 1 - tipV θ a b 1) +
      (∫ t in (0 : ℝ)..(π - θ), Tip.AH θ a t 0 * ((a t + deriv (deriv a) t) • v1 θ t) 1) := by
  have hγ0 : 0 < π - θ := by linarith
  have hV := V_one_le hθ0 hθ1 hd
  have cv2 := Tip.continuous_v2
  have cv1 := Tip.continuous_v1 θ
  have cr1 := continuous_rho1 hθ0 hθ1 hd
  have cr2 := continuous_rho2 hθ0 hθ1 hd
  -- the arc `C`
  have hCp := change_of_variables (g := xK (capD θ a b)) hγ0.le (hasDerivAt_C hd.contDiff_b)
    (cr2.smul cv2) (fun t ht => by
      simp only [PiLp.smul_apply, smul_eq_mul, v2, u_coord_one]
      exact mul_nonneg (hd.rho2 t (Ioo_subset_Icc_self ht))
        (sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, pi_pos])))
    (fun t ht => xK_rightBdry hθ0 hθ1 hd (Or.inl (Or.inl (Or.inl ⟨t, ht, rfl⟩))))
  -- the arc `A`
  have hAp := change_of_variables (g := xK (capD θ a b)) hγ0.le
    (hasDerivAt_A (θ := θ) hd.contDiff_a) (cr1.smul cv1) (fun t ht => by
      simp only [PiLp.smul_apply, smul_eq_mul, v1, u_coord_one]
      exact mul_nonneg (hd.rho1 t (Ioo_subset_Icc_self ht))
        (sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])))
    (fun t ht => xK_rightBdry hθ0 hθ1 hd (Or.inr ⟨t, ht, rfl⟩))
  rw [C_zero_one hθ0 hθ1 hd] at hCp
  rw [A_gamma_one hθ0 hθ1 hd] at hAp
  -- the segments
  have hS1 := segment_piece hθ0 hθ1 hd hV.1 (fun z hz => Or.inl (Or.inl (Or.inr hz)))
  have hS2 := segment_piece hθ0 hθ1 hd hV.2 (fun z hz => Or.inl (Or.inr hz))
  rw [← intervalIntegral.integral_add_adjacent_intervals hCp.2
      ((hS1.2.trans hS2.2).trans hAp.2),
    ← intervalIntegral.integral_add_adjacent_intervals hS1.2 (hS2.2.trans hAp.2),
    ← intervalIntegral.integral_add_adjacent_intervals hS2.2 hAp.2,
    hCp.1, hS1.1, hS2.1, hAp.1]
  ring

/-- **`Q_II(K_d) = Q(d)`** (Lemma 17.5.1). -/
theorem QII_capD : QII (capD θ a b) θ = Qd θ a b := by
  have cv2 := Tip.continuous_v2
  have cv1 := Tip.continuous_v1 θ
  have cr1 := continuous_rho1 hθ0 hθ1 hd
  have cr2 := continuous_rho2 hθ0 hθ1 hd
  have jq := curveJ_eq (α := 0) (β := π - θ) (hasDerivAt_qH hθ0 hθ1 hd)
    (continuous_Dq hθ0 hθ1 hd)
  have jC := curveJ_eq (α := 0) (β := π - θ) (hasDerivAt_C hd.contDiff_b) (cr2.smul cv2)
  have jA := curveJ_eq (α := 0) (β := π - θ) (hasDerivAt_A (θ := θ) hd.contDiff_a)
    (cr1.smul cv1)
  rw [QII, xK_integral hθ0 hθ1 hd, corner_integral hθ0 hθ1 hd, Qd, jq, jC, jA]
  simp only [cross, qH_zero_one hθ0 hθ1 hd, qH_gamma_one hθ0 hθ1 hd, C_zero_one hθ0 hθ1 hd,
    A_gamma_one hθ0 hθ1 hd]
  ring

end Main


/-! ## The curve lies on the boundary of `K_d` -/

theorem dist_mk_sub (z : ℝ²) (r s : ℝ) : dist (!₂[z 0 + r, z 1 + s] : ℝ²) z = √(r ^ 2 + s ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [sq_abs]

theorem not_mem_interior_of {K : Set ℝ²} {z : ℝ²}
    (h : ∀ ε > 0, ∃ w ∉ K, dist w z < ε) : z ∉ interior K := by
  intro hz
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  obtain ⟨w, hw, hd⟩ := h ε hε
  exact hw (hball (Metric.mem_ball.2 hd))

section Frontier

variable {θ : ℝ} {a b : ℝ → ℝ} (hθ0 : π / 2 < θ) (hθ1 : θ < π) (hd : IsSmoothCap θ a b)
include hθ0 hθ1 hd

/-- The curve of Lemma 17.5.1 lies on the boundary of `K_d`. -/
theorem curve_subset_frontier :
    lowerRay b ∪ rightBdry θ a b ∪ upperRay θ a ⊆ frontier (capD θ a b) := by
  have hcl : ∀ z ∈ capD θ a b, z ∈ closure (capD θ a b) := fun z hz => subset_closure hz
  rintro z ((hz | hz) | hz)
  · have hzK : z ∈ capD θ a b := (capD_inter_lower hθ0 hθ1 hd ▸ hz).1
    refine ⟨hcl z hzK, not_mem_interior_of fun ε hε => ⟨!₂[z 0 + 0, z 1 + -(ε / 2)], ?_, ?_⟩⟩
    · intro hw
      have := hw.1.1
      simp at this
      linarith [hz.1]
    · rw [dist_mk_sub, show (0 : ℝ) ^ 2 + (-(ε / 2)) ^ 2 = (ε / 2) ^ 2 by ring, sqrt_sq (by linarith)]
      linarith
  · have hzK := rightBdry_subset_capD hθ0 hθ1 hd hz
    refine ⟨hcl z hzK, not_mem_interior_of fun ε hε => ⟨!₂[z 0 + ε / 2, z 1 + 0], ?_, ?_⟩⟩
    · intro hw
      have := (isGreatest_rightBdry hθ0 hθ1 hd hz).2 (show !₂[z 0 + ε / 2, z 1] ∈ capD θ a b by
        simpa using hw)
      linarith
    · rw [dist_mk_sub, show (ε / 2) ^ 2 + (0 : ℝ) ^ 2 = (ε / 2) ^ 2 by ring,
        sqrt_sq (by linarith)]
      linarith
  · have hzK : z ∈ capD θ a b := (capD_inter_upper hθ0 hθ1 hd ▸ hz).1
    refine ⟨hcl z hzK, not_mem_interior_of fun ε hε => ⟨!₂[z 0 + 0, z 1 + ε / 2], ?_, ?_⟩⟩
    · intro hw
      have := hw.1.2
      simp at this
      linarith [hz.1]
    · rw [dist_mk_sub, show (0 : ℝ) ^ 2 + (ε / 2) ^ 2 = (ε / 2) ^ 2 by ring,
        sqrt_sq (by linarith)]
      linarith

end Frontier


/-! ## Lemma 17.5.1 -/

/-- The tip `V` lies on both supporting lines `{e₁(0) · z = a(0)}` and `{e₂(γ) · z = b(γ)}`. -/
theorem tipV_inner {θ : ℝ} (a b : ℝ → ℝ) (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) :
    ⟪tipV θ a b, e1 θ 0⟫ = a 0 ∧ ⟪tipV θ a b, e2 (π - θ)⟫ = b (π - θ) := by
  constructor <;>
  · rw [inner_eq]
    simp only [tipV, e1_zero, e1_one, e2_zero, e2_one, add_zero, sin_pi_sub, cos_pi_sub]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp
    ring

/-- **Lemma 17.5.1.** Let `π/2 < θ < π`, `γ = π − θ`, and let `d = (a, b)` be a smooth cap
(`IsSmoothCap`). The curve consisting of the half-line `{z₂ = −1/2, z₁ ≤ C(0)₁}`, the arc `C`,
the segments `[C(γ), V]` and `[V, A(0)]`, the arc `A`, and the half-line
`{z₂ = 1/2, z₁ ≤ A(γ)₁}` bounds a cap `K_d` of full height with data `d`, and
`Q_II(K_d) = Q(d)`.

Here `K_d = capD θ a b = H ∩ ⋂_t {e₁(t) · z ≤ a(t), e₂(t) · z ≤ b(t)}`. "The curve bounds
`K_d`" is stated as follows: `K_d` is the set of points of `H` weakly to the left of its right
boundary `x_{K_d}`; the right boundary at every height `h ∈ [−1/2, 1/2]` is a point of the
curve `C ∪ [C(γ), V] ∪ [V, A(0)] ∪ A` (`rightBdry`), and every point of that curve is the
rightmost point of `K_d` at its height; the bottom and top edges of `K_d` are the two
half-lines; and the whole curve lies on the boundary of `K_d`. -/
theorem lem1751 {θ : ℝ} {a b : ℝ → ℝ} (hθ0 : π / 2 < θ) (hθ1 : θ < π)
    (hd : IsSmoothCap θ a b) :
    IsCapII θ (capD θ a b) ∧ IsFullHeight (capD θ a b) ∧
      (∀ t ∈ Icc 0 (π - θ), dataA (capD θ a b) θ t = a t ∧ dataB (capD θ a b) t = b t) ∧
      capD θ a b = {z | z ∈ Hc ∧ z 0 ≤ xK (capD θ a b) (z 1)} ∧
      (∀ h ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∃ z ∈ rightBdry θ a b, z 1 = h) ∧
      (∀ z ∈ rightBdry θ a b, z ∈ capD θ a b ∧ xK (capD θ a b) (z 1) = z 0) ∧
      capD θ a b ∩ {z | z 1 = -(1 / 2)} = lowerRay b ∧
      capD θ a b ∩ {z | z 1 = 1 / 2} = upperRay θ a ∧
      lowerRay b ∪ rightBdry θ a b ∪ upperRay θ a ⊆ frontier (capD θ a b) ∧
      QII (capD θ a b) θ = Qd θ a b :=
  ⟨isCapII_capD hθ0 hθ1 hd, isFullHeight_capD hθ0 hθ1 hd,
    fun _ ht => ⟨dataA_capD hθ0 hθ1 hd ht, dataB_capD hθ0 hθ1 hd ht⟩,
    capD_eq hθ0 hθ1 hd, fun _ hh => exists_rightBdry hθ0 hθ1 hd hh,
    fun _ hz => ⟨rightBdry_subset_capD hθ0 hθ1 hd hz, xK_rightBdry hθ0 hθ1 hd hz⟩,
    capD_inter_lower hθ0 hθ1 hd, capD_inter_upper hθ0 hθ1 hd,
    curve_subset_frontier hθ0 hθ1 hd, QII_capD hθ0 hθ1 hd⟩

end AngledSofa.Obtuse.Lem1751
