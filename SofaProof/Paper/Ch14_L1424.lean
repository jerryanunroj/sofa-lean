import SofaProof.Paper.Ch14_L1415
import SofaProof.Teardrop.HullCompact

/-!
# Lemma 14.2.4 (Convexity of the three contact arcs)

**Lemma 14.2.4.** Let `0 < κ ≤ γ` and let positive radii on `[0, κ]` solve (14.2) with
`ϱ_A + ϱ_C ≥ 2/(2 + c)`. Suppose `A' = ϱ_A v₁`, `C' = ϱ_C v₂`, `q' = −A' − C'` and
`C(κ) = A(0)`. Write `v = v₁(κ)`. Suppose the arcs close in the order
`q −(−v)→ P⁻ −(1,0)→ C → A −(v)→ P⁺ −(−1,0)→ q`, with increasing parameter on each arc, the
labeled arrows being straight segments of nonnegative length in the indicated directions. Then
the curve bounds a convex body, with supporting outward normals `e₁`, `e₂` on `A`, `C` and
`−(ϱ_A e₁ + ϱ_C e₂)` on `q`.

Setting (Section 14.1): `π/2 ≤ θ < π`, `γ = π − θ`, `c = cos θ`, `s = sin θ`; `e₁ = Obtuse.e1 θ`,
`e₂ = Obtuse.e2`, `v₁ = Obtuse.v1 θ`, `v₂ = Obtuse.v2`. The radii `ϱ_A`, `ϱ_C`, their
derivatives `dA`, `dC`, the arcs `A`, `C` and the corner path `q` are arbitrary functions
satisfying the hypotheses on `[0, κ]` (derivatives within `[0, κ]`); the segments are
`P⁻ = q(κ) − λ₁ v`, `C(0) = P⁻ + μ₁ (1, 0)`, `P⁺ = A(κ) + λ₂ v`, `q(0) = P⁺ − μ₂ (1, 0)` with
`λᵢ, μᵢ ≥ 0` (the structure `Hyp`).

## What is proved

With `Γ` the closed curve (`curve`) and `K = conv Γ` (`body`):

* `K` is a convex body: compact, convex, with nonempty interior;
* every point of `Γ` lies on the boundary of `K` (`curve_subset_frontier`);
* the supporting outward normals: for `t ∈ [0, κ]` and `z ∈ K`,
  `e₁(t) · (z − A(t)) ≤ 0`, `e₂(t) · (z − C(t)) ≤ 0` and
  `−(ϱ_A e₁ + ϱ_C e₂)(t) · (z − q(t)) ≤ 0`;
* along the way, the supporting normals of the four segments: `e₁(κ)` on `[A(κ), P⁺]`,
  `(0, 1)` on `[P⁺, q(0)]`, `−e₁(κ)` on `[q(κ), P⁻]` and `(0, −1)` on `[P⁻, C(0)]`.

**Departure.** The printed conclusion "the curve bounds a convex body" is formalized as: `K` is
a convex body and `Γ ⊆ ∂K`. The converse inclusion `∂K ⊆ Γ` (that the curve traverses the whole
boundary) is not proved here.

## Proof

As printed, through the monotone turning of the tangent. In place of tangent angles we use
projections: along each piece the derivative of `z ↦ n · z` is `n · (tangent)`, whose sign is
controlled by explicit trigonometric identities; along the corner path the tangent `q'` points
strictly down and its slope `κ_q = q'₁ / (−q'₂)` is nondecreasing, because
`q' × q'' = 3ϱ_A² + 3ϱ_C² + 4cϱ_Aϱ_C − ϱ_A − ϱ_C ≥ 0` (the computation `|z|²(arg z)' ≥ 0` of the
proof, plus the frame term). Hence each projection is unimodal along the closed curve, and each
tangent line supports.
-/

noncomputable section

namespace AngledSofa.Paper.L1424

open Real Set Sofa AngledSofa.Obtuse L1415
open scoped RealInnerProductSpace

/-! ## Calculus on an interval with one-sided derivatives -/

section Calc

variable {f f' : ℝ → ℝ} {a b : ℝ}

theorem hasDerivAt_of_mem_Ioo {F : ℝ → ℝ} {F' : ℝ} {x : ℝ}
    (h : HasDerivWithinAt F F' (Icc a b) x) (hx : x ∈ Ioo a b) : HasDerivAt F F' x :=
  h.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Monotonicity on a subinterval from a nonnegative one-sided derivative. -/
theorem le_of_deriv_nonneg' (hf : ∀ u ∈ Icc a b, HasDerivWithinAt f (f' u) (Icc a b) u)
    {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) (hd : ∀ u ∈ Icc x y, 0 ≤ f' u) :
    f x ≤ f y := by
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hax hyb
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc x y) (f := f)
    (fun u hu => ((hf u (hsub hu)).continuousWithinAt).mono hsub)
    (fun u hu => by
      rw [interior_Icc] at hu
      exact (hasDerivAt_of_mem_Ioo (hf u (hsub (Ioo_subset_Icc_self hu)))
        ⟨hax.trans_lt hu.1, hu.2.trans_le hyb⟩).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [interior_Icc] at hu
      rw [(hasDerivAt_of_mem_Ioo (hf u (hsub (Ioo_subset_Icc_self hu)))
        ⟨hax.trans_lt hu.1, hu.2.trans_le hyb⟩).deriv]
      exact hd u (Ioo_subset_Icc_self hu))
  exact hm ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

theorem le_of_deriv_nonpos' (hf : ∀ u ∈ Icc a b, HasDerivWithinAt f (f' u) (Icc a b) u)
    {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) (hd : ∀ u ∈ Icc x y, f' u ≤ 0) :
    f y ≤ f x := by
  have := le_of_deriv_nonneg' (f := fun u => -f u) (f' := fun u => -f' u)
    (fun u hu => (hf u hu).neg) hax hxy hyb (fun u hu => by linarith [hd u hu])
  linarith

/-- If the derivative, once negative, stays nonpositive, the function is at least the smaller
end value. -/
theorem min_le_of_deriv (hf : ∀ u ∈ Icc a b, HasDerivWithinAt f (f' u) (Icc a b) u)
    (hP : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → f' x < 0 → f' y ≤ 0)
    {x : ℝ} (hx : x ∈ Icc a b) : min (f a) (f b) ≤ f x := by
  by_cases h : ∃ w ∈ Icc a x, f' w < 0
  · obtain ⟨w, hw, hw'⟩ := h
    have : f b ≤ f x := le_of_deriv_nonpos' hf hx.1 hx.2 le_rfl (fun u hu =>
      hP w ⟨hw.1, hw.2.trans hx.2⟩ u ⟨hx.1.trans hu.1, hu.2⟩ (hw.2.trans hu.1) hw')
    exact (min_le_right _ _).trans this
  · push Not at h
    exact (min_le_left _ _).trans (le_of_deriv_nonneg' hf le_rfl hx.1 hx.2 h)

/-- If the derivative, once positive, stays nonnegative, the function is at most the larger end
value. -/
theorem le_max_of_deriv (hf : ∀ u ∈ Icc a b, HasDerivWithinAt f (f' u) (Icc a b) u)
    (hP : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → 0 < f' x → 0 ≤ f' y)
    {x : ℝ} (hx : x ∈ Icc a b) : f x ≤ max (f a) (f b) := by
  have := min_le_of_deriv (f := fun u => -f u) (f' := fun u => -f' u)
    (fun u hu => (hf u hu).neg)
    (fun x hx y hy hxy h => by have := hP x hx y hy hxy (by linarith); linarith) hx
  rw [min_le_iff] at this
  rw [le_max_iff]
  rcases this with h | h
  · left; linarith
  · right; linarith

/-- The maximum is at `t` if the derivative is `≥ 0` before `t` and `≤ 0` after. -/
theorem le_of_deriv_sign' (hf : ∀ u ∈ Icc a b, HasDerivWithinAt f (f' u) (Icc a b) u)
    {t x : ℝ} (ht : t ∈ Icc a b) (hx : x ∈ Icc a b)
    (h₁ : ∀ u ∈ Icc a b, u ≤ t → 0 ≤ f' u) (h₂ : ∀ u ∈ Icc a b, t ≤ u → f' u ≤ 0) :
    f x ≤ f t := by
  rcases le_total x t with hxt | htx
  · exact le_of_deriv_nonneg' hf hx.1 hxt ht.2 (fun u hu =>
      h₁ u ⟨hx.1.trans hu.1, hu.2.trans ht.2⟩ hu.2)
  · exact le_of_deriv_nonpos' hf ht.1 htx hx.2 (fun u hu =>
      h₂ u ⟨ht.1.trans hu.1, hu.2.trans hx.2⟩ hu.1)

end Calc

/-! ## Inner products of the frame vectors -/

theorem inner_v1_e1' (θ t u : ℝ) : ⟪v1 θ u, e1 θ t⟫ = sin (t - u) := by
  rw [v1_eq, e1_eq, inner_eq]; simp; rw [show t - u = (θ + t) - (θ + u) by ring, sin_sub]; ring

theorem inner_v2_e1' (θ t u : ℝ) : ⟪v2 u, e1 θ t⟫ = sin (θ + t - u) := by
  rw [v2_eq, e1_eq, inner_eq]; simp; rw [sin_sub]; ring

theorem inner_v1_e2' (θ t u : ℝ) : ⟪v1 θ u, e2 t⟫ = -sin (θ + u - t) := by
  rw [v1_eq, e2_eq, inner_eq]; simp; rw [sin_sub]; ring

theorem inner_v2_e2' (t u : ℝ) : ⟪v2 u, e2 t⟫ = sin (t - u) := by
  rw [v2_eq, e2_eq, inner_eq]; simp; rw [sin_sub]; ring

/-- The horizontal unit vector `(1, 0)`. -/
def ex : ℝ² := !₂[1, 0]

theorem inner_ex_e1 (θ t : ℝ) : ⟪ex, e1 θ t⟫ = sin (θ + t) := by
  rw [ex, e1_eq, inner_eq]; simp

theorem inner_ex_e2 (t : ℝ) : ⟪ex, e2 t⟫ = sin t := by
  rw [ex, e2_eq, inner_eq]; simp


/-! ## Linear functionals -/

theorem inner_coords (w n : ℝ²) : ⟪w, n⟫ = w 0 * n 0 + w 1 * n 1 := inner_eq w n

theorem inner_v1_coords (θ u : ℝ) (n : ℝ²) :
    ⟪v1 θ u, n⟫ = n 0 * cos (θ + u) + n 1 * sin (θ + u) := by
  rw [v1_eq, inner_eq]; simp; ring

theorem inner_v2_coords (u : ℝ) (n : ℝ²) : ⟪v2 u, n⟫ = n 0 * cos u + n 1 * sin u := by
  rw [v2_eq, inner_eq]; simp; ring

theorem inner_ex_coords (n : ℝ²) : ⟪ex, n⟫ = n 0 := by
  rw [ex, inner_eq]; simp

theorem hasDerivWithinAt_inner_const {f : ℝ → ℝ²} {f' : ℝ²} {s : Set ℝ} {x : ℝ} (n : ℝ²)
    (h : HasDerivWithinAt f f' s x) : HasDerivWithinAt (fun u => ⟪f u, n⟫) ⟪f', n⟫ s x := by
  have := h.inner ℝ (hasDerivWithinAt_const x s n)
  simpa using this

theorem convex_le (n : ℝ²) (M : ℝ) : Convex ℝ {z : ℝ² | ⟪z, n⟫ ≤ M} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hx hy ⊢
  have hM : M = a * M + b * M := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

theorem convex_ge (n : ℝ²) (M : ℝ) : Convex ℝ {z : ℝ² | M ≤ ⟪z, n⟫} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hx hy ⊢
  have hM : M = a * M + b * M := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

theorem seg_le {x y n : ℝ²} {M : ℝ} (hx : ⟪x, n⟫ ≤ M) (hy : ⟪y, n⟫ ≤ M) :
    ∀ w ∈ segment ℝ x y, ⟪w, n⟫ ≤ M :=
  fun _ hw => (convex_le n M).segment_subset hx hy hw

theorem seg_ge {x y n : ℝ²} {M : ℝ} (hx : M ≤ ⟪x, n⟫) (hy : M ≤ ⟪y, n⟫) :
    ∀ w ∈ segment ℝ x y, M ≤ ⟪w, n⟫ :=
  fun _ hw => (convex_ge n M).segment_subset hx hy hw

/-- On a segment along which `n · z` is constant, `n · z` takes the value at the start. -/
theorem seg_eq {x d n : ℝ²} {l : ℝ} (hd : ⟪d, n⟫ = 0) :
    ∀ w ∈ segment ℝ x (x + l • d), ⟪w, n⟫ = ⟪x, n⟫ := by
  intro w hw
  have e : ⟪x + l • d, n⟫ = ⟪x, n⟫ := by rw [inner_add_left, real_inner_smul_left, hd]; ring
  exact le_antisymm (seg_le le_rfl e.le w hw) (seg_ge le_rfl e.ge w hw)

theorem hull_le {S : Set ℝ²} {n : ℝ²} {M : ℝ} (h : ∀ w ∈ S, ⟪w, n⟫ ≤ M) :
    ∀ z ∈ convexHull ℝ S, ⟪z, n⟫ ≤ M :=
  fun _ hz => convexHull_min (fun w hw => (h w hw : w ∈ {z : ℝ² | ⟪z, n⟫ ≤ M})) (convex_le n M) hz

/-- A point of a set at which a nonzero linear functional attains its maximum over the set is a
boundary point. -/
theorem mem_frontier_of_support {K : Set ℝ²} {p n : ℝ²} (hp : p ∈ K) (hn : n ≠ 0)
    (h : ∀ z ∈ K, ⟪z, n⟫ ≤ ⟪p, n⟫) : p ∈ frontier K := by
  refine ⟨subset_closure hp, fun hi => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hi
  have hn' : 0 < ‖n‖ := norm_pos_iff.mpr hn
  set δ := ε / (2 * ‖n‖)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hmem : p + δ • n ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    rw [show δ * ‖n‖ = ε / 2 by simp only [δ]; field_simp]
    linarith
  have := h _ (interior_subset (hball hmem))
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at this
  nlinarith [mul_pos hδ (pow_pos hn' 2)]

/-- The sign lemma for `n₀ cos α + n₁ sin α` (the monotone turning of the tangent): with
`n₀ ≥ 0`, once negative on `[0, π]` it stays nonpositive. -/
theorem psi_le {n0 n1 a b : ℝ} (hn0 : 0 ≤ n0) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π)
    (h : n0 * cos a + n1 * sin a < 0) : n0 * cos b + n1 * sin b ≤ 0 := by
  rcases hab.eq_or_lt with rfl | hab
  · exact h.le
  have ha0 : 0 < a := by
    rcases ha.eq_or_lt with rfl | ha'
    · simp at h; linarith
    · exact ha'
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have hsb : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi (by linarith) hb
  have hsab : sin (a - b) ≤ 0 := by
    rw [show a - b = -(b - a) by ring, sin_neg]
    linarith [sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ b - a) (by linarith : b - a ≤ π)]
  have e : (n0 * cos b + n1 * sin b) * sin a = n0 * sin (a - b) + (n0 * cos a + n1 * sin a) * sin b := by
    rw [sin_sub]; ring
  by_contra hc
  push Not at hc
  nlinarith [mul_pos hc hsa, mul_nonneg hn0 (neg_nonneg.mpr hsab), mul_nonneg (neg_nonneg.mpr h.le) hsb]

/-! ## The hypotheses of Lemma 14.2.4 -/

/-- The hypotheses of Lemma 14.2.4. `Pm`, `Pp` are `P⁻`, `P⁺`; `l₁, μ₁, l₂, μ₂` are the
lengths of the four segments. -/
structure Hyp (θ κ : ℝ) (ρA ρC dA dC : ℝ → ℝ) (A C q : ℝ → ℝ²) (Pm Pp : ℝ²)
    (l₁ μ₁ l₂ μ₂ : ℝ) : Prop where
  h0 : π / 2 ≤ θ
  h1 : θ < π
  κ_pos : 0 < κ
  κ_le : κ ≤ π - θ
  posA : ∀ t ∈ Icc 0 κ, 0 < ρA t
  posC : ∀ t ∈ Icc 0 κ, 0 < ρC t
  derA : ∀ t ∈ Icc 0 κ, HasDerivWithinAt ρA (dA t) (Icc 0 κ) t
  derC : ∀ t ∈ Icc 0 κ, HasDerivWithinAt ρC (dC t) (Icc 0 κ) t
  odeA : ∀ t ∈ Icc 0 κ, sin θ * dA t = 2 * ρC t + cos θ * ρA t - 1
  odeC : ∀ t ∈ Icc 0 κ, sin θ * dC t = 1 - 2 * ρA t - cos θ * ρC t
  sum_ge : ∀ t ∈ Icc 0 κ, 2 / (2 + cos θ) ≤ ρA t + ρC t
  arcA : ∀ t ∈ Icc 0 κ, HasDerivWithinAt A (ρA t • v1 θ t) (Icc 0 κ) t
  arcC : ∀ t ∈ Icc 0 κ, HasDerivWithinAt C (ρC t • v2 t) (Icc 0 κ) t
  arcq : ∀ t ∈ Icc 0 κ, HasDerivWithinAt q (-(ρA t • v1 θ t) - ρC t • v2 t) (Icc 0 κ) t
  close : C κ = A 0
  l₁_nonneg : 0 ≤ l₁
  μ₁_nonneg : 0 ≤ μ₁
  l₂_nonneg : 0 ≤ l₂
  μ₂_nonneg : 0 ≤ μ₂
  segPm : Pm = q κ + l₁ • (-v1 θ κ)
  segC0 : C 0 = Pm + μ₁ • ex
  segPp : Pp = A κ + l₂ • v1 θ κ
  segq0 : q 0 = Pp + μ₂ • (-ex)

/-- The closed curve `q, [q(κ), P⁻], [P⁻, C(0)], C, A, [A(κ), P⁺], [P⁺, q(0)]`. -/
def curve (κ : ℝ) (A C q : ℝ → ℝ²) (Pm Pp : ℝ²) : Set ℝ² :=
  q '' Icc 0 κ ∪ segment ℝ (q κ) Pm ∪ segment ℝ Pm (C 0) ∪ C '' Icc 0 κ ∪ A '' Icc 0 κ ∪
    segment ℝ (A κ) Pp ∪ segment ℝ Pp (q 0)

/-- The body bounded by the curve: its convex hull. -/
def body (κ : ℝ) (A C q : ℝ → ℝ²) (Pm Pp : ℝ²) : Set ℝ² := convexHull ℝ (curve κ A C q Pm Pp)

/-- `q'₁ = −(ϱ_A cos(θ + t) + ϱ_C cos t)`. -/
def Qx (θ : ℝ) (ρA ρC : ℝ → ℝ) (t : ℝ) : ℝ := -(ρA t * cos (θ + t)) - ρC t * cos t
/-- `q'₂ = −(ϱ_A sin(θ + t) + ϱ_C sin t)`. -/
def Qy (θ : ℝ) (ρA ρC : ℝ → ℝ) (t : ℝ) : ℝ := -(ρA t * sin (θ + t)) - ρC t * sin t
/-- The slope `q'₁ / (−q'₂)` of the corner path. -/
def slope (θ : ℝ) (ρA ρC : ℝ → ℝ) (t : ℝ) : ℝ := Qx θ ρA ρC t / -Qy θ ρA ρC t


theorem Qvec_inner (θ : ℝ) (ρA ρC : ℝ → ℝ) (u : ℝ) (n : ℝ²) :
    ⟪-(ρA u • v1 θ u) - ρC u • v2 u, n⟫ = Qx θ ρA ρC u * n 0 + Qy θ ρA ρC u * n 1 := by
  rw [v1_eq, v2_eq, inner_eq]; unfold Qx Qy; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

theorem e1_ne_zero (θ t : ℝ) : e1 θ t ≠ 0 := by
  intro h
  have h0 := congrArg (fun z : ℝ² => z 0) h
  have h1 := congrArg (fun z : ℝ² => z 1) h
  simp only [e1_zero, e1_one, PiLp.zero_apply, neg_eq_zero] at h0 h1
  have := sin_sq_add_cos_sq (θ + t)
  rw [h0, h1] at this; norm_num at this

theorem e2_ne_zero (t : ℝ) : e2 t ≠ 0 := by
  intro h
  have h0 := congrArg (fun z : ℝ² => z 0) h
  have h1 := congrArg (fun z : ℝ² => z 1) h
  rw [e2_eq] at h0 h1
  simp at h0 h1
  have := sin_sq_add_cos_sq t
  rw [h0, h1] at this; norm_num at this

theorem hull_ge {S : Set ℝ²} {n : ℝ²} {M : ℝ} (h : ∀ w ∈ S, M ≤ ⟪w, n⟫) :
    ∀ z ∈ convexHull ℝ S, M ≤ ⟪z, n⟫ :=
  fun _ hz => convexHull_min (fun w hw => (h w hw : w ∈ {z : ℝ² | M ≤ ⟪z, n⟫})) (convex_ge n M) hz

theorem mem_frontier_of_support' {K : Set ℝ²} {p n : ℝ²} (hp : p ∈ K) (hn : n ≠ 0)
    (h : ∀ z ∈ K, ⟪p, n⟫ ≤ ⟪z, n⟫) : p ∈ frontier K :=
  mem_frontier_of_support hp (neg_ne_zero.mpr hn) (fun z hz => by
    rw [inner_neg_right, inner_neg_right]; linarith [h z hz])

namespace Hyp

variable {θ κ : ℝ} {ρA ρC dA dC : ℝ → ℝ} {A C q : ℝ → ℝ²} {Pm Pp : ℝ²} {l₁ μ₁ l₂ μ₂ : ℝ}
variable (H : Hyp θ κ ρA ρC dA dC A C q Pm Pp l₁ μ₁ l₂ μ₂)
include H

theorem sin_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, H.h0]) H.h1

theorem cos_nonpos : cos θ ≤ 0 :=
  cos_nonpos_of_pi_div_two_le_of_le H.h0 (by linarith [H.h1, pi_pos])

theorem neg_one_lt_cos : -1 < cos θ := (Teardrop.Angle.neg_one_lt_cos ⟨H.h0, H.h1⟩)

theorem κ_le_pi_div_two : κ ≤ π / 2 := by linarith [H.κ_le, H.h0]

/-- `sin (t − u) ≥ 0` for `u ≤ t` in `[0, κ]`. -/
theorem sin_sub_nonneg {t u : ℝ} (ht : t ∈ Icc 0 κ) (hu : u ∈ Icc 0 κ) (hut : u ≤ t) :
    0 ≤ sin (t - u) :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [ht.2, hu.1, H.κ_le_pi_div_two, pi_pos])

theorem sin_sub_nonpos {t u : ℝ} (ht : t ∈ Icc 0 κ) (hu : u ∈ Icc 0 κ) (htu : t ≤ u) :
    sin (t - u) ≤ 0 := by
  have := H.sin_sub_nonneg hu ht htu
  rw [show t - u = -(u - t) by ring, sin_neg]; linarith

/-- `sin (θ + t − u) ≥ 0` for `t, u ∈ [0, κ]`. -/
theorem sin_theta_add_sub_nonneg {t u : ℝ} (ht : t ∈ Icc 0 κ) (hu : u ∈ Icc 0 κ) :
    0 ≤ sin (θ + t - u) :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.2, ht.1, H.κ_le, H.h0])
    (by linarith [ht.2, hu.1, H.κ_le])

theorem sin_theta_add_nonneg {t : ℝ} (ht : t ∈ Icc 0 κ) : 0 ≤ sin (θ + t) := by
  have := H.sin_theta_add_sub_nonneg ht ⟨le_rfl, H.κ_pos.le⟩
  rwa [sub_zero] at this

theorem sin_nonneg' {t : ℝ} (ht : t ∈ Icc 0 κ) : 0 ≤ sin t :=
  sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, H.κ_le_pi_div_two, pi_pos])

theorem mem0 : (0 : ℝ) ∈ Icc 0 κ := ⟨le_rfl, H.κ_pos.le⟩
theorem memκ : κ ∈ Icc 0 κ := ⟨H.κ_pos.le, le_rfl⟩

/-! ### The corner path: `q'` points down and its slope increases -/

theorem Qy_neg {t : ℝ} (ht : t ∈ Icc 0 κ) : Qy θ ρA ρC t < 0 := by
  unfold Qy
  have h1 := H.posA t ht
  have h2 := H.posC t ht
  have h3 := H.sin_theta_add_nonneg ht
  have h4 := H.sin_nonneg' ht
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    simp only [add_zero, sin_zero, mul_zero, sub_zero]
    have := H.sin_pos
    nlinarith
  · have : 0 < sin t := sin_pos_of_pos_of_lt_pi h0 (by linarith [ht.2, H.κ_le_pi_div_two, pi_pos])
    nlinarith [mul_nonneg h1.le h3]

theorem hasDerivWithinAt_Qx {t : ℝ} (ht : t ∈ Icc 0 κ) :
    HasDerivWithinAt (Qx θ ρA ρC) (-(dA t * cos (θ + t) - ρA t * sin (θ + t)) -
      (dC t * cos t - ρC t * sin t)) (Icc 0 κ) t := by
  have hc : HasDerivAt (fun x => cos (θ + x)) (-sin (θ + t)) t := by
    simpa using ((hasDerivAt_id t).const_add θ).cos
  have := ((H.derA t ht).mul hc.hasDerivWithinAt).neg.sub
    ((H.derC t ht).mul (hasDerivAt_cos t).hasDerivWithinAt)
  exact this.congr_deriv (by ring)

theorem hasDerivWithinAt_Qy {t : ℝ} (ht : t ∈ Icc 0 κ) :
    HasDerivWithinAt (Qy θ ρA ρC) (-(dA t * sin (θ + t) + ρA t * cos (θ + t)) -
      (dC t * sin t + ρC t * cos t)) (Icc 0 κ) t := by
  have hs : HasDerivAt (fun x => sin (θ + x)) (cos (θ + t)) t := by
    simpa using ((hasDerivAt_id t).const_add θ).sin
  have := ((H.derA t ht).mul hs.hasDerivWithinAt).neg.sub
    ((H.derC t ht).mul (hasDerivAt_sin t).hasDerivWithinAt)
  exact this.congr_deriv (by ring)

/-- `q' × q'' = 3ϱ_A² + 3ϱ_C² + 4cϱ_Aϱ_C − ϱ_A − ϱ_C ≥ 0` (proof of Lemma 14.2.4). -/
theorem cross_nonneg {t : ℝ} (ht : t ∈ Icc 0 κ) :
    0 ≤ Qx θ ρA ρC t * (-(dA t * sin (θ + t) + ρA t * cos (θ + t)) -
      (dC t * sin t + ρC t * cos t)) -
    Qy θ ρA ρC t * (-(dA t * cos (θ + t) - ρA t * sin (θ + t)) -
      (dC t * cos t - ρC t * sin t)) := by
  have e : Qx θ ρA ρC t * (-(dA t * sin (θ + t) + ρA t * cos (θ + t)) -
      (dC t * sin t + ρC t * cos t)) -
    Qy θ ρA ρC t * (-(dA t * cos (θ + t) - ρA t * sin (θ + t)) -
      (dC t * cos t - ρC t * sin t)) =
      ρA t ^ 2 + ρC t ^ 2 + 2 * ρA t * ρC t * cos θ +
        (ρC t * (sin θ * dA t) - ρA t * (sin θ * dC t)) := by
    unfold Qx Qy
    have h1 : cos (θ + t) * cos t + sin (θ + t) * sin t = cos θ := by
      rw [← cos_sub]; ring_nf
    have h2 : sin (θ + t) * cos t - cos (θ + t) * sin t = sin θ := by
      rw [← sin_sub]; ring_nf
    linear_combination (2 * ρA t * ρC t) * h1 + (ρC t * dA t - ρA t * dC t) * h2 +
      ρA t ^ 2 * sin_sq_add_cos_sq (θ + t) + ρC t ^ 2 * sin_sq_add_cos_sq t
  rw [e, H.odeA t ht, H.odeC t ht]
  have ha := H.posA t ht
  have hb := H.posC t ht
  have hs := H.sum_ge t ht
  have hc0 := H.cos_nonpos
  have hc1 := H.neg_one_lt_cos
  have h2c : 0 < 2 + cos θ := by linarith
  have hp : 2 ≤ (2 + cos θ) * (ρA t + ρC t) := by
    rw [div_le_iff₀ h2c] at hs; linarith
  -- `= p((2 + c)p/2 − 1) + (2 − c)d²/2 + |z|²` with `p = ϱ_A + ϱ_C`, `d = ϱ_A − ϱ_C`
  nlinarith [mul_nonneg (add_pos ha hb).le (by linarith : (0 : ℝ) ≤ (2 + cos θ) * (ρA t + ρC t) - 2),
    sq_nonneg (ρA t - ρC t), mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + cos θ) (sq_nonneg (ρA t + ρC t)),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - cos θ) (sq_nonneg (ρA t - ρC t))]

theorem hasDerivWithinAt_slope {t : ℝ} (ht : t ∈ Icc 0 κ) :
    HasDerivWithinAt (slope θ ρA ρC)
      ((Qx θ ρA ρC t * (-(dA t * sin (θ + t) + ρA t * cos (θ + t)) -
        (dC t * sin t + ρC t * cos t)) -
      Qy θ ρA ρC t * (-(dA t * cos (θ + t) - ρA t * sin (θ + t)) -
        (dC t * cos t - ρC t * sin t))) / (Qy θ ρA ρC t) ^ 2) (Icc 0 κ) t := by
  have hne : -Qy θ ρA ρC t ≠ 0 := by linarith [H.Qy_neg ht]
  have := (H.hasDerivWithinAt_Qx ht).div (H.hasDerivWithinAt_Qy ht).neg hne
  refine this.congr_deriv ?_
  simp only [Pi.neg_apply]
  rw [neg_sq]
  ring

/-- The slope of the corner path is nondecreasing on `[0, κ]`. -/
theorem slope_mono {x y : ℝ} (hx : x ∈ Icc 0 κ) (hy : y ∈ Icc 0 κ) (hxy : x ≤ y) :
    slope θ ρA ρC x ≤ slope θ ρA ρC y :=
  le_of_deriv_nonneg' (fun _ hu => H.hasDerivWithinAt_slope hu) hx.1 hxy hy.2
    (fun _ hu => div_nonneg (H.cross_nonneg ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩) (sq_nonneg _))


/-! ### Continuity and compactness -/

theorem contA : ContinuousOn A (Icc 0 κ) := fun t ht => (H.arcA t ht).continuousWithinAt
theorem contC : ContinuousOn C (Icc 0 κ) := fun t ht => (H.arcC t ht).continuousWithinAt
theorem contq : ContinuousOn q (Icc 0 κ) := fun t ht => (H.arcq t ht).continuousWithinAt

theorem Qx_eq {t : ℝ} (ht : t ∈ Icc 0 κ) :
    Qx θ ρA ρC t = slope θ ρA ρC t * -Qy θ ρA ρC t :=
  (div_mul_cancel₀ _ (by linarith [H.Qy_neg ht])).symm

/-- Along the corner path, `n · q` (with `n₀ ≥ 0`) is at most its larger end value. -/
theorem q_le_max (n : ℝ²) (hn0 : 0 ≤ n 0) {u : ℝ} (hu : u ∈ Icc 0 κ) :
    ⟪q u, n⟫ ≤ max ⟪q 0, n⟫ ⟪q κ, n⟫ := by
  refine le_max_of_deriv (f := fun u => ⟪q u, n⟫)
    (f' := fun u => ⟪-(ρA u • v1 θ u) - ρC u • v2 u, n⟫)
    (fun u hu => hasDerivWithinAt_inner_const n (H.arcq u hu)) ?_ hu
  intro x hx y hy hxy h
  simp only [Qvec_inner, H.Qx_eq hx, H.Qx_eq hy] at h ⊢
  have qx := H.Qy_neg hx
  have qy := H.Qy_neg hy
  have sm := mul_le_mul_of_nonneg_right (H.slope_mono hx hy hxy) hn0
  have h1 : 0 < slope θ ρA ρC x * n 0 - n 1 := by
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ -Qy θ ρA ρC x) hc
    linarith
  have := mul_nonneg (by linarith : 0 ≤ -Qy θ ρA ρC y)
    (by linarith : 0 ≤ slope θ ρA ρC y * n 0 - n 1)
  linarith

/-! ### The supporting normal `e₁(t)` at `A(t)` -/

theorem supp_e1 {t : ℝ} (ht : t ∈ Icc 0 κ) :
    ∀ w ∈ curve κ A C q Pm Pp, ⟪w, e1 θ t⟫ ≤ ⟪A t, e1 θ t⟫ := by
  have hA : ∀ u ∈ Icc 0 κ, ⟪A u, e1 θ t⟫ ≤ ⟪A t, e1 θ t⟫ := fun u hu =>
    le_of_deriv_sign' (f := fun u => ⟪A u, e1 θ t⟫) (f' := fun u => ρA u * sin (t - u))
      (fun u hu => (hasDerivWithinAt_inner_const _ (H.arcA u hu)).congr_deriv
        (by rw [real_inner_smul_left, inner_v1_e1'])) ht hu
      (fun u hu hut => mul_nonneg (H.posA u hu).le (H.sin_sub_nonneg ht hu hut))
      (fun u hu htu => mul_nonpos_of_nonneg_of_nonpos (H.posA u hu).le (H.sin_sub_nonpos ht hu htu))
  have hC : ∀ u ∈ Icc 0 κ, ⟪C u, e1 θ t⟫ ≤ ⟪A t, e1 θ t⟫ := fun u hu => by
    have := le_of_deriv_nonneg' (f := fun u => ⟪C u, e1 θ t⟫)
      (f' := fun u => ρC u * sin (θ + t - u))
      (fun u hu => (hasDerivWithinAt_inner_const _ (H.arcC u hu)).congr_deriv
        (by rw [real_inner_smul_left, inner_v2_e1'])) hu.1 hu.2 le_rfl
      (fun w hw => mul_nonneg (H.posC w ⟨hu.1.trans hw.1, hw.2⟩).le
        (H.sin_theta_add_sub_nonneg ht ⟨hu.1.trans hw.1, hw.2⟩))
    simp only [H.close] at this
    exact this.trans (hA 0 H.mem0)
  have hAκ := hA κ H.memκ
  have hPp : ⟪Pp, e1 θ t⟫ ≤ ⟪A t, e1 θ t⟫ := by
    rw [H.segPp, inner_add_left, real_inner_smul_left, inner_v1_e1']
    nlinarith [mul_nonneg H.l₂_nonneg (neg_nonneg.mpr (H.sin_sub_nonpos ht H.memκ ht.2))]
  have hq0 : ⟪q 0, e1 θ t⟫ ≤ ⟪A t, e1 θ t⟫ := by
    rw [H.segq0, inner_add_left, real_inner_smul_left, inner_neg_left, inner_ex_e1]
    nlinarith [mul_nonneg H.μ₂_nonneg (H.sin_theta_add_nonneg ht)]
  have hPm : ⟪Pm, e1 θ t⟫ ≤ ⟪A t, e1 θ t⟫ := by
    have h := hC 0 H.mem0
    rw [H.segC0, inner_add_left, real_inner_smul_left, inner_ex_e1] at h
    nlinarith [mul_nonneg H.μ₁_nonneg (H.sin_theta_add_nonneg ht)]
  have hqκ : ⟪q κ, e1 θ t⟫ ≤ ⟪A t, e1 θ t⟫ := by
    have h := hPm
    rw [H.segPm, inner_add_left, real_inner_smul_left, inner_neg_left, inner_v1_e1'] at h
    nlinarith [mul_nonneg H.l₁_nonneg (neg_nonneg.mpr (H.sin_sub_nonpos ht H.memκ ht.2))]
  have hq : ∀ u ∈ Icc 0 κ, ⟪q u, e1 θ t⟫ ≤ ⟪A t, e1 θ t⟫ := fun u hu =>
    (H.q_le_max _ (by rw [e1_zero]; exact H.sin_theta_add_nonneg ht) hu).trans (max_le hq0 hqκ)
  rintro w ((((((⟨u, hu, rfl⟩ | hw) | hw) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | hw) | hw)
  · exact hq u hu
  · exact seg_le (hq κ H.memκ) hPm w hw
  · exact seg_le hPm (hC 0 H.mem0) w hw
  · exact hC u hu
  · exact hA u hu
  · exact seg_le hAκ hPp w hw
  · exact seg_le hPp hq0 w hw

/-! ### The supporting normal `e₂(t)` at `C(t)` -/

theorem supp_e2 {t : ℝ} (ht : t ∈ Icc 0 κ) :
    ∀ w ∈ curve κ A C q Pm Pp, ⟪w, e2 t⟫ ≤ ⟪C t, e2 t⟫ := by
  have hC : ∀ u ∈ Icc 0 κ, ⟪C u, e2 t⟫ ≤ ⟪C t, e2 t⟫ := fun u hu =>
    le_of_deriv_sign' (f := fun u => ⟪C u, e2 t⟫) (f' := fun u => ρC u * sin (t - u))
      (fun u hu => (hasDerivWithinAt_inner_const _ (H.arcC u hu)).congr_deriv
        (by rw [real_inner_smul_left, inner_v2_e2'])) ht hu
      (fun u hu hut => mul_nonneg (H.posC u hu).le (H.sin_sub_nonneg ht hu hut))
      (fun u hu htu => mul_nonpos_of_nonneg_of_nonpos (H.posC u hu).le (H.sin_sub_nonpos ht hu htu))
  have hA : ∀ u ∈ Icc 0 κ, ⟪A u, e2 t⟫ ≤ ⟪C t, e2 t⟫ := fun u hu => by
    have := le_of_deriv_nonpos' (f := fun u => ⟪A u, e2 t⟫)
      (f' := fun u => ρA u * -sin (θ + u - t))
      (fun u hu => (hasDerivWithinAt_inner_const _ (H.arcA u hu)).congr_deriv
        (by rw [real_inner_smul_left, inner_v1_e2'])) le_rfl hu.1 hu.2
      (fun w hw => mul_nonpos_of_nonneg_of_nonpos (H.posA w ⟨hw.1, hw.2.trans hu.2⟩).le
        (neg_nonpos.mpr (H.sin_theta_add_sub_nonneg ⟨hw.1, hw.2.trans hu.2⟩ ht)))
    simp only [← H.close] at this
    exact this.trans (hC κ H.memκ)
  have hAκ := hA κ H.memκ
  have hPp : ⟪Pp, e2 t⟫ ≤ ⟪C t, e2 t⟫ := by
    rw [H.segPp, inner_add_left, real_inner_smul_left, inner_v1_e2']
    nlinarith [mul_nonneg H.l₂_nonneg (H.sin_theta_add_sub_nonneg H.memκ ht)]
  have hq0 : ⟪q 0, e2 t⟫ ≤ ⟪C t, e2 t⟫ := by
    rw [H.segq0, inner_add_left, real_inner_smul_left, inner_neg_left, inner_ex_e2]
    nlinarith [mul_nonneg H.μ₂_nonneg (H.sin_nonneg' ht)]
  have hPm : ⟪Pm, e2 t⟫ ≤ ⟪C t, e2 t⟫ := by
    have h := hC 0 H.mem0
    rw [H.segC0, inner_add_left, real_inner_smul_left, inner_ex_e2] at h
    nlinarith [mul_nonneg H.μ₁_nonneg (H.sin_nonneg' ht)]
  have hqκ : ⟪q κ, e2 t⟫ ≤ ⟪C t, e2 t⟫ := by
    have h := hPm
    rw [H.segPm, inner_add_left, real_inner_smul_left, inner_neg_left, inner_v1_e2'] at h
    nlinarith [mul_nonneg H.l₁_nonneg (H.sin_theta_add_sub_nonneg H.memκ ht)]
  have hq : ∀ u ∈ Icc 0 κ, ⟪q u, e2 t⟫ ≤ ⟪C t, e2 t⟫ := fun u hu =>
    (H.q_le_max _ (by rw [e2_zero]; exact H.sin_nonneg' ht) hu).trans (max_le hq0 hqκ)
  rintro w ((((((⟨u, hu, rfl⟩ | hw) | hw) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | hw) | hw)
  · exact hq u hu
  · exact seg_le (hq κ H.memκ) hPm w hw
  · exact seg_le hPm (hC 0 H.mem0) w hw
  · exact hC u hu
  · exact hA u hu
  · exact seg_le hAκ hPp w hw
  · exact seg_le hPp hq0 w hw

/-! ### Normals with `n₀ ≥ 0` minimized on the corner path -/

/-- If `n₀ ≥ 0`, `n · v₁(κ) ≤ 0` and `n · z` is minimized over the corner path at `p`, then
`n · z` is minimized over the whole curve at `p`: along `P⁻ → C → A → P⁺` the function is
unimodal (it increases, then decreases) because the tangent turns monotonically. -/
theorem supp_chain (n p : ℝ²) (hn0 : 0 ≤ n 0) (hv : ⟪v1 θ κ, n⟫ ≤ 0)
    (hq : ∀ u ∈ Icc 0 κ, ⟪p, n⟫ ≤ ⟪q u, n⟫) :
    ∀ w ∈ curve κ A C q Pm Pp, ⟪p, n⟫ ≤ ⟪w, n⟫ := by
  have hPm : ⟪p, n⟫ ≤ ⟪Pm, n⟫ := by
    rw [H.segPm, inner_add_left, real_inner_smul_left, inner_neg_left]
    nlinarith [hq κ H.memκ, mul_nonneg H.l₁_nonneg (neg_nonneg.mpr hv)]
  have hC0 : ⟪p, n⟫ ≤ ⟪C 0, n⟫ := by
    rw [H.segC0, inner_add_left, real_inner_smul_left, inner_ex_coords]
    nlinarith [mul_nonneg H.μ₁_nonneg hn0]
  have hPp : ⟪p, n⟫ ≤ ⟪Pp, n⟫ := by
    have h := hq 0 H.mem0
    rw [H.segq0, inner_add_left, real_inner_smul_left, inner_neg_left, inner_ex_coords] at h
    nlinarith [mul_nonneg H.μ₂_nonneg hn0]
  have hAκ : ⟪p, n⟫ ≤ ⟪A κ, n⟫ := by
    have h := hPp
    rw [H.segPp, inner_add_left, real_inner_smul_left] at h
    nlinarith [mul_nonneg H.l₂_nonneg (neg_nonneg.mpr hv)]
  have dC : ∀ u ∈ Icc 0 κ, HasDerivWithinAt (fun u => ⟪C u, n⟫)
      (ρC u * (n 0 * cos u + n 1 * sin u)) (Icc 0 κ) u := fun u hu =>
    (hasDerivWithinAt_inner_const n (H.arcC u hu)).congr_deriv
      (by rw [real_inner_smul_left, inner_v2_coords])
  have dA : ∀ u ∈ Icc 0 κ, HasDerivWithinAt (fun u => ⟪A u, n⟫)
      (ρA u * (n 0 * cos (θ + u) + n 1 * sin (θ + u))) (Icc 0 κ) u := fun u hu =>
    (hasDerivWithinAt_inner_const n (H.arcA u hu)).congr_deriv
      (by rw [real_inner_smul_left, inner_v1_coords])
  have hκπ := H.κ_le_pi_div_two
  have hA0 : ⟪p, n⟫ ≤ ⟪A 0, n⟫ := by
    by_cases hneg : ∃ u0 ∈ Icc 0 κ, n 0 * cos u0 + n 1 * sin u0 < 0
    · obtain ⟨u0, hu0, h0⟩ := hneg
      have := le_of_deriv_nonpos' dA le_rfl H.κ_pos.le le_rfl (fun u hu =>
        mul_nonpos_of_nonneg_of_nonpos (H.posA u hu).le
          (psi_le hn0 hu0.1 (by linarith [hu0.2, hu.1, H.h0]) (by linarith [hu.2, H.κ_le]) h0))
      exact hAκ.trans this
    · push Not at hneg
      have := le_of_deriv_nonneg' dC le_rfl H.κ_pos.le le_rfl (fun u hu =>
        mul_nonneg (H.posC u hu).le (hneg u hu))
      simp only [H.close] at this
      exact hC0.trans this
  have hCκ : ⟪p, n⟫ ≤ ⟪C κ, n⟫ := by rw [H.close]; exact hA0
  have hCs : ∀ u ∈ Icc 0 κ, ⟪p, n⟫ ≤ ⟪C u, n⟫ := fun u hu =>
    (le_min hC0 hCκ).trans (min_le_of_deriv dC (fun x hx y hy hxy h =>
      mul_nonpos_of_nonneg_of_nonpos (H.posC y hy).le
        (psi_le hn0 hx.1 hxy (by linarith [hy.2, pi_pos])
          (neg_of_mul_neg_right h (H.posC x hx).le))) hu)
  have hAs : ∀ u ∈ Icc 0 κ, ⟪p, n⟫ ≤ ⟪A u, n⟫ := fun u hu =>
    (le_min hA0 hAκ).trans (min_le_of_deriv dA (fun x hx y hy hxy h =>
      mul_nonpos_of_nonneg_of_nonpos (H.posA y hy).le
        (psi_le hn0 (by linarith [hx.1, H.h0, pi_pos]) (by linarith) (by linarith [hy.2, H.κ_le])
          (neg_of_mul_neg_right h (H.posA x hx).le))) hu)
  rintro w ((((((⟨u, hu, rfl⟩ | hw) | hw) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | hw) | hw)
  · exact hq u hu
  · exact seg_ge (hq κ H.memκ) hPm w hw
  · exact seg_ge hPm hC0 w hw
  · exact hCs u hu
  · exact hAs u hu
  · exact seg_ge hAκ hPp w hw
  · exact seg_ge hPp (hq 0 H.mem0) w hw

omit H in
theorem nvec_eq (t : ℝ) :
    ρA t • e1 θ t + ρC t • e2 t = !₂[-Qy θ ρA ρC t, Qx θ ρA ρC t] := by
  rw [e1_eq, e2_eq]
  ext i; fin_cases i <;> simp [Qx, Qy] <;> ring

/-- The supporting normal `−(ϱ_A e₁ + ϱ_C e₂)(t)` at `q(t)`. -/
theorem supp_q {t : ℝ} (ht : t ∈ Icc 0 κ) :
    ∀ w ∈ curve κ A C q Pm Pp,
      ⟪q t, ρA t • e1 θ t + ρC t • e2 t⟫ ≤ ⟪w, ρA t • e1 θ t + ρC t • e2 t⟫ := by
  have hv : ⟪v1 θ κ, ρA t • e1 θ t + ρC t • e2 t⟫ ≤ 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_v1_e1',
      inner_v1_e2']
    nlinarith [mul_nonneg (H.posA t ht).le (neg_nonneg.mpr (H.sin_sub_nonpos ht H.memκ ht.2)),
      mul_nonneg (H.posC t ht).le (H.sin_theta_add_sub_nonneg H.memκ ht)]
  rw [nvec_eq] at hv ⊢
  refine H.supp_chain _ _ (by simp; linarith [H.Qy_neg ht]) hv (fun u hu => ?_)
  have := le_of_deriv_sign' (f := fun u => -⟪q u, !₂[-Qy θ ρA ρC t, Qx θ ρA ρC t]⟫)
    (f' := fun u => -⟪-(ρA u • v1 θ u) - ρC u • v2 u, !₂[-Qy θ ρA ρC t, Qx θ ρA ρC t]⟫)
    (fun u hu => (hasDerivWithinAt_inner_const _ (H.arcq u hu)).neg) ht hu
    (fun u hu hut => by
      simp only [Qvec_inner]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [H.Qx_eq hu, H.Qx_eq ht]
      have hp := mul_pos (neg_pos.mpr (H.Qy_neg hu)) (neg_pos.mpr (H.Qy_neg ht))
      have hs := H.slope_mono hu ht hut
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith : slope θ ρA ρC u - slope θ ρA ρC t ≤ 0)])
    (fun u hu htu => by
      simp only [Qvec_inner]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [H.Qx_eq hu, H.Qx_eq ht]
      have hp := mul_pos (neg_pos.mpr (H.Qy_neg hu)) (neg_pos.mpr (H.Qy_neg ht))
      have hs := H.slope_mono ht hu htu
      nlinarith [mul_nonneg hp.le (by linarith : 0 ≤ slope θ ρA ρC u - slope θ ρA ρC t)])
  linarith

/-- The top: `z₂ ≤ q(0)₂` on the curve. -/
theorem supp_top : ∀ w ∈ curve κ A C q Pm Pp, ⟪q 0, !₂[0, -1]⟫ ≤ ⟪w, !₂[0, -1]⟫ := by
  refine H.supp_chain _ _ (by simp) ?_ (fun u hu => ?_)
  · rw [inner_v1_coords]; simp; exact H.sin_theta_add_nonneg H.memκ
  · exact le_of_deriv_nonneg' (f := fun u => ⟪q u, !₂[0, -1]⟫)
      (f' := fun u => ⟪-(ρA u • v1 θ u) - ρC u • v2 u, !₂[0, -1]⟫)
      (fun u hu => hasDerivWithinAt_inner_const _ (H.arcq u hu)) le_rfl hu.1 hu.2
      (fun w hw => by
        rw [Qvec_inner]; simp
        linarith [H.Qy_neg ⟨hw.1, hw.2.trans hu.2⟩])

/-- The side `[q(κ), P⁻]`: `e₁(κ) · z ≥ e₁(κ) · q(κ)` on the curve. -/
theorem supp_side : ∀ w ∈ curve κ A C q Pm Pp, ⟪q κ, e1 θ κ⟫ ≤ ⟪w, e1 θ κ⟫ := by
  refine H.supp_chain _ _ (by rw [e1_zero]; exact H.sin_theta_add_nonneg H.memκ)
    (by rw [inner_v1_e1', sub_self, sin_zero]) (fun u hu => ?_)
  exact le_of_deriv_nonpos' (f := fun u => ⟪q u, e1 θ κ⟫)
    (f' := fun u => -(ρA u * sin (κ - u)) - ρC u * sin (θ + κ - u))
    (fun u hu => (hasDerivWithinAt_inner_const _ (H.arcq u hu)).congr_deriv (by
      rw [inner_sub_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left,
        inner_v1_e1', inner_v2_e1']))
    hu.1 hu.2 le_rfl
    (fun w hw => by
      have hw' : w ∈ Icc 0 κ := ⟨hu.1.trans hw.1, hw.2⟩
      nlinarith [mul_nonneg (H.posA w hw').le (H.sin_sub_nonneg H.memκ hw' hw.2),
        mul_nonneg (H.posC w hw').le (H.sin_theta_add_sub_nonneg H.memκ hw')])


/-! ### The body -/

theorem isCompact_curve : IsCompact (curve κ A C q Pm Pp) := by
  have hs : ∀ x y : ℝ², IsCompact (segment ℝ x y) := fun x y => by
    rw [← convexHull_pair]; exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.toFinite _)
  unfold curve
  exact ((((((isCompact_Icc.image_of_continuousOn H.contq).union (hs _ _)).union (hs _ _)).union
    (isCompact_Icc.image_of_continuousOn H.contC)).union
    (isCompact_Icc.image_of_continuousOn H.contA)).union (hs _ _)).union (hs _ _)

theorem isCompact_body : IsCompact (body κ A C q Pm Pp) :=
  Teardrop.isCompact_convexHull H.isCompact_curve

omit H in
theorem convex_body : Convex ℝ (body κ A C q Pm Pp) := convex_convexHull ℝ _

omit H in
theorem A_mem {u : ℝ} (hu : u ∈ Icc 0 κ) : A u ∈ curve κ A C q Pm Pp :=
  Or.inl (Or.inl (Or.inr ⟨u, hu, rfl⟩))

omit H in
theorem C_mem {u : ℝ} (hu : u ∈ Icc 0 κ) : C u ∈ curve κ A C q Pm Pp :=
  Or.inl (Or.inl (Or.inl (Or.inr ⟨u, hu, rfl⟩)))

/-- If `n · z` is constant on the curve, then `n = 0`: the body has nonempty interior. -/
theorem interior_body_nonempty : (interior (body κ A C q Pm Pp)).Nonempty := by
  rw [body, interior_convexHull_nonempty_iff_affineSpan_eq_top]
  by_contra hne
  have hA0 : A 0 ∈ curve κ A C q Pm Pp := A_mem H.mem0
  have hdir : (affineSpan ℝ (curve κ A C q Pm Pp)).direction ≠ ⊤ := fun h =>
    hne ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨A 0, mem_affineSpan ℝ hA0⟩).mp h)
  have hperp : (affineSpan ℝ (curve κ A C q Pm Pp)).directionᗮ ≠ ⊥ := fun h =>
    hdir (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp
  have hconst : ∀ z ∈ curve κ A C q Pm Pp, ⟪z, n⟫ = ⟪A 0, n⟫ := fun z hz => by
    have := Submodule.inner_right_of_mem_orthogonal
      (AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hz) (mem_affineSpan ℝ hA0)) hn
    rw [vsub_eq_sub, inner_sub_left] at this
    linarith
  set u0 := κ / 2
  have hu0 : u0 ∈ Ioo 0 κ := ⟨by simp only [u0]; linarith [H.κ_pos], by simp only [u0]; linarith [H.κ_pos]⟩
  have key : ∀ (F : ℝ → ℝ²) (r : ℝ → ℝ) (v : ℝ → ℝ²),
      (∀ u ∈ Icc 0 κ, HasDerivWithinAt F (r u • v u) (Icc 0 κ) u) →
      (∀ u ∈ Icc 0 κ, F u ∈ curve κ A C q Pm Pp) → 0 < r u0 → ⟪v u0, n⟫ = 0 := by
    intro F r v hF hmem hr
    have h1 := hasDerivAt_of_mem_Ioo
      (hasDerivWithinAt_inner_const n (hF u0 (Ioo_subset_Icc_self hu0))) hu0
    have h2 : HasDerivAt (fun u => ⟪F u, n⟫) 0 u0 := by
      refine (hasDerivAt_const u0 ⟪A 0, n⟫).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hu0.1 hu0.2] with u hu
      exact hconst _ (hmem u hu)
    have := h1.unique h2
    rw [real_inner_smul_left] at this
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have e1' := key A ρA (v1 θ) H.arcA (fun u hu => A_mem hu) (H.posA u0 (Ioo_subset_Icc_self hu0))
  have e2' := key C ρC v2 H.arcC (fun u hu => C_mem hu) (H.posC u0 (Ioo_subset_Icc_self hu0))
  rw [inner_v1_coords] at e1'
  rw [inner_v2_coords] at e2'
  have hs := H.sin_pos
  have hsc := sin_sq_add_cos_sq u0
  rw [cos_add, sin_add] at e1'
  have h0 : n 0 * sin θ = 0 := by
    linear_combination (-sin u0) * e1' + (sin θ * cos u0 + cos θ * sin u0) * e2' -
      n 0 * sin θ * hsc
  have h1 : n 1 * sin θ = 0 := by
    linear_combination (cos u0) * e1' - (cos θ * cos u0 - sin θ * sin u0) * e2' -
      n 1 * sin θ * hsc
  apply hn0
  ext i; fin_cases i
  · simpa [hs.ne'] using h0
  · simpa [hs.ne'] using h1

theorem supp_e1_body {t : ℝ} (ht : t ∈ Icc 0 κ) :
    ∀ z ∈ body κ A C q Pm Pp, ⟪z, e1 θ t⟫ ≤ ⟪A t, e1 θ t⟫ := hull_le (H.supp_e1 ht)

theorem supp_e2_body {t : ℝ} (ht : t ∈ Icc 0 κ) :
    ∀ z ∈ body κ A C q Pm Pp, ⟪z, e2 t⟫ ≤ ⟪C t, e2 t⟫ := hull_le (H.supp_e2 ht)

theorem supp_q_body {t : ℝ} (ht : t ∈ Icc 0 κ) :
    ∀ z ∈ body κ A C q Pm Pp,
      ⟪q t, ρA t • e1 θ t + ρC t • e2 t⟫ ≤ ⟪z, ρA t • e1 θ t + ρC t • e2 t⟫ :=
  hull_ge (H.supp_q ht)

/-- Every point of the curve is a boundary point of the body. -/
theorem curve_subset_frontier : curve κ A C q Pm Pp ⊆ frontier (body κ A C q Pm Pp) := by
  have hsub : curve κ A C q Pm Pp ⊆ body κ A C q Pm Pp := subset_convexHull ℝ _
  intro w hw
  have hwK := hsub hw
  rcases hw with ((((((⟨u, hu, rfl⟩ | hw) | hw) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | hw) | hw)
  · refine mem_frontier_of_support' hwK ?_ (H.supp_q_body hu)
    rw [nvec_eq]; intro h
    have := congrArg (fun z : ℝ² => z 0) h
    simp at this; linarith [H.Qy_neg hu]
  · rw [H.segPm] at hw
    have he := seg_eq (n := e1 θ κ) (by rw [inner_neg_left, inner_v1_e1', sub_self, sin_zero, neg_zero]) w hw
    refine mem_frontier_of_support' hwK (e1_ne_zero θ κ) (fun z hz => ?_)
    rw [he]; exact hull_ge H.supp_side z hz
  · rw [H.segC0] at hw
    have he := seg_eq (n := e2 0) (by rw [inner_ex_e2, sin_zero]) w hw
    refine mem_frontier_of_support hwK (e2_ne_zero 0) (fun z hz => ?_)
    rw [he, show ⟪Pm, e2 0⟫ = ⟪C 0, e2 0⟫ by
      rw [H.segC0, inner_add_left, real_inner_smul_left, inner_ex_e2, sin_zero, mul_zero, add_zero]]
    exact H.supp_e2_body H.mem0 z hz
  · exact mem_frontier_of_support hwK (e2_ne_zero u) (H.supp_e2_body hu)
  · exact mem_frontier_of_support hwK (e1_ne_zero θ u) (H.supp_e1_body hu)
  · rw [H.segPp] at hw
    have he := seg_eq (n := e1 θ κ) (by rw [inner_v1_e1', sub_self, sin_zero]) w hw
    refine mem_frontier_of_support hwK (e1_ne_zero θ κ) (fun z hz => ?_)
    rw [he]; exact H.supp_e1_body H.memκ z hz
  · rw [H.segq0] at hw
    have he := seg_eq (n := !₂[0, -1]) (by rw [inner_neg_left, inner_ex_coords]; simp) w hw
    refine mem_frontier_of_support' (n := !₂[0, -1]) hwK (by
      intro h; have := congrArg (fun z : ℝ² => z 1) h; simp at this) (fun z hz => ?_)
    rw [he, show ⟪Pp, !₂[0, -1]⟫ = ⟪q 0, !₂[0, -1]⟫ by
      rw [H.segq0, inner_add_left, real_inner_smul_left, inner_neg_left, inner_ex_coords]; simp]
    exact hull_ge H.supp_top z hz

end Hyp

/-- **Lemma 14.2.4** (Convexity of the three contact arcs). Under the hypotheses `Hyp` (the
printed ones, see the module docstring), the convex hull `K` of the closed curve
`q → P⁻ → C → A → P⁺ → q` is a convex body (compact, convex, with nonempty interior), the
whole curve lies on its boundary, and the outward normals `e₁(t)`, `e₂(t)`,
`−(ϱ_A e₁ + ϱ_C e₂)(t)` support `K` at `A(t)`, `C(t)`, `q(t)` for every `t ∈ [0, κ]`.
Not proved: that the curve is all of `∂K`. -/
theorem lemma_14_2_4 {θ κ : ℝ} {ρA ρC dA dC : ℝ → ℝ} {A C q : ℝ → ℝ²} {Pm Pp : ℝ²}
    {l₁ μ₁ l₂ μ₂ : ℝ} (H : Hyp θ κ ρA ρC dA dC A C q Pm Pp l₁ μ₁ l₂ μ₂) :
    IsCompact (body κ A C q Pm Pp) ∧ Convex ℝ (body κ A C q Pm Pp) ∧
    (interior (body κ A C q Pm Pp)).Nonempty ∧
    curve κ A C q Pm Pp ⊆ frontier (body κ A C q Pm Pp) ∧
    (∀ t ∈ Icc 0 κ, ∀ z ∈ body κ A C q Pm Pp, ⟪z - A t, e1 θ t⟫ ≤ 0) ∧
    (∀ t ∈ Icc 0 κ, ∀ z ∈ body κ A C q Pm Pp, ⟪z - C t, e2 t⟫ ≤ 0) ∧
    (∀ t ∈ Icc 0 κ, ∀ z ∈ body κ A C q Pm Pp,
      ⟪z - q t, -(ρA t • e1 θ t + ρC t • e2 t)⟫ ≤ 0) := by
  refine ⟨H.isCompact_body, convex_convexHull ℝ _, H.interior_body_nonempty,
    H.curve_subset_frontier, fun t ht z hz => ?_, fun t ht z hz => ?_, fun t ht z hz => ?_⟩
  · rw [inner_sub_left]; linarith [H.supp_e1_body ht z hz]
  · rw [inner_sub_left]; linarith [H.supp_e2_body ht z hz]
  · rw [inner_neg_right, inner_sub_left]; linarith [H.supp_q_body ht z hz]

end AngledSofa.Paper.L1424
