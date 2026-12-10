import SofaProof.AcuteMono.GreenPiece

/-!
# Lemma 9.6.7: area variation at balanced contacts

**Lemma 9.6.7** (Area variation at balanced contacts). Suppose a closed oriented curve consists
of finitely many smoothly varying pieces, each smooth up to its moving endpoints. Group the arcs
by their common time `t`. Write `ν_z(t) dt` for the signed normal measure on an arc `z`, so
`h · ν_z = ± h × z'` with the sign determined by traversal in increasing or decreasing `t`.
Suppose the normal measures in a group sum to zero at each time. The arcs in that group consist
of the corner `q` when present and contacts `z` satisfying `ν_z = b_z u_{α_z}` and
`(z − q) · u_{α_z}` constant under the variation. With a dot denoting variation at fixed `t`,
the contribution of the group to the derivative of signed area is
`−∫ ∑_{z ≠ q} b_z α̇_z (z − q) · v_{α_z} dt`, where the sum is over contact arcs. Straight
segments on fixed lines contribute zero.

## Formalization

Points of `ℝ²` are written in coordinates `(X, Y)`; `u_ψ = (cos ψ, sin ψ)`,
`v_ψ = (− sin ψ, cos ψ)` and `p × q = p₀ q₁ − p₁ q₀`, as in the rest of the development.
The variation parameter is `λ` (written `l`).

**Pieces.** Piece `k : Fin N` is `t ↦ (X k l t, Y k l t)` for `t` from `a k l` to `b k l` (in
either order: `a k l > b k l` means traversal in decreasing `t`). Its signed area is
`½ ∫_{a}^{b} (X ∂_t Y − Y ∂_t X) dt` (`pieceArea`), and the curve's signed area `closedArea`
is the sum over the pieces. The curve is closed: the end of piece `k` is the start of piece
`k + 1` (cyclically, `finRotate N`), for every `l`.

**Smoothness.** "Smoothly varying, smooth up to the moving endpoints" is formalized by the
existence of the partial derivatives `Xl = ∂_l X`, `Xt = ∂_t X`, `Xtl = ∂_l ∂_t X = ∂_t ∂_l X`
(and the same for `Y`) with `X` differentiable as a function of `(l, t)` and `Xl, Xt, Xtl`
continuous (`PieceSmooth`): this is a `C²`-type hypothesis, weaker than smoothness. Each piece
is assumed to be given on all of `ℝ × ℝ` (a smooth extension past its moving ends); this is the
one restriction against the printed wording "smooth up to its moving endpoints".

**Results.**
* `lem967_closed` (the first step of the printed proof: rescale, integrate by parts, the
  junction terms cancel in pairs): the derivative of the signed area is
  `∑_k ∫_{a_k}^{b_k} ż_k × ∂_t z_k dt`, with `ż` the variation at fixed `t`.
* `lem967_group_pointwise` (the second step: subtract `q̇` using `∑ ν_z = 0`; the corner term
  vanishes; differentiate the contact equation): at each time,
  `∑_{z in group} ż · ν_z = −∑_{contacts} b_z α̇_z (z − q) · v_{α_z}`.
* `lem967_segment`: a piece on a fixed line contributes zero.
* `lem967`: the assembled statement. The pieces are sorted into groups `g` (`grp k = some g`),
  each with a common time interval `[s g, e g]` traversed by every piece of the group in one of
  the two directions, and fixed-line segments (`grp k = none`). The derivative of the signed
  area is the sum over the groups of `−∫_{s g}^{e g} ∑_{contacts} b_z α̇_z (z − q) · v_{α_z} dt`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

/-! ## Differentiation under the integral sign -/

/-- Differentiation under the integral sign over a fixed interval, for an integrand with a
jointly continuous partial derivative. -/
theorem hasDerivAt_intervalIntegral_param {g g' : ℝ → ℝ → ℝ}
    (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) (hg' : Continuous fun p : ℝ × ℝ => g' p.1 p.2)
    (hd : ∀ l t, HasDerivAt (fun m => g m t) (g' l t) l) (α β l₀ : ℝ) :
    HasDerivAt (fun l => ∫ t in α..β, g l t) (∫ t in α..β, g' l₀ t) l₀ := by
  have hK : IsCompact (Metric.closedBall l₀ 1 ×ˢ [[α, β]]) :=
    (isCompact_closedBall l₀ 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg'.continuousOn
  have hgc : ∀ l, Continuous (g l) := fun l => hg.comp (Continuous.prodMk_right l)
  have hg'c : ∀ l, Continuous (g' l) := fun l => hg'.comp (Continuous.prodMk_right l)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) (s := Metric.ball l₀ 1) (Metric.ball_mem_nhds l₀ one_pos)
    (Eventually.of_forall fun l => (hgc l).aestronglyMeasurable)
    ((hgc l₀).intervalIntegrable _ _) (hg'c l₀).aestronglyMeasurable
    (ae_of_all _ fun t ht l hl => hC (l, t) ⟨Metric.ball_subset_closedBall hl,
      uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (ae_of_all _ fun t _ l _ => hd l t)).2

/-! ## One piece -/

/-- The linear map `(dl, dt) ↦ p dl + q dt`. -/
def lin2 (p q : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem lin2_apply (p q : ℝ) (z : ℝ × ℝ) : lin2 p q z = p * z.1 + q * z.2 := by
  simp [lin2]

/-- The smoothness of one coordinate `X` of a piece: `X` is differentiable in `(l, t)` with
partial derivatives `Xl = ∂_l X`, `Xt = ∂_t X`, and `Xtl = ∂_l Xt = ∂_t Xl`; `Xl`, `Xt`, `Xtl`
are jointly continuous. -/
structure PieceSmooth (X Xl Xt Xtl : ℝ → ℝ → ℝ) : Prop where
  fderiv : ∀ l t, HasFDerivAt (fun p : ℝ × ℝ => X p.1 p.2) (lin2 (Xl l t) (Xt l t)) (l, t)
  deriv_t_l : ∀ l t, HasDerivAt (fun m => Xt m t) (Xtl l t) l
  deriv_l_t : ∀ l t, HasDerivAt (Xl l) (Xtl l t) t
  cont_l : Continuous fun p : ℝ × ℝ => Xl p.1 p.2
  cont_t : Continuous fun p : ℝ × ℝ => Xt p.1 p.2
  cont_tl : Continuous fun p : ℝ × ℝ => Xtl p.1 p.2

namespace PieceSmooth

variable {X Xl Xt Xtl : ℝ → ℝ → ℝ} (h : PieceSmooth X Xl Xt Xtl)
include h

theorem cont : Continuous fun p : ℝ × ℝ => X p.1 p.2 :=
  continuous_iff_continuousAt.2 fun p => (h.fderiv p.1 p.2).continuousAt

theorem deriv_l (l t : ℝ) : HasDerivAt (fun m => X m t) (Xl l t) l := by
  have h1 := (h.fderiv l t).comp_hasDerivAt l ((hasDerivAt_id' l).prodMk (hasDerivAt_const l t))
  simp only [lin2_apply, mul_one, mul_zero, add_zero] at h1
  exact h1

theorem deriv_t (l t : ℝ) : HasDerivAt (X l) (Xt l t) t := by
  have h1 : HasDerivAt (X l) (lin2 (Xl l t) (Xt l t) (0, 1)) t :=
    (h.fderiv l t).comp_hasDerivAt t ((hasDerivAt_const t l).prodMk (hasDerivAt_id t))
  simpa using h1

/-- The derivative of `X` along a moving end `c(l)`. -/
theorem deriv_end {c : ℝ → ℝ} {c' l₀ : ℝ} (hc : HasDerivAt c c' l₀) :
    HasDerivAt (fun l => X l (c l)) (Xl l₀ (c l₀) + Xt l₀ (c l₀) * c') l₀ := by
  have h1 := (h.fderiv l₀ (c l₀)).comp_hasDerivAt l₀ ((hasDerivAt_id' l₀).prodMk hc)
  simp only [lin2_apply, mul_one] at h1
  exact h1

theorem cont_slice_l (l : ℝ) : Continuous (Xl l) := h.cont_l.comp (Continuous.prodMk_right l)
theorem cont_slice_t (l : ℝ) : Continuous (Xt l) := h.cont_t.comp (Continuous.prodMk_right l)
theorem cont_slice (l : ℝ) : Continuous (X l) := h.cont.comp (Continuous.prodMk_right l)
theorem cont_slice_tl (l : ℝ) : Continuous (Xtl l) := h.cont_tl.comp (Continuous.prodMk_right l)

end PieceSmooth

/-- The signed area `½ ∫_a^b (X ∂_t Y − Y ∂_t X) dt` of a piece at parameter `l`. -/
def pieceArea (X Y : ℝ → ℝ → ℝ) (a b : ℝ → ℝ) (l : ℝ) : ℝ :=
  (∫ t in a l..b l, (X l t * deriv (Y l) t - Y l t * deriv (X l) t)) / 2

/-- The end term `X (Ẏ + Y_t c') − Y (Ẋ + X_t c')` at a moving end `c` with speed `c'`: the
cross product of the end point with its velocity. -/
def endTerm (X Y Xl Yl Xt Yt : ℝ → ℝ → ℝ) (l c c' : ℝ) : ℝ :=
  X l c * (Yl l c + Yt l c * c') - Y l c * (Xl l c + Xt l c * c')

/-- **One piece** (the rescaling and integration by parts in the proof of Lemma 9.6.7):
`d/dl ½ ∫_{a}^{b} z × ∂_t z = ∫_a^b ż × ∂_t z + ½ [z × (d/dl) z(end)]_a^b`. -/
theorem lem967_piece {X Y Xl Yl Xt Yt Xtl Ytl : ℝ → ℝ → ℝ} (hX : PieceSmooth X Xl Xt Xtl)
    (hY : PieceSmooth Y Yl Yt Ytl) {a b : ℝ → ℝ} {l₀ a' b' : ℝ} (ha : HasDerivAt a a' l₀)
    (hb : HasDerivAt b b' l₀) :
    HasDerivAt (pieceArea X Y a b)
      ((∫ t in a l₀..b l₀, (Xl l₀ t * Yt l₀ t - Yl l₀ t * Xt l₀ t)) +
        (endTerm X Y Xl Yl Xt Yt l₀ (b l₀) b' - endTerm X Y Xl Yl Xt Yt l₀ (a l₀) a') / 2) l₀ := by
  have e : pieceArea X Y a b =
      fun l => (∫ t in a l..b l, (X l t * Yt l t - Y l t * Xt l t)) / 2 := by
    funext l
    simp only [pieceArea, (hY.deriv_t _ _).deriv, (hX.deriv_t _ _).deriv]
  rw [e]
  set H : ℝ → ℝ → ℝ := fun l t => X l t * Yt l t - Y l t * Xt l t
  set H' : ℝ → ℝ → ℝ := fun l t =>
    Xl l t * Yt l t + X l t * Ytl l t - (Yl l t * Xt l t + Y l t * Xtl l t)
  have hHc : Continuous fun p : ℝ × ℝ => H p.1 p.2 :=
    (hX.cont.mul hY.cont_t).sub (hY.cont.mul hX.cont_t)
  have hH'c : Continuous fun p : ℝ × ℝ => H' p.1 p.2 :=
    ((hX.cont_l.mul hY.cont_t).add (hX.cont.mul hY.cont_tl)).sub
      ((hY.cont_l.mul hX.cont_t).add (hY.cont.mul hX.cont_tl))
  have hd : ∀ l t, HasDerivAt (fun m => H m t) (H' l t) l := fun l t =>
    ((hX.deriv_l l t).mul (hY.deriv_t_l l t)).sub ((hY.deriv_l l t).mul (hX.deriv_t_l l t))
  have hfix := hasDerivAt_intervalIntegral_param hHc hH'c hd (a l₀) (b l₀) l₀
  have hM := AcuteMono.hasDerivAt_integral_moving (H := H) ha hb hHc.continuousAt
    hHc.continuousAt (Eventually.of_forall fun l u v =>
      (hHc.comp (Continuous.prodMk_right l)).intervalIntegrable u v) hfix
  -- integration by parts
  have hibp : ∫ t in a l₀..b l₀,
      (Xt l₀ t * Yl l₀ t + X l₀ t * Ytl l₀ t - (Yt l₀ t * Xl l₀ t + Y l₀ t * Xtl l₀ t)) =
      (X l₀ (b l₀) * Yl l₀ (b l₀) - Y l₀ (b l₀) * Xl l₀ (b l₀)) -
        (X l₀ (a l₀) * Yl l₀ (a l₀) - Y l₀ (a l₀) * Xl l₀ (a l₀)) := by
    refine integral_eq_sub_of_hasDerivAt (fun t _ =>
      ((hX.deriv_t l₀ t).mul (hY.deriv_l_t l₀ t)).sub ((hY.deriv_t l₀ t).mul (hX.deriv_l_t l₀ t)))
      ?_
    have c1 := hX.cont_slice_t l₀; have c2 := hY.cont_slice_l l₀; have c3 := hX.cont_slice l₀
    have c4 := hY.cont_slice_tl l₀; have c5 := hY.cont_slice_t l₀; have c6 := hX.cont_slice_l l₀
    have c7 := hY.cont_slice l₀; have c8 := hX.cont_slice_tl l₀
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hA : Continuous fun t => Xl l₀ t * Yt l₀ t - Yl l₀ t * Xt l₀ t :=
    ((hX.cont_slice_l l₀).mul (hY.cont_slice_t l₀)).sub
      ((hY.cont_slice_l l₀).mul (hX.cont_slice_t l₀))
  have hB : Continuous fun t => X l₀ t * Ytl l₀ t - Y l₀ t * Xtl l₀ t :=
    ((hX.cont_slice l₀).mul (hY.cont_slice_tl l₀)).sub ((hY.cont_slice l₀).mul (hX.cont_slice_tl l₀))
  have hsplit : ∫ t in a l₀..b l₀, H' l₀ t =
      (∫ t in a l₀..b l₀, (Xl l₀ t * Yt l₀ t - Yl l₀ t * Xt l₀ t)) +
        ∫ t in a l₀..b l₀, (X l₀ t * Ytl l₀ t - Y l₀ t * Xtl l₀ t) := by
    rw [← integral_add (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)]
    congr 1; funext t; simp only [H']; ring
  have hsplit2 : ∫ t in a l₀..b l₀,
      (Xt l₀ t * Yl l₀ t + X l₀ t * Ytl l₀ t - (Yt l₀ t * Xl l₀ t + Y l₀ t * Xtl l₀ t)) =
      (∫ t in a l₀..b l₀, (X l₀ t * Ytl l₀ t - Y l₀ t * Xtl l₀ t)) -
        ∫ t in a l₀..b l₀, (Xl l₀ t * Yt l₀ t - Yl l₀ t * Xt l₀ t) := by
    rw [← integral_sub (hB.intervalIntegrable _ _) (hA.intervalIntegrable _ _)]
    congr 1; funext t; ring
  refine (hM.div_const 2).congr_deriv ?_
  rw [hsplit]
  rw [hsplit2] at hibp
  simp only [endTerm, H]
  linarith

/-! ## The closed curve -/

/-- The signed area `½ ∮ z × dz` of the closed curve formed by the pieces. -/
def closedArea {N : ℕ} (X Y : Fin N → ℝ → ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (l : ℝ) : ℝ :=
  ∑ k, pieceArea (X k) (Y k) (a k) (b k) l

/-- **Lemma 9.6.7, first step.** For a closed curve made of finitely many smoothly varying
pieces (the end of piece `k` is the start of piece `k + 1`, cyclically, for every `l`), the
junction terms cancel in pairs and
`d/dl ½ ∮ z × dz = ∑_k ∫_{a_k}^{b_k} ż_k × ∂_t z_k dt`, the variation `ż` taken at fixed `t`. -/
theorem lem967_closed {N : ℕ} {X Y Xl Yl Xt Yt Xtl Ytl : Fin N → ℝ → ℝ → ℝ}
    (hX : ∀ k, PieceSmooth (X k) (Xl k) (Xt k) (Xtl k))
    (hY : ∀ k, PieceSmooth (Y k) (Yl k) (Yt k) (Ytl k)) {a b : Fin N → ℝ → ℝ} {l₀ : ℝ}
    {a' b' : Fin N → ℝ} (ha : ∀ k, HasDerivAt (a k) (a' k) l₀)
    (hb : ∀ k, HasDerivAt (b k) (b' k) l₀)
    (hcX : ∀ k l, X k l (b k l) = X (finRotate N k) l (a (finRotate N k) l))
    (hcY : ∀ k l, Y k l (b k l) = Y (finRotate N k) l (a (finRotate N k) l)) :
    HasDerivAt (closedArea X Y a b)
      (∑ k, ∫ t in a k l₀..b k l₀, (Xl k l₀ t * Yt k l₀ t - Yl k l₀ t * Xt k l₀ t)) l₀ := by
  have hP := fun k => lem967_piece (hX k) (hY k) (ha k) (hb k)
  have hS := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hP k
  have hcl : closedArea X Y a b = fun l => ∑ k, pieceArea (X k) (Y k) (a k) (b k) l := rfl
  rw [hcl]
  refine hS.congr_deriv ?_
  -- the junction terms
  set E : Fin N → ℝ → ℝ → ℝ := fun k c c' =>
    endTerm (X k) (Y k) (Xl k) (Yl k) (Xt k) (Yt k) l₀ c c'
  have hjunc : ∀ k, E k (b k l₀) (b' k) =
      E (finRotate N k) (a (finRotate N k) l₀) (a' (finRotate N k)) := by
    intro k
    set k' := finRotate N k
    have dX := ((hX k).deriv_end (hb k)).unique
      (((hX k').deriv_end (ha k')).congr_of_eventuallyEq
        (Eventually.of_forall fun l => hcX k l))
    have dY := ((hY k).deriv_end (hb k)).unique
      (((hY k').deriv_end (ha k')).congr_of_eventuallyEq
        (Eventually.of_forall fun l => hcY k l))
    simp only [E, endTerm]
    rw [hcX k l₀, hcY k l₀, dX, dY]
  have hsum : ∑ k, E k (b k l₀) (b' k) = ∑ k, E k (a k l₀) (a' k) := by
    rw [Finset.sum_congr rfl fun k _ => hjunc k]
    exact Equiv.sum_comp (finRotate N) fun k => E k (a k l₀) (a' k)
  have : ∑ k, ((∫ t in a k l₀..b k l₀, (Xl k l₀ t * Yt k l₀ t - Yl k l₀ t * Xt k l₀ t)) +
      (E k (b k l₀) (b' k) - E k (a k l₀) (a' k)) / 2) =
      ∑ k, (∫ t in a k l₀..b k l₀, (Xl k l₀ t * Yt k l₀ t - Yl k l₀ t * Xt k l₀ t)) +
        ((∑ k, E k (b k l₀) (b' k)) - ∑ k, E k (a k l₀) (a' k)) / 2 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [E] at this hsum
  rw [this, hsum, sub_self, zero_div, add_zero]

/-! ## Groups at balanced contacts -/

/-- **Lemma 9.6.7, second step (pointwise).** At one time `t`, let the arcs of a group have
variations `(ẋ_k, ẏ_k)` (at fixed `t`) and signed normals `ν_k = ε_k (∂_t y_k, −∂_t x_k)`, with
`∑ ν_k = 0`. Each arc is either the corner (`ż_k = q̇`) or a contact with
`ν_k = b_k u_{α_k}` and `d/dl [(z_k − q) · u_{α_k}] = 0`. Then
`∑_k ż_k · ν_k = −∑_{contacts} b_k α̇_k (z_k − q) · v_{α_k}`. -/
theorem lem967_group_pointwise {ι : Type*} (s : Finset ι) (ctc : ι → Prop) [DecidablePred ctc]
    (ε x y xd yd xt yt bc al ald : ι → ℝ) (q₀ q₁ q₀d q₁d : ℝ)
    (hνx : ∑ k ∈ s, ε k * yt k = 0) (hνy : ∑ k ∈ s, ε k * xt k = 0)
    (hcorner : ∀ k ∈ s, ¬ ctc k → xd k = q₀d ∧ yd k = q₁d)
    (hnormal : ∀ k ∈ s, ctc k → ε k * yt k = bc k * cos (al k) ∧ -(ε k * xt k) = bc k * sin (al k))
    (hconst : ∀ k ∈ s, ctc k →
      (xd k - q₀d) * cos (al k) - (x k - q₀) * sin (al k) * ald k +
        ((yd k - q₁d) * sin (al k) + (y k - q₁) * cos (al k) * ald k) = 0) :
    ∑ k ∈ s, ε k * (xd k * yt k - yd k * xt k) =
      -∑ k ∈ s.filter ctc, bc k * ald k * (-(x k - q₀) * sin (al k) + (y k - q₁) * cos (al k)) := by
  have h1 : ∑ k ∈ s, ε k * (xd k * yt k - yd k * xt k) =
      ∑ k ∈ s, ε k * ((xd k - q₀d) * yt k - (yd k - q₁d) * xt k) := by
    have : ∑ k ∈ s, ε k * ((xd k - q₀d) * yt k - (yd k - q₁d) * xt k) =
        ∑ k ∈ s, ε k * (xd k * yt k - yd k * xt k) - q₀d * ∑ k ∈ s, ε k * yt k +
          q₁d * ∑ k ∈ s, ε k * xt k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, hνx, hνy]; ring
  rw [h1, ← Finset.sum_filter_add_sum_filter_not s ctc]
  have h2 : ∑ k ∈ s.filter (fun k => ¬ ctc k),
      ε k * ((xd k - q₀d) * yt k - (yd k - q₁d) * xt k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_filter] at hk
    obtain ⟨e1, e2⟩ := hcorner k hk.1 hk.2
    rw [e1, e2]; ring
  rw [h2, add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_filter] at hk
  obtain ⟨n1, n2⟩ := hnormal k hk.1 hk.2
  have hc := hconst k hk.1 hk.2
  have : ε k * ((xd k - q₀d) * yt k - (yd k - q₁d) * xt k) =
      (xd k - q₀d) * (ε k * yt k) + (yd k - q₁d) * (-(ε k * xt k)) := by ring
  rw [this, n1, n2]
  linear_combination bc k * hc

/-- **Straight segments on fixed lines contribute zero**: if a piece stays on the fixed line
`X cos ψ + Y sin ψ = h`, then `ż × ∂_t z = 0`. -/
theorem lem967_segment {X Y Xl Yl Xt Yt Xtl Ytl : ℝ → ℝ → ℝ} (hX : PieceSmooth X Xl Xt Xtl)
    (hY : PieceSmooth Y Yl Yt Ytl) {ψ h : ℝ} (hline : ∀ l t, X l t * cos ψ + Y l t * sin ψ = h)
    (l t : ℝ) : Xl l t * Yt l t - Yl l t * Xt l t = 0 := by
  have d1 := ((hX.deriv_l l t).mul_const (cos ψ)).add ((hY.deriv_l l t).mul_const (sin ψ))
  have d2 := ((hX.deriv_t l t).mul_const (cos ψ)).add ((hY.deriv_t l t).mul_const (sin ψ))
  have e1 := d1.unique ((hasDerivAt_const l h).congr_of_eventuallyEq
    (Eventually.of_forall fun m => hline m t))
  have e2 := d2.unique ((hasDerivAt_const t h).congr_of_eventuallyEq
    (Eventually.of_forall fun s => hline l s))
  have hcs := sin_sq_add_cos_sq ψ
  linear_combination (cos ψ * Yt l t - sin ψ * Xt l t) * e1 +
    (sin ψ * Xl l t - cos ψ * Yl l t) * e2 - (Xl l t * Yt l t - Yl l t * Xt l t) * hcs

/-- **Lemma 9.6.7** (Area variation at balanced contacts), assembled.

The closed curve consists of the pieces `k : Fin N` (`lem967_closed`). Each piece is either a
straight segment on a fixed line (`grp k = none`) or belongs to a group `g` (`grp k = some g`).
All pieces of group `g` are parametrized by the common time `t ∈ [s g, e g]`, each traversed in
increasing (`ε k = 1`) or decreasing (`ε k = -1`) time, so that its signed normal is
`ν_k = ε_k (∂_t Y_k, −∂_t X_k)`. At each time the normals of a group sum to zero. Each piece of
a group is the corner `q_g = (Q₀ g, Q₁ g)` (its variation at fixed `t` is `q̇_g`) or a contact
(`ctc k`) with `ν_k = b_k u_{α_k}` and `(z_k − q_g) · u_{α_k}` constant under the variation
(derivative zero at `l₀`). Then the derivative of the signed area is
`∑_g −∫_{s g}^{e g} ∑_{contacts k of g} b_k α̇_k (z_k − q_g) · v_{α_k} dt`,
with `v_ψ = (− sin ψ, cos ψ)`. -/
theorem lem967 {N : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {X Y Xl Yl Xt Yt Xtl Ytl : Fin N → ℝ → ℝ → ℝ}
    (hX : ∀ k, PieceSmooth (X k) (Xl k) (Xt k) (Xtl k))
    (hY : ∀ k, PieceSmooth (Y k) (Yl k) (Yt k) (Ytl k)) {a b : Fin N → ℝ → ℝ} {l₀ : ℝ}
    {a' b' : Fin N → ℝ} (ha : ∀ k, HasDerivAt (a k) (a' k) l₀)
    (hb : ∀ k, HasDerivAt (b k) (b' k) l₀)
    (hcX : ∀ k l, X k l (b k l) = X (finRotate N k) l (a (finRotate N k) l))
    (hcY : ∀ k l, Y k l (b k l) = Y (finRotate N k) l (a (finRotate N k) l))
    (grp : Fin N → Option G) (s e : G → ℝ) (ε : Fin N → ℝ)
    (hint : ∀ k g, grp k = some g →
      (a k l₀ = s g ∧ b k l₀ = e g ∧ ε k = 1) ∨ (a k l₀ = e g ∧ b k l₀ = s g ∧ ε k = -1))
    (hseg : ∀ k, grp k = none → ∃ ψ h, ∀ l t, X k l t * cos ψ + Y k l t * sin ψ = h)
    (hbal : ∀ g, ∀ t ∈ [[s g, e g]],
      (∑ k ∈ Finset.univ.filter (fun k => grp k = some g), ε k * Yt k l₀ t) = 0 ∧
        (∑ k ∈ Finset.univ.filter (fun k => grp k = some g), ε k * Xt k l₀ t) = 0)
    (Q₀ Q₁ : G → ℝ → ℝ → ℝ) (Q₀d Q₁d : G → ℝ → ℝ)
    (hQ₀ : ∀ g t, HasDerivAt (fun l => Q₀ g l t) (Q₀d g t) l₀)
    (hQ₁ : ∀ g t, HasDerivAt (fun l => Q₁ g l t) (Q₁d g t) l₀)
    (ctc : Fin N → Prop) [DecidablePred ctc] (bc : Fin N → ℝ → ℝ) (αc : Fin N → ℝ → ℝ → ℝ)
    (αd : Fin N → ℝ → ℝ) (hα : ∀ k t, HasDerivAt (fun l => αc k l t) (αd k t) l₀)
    (hcorner : ∀ k g, grp k = some g → ¬ ctc k → ∀ t ∈ [[s g, e g]],
      Xl k l₀ t = Q₀d g t ∧ Yl k l₀ t = Q₁d g t)
    (hnormal : ∀ k g, grp k = some g → ctc k → ∀ t ∈ [[s g, e g]],
      ε k * Yt k l₀ t = bc k t * cos (αc k l₀ t) ∧ -(ε k * Xt k l₀ t) = bc k t * sin (αc k l₀ t))
    (hconst : ∀ k g, grp k = some g → ctc k → ∀ t ∈ [[s g, e g]],
      HasDerivAt (fun l => (X k l t - Q₀ g l t) * cos (αc k l t) +
        (Y k l t - Q₁ g l t) * sin (αc k l t)) 0 l₀) :
    HasDerivAt (closedArea X Y a b)
      (∑ g, -∫ t in s g..e g, ∑ k ∈ (Finset.univ.filter (fun k => grp k = some g)).filter ctc,
        bc k t * αd k t * (-(X k l₀ t - Q₀ g l₀ t) * sin (αc k l₀ t) +
          (Y k l₀ t - Q₁ g l₀ t) * cos (αc k l₀ t))) l₀ := by
  refine (lem967_closed hX hY ha hb hcX hcY).congr_deriv ?_
  set f : Fin N → ℝ → ℝ := fun k t => Xl k l₀ t * Yt k l₀ t - Yl k l₀ t * Xt k l₀ t
  have hfc : ∀ k, Continuous (f k) := fun k =>
    (((hX k).cont_slice_l l₀).mul ((hY k).cont_slice_t l₀)).sub
      (((hY k).cont_slice_l l₀).mul ((hX k).cont_slice_t l₀))
  rw [← Finset.sum_fiberwise Finset.univ grp, Fintype.sum_option]
  have hnone : ∑ k ∈ Finset.univ.filter (fun k => grp k = none),
      ∫ t in a k l₀..b k l₀, f k t = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_filter] at hk
    obtain ⟨ψ, h, hl⟩ := hseg k hk.2
    have : f k = fun _ => 0 := funext fun t => lem967_segment (hX k) (hY k) hl l₀ t
    rw [this, intervalIntegral.integral_zero]
  simp only [f] at hnone
  rw [hnone, zero_add]
  refine Finset.sum_congr rfl fun g _ => ?_
  set S := Finset.univ.filter (fun k => grp k = some g)
  have h1 : ∀ k ∈ S, ∫ t in a k l₀..b k l₀, f k t = ε k * ∫ t in s g..e g, f k t := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rcases hint k g hk.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [h1, h2, h3, one_mul]
    · rw [h1, h2, h3, intervalIntegral.integral_symm, neg_one_mul]
  simp only [f] at h1
  rw [Finset.sum_congr rfl h1]
  simp only [← intervalIntegral.integral_const_mul]
  have hsum : ∫ t in s g..e g, ∑ k ∈ S, ε k * (Xl k l₀ t * Yt k l₀ t - Yl k l₀ t * Xt k l₀ t) =
      ∑ k ∈ S, ∫ t in s g..e g, ε k * (Xl k l₀ t * Yt k l₀ t - Yl k l₀ t * Xt k l₀ t) :=
    intervalIntegral.integral_finsetSum fun k _ =>
      ((continuous_const.mul (hfc k) : Continuous fun t =>
        ε k * (Xl k l₀ t * Yt k l₀ t - Yl k l₀ t * Xt k l₀ t)).intervalIntegrable _ _)
  rw [← hsum, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [lem967_group_pointwise S ctc ε (fun k => X k l₀ t) (fun k => Y k l₀ t)
    (fun k => Xl k l₀ t) (fun k => Yl k l₀ t) (fun k => Xt k l₀ t) (fun k => Yt k l₀ t)
    (fun k => bc k t) (fun k => αc k l₀ t) (fun k => αd k t) (Q₀ g l₀ t) (Q₁ g l₀ t)
    (Q₀d g t) (Q₁d g t) (hbal g t ht).1 (hbal g t ht).2
    (fun k hk hn => hcorner k g (Finset.mem_filter.1 hk).2 hn t ht)
    (fun k hk hc => hnormal k g (Finset.mem_filter.1 hk).2 hc t ht)
    (fun k hk hc => ?_)]
  have hd := (((((hX k).deriv_l l₀ t).sub (hQ₀ g t)).mul ((hα k t).cos)).add
    ((((hY k).deriv_l l₀ t).sub (hQ₁ g t)).mul ((hα k t).sin)))
  have := hd.unique (hconst k g (Finset.mem_filter.1 hk).2 hc t ht)
  simp only [Pi.sub_apply] at this
  linear_combination this

end AngledSofa.Paper
