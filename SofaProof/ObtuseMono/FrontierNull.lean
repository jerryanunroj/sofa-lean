import SofaProof.ObtuseMono.VolCont
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# The frontier of a sofa `sofaOfArm θ f` is null

For `0 < θ < π` and a continuous arm `f`, the frontier of `sofaOfArm θ f` has measure zero
(`volume_frontier_sofaOfArm`).  The sofa is `K \ N`: `K` is the convex cap, and `N` is the union of
the open wedges `{a_t < -1, b_t < -1}`, `t ∈ [0, θ]`.

* A point of the frontier of the sofa that is in the interior of the cap lies on the closure of
  some wedge: otherwise it satisfies `-1 < a_t ∨ -1 < b_t` for every `t`, and by compactness in
  `t` so do nearby points, which are then in the sofa.  Call these points *tight*.
* The frontier of the convex cap is null.
* The tight points are null, by the Lebesgue density theorem: at a tight point `p` on the closure
  of the wedge at time `t`, the open cone `p + {v : n_a · v < 0, n_b · v < 0}` lies in the wedge,
  hence outside the sofa, and it contains a ball of radius `κ r` inside the ball `B(p, r)`, with
  `κ = cos (θ / 2) / 4` independent of `p`, `t` and `r`.  So the density of the tight points is at
  most `1 - κ²` at each of their points.
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology MeasureTheory FiveSofa Metric

section General

variable {θ : ℝ} {f : ℝ → ℝ}

theorem dot_le_norm (e : EuclideanSpace ℝ (Fin 2)) {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    e 0 * a + e 1 * b ≤ ‖e‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  nlinarith [sq_nonneg (e 0 * b - e 1 * a)]

theorem continuous_aval_joint (hf : Continuous f) :
    Continuous fun z : EuclideanSpace ℝ (Fin 2) × ℝ => aval θ f z.2 (z.1 0) (z.1 1) := by
  have h1 := continuous_Y1 (θ := θ) hf
  have h2 := continuous_Y2 (θ := θ) hf
  unfold aval
  fun_prop

theorem continuous_bval_joint (hf : Continuous f) :
    Continuous fun z : EuclideanSpace ℝ (Fin 2) × ℝ => bval θ f z.2 (z.1 0) (z.1 1) := by
  have h1 := continuous_Y1 (θ := θ) hf
  have h2 := continuous_Y2 (θ := θ) hf
  unfold bval
  fun_prop

/-- Points off the closures of all wedges stay off them nearby, uniformly in the time. -/
theorem eventually_loose (hf : Continuous f) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ t ∈ Icc 0 θ, -1 < aval θ f t (p 0) (p 1) ∨ -1 < bval θ f t (p 0) (p 1)) :
    ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc 0 θ, -1 < aval θ f t (q 0) (q 1) ∨ -1 < bval θ f t (q 0) (q 1) := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) × ℝ |
      -1 < aval θ f z.2 (z.1 0) (z.1 1) ∨ -1 < bval θ f z.2 (z.1 0) (z.1 1)} :=
    (isOpen_lt continuous_const (continuous_aval_joint hf)).union
      (isOpen_lt continuous_const (continuous_bval_joint hf))
  exact hopen.mem_nhds (hp t ht)

/-- The tight points: points of the sofa on the closure of some wedge. -/
def tightSet (θ : ℝ) (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p ∈ sofaOfArm θ f ∧
    ∃ t ∈ Icc 0 θ, aval θ f t (p 0) (p 1) ≤ -1 ∧ bval θ f t (p 0) (p 1) ≤ -1}

theorem isClosed_tightSet (hf : Continuous f) : IsClosed (tightSet θ f) := by
  have e : tightSet θ f = sofaOfArm θ f ∩ {p | ∃ t ∈ Icc 0 θ,
      aval θ f t (p 0) (p 1) ≤ -1 ∧ bval θ f t (p 0) (p 1) ≤ -1} := rfl
  rw [e]
  refine (isClosed_sofaOfArm θ f).inter ?_
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  have hp' : ∀ t ∈ Icc 0 θ, -1 < aval θ f t (p 0) (p 1) ∨ -1 < bval θ f t (p 0) (p 1) := by
    intro t ht
    by_contra h
    push Not at h
    exact hp ⟨t, ht, h⟩
  filter_upwards [eventually_loose hf hp'] with q hq ⟨t, ht, h1, h2⟩
  rcases hq t ht with h | h <;> linarith

/-- The frontier of the sofa lies in the frontier of the cap and the tight points. -/
theorem frontier_subset (h0 : 0 < θ) (hπ : θ < π) (hf : Continuous f) :
    frontier (sofaOfArm θ f) ⊆ frontier (cap θ f) ∪ tightSet θ f := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  intro p hp
  have hpS : p ∈ sofaOfArm θ f := (isClosed_sofaOfArm θ f).frontier_subset hp
  by_contra hno
  simp only [mem_union, not_or] at hno
  obtain ⟨hfc, hti⟩ := hno
  have hmem := (mem_sofaOfArm_iff' h0 hs hf p).mp hpS
  have hint : p ∈ interior (cap θ f) := by
    rw [← self_sdiff_frontier]; exact ⟨hmem.1, hfc⟩
  have hp' : ∀ t ∈ Icc 0 θ, -1 < aval θ f t (p 0) (p 1) ∨ -1 < bval θ f t (p 0) (p 1) := by
    intro t ht
    by_contra h
    push Not at h
    exact hti ⟨hpS, t, ht, h⟩
  have hS : sofaOfArm θ f ∈ 𝓝 p := by
    filter_upwards [eventually_loose hf hp', mem_interior_iff_mem_nhds.mp hint] with q hq hc
    refine (mem_sofaOfArm_iff' h0 hs hf q).mpr ⟨hc, fun t ht hw => ?_⟩
    rcases hq t ht with h | h
    · exact lt_asymm h hw.1
    · exact lt_asymm h hw.2
  exact hp.2 (mem_interior_iff_mem_nhds.mpr hS)

/-- **A ball inside the wedge.**  At a tight point `p` on the closure of the wedge at time `t`,
the ball of radius `κ r`, `κ = cos (θ/2) / 4`, around `p + (r / (4 cos (θ/2))) d`,
`d = -(n_a + n_b)`, lies in `B(p, r)` and outside the sofa. -/
theorem ball_in_wedge (h0 : 0 < θ) (hπ : θ < π) (hf : Continuous f)
    {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : t ∈ Icc 0 θ)
    (ha : aval θ f t (p 0) (p 1) ≤ -1) (hb : bval θ f t (p 0) (p 1) ≤ -1) {r : ℝ} (hr : 0 < r) :
    ∃ m, ball m (cos (θ / 2) / 4 * r) ⊆ closedBall p r ∧
      ∀ w ∈ ball m (cos (θ / 2) / 4 * r), w ∉ sofaOfArm θ f := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  set c := cos (θ / 2) with hcdef
  have hc : 0 < c := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hc1 : c ≤ 1 := cos_le_one _
  have h1c : 1 + cos θ = 2 * c ^ 2 := by
    rw [hcdef, cos_sq (θ / 2), show 2 * (θ / 2) = θ by ring]; ring
  have hcos : cos θ = cos (θ - t) * cos t - sin (θ - t) * sin t := by
    rw [← cos_add, sub_add_cancel]
  set k := r / (4 * c) with hk
  have hk0 : 0 < k := by positivity
  have hkc : k * (1 + cos θ) = r * c / 2 := by
    rw [h1c, hk]; field_simp; ring
  set d0 := -sin (θ - t) + sin t
  set d1 := -cos (θ - t) - cos t
  set dv : EuclideanSpace ℝ (Fin 2) := !₂[d0, d1] with hdv
  have hd0 : dv 0 = d0 := by simp [hdv]
  have hd1 : dv 1 = d1 := by simp [hdv]
  have hDa : d0 * sin (θ - t) + d1 * cos (θ - t) = -(1 + cos θ) := by
    rw [hcos]; linear_combination (-1 : ℝ) * sin_sq_add_cos_sq (θ - t)
  have hDb : -(d0 * sin t) + d1 * cos t = -(1 + cos θ) := by
    rw [hcos]; linear_combination (-1 : ℝ) * sin_sq_add_cos_sq t
  have hnd : ‖dv‖ = 2 * c := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, hd0, hd1]
    have : d0 ^ 2 + d1 ^ 2 = (2 * c) ^ 2 := by
      have := sin_sq_add_cos_sq (θ - t)
      have := sin_sq_add_cos_sq t
      nlinarith [hcos, h1c]
    rw [this, Real.sqrt_sq (by positivity)]
  refine ⟨p + k • dv, ?_, ?_⟩
  · intro w hw
    rw [mem_ball] at hw
    rw [mem_closedBall]
    have hmp : dist (p + k • dv) p = r / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hk0, hnd,
        hk]
      field_simp; ring
    calc dist w p ≤ dist w (p + k • dv) + dist (p + k • dv) p := dist_triangle _ _ _
      _ ≤ c / 4 * r + r / 2 := by rw [hmp]; linarith
      _ ≤ r := by nlinarith
  · intro w hw hwS
    rw [mem_ball, dist_eq_norm] at hw
    set e := w - (p + k • dv) with he
    have hw0 : w 0 = p 0 + k * d0 + e 0 := by
      rw [he, PiLp.sub_apply, coord_add_smul', hd0]; ring
    have hw1 : w 1 = p 1 + k * d1 + e 1 := by
      rw [he, PiLp.sub_apply, coord_add_smul', hd1]; ring
    have Ea := dot_le_norm e (a := sin (θ - t)) (b := cos (θ - t)) (sin_sq_add_cos_sq _)
    have Eb := dot_le_norm e (a := -sin t) (b := cos t) (by rw [neg_sq]; exact sin_sq_add_cos_sq _)
    have hA : aval θ f t (w 0) (w 1) = aval θ f t (p 0) (p 1) +
        k * (d0 * sin (θ - t) + d1 * cos (θ - t)) + (e 0 * sin (θ - t) + e 1 * cos (θ - t)) := by
      rw [aval_sub θ f t (w 0) (w 1) (p 0) (p 1), hw0, hw1]; ring
    have hB : bval θ f t (w 0) (w 1) = bval θ f t (p 0) (p 1) +
        k * (-(d0 * sin t) + d1 * cos t) + (e 0 * -sin t + e 1 * cos t) := by
      rw [bval_sub θ f t (w 0) (w 1) (p 0) (p 1), hw0, hw1]; ring
    rw [hDa] at hA
    rw [hDb] at hB
    have hrc : 0 < r * c := mul_pos hr hc
    have hwA : aval θ f t (w 0) (w 1) < -1 := by
      rw [hA]; nlinarith
    have hwB : bval θ f t (w 0) (w 1) < -1 := by
      rw [hB]; nlinarith
    exact ((mem_sofaOfArm_iff' h0 hs hf w).mp hwS).2 t ht ⟨hwA, hwB⟩

/-- **The tight points are null** (Lebesgue density). -/
theorem volume_tightSet (h0 : 0 < θ) (hπ : θ < π) (hf : Continuous f) :
    volume (tightSet θ f) = 0 := by
  set E := tightSet θ f
  set c := cos (θ / 2) with hcdef
  have hc : 0 < c := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hc1 : c ≤ 1 := cos_le_one _
  set κ := c / 4 with hκdef
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκdef]; linarith
  set x : ENNReal := ENNReal.ofReal (κ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) with hxdef
  have hx0 : x ≠ 0 := by
    rw [hxdef, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hx1 : 1 - x < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hx0
  have key : ∀ p ∈ E, ∀ r : ℝ, 0 < r →
      volume (E ∩ closedBall p r) / volume (closedBall p r) ≤ 1 - x := by
    intro p hp r hr
    obtain ⟨-, t, ht, ha, hb⟩ := hp
    obtain ⟨m, hsub, hout⟩ := ball_in_wedge h0 hπ hf ht ha hb hr
    have hV0 : volume (closedBall p r) ≠ 0 := (measure_closedBall_pos volume p hr).ne'
    have hVt : volume (closedBall p r) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hB : volume (ball m (κ * r)) = x * volume (closedBall p r) := by
      rw [Measure.addHaar_ball_mul volume m hκ.le r, Measure.addHaar_closedBall_eq_addHaar_ball,
        Measure.addHaar_ball_center, Measure.addHaar_ball_center volume p r]
    have hdisj : E ∩ closedBall p r ⊆ closedBall p r \ ball m (κ * r) := by
      intro w ⟨hwE, hwB⟩
      exact ⟨hwB, fun h => hout w h hwE.1⟩
    have hle : volume (E ∩ closedBall p r) ≤ (1 - x) * volume (closedBall p r) := by
      calc volume (E ∩ closedBall p r) ≤ volume (closedBall p r \ ball m (κ * r)) :=
            measure_mono hdisj
        _ = volume (closedBall p r) - volume (ball m (κ * r)) :=
            measure_sdiff hsub measurableSet_ball.nullMeasurableSet
              (measure_ne_top_of_subset hsub hVt)
        _ = (1 - x) * volume (closedBall p r) := by
            rw [hB, ENNReal.sub_mul (fun _ _ => hVt), one_mul]
    exact ENNReal.div_le_of_le_mul hle
  have hae := Besicovitch.ae_tendsto_measure_inter_div volume E
  have hfalse : ∀ᵐ p ∂volume.restrict E, False := by
    filter_upwards [hae, ae_restrict_mem (isClosed_tightSet hf).measurableSet] with p hp hpE
    have h1 : (1 : ENNReal) ≤ 1 - x :=
      le_of_tendsto hp (eventually_nhdsWithin_of_forall fun r hr => key p hpE r hr)
    exact absurd h1 (not_le.mpr hx1)
  have : volume.restrict E = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← ae_iff.mp hfalse]
    simp
  exact Measure.restrict_eq_zero.mp this

/-- **The frontier of a sofa `sofaOfArm θ f` is null**, for `0 < θ < π` and continuous `f`. -/
theorem volume_frontier_sofaOfArm (h0 : 0 < θ) (hπ : θ < π) (hf : Continuous f) :
    volume (frontier (sofaOfArm θ f)) = 0 :=
  measure_mono_null (frontier_subset h0 hπ hf)
    (measure_union_null ((convex_cap θ f).addHaar_frontier volume) (volume_tightSet h0 hπ hf))

end General

end AngledSofa.ObtuseMono
