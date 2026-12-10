import SofaProof.Obtuse.PatternI.C2062Geo

/-!
# Lemma 20.6.2 (marginal contact lies on the corner path)

"For `H¹`-almost every `p ∈ Γ* ∩ (cl N ∖ N)` the following holds. `p` has a unique outer normal
`n`; every `u ∈ [0, θ]` with `p ∈ cl W(u)` (an active parameter) has `p = q(u)`; and at every
active `u` we have that `q` is differentiable at `u`, `q'(u) ≠ 0` is tangent to `∂K` at `p`, and,
with `F(u)`, `G(u)` defined by `q'(u) = G(u) v_α(u) + F(u) v_β(u)`, `F(u) > 0`, `G(u) > 0`,
`n ∈ {x u_α(u) + y u_β(u) : x, y > 0}`."

## The proof

We follow the printed proof, with one change. The printed proof uses density points of `Z` in
`∂K` to show that a single active wall is tangent to `∂K`. We use instead a countability
argument with the arc-length parametrization `γ` of `∂K` (`C2076Len2.lean`). If only one wall
is active at `p`, it is transversal to `∂K` (`C2062.transversal_al`, `C2062.transversal_be`, by
Lemma 20.6.1(b)). Then one side of `p` along `γ` lies in the open wedge
(`C2062.side_right`, `C2062.side_left`), so `p` is a one-sided endpoint of `γ⁻¹(N)`, and these
points are countable (`C2062.countable_endpoint_right`). The exceptional set `badSet θ K` is the
union of:

* the vertices (`C2062.multiNormal`, countable);
* the two ends of `γ` and the one-sided endpoints of `γ⁻¹(N)` (countable);
* `q(D)` for the Lebesgue-null set `D` where `q` is not differentiable (Rademacher; "the
  Lipschitz map `q` sends null sets [...] to sets of length zero");
* `q({q' = 0})` (the one-dimensional Sard lemma, `C2062.hausdorff_image_deriv_zero`);
* `q(I)` for the countable set `I` of points isolated from one side in `q⁻¹(K)`. This replaces
  "density point of `q⁻¹(∂K)`": tangency only needs points of `q⁻¹(K)` on both sides.

## Main statements

* `C2062.badSet_null`: `H¹(badSet θ K) = 0`.
* `C2062.good_point`: the conclusion of Lemma 20.6.2 at every `p ∈ Z ∖ badSet θ K`.
* `C2076.lem2062 : Lem2062`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2062

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute AngledSofa.Obtuse
  AngledSofa.Obtuse.PatternI.C2076
open scoped RealInnerProductSpace NNReal

variable {θ : ℝ} {K : Set ℝ²}

/-- The window `(a₀, b₀]` of normal angles for the parametrization; it contains `J` and is
shorter than `2π`. -/
def winA (θ : ℝ) : ℝ := π / 2 - θ - (π - θ) / 2

def winB (θ : ℝ) : ℝ := π / 2 + θ + (π - θ) / 2

/-- The arc-length parametrization of the boundary arc with normals in the window. -/
def gamW (θ : ℝ) (K : Set ℝ²) : ℝ → ℝ² := gam K (winA θ) (winB θ)

/-- The points of `[0, θ]` where `q` is not differentiable. -/
def nonDiff (θ : ℝ) (K : Set ℝ²) : Set ℝ := {w | ¬ DifferentiableAt ℝ (innerC θ K) w}

/-- The points where `q' = 0`. -/
def critSet (θ : ℝ) (K : Set ℝ²) : Set ℝ := {w | HasDerivAt (innerC θ K) 0 w}

/-- The points of `q⁻¹(K)` isolated from one side in `q⁻¹(K)`. -/
def isoSet (θ : ℝ) (K : Set ℝ²) : Set ℝ :=
  {w ∈ innerC θ K ⁻¹' K | 𝓝[innerC θ K ⁻¹' K ∩ Ioi w] w = ⊥} ∪
    {w ∈ innerC θ K ⁻¹' K | 𝓝[innerC θ K ⁻¹' K ∩ Iio w] w = ⊥}

/-- The exceptional set of Lemma 20.6.2. -/
def badSet (θ : ℝ) (K : Set ℝ²) : Set ℝ² :=
  multiNormal K ∪ {gamW θ K (arcFn K (winA θ)), gamW θ K (arcFn K (winB θ))} ∪
    endR (gamW θ K) (nicheI θ K) ∪ endL (gamW θ K) (nicheI θ K) ∪
    innerC θ K '' nonDiff θ K ∪ innerC θ K '' critSet θ K ∪ innerC θ K '' isoSet θ K

/-- **The exceptional set is `H¹`-null.** -/
theorem badSet_null (hs : 0 < sin θ) (hc : 0 < 1 + cos θ) (hK : IsCompact K)
    (hint : (interior K).Nonempty) : Measure.hausdorffMeasure 1 (badSet θ K) = 0 := by
  have hne : K.Nonempty := hint.mono interior_subset
  obtain ⟨C, hC⟩ := lipschitz_innerC hs hc hK hne
  refine measure_union_null (measure_union_null (measure_union_null (measure_union_null
    (measure_union_null (measure_union_null ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact hausdorff_multiNormal hK hint
  · exact hausdorff_countable ((Set.finite_singleton _).insert _).countable
  · exact hausdorff_countable (countable_endpoint_right _ _)
  · exact hausdorff_countable (countable_endpoint_left _ _)
  · refine hausdorff_image_null (hC.lipschitzOnWith (s := univ)) (subset_univ _) ?_
    have := hC.ae_differentiableAt (μ := volume)
    rw [ae_iff] at this
    exact this
  · exact hausdorff_image_deriv_zero fun w hw => hw
  · exact hausdorff_countable ((countable_setOfPred_isolated_right_within.union
      countable_setOfPred_isolated_left_within).image _)

/-! ## Pointwise steps -/

/-- A vector orthogonal to `u_α(w)` and `u_β(w)` vanishes. -/
theorem eq_zero_of_inner_al_be (hs : sin θ ≠ 0) {d : ℝ²} {w : ℝ} (h1 : ⟪d, u (al θ w)⟫ = 0)
    (h2 : ⟪d, u (be w)⟫ = 0) : d = 0 := by
  have e := u_eq_cos_sin (be w) (al θ w)
  rw [show be w - al θ w = θ by simp only [al, be]; ring] at e
  rw [e, inner_add_right, inner_smul_right, inner_smul_right, h1, mul_zero, zero_add] at h2
  exact eq_zero_of_inner_u_v h1 ((mul_eq_zero.1 h2).resolve_left hs)

theorem continuous_aval_pt (w : ℝ) : Continuous fun z : ℝ² => Aval θ K z w := by
  unfold Aval; exact (continuous_id.inner continuous_const).sub continuous_const

theorem continuous_bval_pt (w : ℝ) : Continuous fun z : ℝ² => Bval K z w := by
  unfold Bval; exact (continuous_id.inner continuous_const).sub continuous_const

theorem mem_bad_multi {p : ℝ²} (h : p ∈ multiNormal K) : p ∈ badSet θ K := by
  simp only [badSet, mem_union]; tauto

theorem mem_bad_ends {p : ℝ²}
    (h : p ∈ ({gamW θ K (arcFn K (winA θ)), gamW θ K (arcFn K (winB θ))} : Set ℝ²)) :
    p ∈ badSet θ K := by
  simp only [badSet, mem_union]; tauto

theorem mem_bad_endR {p : ℝ²} (h : p ∈ endR (gamW θ K) (nicheI θ K)) : p ∈ badSet θ K := by
  simp only [badSet, mem_union]; tauto

theorem mem_bad_endL {p : ℝ²} (h : p ∈ endL (gamW θ K) (nicheI θ K)) : p ∈ badSet θ K := by
  simp only [badSet, mem_union]; tauto

theorem mem_bad_nonDiff {w : ℝ} (h : w ∈ nonDiff θ K) : innerC θ K w ∈ badSet θ K := by
  have : innerC θ K w ∈ innerC θ K '' nonDiff θ K := mem_image_of_mem _ h
  simp only [badSet, mem_union]; tauto

theorem mem_bad_crit {w : ℝ} (h : w ∈ critSet θ K) : innerC θ K w ∈ badSet θ K := by
  have : innerC θ K w ∈ innerC θ K '' critSet θ K := mem_image_of_mem _ h
  simp only [badSet, mem_union]; tauto

theorem mem_bad_iso {w : ℝ} (h : w ∈ isoSet θ K) : innerC θ K w ∈ badSet θ K := by
  have : innerC θ K w ∈ innerC θ K '' isoSet θ K := mem_image_of_mem _ h
  simp only [badSet, mem_union]; tauto

/-- The closed wedge lies in `{A ≤ 0, B ≤ 0}`. -/
theorem closure_wedge_sub (hK : IsCompact K) (hne : K.Nonempty) (w : ℝ) :
    closure (wedgeS θ K w) ⊆ {z | Aval θ K z w ≤ 0 ∧ Bval K z w ≤ 0} := by
  refine closure_minimal (fun z hz => ?_) ?_
  · have := S2063.mem_wedgeS_iff.1 hz
    exact ⟨this.1.le, this.2.le⟩
  · exact (isClosed_le (continuous_aval_pt w) continuous_const).inter
      (isClosed_le (continuous_bval_pt w) continuous_const)

theorem aval_add (z d : ℝ²) (w : ℝ) :
    Aval θ K (z + d) w = Aval θ K z w + ⟪d, u (al θ w)⟫ := by
  simp only [Aval, inner_add_left]; ring

theorem bval_add (z d : ℝ²) (w : ℝ) : Bval K (z + d) w = Bval K z w + ⟪d, u (be w)⟫ := by
  simp only [Bval, inner_add_left]; ring

/-- A one-sided neighborhood mapped into `N ∪ {p}` makes `p` a right endpoint. -/
theorem mem_endR {γ : ℝ → ℝ²} {U : Set ℝ²} {p : ℝ²} {x₀ : ℝ} (hp : γ x₀ = p) (hpU : p ∉ U)
    (h : ∀ᶠ x in 𝓝[>] x₀, γ x ∈ U ∨ γ x = p) : p ∈ endR γ U := by
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨hpU, x₀, hp, b - x₀, sub_pos.2 hb, fun y hy => hsub ⟨hy.1, by linarith [hy.2]⟩⟩

theorem mem_endL {γ : ℝ → ℝ²} {U : Set ℝ²} {p : ℝ²} {x₀ : ℝ} (hp : γ x₀ = p) (hpU : p ∉ U)
    (h : ∀ᶠ x in 𝓝[<] x₀, γ x ∈ U ∨ γ x = p) : p ∈ endL γ U := by
  obtain ⟨b, hb, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
  exact ⟨hpU, x₀, hp, x₀ - b, sub_pos.2 hb, fun y hy => hsub ⟨by linarith [hy.1], hy.2⟩⟩

/-- **Tangency**: if `q(w) ∈ e_K(ν)` and `w` is a two-sided accumulation point of `q⁻¹(K)`, then
`q'(w)` is orthogonal to `u_ν`. -/
theorem tangent_of_two_sided (hK : IsCompact K) {Q : ℝ → ℝ²} {q' : ℝ²} {w ν : ℝ}
    (hd : HasDerivAt Q q' w) (hQw : Q w ∈ edge K ν)
    (hR : (𝓝[Q ⁻¹' K ∩ Ioi w] w).NeBot) (hL : (𝓝[Q ⁻¹' K ∩ Iio w] w).NeBot) :
    ⟪q', u ν⟫ = 0 := by
  have hf : HasDerivAt (fun t => ⟪Q t, u ν⟫) ⟪q', u ν⟫ w := by
    have := hd.inner ℝ (hasDerivAt_const w (u ν))
    rwa [inner_zero_right, zero_add] at this
  have hsl := hasDerivAt_iff_tendsto_slope.1 hf
  have hQ : ⟪Q w, u ν⟫ = supportFn K ν := hQw.2
  have hle : ∀ t, Q t ∈ K → ⟪Q t, u ν⟫ - ⟪Q w, u ν⟫ ≤ 0 := fun t ht => by
    rw [hQ]; linarith [le_supportFn hK ht ν]
  have h1 : ⟪q', u ν⟫ ≤ 0 := by
    have hsub : Q ⁻¹' K ∩ Ioi w ⊆ {w}ᶜ := fun t ht => ne_of_gt (show w < t from ht.2)
    have hT := hsl.mono_left (nhdsWithin_mono w hsub)
    refine le_of_tendsto hT ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Q ⁻¹' K ∩ Ioi w)
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (hle t ht.1) (sub_pos.2 ht.2).le
  have h2 : 0 ≤ ⟪q', u ν⟫ := by
    have hsub : Q ⁻¹' K ∩ Iio w ⊆ {w}ᶜ := fun t ht => ne_of_lt (show t < w from ht.2)
    have hT := hsl.mono_left (nhdsWithin_mono w hsub)
    refine ge_of_tendsto hT ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Q ⁻¹' K ∩ Iio w)
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (hle t ht.1) (sub_neg.2 ht.2).le
  linarith

section good

variable (h0 : π / 2 < θ) (h1 : θ ≤ θc) (hK : IsCapI θ K) (hg : IsGrounded K)
  (hlen : 1 / sin θ < floorLen K)
include h0 h1 hK hg hlen

/-- **Both walls are active**: at an active parameter of `p ∈ Z ∖ badSet`, `A_p = B_p = 0`. -/
theorem both_active {p : ℝ²} {ν w : ℝ} (hpN : p ∉ nicheI θ K) (hpB : p ∉ badSet θ K)
    (hpe : p ∈ edge K ν) (hν : ν ∈ Jθ θ) (hu : ∀ ψ : ℝ, p ∈ edge K ψ ↔ ∃ k : ℤ, ψ = ν + 2 * π * k)
    (hw : w ∈ Icc 0 θ) (hA : Aval θ K p w ≤ 0) (hB : Bval K p w ≤ 0) :
    Aval θ K p w = 0 ∧ Bval K p w = 0 := by
  have hπ : θ < π := h1.trans_lt (θc_lt_θq.trans θq_lt_pi)
  have hKc := hK.isCompact
  have hne := hK.nonempty
  have hcv := hK.convex
  have hnot : ¬ (Aval θ K p w < 0 ∧ Bval K p w < 0) := fun h =>
    hpN (mem_iUnion₂.2 ⟨w, hw, S2063.mem_wedgeS_iff.2 h⟩)
  have hν' := hν
  simp only [Jθ, mem_Icc] at hν'
  have hab : winA θ ≤ winB θ := by simp only [winA, winB]; linarith
  have hab2 : winB θ - winA θ < 2 * π := by simp only [winA, winB]; linarith
  have hνw : ν ∈ Icc (winA θ) (winB θ) := by
    simp only [winA, winB]; constructor <;> linarith
  have hpS : p ∈ normSet K (Ioc (winA θ) (winB θ)) :=
    mem_normSet.2 ⟨ν, ⟨by simp only [winA]; linarith, hνw.2⟩, hpe⟩
  obtain ⟨x₀, hx₀, hpx⟩ := normSet_subset_image hKc hne hab hcv hpS
  have hx₀' : x₀ ∈ Ioo (arcFn K (winA θ)) (arcFn K (winB θ)) := by
    refine ⟨lt_of_le_of_ne hx₀.1 fun h => hpB ?_, lt_of_le_of_ne hx₀.2 fun h => hpB ?_⟩
    · refine mem_bad_ends ?_
      rw [← hpx, ← h]; exact mem_insert _ _
    · refine mem_bad_ends ?_
      rw [← hpx, h]; exact mem_insert_of_mem _ rfl
  have hγ := tendsto_gam_x₀ hKc hne hcv hab hab2 hx₀' hpx hνw hu
  have hR : p ∉ endR (gamW θ K) (nicheI θ K) := fun h =>
    hpB (mem_bad_endR h)
  have hL : p ∉ endL (gamW θ K) (nicheI θ K) := fun h =>
    hpB (mem_bad_endL h)
  have hAc : Continuous fun z : ℝ² => Aval θ K z w := continuous_aval_pt w
  have hBc : Continuous fun z : ℝ² => Bval K z w := continuous_bval_pt w
  have hwN : ∀ z, Aval θ K z w < 0 → Bval K z w < 0 → z ∈ nicheI θ K := fun z ha hb =>
    mem_iUnion₂.2 ⟨w, hw, S2063.mem_wedgeS_iff.2 ⟨ha, hb⟩⟩
  by_contra hcon
  rcases eq_or_lt_of_le hA with hA0 | hA0 <;> rcases eq_or_lt_of_le hB with hB0 | hB0
  · exact hcon ⟨hA0, hB0⟩
  · -- only the `α`-wall is active
    have hBev : ∀ᶠ x in 𝓝 x₀, Bval K (gam K (winA θ) (winB θ) x) w < 0 :=
      (hBc.tendsto p).comp hγ |>.eventually (gt_mem_nhds hB0)
    have key : ∀ x, Bval K (gam K (winA θ) (winB θ) x) w < 0 →
        (gam K (winA θ) (winB θ) x = p ∨
          ⟪gam K (winA θ) (winB θ) x - p, u (al θ w)⟫ < 0) →
        gam K (winA θ) (winB θ) x ∈ nicheI θ K ∨ gam K (winA θ) (winB θ) x = p := by
      intro x hb hx
      rcases hx with hx | hx
      · exact Or.inr hx
      · left
        refine hwN _ ?_ hb
        have := aval_add (θ := θ) (K := K) p (gam K (winA θ) (winB θ) x - p) w
        rw [add_sub_cancel] at this
        rw [this, hA0]; linarith
    rcases lt_or_gt_of_ne (transversal_al h0 h1 hK hg hlen hpe hν hw hA0) with hm | hm
    · refine hR (mem_endR hpx hpN ?_)
      filter_upwards [side_right hKc hne hcv hab hab2 hx₀' hpx hνw hu hm,
        nhdsWithin_le_nhds hBev] with x hx hb
      exact key x hb hx
    · refine hL (mem_endL hpx hpN ?_)
      filter_upwards [side_left hKc hne hcv hab hab2 hx₀' hpx hνw hu hm,
        nhdsWithin_le_nhds hBev] with x hx hb
      exact key x hb hx
  · -- only the `β`-wall is active
    have hAev : ∀ᶠ x in 𝓝 x₀, Aval θ K (gam K (winA θ) (winB θ) x) w < 0 :=
      (hAc.tendsto p).comp hγ |>.eventually (gt_mem_nhds hA0)
    have key : ∀ x, Aval θ K (gam K (winA θ) (winB θ) x) w < 0 →
        (gam K (winA θ) (winB θ) x = p ∨
          ⟪gam K (winA θ) (winB θ) x - p, u (be w)⟫ < 0) →
        gam K (winA θ) (winB θ) x ∈ nicheI θ K ∨ gam K (winA θ) (winB θ) x = p := by
      intro x ha hx
      rcases hx with hx | hx
      · exact Or.inr hx
      · left
        refine hwN _ ha ?_
        have := bval_add (K := K) p (gam K (winA θ) (winB θ) x - p) w
        rw [add_sub_cancel] at this
        rw [this, hB0]; linarith
    rcases lt_or_gt_of_ne (transversal_be h0 h1 hK hg hlen hpe hν hw hB0) with hm | hm
    · refine hR (mem_endR hpx hpN ?_)
      filter_upwards [side_right hKc hne hcv hab hab2 hx₀' hpx hνw hu hm,
        nhdsWithin_le_nhds hAev] with x hx ha
      exact key x ha hx
    · refine hL (mem_endL hpx hpN ?_)
      filter_upwards [side_left hKc hne hcv hab hab2 hx₀' hpx hνw hu hm,
        nhdsWithin_le_nhds hAev] with x hx ha
      exact key x ha hx
  · exact hnot ⟨hA0, hB0⟩

/-- **The conclusion of Lemma 20.6.2 at a good point.** -/
theorem good_point {p : ℝ²} (hpZ : p ∈ Zset θ K) (hpB : p ∉ badSet θ K) :
    ∃ ν : ℝ, (∀ ψ : ℝ, p ∈ edge K ψ ↔ ∃ k : ℤ, ψ = ν + 2 * π * k) ∧
      ∀ w ∈ Icc 0 θ, p ∈ closure (wedgeS θ K w) →
        p = innerC θ K w ∧ ∃ F G : ℝ,
          HasDerivAt (innerC θ K) (G • v (al θ w) + F • v (be w)) w ∧
          G • v (al θ w) + F • v (be w) ≠ 0 ∧ ⟪G • v (al θ w) + F • v (be w), u ν⟫ = 0 ∧
          0 < F ∧ 0 < G ∧ ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ u ν = x • u (al θ w) + y • u (be w) := by
  have hπ : θ < π := h1.trans_lt (θc_lt_θq.trans θq_lt_pi)
  have hθ : 0 < θ := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ hπ
  have hc : 0 < 1 + cos θ := by
    have : -1 < cos θ := by
      rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi hθ.le le_rfl hπ
    linarith
  have hKc := hK.isCompact
  have hne := hK.nonempty
  obtain ⟨⟨hpF, hp0⟩, hpcl, hpN⟩ := hpZ
  have hp0 : 0 < p 1 := hp0
  have hpK : p ∈ K := hKc.isClosed.frontier_subset hpF
  have hp1 : p 1 ≤ 1 := (hK.subset hpK).2
  -- an outer normal in `J`
  obtain ⟨ν, hν, hpe⟩ : ∃ ν ∈ Jθ θ, p ∈ edge K ν := by
    rcases lt_or_eq_of_le hp1 with h | h
    · exact exists_mem_edge_of_mem_frontier hK hθ.le hpF hp0 h
    · refine ⟨π / 2, pi_div_two_mem_Jθ hθ.le, hpK, ?_⟩
      show ⟪p, u (π / 2)⟫ = supportFn K (π / 2)
      rw [inner_u_pi_div_two, hK.supp_top, h]
  have hu := unique_normal_of_not_mem hpe fun h =>
    hpB (mem_bad_multi h)
  refine ⟨ν, hu, fun w hw hpw => ?_⟩
  obtain ⟨hA, hB⟩ := closure_wedge_sub hKc hne w hpw
  -- the active parameter is interior
  have hw' : w ∈ Ioo 0 θ := by
    refine ⟨lt_of_le_of_ne hw.1 fun h => ?_, lt_of_le_of_ne hw.2 fun h => ?_⟩
    · subst h
      have : Bval K p 0 = p 1 := by
        simp only [Bval, show be 0 = π / 2 by simp [be], inner_u_pi_div_two, hK.supp_top]; ring
      linarith
    · subst h
      have : Aval w K p w = p 1 := by
        simp only [Aval, show al w w = π / 2 by simp [al], inner_u_pi_div_two, hK.supp_top]; ring
      linarith
  obtain ⟨hA0, hB0⟩ := both_active h0 h1 hK hg hlen hpN hpB hpe hν hu hw hA hB
  -- `p = q(w)`
  have hpq : p = innerC θ K w := by
    have e1 := S2063.aval_eq hs.ne' hc.ne' (K := K) p w
    have e2 := S2063.bval_eq hs.ne' hc.ne' (K := K) p w
    rw [hA0] at e1; rw [hB0] at e2
    exact sub_eq_zero.1 (eq_zero_of_inner_al_be hs.ne' e1.symm e2.symm)
  refine ⟨hpq, ?_⟩
  -- differentiability, `q' ≠ 0`, two-sided accumulation
  have hdiff : DifferentiableAt ℝ (innerC θ K) w := by
    by_contra h
    exact hpB (hpq ▸ mem_bad_nonDiff h)
  set q' := deriv (innerC θ K) w
  have hd : HasDerivAt (innerC θ K) q' w := hdiff.hasDerivAt
  have hq'0 : q' ≠ 0 := by
    intro h
    rw [h] at hd
    exact hpB (hpq ▸ mem_bad_crit hd)
  have hwK : w ∈ innerC θ K ⁻¹' K := by rw [mem_preimage, ← hpq]; exact hpK
  have hRb : (𝓝[innerC θ K ⁻¹' K ∩ Ioi w] w).NeBot := by
    rw [neBot_iff]; intro h
    exact hpB (hpq ▸ mem_bad_iso (Or.inl ⟨hwK, h⟩))
  have hLb : (𝓝[innerC θ K ⁻¹' K ∩ Iio w] w).NeBot := by
    rw [neBot_iff]; intro h
    exact hpB (hpq ▸ mem_bad_iso (Or.inr ⟨hwK, h⟩))
  have htan : ⟪q', u ν⟫ = 0 := tangent_of_two_sided hKc hd (hpq ▸ hpe) hRb hLb
  -- the arms
  set F := -⟪q', u (al θ w)⟫ / sin θ
  set G := ⟪q', u (be w)⟫ / sin θ
  have hqa : ⟪q', u (al θ w)⟫ = -(sin θ * F) := by simp only [F]; field_simp
  have hqb : ⟪q', u (be w)⟫ = sin θ * G := by simp only [G]; field_simp
  have hqeq : q' = G • v (al θ w) + F • v (be w) := by
    refine sub_eq_zero.1 (eq_zero_of_inner_al_be (w := w) hs.ne' ?_ ?_)
    · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_v_u,
        inner_v_be_u_al, hqa]; ring
    · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_v_u,
        inner_v_al_u_be, hqb]; ring
  -- `F G ≥ 0`: the wedges near `w` miss `p`
  have hdA := hasDerivAt_aval hs.ne' hc.ne' hd p
  have hdB := hasDerivAt_bval hs.ne' hc.ne' hd p
  rw [← hpq, sub_self, inner_zero_left, zero_sub, hqa] at hdA
  rw [← hpq, sub_self, inner_zero_left, zero_sub, hqb] at hdB
  have hinN : ∀ t ∈ Icc 0 θ, Aval θ K p t < 0 → Bval K p t < 0 → False := fun t ht ha hb =>
    hpN (mem_iUnion₂.2 ⟨t, ht, S2063.mem_wedgeS_iff.2 ⟨ha, hb⟩⟩)
  have hFG1 : ¬ (F < 0 ∧ 0 < G) := by
    rintro ⟨hF, hG⟩
    have e1 := eventually_neg_right hdA hA0 (by nlinarith)
    have e2 := eventually_neg_right hdB hB0 (by nlinarith)
    obtain ⟨t, ht1, ht2, ht3⟩ := (e1.and (e2.and (Ioo_mem_nhdsGT hw'.2))).exists
    exact hinN t ⟨(hw.1.trans ht3.1.le), ht3.2.le⟩ ht1 ht2
  have hFG2 : ¬ (0 < F ∧ G < 0) := by
    rintro ⟨hF, hG⟩
    have e1 := eventually_neg_left hdA hA0 (by nlinarith)
    have e2 := eventually_neg_left hdB hB0 (by nlinarith)
    obtain ⟨t, ht1, ht2, ht3⟩ := (e1.and (e2.and (Ioo_mem_nhdsLT hw'.1))).exists
    exact hinN t ⟨ht3.1.le, ht3.2.le.trans hw.2⟩ ht1 ht2
  have hne0 : ¬ (F = 0 ∧ G = 0) := by
    rintro ⟨hF, hG⟩
    apply hq'0
    rw [hqeq, hF, hG, zero_smul, zero_smul, add_zero]
  -- the normal in the frame `u_α, u_β`
  set d := ν - al θ w
  set x := sin (θ - d) / sin θ
  set y := sin d / sin θ
  have hn : u ν = x • u (al θ w) + y • u (be w) := by
    have e := sin_smul_u (al θ w) ν (be w)
    rw [show be w - al θ w = θ by simp only [al, be]; ring,
      show be w - ν = θ - d by simp only [d, al, be]; ring] at e
    have : u ν = (sin θ)⁻¹ • (sin θ • u ν) := by rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [this, e, smul_add, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> simp only [x, y, d] <;> field_simp
  obtain ⟨hcf1, hcf2, hcf3⟩ := cone_facts h0 h1 hK hg hlen hpe hν hw hA0 hB0
  have hx0 : x ≠ 0 := div_ne_zero hcf2 hs.ne'
  have hy0 : y ≠ 0 := div_ne_zero hcf1 hs.ne'
  have hneg : ¬ (x ≤ 0 ∧ y ≤ 0) := by
    rintro ⟨hx, hy⟩
    refine hcf3 ⟨?_, ?_⟩
    · have e : sin (θ - d) = x * sin θ := by simp only [x]; field_simp
      rw [e]; exact mul_nonpos_of_nonpos_of_nonneg hx hs.le
    · have e : sin d = y * sin θ := by simp only [y]; field_simp
      rw [e]; exact mul_nonpos_of_nonpos_of_nonneg hy hs.le
  -- tangency in coordinates: `G y = F x`
  have hxy : G * y = F * x := by
    have := htan
    rw [hqeq, hn] at this
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_v_u, inner_v_al_u_be, inner_v_be_u_al] at this
    have : sin θ * (G * y - F * x) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hs.ne'
    linarith
  -- the two outer contacts
  have hpν : ⟪p, u ν⟫ = supportFn K ν := hpe.2
  set rα := vtxP K (al θ w)
  have hrα : rα ∈ edge K (al θ w) := vtxP_mem_edge hKc hne _
  have hrαv := contact_al hs.ne' hc.ne' hd hKc hrα
  rw [← hpq, hqa] at hrαv
  set rβ := vtxP K (be w)
  have hrβ : rβ ∈ edge K (be w) := vtxP_mem_edge hKc hne _
  have hrβv := contact_be hs.ne' hc.ne' hd hKc hrβ
  rw [← hpq, hqb] at hrβv
  have hα : x + y * (cos θ - sin θ * sin θ * F) ≤ 0 := by
    have h1 : ⟪rα - p, u ν⟫ ≤ 0 := by
      rw [inner_sub_left, hpν]; linarith [le_supportFn hKc hrα.1 ν]
    have h2 : ⟪rα - p, u (al θ w)⟫ = 1 := by
      have : ⟪rα, u (al θ w)⟫ = supportFn K (al θ w) := hrα.2
      rw [inner_sub_left, this]
      have := hA0; simp only [Aval] at this; linarith
    have h3 : ⟪rα - p, v (al θ w)⟫ = -(sin θ * F) := by rw [inner_sub_left]; linarith
    have h4 : ⟪rα - p, u (be w)⟫ = cos θ - sin θ * sin θ * F := by
      rw [inner_decomp (rα - p) (u (be w)) (al θ w), h2, h3, inner_u_al_u_be, inner_v_al_u_be]
      ring
    rw [hn, inner_add_right, real_inner_smul_right, real_inner_smul_right, h2, h4] at h1
    linarith
  have hβ : x * (cos θ - sin θ * sin θ * G) + y ≤ 0 := by
    have h1 : ⟪rβ - p, u ν⟫ ≤ 0 := by
      rw [inner_sub_left, hpν]; linarith [le_supportFn hKc hrβ.1 ν]
    have h2 : ⟪rβ - p, u (be w)⟫ = 1 := by
      have : ⟪rβ, u (be w)⟫ = supportFn K (be w) := hrβ.2
      rw [inner_sub_left, this]
      have := hB0; simp only [Bval] at this; linarith
    have h3 : ⟪rβ - p, v (be w)⟫ = sin θ * G := by rw [inner_sub_left]; linarith
    have h4 : ⟪rβ - p, u (al θ w)⟫ = cos θ - sin θ * sin θ * G := by
      rw [inner_decomp (rβ - p) (u (al θ w)) (be w), h2, h3, inner_u_be_u_al, inner_v_be_u_al]
      ring
    rw [hn, inner_add_right, real_inner_smul_right, real_inner_smul_right, h2, h4] at h1
    linarith
  obtain ⟨hF, hG, hx, hy⟩ := signs hs hc hxy hx0 hy0 hneg hFG1 hFG2 hne0 hα hβ
  refine ⟨F, G, hqeq ▸ hd, hqeq ▸ hq'0, hqeq ▸ htan, hF, hG, x, y, hx, hy, hn⟩

end good

end AngledSofa.Obtuse.PatternI.C2062

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Obtuse.PatternI.C2062

/-- **Lemma 20.6.2** (marginal contact lies on the corner path). -/
theorem lem2062 : Lem2062 := by
  intro θ h0 h1 K hK hg hlen
  have hπ : θ < π := h1.trans_lt (θc_lt_θq.trans θq_lt_pi)
  have hθ : 0 < θ := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ hπ
  have hc : 0 < 1 + cos θ := by
    have : -1 < cos θ := by
      rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi hθ.le le_rfl hπ
    linarith
  have hlen0 : 0 < floorLen K := lt_trans (by positivity) hlen
  have hint := interior_nonempty_cap h0 hπ hK hg hlen0
  rw [ae_restrict_iff' (T2063.measurableSet_Zset θ K), ae_iff]
  refine measure_mono_null (fun p hp => ?_) (badSet_null hs hc hK.isCompact hint)
  by_contra hb
  exact hp fun hz => good_point h0 h1 hK hg hlen hz hb

end AngledSofa.Obtuse.PatternI.C2076
