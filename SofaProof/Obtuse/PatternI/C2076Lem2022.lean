import SofaProof.Obtuse.PatternI.C2076Lem2022Geo
import SofaProof.Obtuse.PatternI.Ch20SinThetaC

/-!
# Lemma 20.2.2 (persistence of exposed length)

"Suppose polygon caps `K_i` converge to a cap `K` with interior. For every open set `V` of
normals, `σ_{K,exp}(V) ≤ liminf_i σ_{K_i,exp}(V)`." Here `σ_{K,exp}(V) = expLen θ K V` and, for
the polygons, `σ_{K_i,exp}(V) = expLenN θ n_i K_i V` with `N_{n_i}` in place of `N`.

We follow the printed proof. "Take a compact subset `D` of the exposed boundary of `K` consisting
of points with unique normal in `V`. Shrink `K` about an interior point by factors `a_i < 1`
tending to one so that the shrunken bodies `L_i` lie inside `K_i`. … From each point of the
shrunken copy of `D` follow its outward normal to `∂K_i`. … All normals at the resulting points
belong to `V` for large `i`. … The points are also exposed for large `i` … Projection is
`1`-Lipschitz, so `σ_{K_i,exp}(V) ≥ a_i H¹(D)`. Take the lower limit and exhaust the measure by
compact subsets."

* `ofReal_mul_hausdorffMeasure_le`: if `g` maps `D` into `E` and expands distances by at least
  the factor `a`, then `a H¹(D) ≤ H¹(E)`. This is the Lipschitz bound for the inverse of `g`,
  the nearest-point projection onto `L_i` followed by the expansion by `1/a_i`.
* `step`: the construction for one body `K'` close to `K`: the point `c + a(x − c)` of `L` is
  moved along the outer normal of `x ∈ D` to the last point of `K'` on that ray.
* `le_liminf_of_compact`: `H¹(D) ≤ liminf_i σ_{K_i,exp}(V)` for a compact `D` of points whose
  normals all lie in `V` (modulo `2π`), at positive distance from `N(K)`.
* `lem2022 : Lem2022`. The exhaustion uses the compact sets `D_m` of boundary points at distance
  at least `1/(m+1)` from `N(K)` and from the boundary points with a normal outside `V`. The
  points of the exposed boundary with normals in `V` that are missed are corners of `K`, which
  are countable (`countable_corners`), hence `H¹`-null.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.L2022

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal NNReal

variable {K : Set ℝ²}

/-! ## Expanding maps and length -/

/-- If `g` maps `D` into `E` and `a ‖x − x'‖ ≤ ‖g x − g x'‖` on `D`, then `a H¹(D) ≤ H¹(E)`. -/
theorem ofReal_mul_hausdorffMeasure_le {D E : Set ℝ²} {g : ℝ² → ℝ²} {a : ℝ} (ha : 0 < a)
    (hgE : ∀ x ∈ D, g x ∈ E) (hg : ∀ x ∈ D, ∀ x' ∈ D, a * dist x x' ≤ dist (g x) (g x')) :
    ENNReal.ofReal a * μH[1] D ≤ μH[1] E := by
  have hinj : InjOn g D := by
    intro x hx x' hx' he
    have h := hg x hx x' hx'
    rw [he, dist_self] at h
    have h' : dist x x' ≤ 0 := by
      by_contra hlt
      push Not at hlt
      have := mul_pos ha hlt
      linarith
    exact dist_le_zero.1 h'
  set f := Function.invFunOn g D
  have hleft : LeftInvOn f g D := hinj.leftInvOn_invFunOn
  have hlip : LipschitzOnWith (Real.toNNReal a⁻¹) f (g '' D) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    rw [hleft hx, hleft hx', Real.coe_toNNReal _ (inv_nonneg.2 ha.le), inv_mul_eq_div,
      le_div_iff₀ ha, mul_comm]
    exact hg x hx x' hx'
  have h1 := hlip.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hleft.image_image, ENNReal.rpow_one] at h1
  have h2 : μH[1] (g '' D) ≤ μH[1] E :=
    measure_mono (by rintro _ ⟨x, hx, rfl⟩; exact hgE x hx)
  calc ENNReal.ofReal a * μH[1] D
      ≤ ENNReal.ofReal a * ((Real.toNNReal a⁻¹ : ℝ≥0∞) * μH[1] E) := by
        gcongr; exact h1.trans (by gcongr)
    _ = μH[1] E := by
      rw [← mul_assoc, ENNReal.ofReal, ← ENNReal.coe_mul, ← Real.toNNReal_mul ha.le,
        mul_inv_cancel₀ ha.ne', Real.toNNReal_one, ENNReal.coe_one, one_mul]

/-! ## One body close to `K` -/

/-- **The construction for one body `K'` close to `K`.** Here `ε = d_H(K', K)`, the shrinking
factor is `a = 1 − ε/r`, `c` is the center of a disc of radius `r` in `K`, and `K ⊆ B(c, R)`.
If every point of `D` keeps a margin `m` below the supporting lines of `K` with normals in
`badC V` and lies at distance at least `δ₀` from `N(K)`, and `ε` is small, then
`a H¹(D) ≤ σ_{K',exp}(V)`. -/
theorem step {θ : ℝ} (hθ : 0 ≤ θ) (hc : 0 < 1 + cos θ) {K' : Set ℝ²}
    (hK : IsCompact K) (hne : K.Nonempty)
    (hK' : IsCompact K') (hcv' : Convex ℝ K') (hne' : K'.Nonempty)
    {V : Set ℝ} {D : Set ℝ²} (hDK : D ⊆ K) (hDV : ∀ x ∈ D, ∃ ψ, x ∈ edge K ψ)
    {c : ℝ²} {r R m δ₀ : ℝ} (hr : 0 < r) (hcr : ∀ ψ, ⟪c, u ψ⟫ + r ≤ supportFn K ψ)
    (hR : ∀ x ∈ K, ‖x - c‖ ≤ R)
    (hm : ∀ x ∈ D, ∀ ψ ∈ badC V, ⟪x, u ψ⟫ + m ≤ supportFn K ψ)
    (hDN : ∀ x ∈ D, ∀ y ∈ nicheI θ K, δ₀ ≤ dist x y) (n : ℕ)
    (h1 : hausdorffDist K' K < r)
    (h2 : hausdorffDist K' K * (2 * R / r + 1) + hausdorffDist K' K < m)
    (h3 : hausdorffDist K' K * (2 * R / r + 1) + 2 / (1 + cos θ) * hausdorffDist K' K < δ₀) :
    ENNReal.ofReal (1 - hausdorffDist K' K / r) * μH[1] D ≤ expLenN θ n K' V := by
  set ε := hausdorffDist K' K with hεdef
  have hε0 : 0 ≤ ε := hausdorffDist_nonneg
  set a := 1 - ε / r with hadef
  have ha : 0 < a := by
    rw [hadef, sub_pos, div_lt_one hr]; exact h1
  have h1a : (1 - a) * r = ε := by rw [hadef]; field_simp; ring
  have h1a0 : 0 ≤ 1 - a := by rw [hadef]; simp only [sub_sub_cancel]; positivity
  clear_value a
  have hsupp : ∀ t, |supportFn K' t - supportFn K t| ≤ ε := fun t =>
    abs_supportFn_sub_le_hausdorffDist hK' hK hne' hne t
  -- the shrunken body lies in `K'`
  have hL : ∀ x ∈ K, c + a • (x - c) ∈ K' := by
    intro x hx
    refine mem_of_forall_inner_le_supportFn hK' hcv' hne' fun t => ?_
    have e : ⟪c + a • (x - c), u t⟫ = ⟪c, u t⟫ + a * (⟪x, u t⟫ - ⟪c, u t⟫) := by
      rw [inner_add_left, inner_smul_left, inner_sub_left]; simp
    rw [e]
    have hx1 := le_supportFn hK hx t
    have hc1 := hcr t
    have hs := (abs_le.1 (hsupp t)).1
    have k1 : a * ⟪x, u t⟫ ≤ a * supportFn K t := mul_le_mul_of_nonneg_left hx1 ha.le
    have k2 : (1 - a) * r ≤ (1 - a) * (supportFn K t - ⟪c, u t⟫) :=
      mul_le_mul_of_nonneg_left (by linarith) h1a0
    nlinarith
  -- the points `z = y + s u_ψ`
  have key : ∀ x ∈ D, ∃ z, z ∈ normPre K' V \ closure (nicheN θ n K') ∧
      ∃ s : ℝ, 0 ≤ s ∧ ∃ ψ, x ∈ edge K ψ ∧ z = (c + a • (x - c)) + s • u ψ := by
    intro x hx
    obtain ⟨ψ, hxψ⟩ := hDV x hx
    set y := c + a • (x - c) with hydef
    have hy : y ∈ K' := hL x (hDK hx)
    set S : Set ℝ := {s | 0 ≤ s ∧ y + s • u ψ ∈ K'} with hSdef
    have hbdd : ∀ s ∈ S, s ≤ supportFn K' ψ - ⟪y, u ψ⟫ := by
      intro s hs
      have := le_supportFn hK' hs.2 ψ
      rw [inner_add_left, inner_smul_left, inner_u_u] at this
      simp only [conj_trivial, mul_one] at this
      linarith
    have hS0 : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using hy⟩
    have hScl : IsClosed S :=
      isClosed_Ici.inter (hK'.isClosed.preimage (continuous_const.add
        (continuous_id.smul continuous_const)))
    have hSbdd : BddAbove S := ⟨_, hbdd⟩
    set s₀ := sSup S with hs₀def
    have hs₀ : s₀ ∈ S := hScl.csSup_mem ⟨0, hS0⟩ hSbdd
    set z := y + s₀ • u ψ with hzdef
    have hz : z ∈ K' := hs₀.2
    have hzi : z ∉ interior K' := by
      intro hzi
      obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hzi
      have hmem : s₀ + e / 2 ∈ S := by
        refine ⟨by linarith [hs₀.1], interior_subset (hball ?_)⟩
        rw [mem_ball, dist_eq_norm, add_smul, ← add_assoc, ← hzdef, add_sub_cancel_left,
          norm_smul, norm_u, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      have := le_csSup hSbdd hmem
      linarith
    obtain ⟨ψ', hzψ'⟩ := exists_mem_edge_of_not_mem_interior hK' hcv' hz hzi
    obtain ⟨k, hk⟩ := exists_int_add_mem_Ico ψ'
    set ψ₀ := ψ' + k * (2 * π)
    have hzψ₀ : z ∈ edge K' ψ₀ := by rw [edge_add_int_mul]; exact hzψ'
    -- the distance from `z` to `x`
    have hyx : y - x = -((1 - a) • (x - c)) := by
      rw [hydef, sub_smul, one_smul]; abel
    have hxc := hR x (hDK hx)
    have hxcu : ⟪x - c, u ψ⟫ ≤ R := by
      have := real_inner_le_norm (x - c) (u ψ); rw [norm_u, mul_one] at this; linarith
    have hs₀le : s₀ ≤ ε + (1 - a) * R := by
      have hb := hbdd s₀ hs₀
      have hyu : ⟪y, u ψ⟫ = ⟪x, u ψ⟫ - (1 - a) * ⟪x - c, u ψ⟫ := by
        have : y = x + (y - x) := by abel
        rw [this, hyx, inner_add_left, inner_neg_left, inner_smul_left]
        simp only [conj_trivial]; ring
      have hxu : ⟪x, u ψ⟫ = supportFn K ψ := hxψ.2
      have hs := (abs_le.1 (hsupp ψ)).2
      have := mul_le_mul_of_nonneg_left hxcu h1a0
      linarith
    have hdist : ‖z - x‖ ≤ ε * (2 * R / r + 1) := by
      have e : z - x = (y - x) + s₀ • u ψ := by rw [hzdef]; abel
      have hn1 : ‖y - x‖ ≤ (1 - a) * R := by
        rw [hyx, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1a0]
        exact mul_le_mul_of_nonneg_left hxc h1a0
      have hn2 : ‖s₀ • u ψ‖ = s₀ := by
        rw [norm_smul, norm_u, mul_one, Real.norm_eq_abs, abs_of_nonneg hs₀.1]
      have e2 : ε * (2 * R / r + 1) = 2 * ((1 - a) * R) + ε := by
        rw [← h1a]; field_simp
      rw [e, e2]
      calc ‖(y - x) + s₀ • u ψ‖ ≤ ‖y - x‖ + ‖s₀ • u ψ‖ := norm_add_le _ _
        _ ≤ 2 * ((1 - a) * R) + ε := by rw [hn2]; linarith
    have hzx_u : ∀ t, ⟪z, u t⟫ ≤ ⟪x, u t⟫ + ‖z - x‖ := by
      intro t
      have := real_inner_le_norm (z - x) (u t)
      rw [norm_u, mul_one, inner_sub_left] at this
      linarith
    refine ⟨z, ⟨?_, ?_⟩, s₀, hs₀.1, ψ, hxψ, rfl⟩
    · by_cases hb : ψ₀ ∈ badC V
      · exfalso
        have hm1 := hm x hx ψ₀ hb
        have hz1 : ⟪z, u ψ₀⟫ = supportFn K' ψ₀ := hzψ₀.2
        have hs := (abs_le.1 (hsupp ψ₀)).1
        have := hzx_u ψ₀
        linarith
      · exact mem_normPre_of_not_badC (Ico_subset_Icc_self hk) hb hzψ₀
    · intro hcl
      set η := δ₀ - (ε * (2 * R / r + 1) + 2 / (1 + cos θ) * ε) with hηdef
      have hη : 0 < η := by rw [hηdef]; linarith
      obtain ⟨w, hw, hzw⟩ := exists_close_wedge hθ hc hK hne hK' hne' hcl hη
      have hxw := hDN x hx w hw
      have : dist x w ≤ dist x z + dist z w := dist_triangle _ _ _
      rw [dist_comm x z, dist_eq_norm z x] at this
      linarith
  choose! g hgE hgform using key
  refine ofReal_mul_hausdorffMeasure_le ha hgE fun x hx x' hx' => ?_
  obtain ⟨s, hs, ψ, hxψ, hgx⟩ := hgform x hx
  obtain ⟨s', hs', ψ', hxψ', hgx'⟩ := hgform x' hx'
  set d : ℝ² := a • (x - x') with hddef
  set e : ℝ² := s • u ψ - s' • u ψ' with hedef
  have hge : g x - g x' = d + e := by
    rw [hgx, hgx', hddef, hedef]; simp only [smul_sub]; abel
  have hd1 : 0 ≤ ⟪d, u ψ⟫ := by
    rw [hddef, inner_smul_left, inner_sub_left]
    have := le_supportFn hK (hDK hx') ψ
    rw [← hxψ.2] at this
    simp only [conj_trivial]
    exact mul_nonneg ha.le (by linarith)
  have hd2 : ⟪d, u ψ'⟫ ≤ 0 := by
    rw [hddef, inner_smul_left, inner_sub_left]
    have := le_supportFn hK (hDK hx) ψ'
    rw [← hxψ'.2] at this
    simp only [conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)
  have hde : 0 ≤ ⟪d, e⟫ := by
    rw [hedef, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith [mul_nonneg hs hd1, mul_nonneg hs' (neg_nonneg.2 hd2)]
  have hsq : ‖d‖ ^ 2 ≤ ‖g x - g x'‖ ^ 2 := by
    rw [hge, norm_add_sq_real]
    nlinarith [sq_nonneg ‖e‖]
  have hle : ‖d‖ ≤ ‖g x - g x'‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
  rw [hddef, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hle
  rw [dist_eq_norm, dist_eq_norm]
  exact hle

/-! ## A compact piece of the exposed boundary -/

/-- **`H¹(D) ≤ liminf_i σ_{K_i,exp}(V)`** for a compact set `D` of boundary points of `K` whose
normals all lie in `V` modulo `2π` (no point of `D` is on a face with normal in `badC V`), at
positive distance from `N(K)`. -/
theorem le_liminf_of_compact {θ : ℝ} (hθ : 0 ≤ θ) (hc : 0 < 1 + cos θ) {ns : ℕ → ℕ}
    {Ks : ℕ → Set ℝ²} (hKs : ∀ i, IsCompact (Ks i)) (hcvs : ∀ i, Convex ℝ (Ks i))
    (hnes : ∀ i, (Ks i).Nonempty) (hK : IsCompact K) (hint : (interior K).Nonempty)
    (hlim : Tendsto (fun i => hausdorffDist (Ks i) K) atTop (𝓝 0)) {V : Set ℝ} (hV : IsOpen V)
    {D : Set ℝ²} (hD : IsCompact D) (hDK : D ⊆ K) (hDV : ∀ x ∈ D, ∃ ψ, x ∈ edge K ψ)
    (hDC : ∀ x ∈ D, ∀ ψ ∈ badC V, x ∉ edge K ψ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hDN : ∀ x ∈ D, ∀ y ∈ nicheI θ K, δ₀ ≤ dist x y) :
    μH[1] D ≤ liminf (fun i => expLenN θ (ns i) (Ks i) V) atTop := by
  have hne : K.Nonempty := hint.mono interior_subset
  obtain ⟨c, hcK⟩ := hint
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hcK
  set r := r₀ / 2 with hrdef
  have hr : 0 < r := by positivity
  have hcr : ∀ ψ, ⟪c, u ψ⟫ + r ≤ supportFn K ψ := by
    intro ψ
    have hmem : c + r • u ψ ∈ K := by
      refine interior_subset (hball ?_)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_u, mul_one,
        Real.norm_eq_abs, abs_of_pos hr]
      linarith
    have := le_supportFn hK hmem ψ
    rw [inner_add_left, inner_smul_left, inner_u_u] at this
    simpa using this
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  set R := R₀ + ‖c‖
  have hR : ∀ x ∈ K, ‖x - c‖ ≤ R := fun x hx =>
    (norm_sub_le x c).trans (by linarith [hR₀ x hx])
  obtain ⟨m, hm0, hm⟩ := exists_gap hK hne hD (isCompact_badC hV) hDK hDC
  set ε : ℕ → ℝ := fun i => hausdorffDist (Ks i) K with hεdef
  have t1 : Tendsto (fun i => ε i * (2 * R / r + 1) + ε i) atTop (𝓝 0) := by
    simpa using (hlim.mul_const (2 * R / r + 1)).add hlim
  have t2 : Tendsto (fun i => ε i * (2 * R / r + 1) + 2 / (1 + cos θ) * ε i) atTop (𝓝 0) := by
    simpa using (hlim.mul_const (2 * R / r + 1)).add (hlim.const_mul (2 / (1 + cos θ)))
  have hev : ∀ᶠ i in atTop,
      ENNReal.ofReal (1 - ε i / r) * μH[1] D ≤ expLenN θ (ns i) (Ks i) V := by
    filter_upwards [(tendsto_order.1 hlim).2 r hr, (tendsto_order.1 t1).2 m hm0,
      (tendsto_order.1 t2).2 δ₀ hδ₀] with i h1 h2 h3
    exact step hθ hc hK hne (hKs i) (hcvs i) (hnes i) hDK hDV hr hcr hR hm hDN (ns i) h1 h2 h3
  have hlimA : Tendsto (fun i => ENNReal.ofReal (1 - ε i / r) * μH[1] D) atTop
      (𝓝 (μH[1] D)) := by
    have ta : Tendsto (fun i => 1 - ε i / r) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim.div_const r)
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ta) (b := μH[1] D)
      (Or.inl (by simp))
    simpa using this
  calc μH[1] D = liminf (fun i => ENNReal.ofReal (1 - ε i / r) * μH[1] D) atTop :=
        hlimA.liminf_eq.symm
    _ ≤ liminf (fun i => expLenN θ (ns i) (Ks i) V) atTop := liminf_le_liminf hev

/-! ## Exhaustion -/

theorem isClosed_farFrom (S : Set ℝ²) (ρ : ℝ) : IsClosed {x : ℝ² | ∀ y ∈ S, ρ ≤ dist x y} := by
  have e : {x : ℝ² | ∀ y ∈ S, ρ ≤ dist x y} = ⋂ y ∈ S, {x | ρ ≤ dist x y} := by
    ext x; simp
  rw [e]
  exact isClosed_biInter fun y _ => isClosed_le continuous_const (continuous_id.dist continuous_const)

theorem exists_farFrom {S : Set ℝ²} {x : ℝ²} (hx : x ∉ closure S) :
    ∃ ρ > 0, ∀ y ∈ S, ρ ≤ dist x y := by
  rw [Metric.mem_closure_iff] at hx
  push Not at hx
  exact hx

end AngledSofa.Obtuse.PatternI.C2076.L2022

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric L2022
open scoped RealInnerProductSpace ENNReal

/-- **Lemma 20.2.2** (persistence of exposed length): "Suppose polygon caps `K_i` converge to a
cap `K` with interior. For every open set `V` of normals,
`σ_{K,exp}(V) ≤ liminf_i σ_{K_i,exp}(V)`." -/
theorem lem2022 : Lem2022 := by
  intro θ hθ1 hθc k Ks K hKs hK hint hlim V hV
  have hθπ : θ < π := hθc.trans_lt (θc_lt_θq.trans θq_lt_pi)
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  have hc : 0 < 1 + cos θ := by
    have := cos_lt_cos_of_nonneg_of_le_pi hθ0 le_rfl hθπ
    rw [cos_pi] at this; linarith
  have hKc := hK.isCompact
  have hne : K.Nonempty := hK.nonempty
  set N := nicheI θ K
  set Bdry := normPre K (Icc 0 (2 * π))
  set Bd := normPre K (badC V)
  have hBd : IsCompact Bd := isCompact_normPre hKc hne (isCompact_badC hV)
  set Dm : ℕ → Set ℝ² := fun m =>
    Bdry ∩ ({x | ∀ y ∈ Bd, 1 / ((m : ℝ) + 1) ≤ dist x y} ∩
      {x | ∀ y ∈ N, 1 / ((m : ℝ) + 1) ≤ dist x y}) with hDmdef
  have hDmc : ∀ m, IsCompact (Dm m) := fun m =>
    (isCompact_normPre hKc hne isCompact_Icc).inter_right
      ((isClosed_farFrom _ _).inter (isClosed_farFrom _ _))
  have hmono : Monotone Dm := by
    intro m m' hmm' x hx
    have hle : 1 / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmm' 1)
    exact ⟨hx.1, fun y hy => hle.trans (hx.2.1 y hy), fun y hy => hle.trans (hx.2.2 y hy)⟩
  -- the corners
  set Cor := {p : ℝ² | ∃ a b : ℝ, p ∈ edge K a ∧ p ∈ edge K b ∧ ∀ k : ℤ, b + k * (2 * π) ≠ a}
  have hCor : μH[1] Cor = 0 := by
    have := Measure.nullSingletonClass_hausdorff ℝ² (d := 1) one_pos
    exact (countable_corners hKc hint).measure_zero _
  -- the exposed boundary with normals in `V` is covered
  have hcover : normPre K V \ closure N ⊆ (⋃ m, Dm m) ∪ Cor := by
    rintro x ⟨hxV, hxN⟩
    obtain ⟨ψ, hψV, hxψ⟩ := mem_iUnion₂.1 hxV
    by_cases hxBd : x ∈ Bd
    · right
      obtain ⟨ψ', hψ', hxψ'⟩ := mem_iUnion₂.1 hxBd
      refine ⟨ψ, ψ', hxψ, hxψ', fun j hj => ?_⟩
      exact hψ'.2 j (hj ▸ hψV)
    · left
      obtain ⟨j, hj⟩ := exists_int_add_mem_Ico ψ
      have hxB : x ∈ Bdry :=
        mem_iUnion₂.2 ⟨_, Ico_subset_Icc_self hj, by rw [edge_add_int_mul]; exact hxψ⟩
      obtain ⟨ρ₁, hρ₁, h₁⟩ := exists_farFrom (S := Bd) (by rwa [hBd.isClosed.closure_eq])
      obtain ⟨ρ₂, hρ₂, h₂⟩ := exists_farFrom hxN
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hρ₁ hρ₂)
      refine mem_iUnion.2 ⟨m, hxB, fun y hy => ?_, fun y hy => ?_⟩
      · exact (hm.le.trans (min_le_left _ _)).trans (h₁ y hy)
      · exact (hm.le.trans (min_le_right _ _)).trans (h₂ y hy)
  -- each compact piece
  have hpiece : ∀ m, μH[1] (Dm m) ≤
      liminf (fun i => expLenN θ (2 ^ (k i + 2)) (Ks i) V) atTop := by
    intro m
    refine le_liminf_of_compact hθ0 hc (fun i => (hKs i).1.isCompact)
      (fun i => (hKs i).1.convex) (fun i => (hKs i).1.nonempty) hKc hint hlim hV (hDmc m)
      ?_ ?_ ?_ (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) ?_
    · intro x hx
      obtain ⟨ψ, -, hxψ⟩ := mem_iUnion₂.1 hx.1
      exact hxψ.1
    · intro x hx
      obtain ⟨ψ, -, hxψ⟩ := mem_iUnion₂.1 hx.1
      exact ⟨ψ, hxψ⟩
    · intro x hx ψ hψ hxψ
      have := hx.2.1 x (mem_iUnion₂.2 ⟨ψ, hψ, hxψ⟩)
      rw [dist_self] at this
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    · exact fun x hx => hx.2.2
  calc expLen θ K V = μH[1] (normPre K V \ closure N) := rfl
    _ ≤ μH[1] ((⋃ m, Dm m) ∪ Cor) := measure_mono hcover
    _ ≤ μH[1] (⋃ m, Dm m) + μH[1] Cor := measure_union_le _ _
    _ = ⨆ m, μH[1] (Dm m) := by rw [hCor, add_zero, hmono.measure_iUnion]
    _ ≤ liminf (fun i => expLenN θ (2 ^ (k i + 2)) (Ks i) V) atTop := iSup_le hpiece

end AngledSofa.Obtuse.PatternI.C2076
