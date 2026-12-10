import SofaProof.Obtuse.PatternI.C2076Thm2023
import Sofa.BalancedMax
import Sofa.Hausdorff

/-!
# Upper semicontinuity of the polygon areas (proof of Theorem 20.2.3(a))

"Each point of any open wedge of `K` belongs eventually to a wedge of `K_i` at a nearby dyadic
angle. Each point outside `K` is eventually outside `K_i`. Integrating the upper limit of the
surviving indicators in a common box gives `limsup_i A_{n_i}(K_i) ≤ A(K)`."

We integrate in the closed ball `B` of radius `R + 1` around the origin, which eventually
contains every `K_i`: the complement `M = B ∖ (K ∖ N(K))` of the surviving set is eventually
covered pointwise by `B ∖ (K_i ∖ N_{n_i}(K_i))`, and `eventually_le_volume_of_eventually_mem`
turns this into a bound on the measures.

## Main statements

* `U2023.exists_near_mesh`: points of the mesh `Θ_m` come arbitrarily close to every
  `t ∈ [0, θ]` once `m` is large.
* `U2023.eventually_mem_nicheN`: each point of an open wedge `W_K(t)`, `0 ≤ t ≤ θ`, lies
  eventually in `N_{n_i}(K_i)`.
* `U2023.eventually_not_mem`: each point outside `K` is eventually outside `K_i`.
* `usc2023 : Usc2023`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

namespace U2023

variable {θ : ℝ} {Ks : ℕ → Set ℝ²} {K : Set ℝ²}

/-- Points of `Θ_m` approximate every `t ∈ [0, θ]` for `m` large. -/
theorem exists_near_mesh (hθ : 0 < θ) {t : ℝ} (ht : t ∈ Icc 0 θ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ t' ∈ meshO θ m, |t' - t| < ε := by
  set l : ℝ := min 1 (ε / (θ + 1)) with hl
  have hl0 : 0 < l := lt_min one_pos (by positivity)
  have hl1 : l ≤ 1 := min_le_left _ _
  have hl2 : l ≤ ε / (θ + 1) := min_le_right _ _
  set s : ℝ := (1 - l) * t + l * (θ / 2) with hs
  have hs0 : 0 < s := by
    have : 0 ≤ (1 - l) * t := mul_nonneg (by linarith) ht.1
    have : 0 < l * (θ / 2) := by positivity
    linarith
  have hsθ : s < θ := by
    have : (1 - l) * t ≤ (1 - l) * θ := mul_le_mul_of_nonneg_left ht.2 (by linarith)
    have : 0 < l * (θ / 2) := by positivity
    nlinarith
  have hst : |s - t| < ε / 2 := by
    have e : s - t = l * (θ / 2 - t) := by rw [hs]; ring
    rw [e, abs_mul, abs_of_pos hl0]
    have h1 : |θ / 2 - t| ≤ θ / 2 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h2 : l * (θ + 1) ≤ ε := by rwa [le_div_iff₀ (by linarith)] at hl2
    calc l * |θ / 2 - t| ≤ l * (θ / 2) := mul_le_mul_of_nonneg_left h1 hl0.le
      _ < ε / 2 := by nlinarith
  filter_upwards [eventually_exists_mem_uniformAngles hθ hs0 hsθ (half_pos hε)] with m hm
  obtain ⟨t', ht', h1, h2⟩ := hm
  refine ⟨t', ht', ?_⟩
  have : |t' - s| < ε / 2 := by rw [abs_lt]; constructor <;> linarith
  calc |t' - t| = |(t' - s) + (s - t)| := by ring_nf
    _ ≤ |t' - s| + |s - t| := abs_add_le _ _
    _ < ε := by linarith

/-- **Each point of an open wedge of `K` lies eventually in a wedge of `K_i` at a nearby dyadic
angle.** -/
theorem eventually_mem_nicheN {ns : ℕ → ℕ} (hθ : 0 < θ) (hKc : IsCompact K) (hKne : K.Nonempty)
    (hKsc : ∀ i, IsCompact (Ks i)) (hKsne : ∀ i, (Ks i).Nonempty)
    (hns : Tendsto ns atTop atTop)
    (hlim : Tendsto (fun i => hausdorffDist (Ks i) K) atTop (𝓝 0))
    {t : ℝ} (ht : t ∈ Icc 0 θ) {p : ℝ²} (hQ : p ∈ wedgeS θ K t) :
    ∀ᶠ i in atTop, p ∈ nicheN θ (ns i) (Ks i) := by
  have hQ1 := hQ.1
  have hQ2 := hQ.2
  simp only [hpLt, mem_ofPred_eq] at hQ1 hQ2
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hKc.isBounded
  obtain ⟨q₀, hq₀⟩ := hKne
  have hR0 : 0 ≤ R := le_trans (norm_nonneg q₀) (hR q₀ hq₀)
  set g : ℝ := min (supportFn K (al θ t) - 1 - ⟪p, u (al θ t)⟫)
      (supportFn K (be t) - 1 - ⟪p, u (be t)⟫) with hg
  have hg0 : 0 < g := lt_min (by linarith) (by linarith)
  set C : ℝ := ‖p‖ + R + 1 with hC
  have hC0 : 0 < C := by rw [hC]; positivity
  set ε : ℝ := g / (2 * C) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  filter_upwards [hns.eventually (exists_near_mesh hθ ht hε0),
    hlim.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < g / 2))] with i hi hd
  obtain ⟨t', ht'mem, ht'lt⟩ := hi
  have step : ∀ s : ℝ, g ≤ supportFn K s - 1 - ⟪p, u s⟫ →
      ⟪p, u (s + (t' - t))⟫ < supportFn (Ks i) (s + (t' - t)) - 1 := by
    intro s hs
    have hdiff : |s + (t' - t) - s| = |t' - t| := by ring_nf
    have h1 : |⟪p, u (s + (t' - t))⟫ - ⟪p, u s⟫| ≤ ‖p‖ * |s + (t' - t) - s| := by
      have e : ⟪p, u (s + (t' - t))⟫ - ⟪p, u s⟫ = ⟪p, u (s + (t' - t)) - u s⟫ := by
        rw [inner_sub_right]
      rw [e]
      calc |⟪p, u (s + (t' - t)) - u s⟫| ≤ ‖p‖ * ‖u (s + (t' - t)) - u s‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖p‖ * |s + (t' - t) - s| :=
            mul_le_mul_of_nonneg_left (norm_u_sub_u_le _ _) (norm_nonneg p)
    have h2 : |supportFn K (s + (t' - t)) - supportFn K s| ≤ R * |s + (t' - t) - s| :=
      abs_supportFn_sub_le hKc ⟨q₀, hq₀⟩ hR _ _
    have h3 : |supportFn (Ks i) (s + (t' - t)) - supportFn K (s + (t' - t))| ≤
        hausdorffDist (Ks i) K :=
      abs_supportFn_sub_le_hausdorffDist (hKsc i) hKc (hKsne i) ⟨q₀, hq₀⟩ _
    rw [hdiff] at h1 h2
    have hkey : (‖p‖ + R) * |t' - t| ≤ g / 2 := by
      have h4 : (‖p‖ + R) * |t' - t| ≤ C * ε :=
        mul_le_mul (by rw [hC]; linarith) ht'lt.le (abs_nonneg _) hC0.le
      have h5 : C * ε = g / 2 := by rw [hε]; field_simp
      linarith
    have a1 := abs_le.1 h1
    have a2 := abs_le.1 h2
    have a3 := abs_le.1 h3
    nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  refine mem_iUnion₂.2 ⟨t', ht'mem, ?_, ?_⟩
  · have hst := step (al θ t) (by rw [hg]; exact min_le_left _ _)
    rwa [show al θ t + (t' - t) = al θ t' by simp only [al]; ring] at hst
  · have hst := step (be t) (by rw [hg]; exact min_le_right _ _)
    rwa [show be t + (t' - t) = be t' by simp only [be]; ring] at hst

/-- **Each point outside `K` is eventually outside `K_i`.** -/
theorem eventually_not_mem (hKc : IsCompact K) (hKne : K.Nonempty)
    (hKsc : ∀ i, IsCompact (Ks i)) (hKsne : ∀ i, (Ks i).Nonempty)
    (hlim : Tendsto (fun i => hausdorffDist (Ks i) K) atTop (𝓝 0)) {p : ℝ²} (hp : p ∉ K) :
    ∀ᶠ i in atTop, p ∉ Ks i := by
  have hpos : 0 < infDist p K := by
    rcases (infDist_nonneg (x := p) (s := K)).lt_or_eq with h | h
    · exact h
    · exact absurd ((hKc.isClosed.mem_iff_infDist_zero hKne).2 h.symm) hp
  filter_upwards [(tendsto_order.1 hlim).2 _ hpos] with i hi hpi
  have := infDist_le_hausdorffDist_of_mem hpi
    (hausdorffEDist_ne_top_of_isCompact (hKsc i) hKc (hKsne i) hKne)
  linarith

/-- The `K_i` lie eventually in the ball of radius `R + 1`. -/
theorem eventually_subset_ball {R : ℝ} (hR : ∀ q ∈ K, ‖q‖ ≤ R) (hKc : IsCompact K)
    (hKne : K.Nonempty) (hKsc : ∀ i, IsCompact (Ks i)) (hKsne : ∀ i, (Ks i).Nonempty)
    (hlim : Tendsto (fun i => hausdorffDist (Ks i) K) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Ks i ⊆ closedBall (0 : ℝ²) (R + 1) := by
  filter_upwards [(tendsto_order.1 hlim).2 1 one_pos] with i hi q hq
  obtain ⟨y, hy, hd⟩ := exists_dist_lt_of_hausdorffDist_lt hq hi
    (hausdorffEDist_ne_top_of_isCompact (hKsc i) hKc (hKsne i) hKne)
  rw [mem_closedBall, dist_zero_right]
  have h1 := hR y hy
  have h2 : ‖q‖ ≤ ‖y‖ + dist q y := by
    rw [dist_eq_norm]; linarith [norm_le_insert' q y]
  linarith

theorem isOpen_nicheN (θ : ℝ) (n : ℕ) (K : Set ℝ²) : IsOpen (nicheN θ n K) :=
  isOpen_biUnion fun _ _ => (isOpen_hpLt _ _).inter (isOpen_hpLt _ _)

end U2023

open U2023 in
/-- **Upper semicontinuity of the polygon areas** (proof of Theorem 20.2.3(a)):
`limsup_i A_{n_i}(K_i) ≤ A(K)`. -/
theorem usc2023 : Usc2023 := by
  intro θ h0 _ k Ks K hk hpoly hK hlim
  have hθ : 0 < θ := by linarith [pi_pos]
  have hKc := hK.isCompact
  have hKne := hK.nonempty
  have hKsc : ∀ i, IsCompact (Ks i) := fun i => (hpoly i).1.isCompact
  have hKsne : ∀ i, (Ks i).Nonempty := fun i => (hpoly i).1.nonempty
  have hns : Tendsto (fun i => 2 ^ (k i + 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2)).comp
      (tendsto_atTop_mono (fun i => Nat.le_add_right (k i) 2) hk.tendsto_atTop)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hKc.isBounded
  set B : Set ℝ² := closedBall (0 : ℝ²) (R + 1) with hB
  have hBfin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hKB : K ⊆ B := fun q hq => by
    rw [hB, mem_closedBall, dist_zero_right]; linarith [hR q hq]
  set A : Set ℝ² := K \ nicheI θ K with hA
  set As : ℕ → Set ℝ² := fun i => Ks i \ nicheN θ (2 ^ (k i + 2)) (Ks i) with hAs
  have hAm : MeasurableSet A :=
    hKc.isClosed.measurableSet.diff (isOpen_nicheI θ K).measurableSet
  have hAsm : ∀ i, MeasurableSet (As i) := fun i =>
    (hKsc i).isClosed.measurableSet.diff (isOpen_nicheN _ _ _).measurableSet
  have hAB : A ⊆ B := sdiff_subset.trans hKB
  have hMfin : volume (B \ A) ≠ ⊤ := ne_top_of_le_ne_top hBfin (measure_mono sdiff_subset)
  have hNsfin : ∀ i, volume (B \ As i) ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top hBfin (measure_mono sdiff_subset)
  have hmem : ∀ p ∈ B \ A, ∀ᶠ i in atTop, p ∈ B \ As i := by
    intro p hp
    by_cases hpK : p ∈ K
    · have hpN : p ∈ nicheI θ K := by
        by_contra h; exact hp.2 ⟨hpK, h⟩
      obtain ⟨t, ht, hQ⟩ := mem_iUnion₂.1 hpN
      filter_upwards [eventually_mem_nicheN hθ hKc hKne hKsc hKsne hns hlim ht hQ] with i hi
      exact ⟨hp.1, fun h => h.2 hi⟩
    · filter_upwards [eventually_not_mem hKc hKne hKsc hKsne hlim hpK] with i hi
      exact ⟨hp.1, fun h => hi h.1⟩
  have hfinA : volume A ≠ ⊤ := ne_top_of_le_ne_top hBfin (measure_mono hAB)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_le_volume_of_eventually_mem hMfin hNsfin hmem
      (NNReal.coe_pos.2 hε), eventually_subset_ball hR hKc hKne hKsc hKsne hlim] with i h1 h2
  have hAsB : As i ⊆ B := sdiff_subset.trans h2
  have hfinAs : volume (As i) ≠ ⊤ := ne_top_of_le_ne_top hBfin (measure_mono hAsB)
  rw [measure_sdiff hAB hAm.nullMeasurableSet hfinA,
    measure_sdiff hAsB (hAsm i).nullMeasurableSet hfinAs,
    ENNReal.toReal_sub_of_le (measure_mono hAB) hBfin,
    ENNReal.toReal_sub_of_le (measure_mono hAsB) hBfin] at h1
  have h3 : (volume (As i)).toReal ≤ (volume A).toReal + ε := by linarith
  change volume (As i) ≤ volume A + ε
  have := (ENNReal.ofReal_le_ofReal h3).trans ENNReal.ofReal_add_le
  rwa [ENNReal.ofReal_toReal hfinAs, ENNReal.ofReal_toReal hfinA,
    ENNReal.ofReal_coe_nnreal] at this
