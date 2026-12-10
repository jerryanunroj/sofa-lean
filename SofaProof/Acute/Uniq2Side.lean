import SofaProof.Acute.UniqRotation
import SofaProof.Acute.Defect

/-!
# The side-length bound for defect limits (Theorem 11.2.2, limits; Theorem 12.3.1)

Theorem 11.2.2 also states that the side-length inequalities hold "for any ω-cap `K` obtained as
a limit of polygon caps `K_i` with `E_{Θ_i}(K_i) → 0`". We prove this in the segment form of
`IsBalancedMaxCapθ.mem_top_segment`:

* `tauH_sub_sigmaH_pi_div_two_le`: the defect bound of Lemma 6.5.1 at `π/2`,
  `τ_K(π/2) ≤ σ_K({π/2}) + E_Θ(K)`, from `Σ_{φ ∈ Θ⋄} (σ − τ)(φ) sin φ = 0`;
* `IsPolyCapθ.mem_top_segment_of_defect`: Theorem 11.2.2 for polygon caps, with the error
  `E_Θ(K)`;
* `IsDefectLimit.mem_top_segment`: Theorem 11.2.2 for limits with `E_{Θ_i}(K_i) → 0`.

Then Theorem 12.3.1 (second side-length bound) follows from the selection step:

* `Thm1231Defect`: the named input **Lemma 12.2.3 and Proposition 12.2.4** (every maximizing
  ω-cap is a Hausdorff limit of polygon caps on refining dyadic meshes with total positive
  defect tending to zero);
* `thm1231Side_of`: `Thm1231Side` from `Thm1231Defect`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Filter Topology MeasureTheory Sofa
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {Θ : Finset ℝ} {K : Set ℝ²}

section Poly

variable (hP : PolySetupθ θ ω Θ)
include hP

/-- **Lemma 6.5.1** at `π/2`: `τ_K(π/2) − σ_K({π/2}) ≤ E_Θ(K)`. -/
theorem tauH_sub_sigmaH_pi_div_two_le (hK : IsPolyCapθ θ ω Θ K) :
    tauHθ θ ω Θ hP.nonempty (supportFn K) (π / 2) - sigmaHθ θ ω Θ (supportFn K) (π / 2) ≤
      totalDefectθ θ ω Θ K := by
  have hsum := sum_sigmaH_sub_tauHθ hP (supportFn K)
  have hmem : π / 2 ∈ diamondθFin θ ω Θ :=
    mem_diamondθFin_of_fan (pi_div_two_mem_fanθFin θ ω)
  rw [← Finset.add_sum_erase _ _ hmem, sin_pi_div_two, mul_one] at hsum
  have hle : ∑ t ∈ (diamondθFin θ ω Θ).erase (π / 2),
      (sigmaHθ θ ω Θ (supportFn K) t - tauHθ θ ω Θ hP.nonempty (supportFn K) t) * sin t ≤
      ∑ t ∈ (diamondθFin θ ω Θ).erase (π / 2), max (defectθ θ ω Θ K t) 0 := by
    refine Finset.sum_le_sum fun t ht => ?_
    have ht' := Finset.mem_of_mem_erase ht
    have hd : defectθ θ ω Θ K t =
        sigmaHθ θ ω Θ (supportFn K) t - tauHθ θ ω Θ hP.nonempty (supportFn K) t := by
      rw [defectθ, edgeLength_eq_sigmaHθ hP hK ht', tauθ_eq_tauHθ hP hK ht']
    rw [← hd]
    have hs0 := (hP.sin_pos ht').le
    have hs1 := sin_le_one t
    have hm0 : 0 ≤ max (defectθ θ ω Θ K t) 0 := le_max_right _ _
    calc defectθ θ ω Θ K t * sin t ≤ max (defectθ θ ω Θ K t) 0 * sin t :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
      _ ≤ max (defectθ θ ω Θ K t) 0 * 1 := mul_le_mul_of_nonneg_left hs1 hm0
      _ = _ := mul_one _
  have hsub : ∑ t ∈ (diamondθFin θ ω Θ).erase (π / 2), max (defectθ θ ω Θ K t) 0 ≤
      totalDefectθ θ ω Θ K :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ => le_max_right _ _
  linarith

/-- **Theorem 11.2.2** for polygon caps, with the error `E_Θ(K)`: if `g ≥ 0` and
`g + E_Θ(K)` is at most `(V_R)_1` and every sampled gap `w_K(t)`, then `C − (g, 0) ∈ K`. -/
theorem IsPolyCapθ.mem_top_segment_of_defect (hlt : ω < θ) (hK : IsPolyCapθ θ ω Θ K)
    {g : ℝ} (hg0 : 0 ≤ g) (hgR : g + totalDefectθ θ ω Θ K ≤ cornerR θ K 0)
    (hg : ∀ t ∈ Θ, g + totalDefectθ θ ω Θ K ≤ gapWθ θ K t) :
    pt (tan ((θ - ω) / 2) - g) 1 ∈ K := by
  have hC := topC_mem hP.setup hK.1 hlt
  have hτ := le_tauHθ_pi_div_two hP hlt hK hC hgR hg
  have hE := tauH_sub_sigmaH_pi_div_two_le hP hK
  exact pt_one_mem_of_mem_Iccθ hP hlt hK hC ⟨by linarith, by linarith⟩

end Poly

/-- **Theorem 11.2.2** for limits of polygon caps with `E_{Θ_i}(K_i) → 0`, in segment form: if
`0 ≤ g ≤ w_K(t)` for all `t ∈ (0, ω)`, then the top edge contains `C − (g, 0)`. -/
theorem IsDefectLimit.mem_top_segment (hs : Setup θ ω) (hlt : ω < θ)
    (hK : IsDefectLimit θ ω K) {g : ℝ} (hg0 : 0 ≤ g)
    (hg : ∀ t ∈ Ioo 0 ω, g ≤ gapWθ θ K t) : pt (tan ((θ - ω) / 2) - g) 1 ∈ K := by
  have hcap := hK.isCap
  obtain ⟨n, Ks, -, hn, hpoly, hlim, hE⟩ := hK.approx
  have hP : ∀ i, PolySetupθ θ ω (uniformAngles ω (n i)) :=
    fun i => ⟨hs, uniformAngles_isAngleSet hs.ω_pos (hn i).1⟩
  have hsθ := hs.sin_pos
  have hsε := hs.sin_ε_pos_of_lt hlt
  have hgR : g ≤ cornerR θ K 0 := hcap.le_cornerR_of_le_gapWθ hs hlt hg
  set L : ℝ := 1 / sin θ + 1 / sin (θ - ω) with hL
  have hL0 : 0 < L := by positivity
  have key : ∀ g' : ℝ, 0 ≤ g' → g' < g → pt (tan ((θ - ω) / 2) - g') 1 ∈ K := by
    intro g' hg'0 hg'
    refine Sofa.mem_of_eventually_mem hcap.isCompact hcap.nonempty
      (fun i => (hpoly i).1.isCompact) (fun i => (hpoly i).1.nonempty) hlim ?_
    have hc : Tendsto (fun i => L * Metric.hausdorffDist (Ks i) K) atTop (𝓝 0) := by
      simpa using hlim.const_mul L
    filter_upwards [hc.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < (g - g') / 2)),
      hE.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < (g - g') / 2))] with i hi hEi
    have hKi := (hpoly i).1
    have hd0 : 0 ≤ Metric.hausdorffDist (Ks i) K := Metric.hausdorffDist_nonneg
    refine IsPolyCapθ.mem_top_segment_of_defect (hP i) hlt (hpoly i) hg'0 ?_ ?_
    · have e : cornerR θ (Ks i) 0 - cornerR θ K 0 =
          (supportFn (Ks i) (al θ 0) - supportFn K (al θ 0)) / sin θ := by
        simp only [cornerR_zero]; field_simp
      have hq : |(supportFn (Ks i) (al θ 0) - supportFn K (al θ 0)) / sin θ| ≤
          Metric.hausdorffDist (Ks i) K / sin θ := by
        rw [abs_div, abs_of_pos hsθ]
        exact div_le_div_of_nonneg_right (abs_supportFn_sub_le_hausdorffDist hKi.isCompact
          hcap.isCompact hKi.nonempty hcap.nonempty _) hsθ.le
      have hq' := (abs_le.1 hq).1
      have hle : Metric.hausdorffDist (Ks i) K / sin θ ≤ L * Metric.hausdorffDist (Ks i) K := by
        rw [hL, add_mul, div_eq_mul_one_div, mul_comm]
        have : 0 ≤ 1 / sin (θ - ω) * Metric.hausdorffDist (Ks i) K := by positivity
        linarith
      linarith
    · intro t ht
      have ht' := (hP i).mem_Θ ht
      have h1 := (abs_le.1 (abs_gapWθ_sub_le hs hlt hKi.isCompact hcap.isCompact hKi.nonempty
        hcap.nonempty ⟨ht'.1.le, ht'.2.le⟩)).1
      have h2 := hg t ht'
      linarith
  rcases eq_or_lt_of_le hg0 with h0 | h0
  · rw [← h0, sub_zero, pt_tan_one_eq_topC]; exact topC_mem hs hcap hlt
  have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun m : ℕ => g - g * (1 / ((m : ℝ) + 1))) atTop (𝓝 g) := by
    simpa using tendsto_const_nhds.sub (h1.const_mul g)
  have htend : Tendsto (fun m : ℕ => pt (tan ((θ - ω) / 2) - (g - g * (1 / ((m : ℝ) + 1)))) 1)
      atTop (𝓝 (pt (tan ((θ - ω) / 2) - g) 1)) :=
    ((continuous_pt_sub_one _).tendsto g).comp h2
  refine hcap.isCompact.isClosed.mem_of_tendsto htend ?_
  filter_upwards with m
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmle : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hm]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ (m:ℝ))]
  have hmpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  exact key _ (by nlinarith) (by nlinarith)

/-- **Lemma 12.2.3 and Proposition 12.2.4** (penalized selection and total defect), the named
input: for `0 < ω ≤ θ ≤ π/2`, every maximizing ω-cap `K*` is the Hausdorff limit of polygon
ω-caps `K_n` on the dyadic meshes `Θ_n` with `E_{Θ_n}(K_n) → 0`. -/
def Thm1231Defect : Prop :=
  ∀ θ ω (K : Set ℝ²), Setup θ ω → IsMaxCapθ θ ω K → IsDefectLimit θ ω K

/-- **Theorem 12.3.1** (second side-length bound) from Lemma 12.2.3 and Proposition 12.2.4: its
proof applies Theorem 11.2.2 (limits) to the selected polygons. -/
theorem thm1231Side_of (h : Thm1231Defect) : Thm1231Side :=
  fun θ ω K hs hlt hmax _ _ hg0 hg => (h θ ω K hs hmax).mem_top_segment hs hlt hg0 hg

end AngledSofa.Acute
