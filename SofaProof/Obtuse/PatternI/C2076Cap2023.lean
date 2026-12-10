import SofaProof.Obtuse.PatternI.C2076Thm2023
import SofaProof.Obtuse.PatternI.C2076Prop2031
import Sofa.BalancedMax
import Sofa.DirDerivQ
import SofaProof.Obtuse.PatternI.Ch20ThetaPlusBounds

/-!
# The limit of the approximating polygon caps is a cap (proof of Theorem 20.2.3(a))

"Its surface area measure is supported on `J ∪ {3π/2}` by weak convergence, and its top support
is one. Thus `K` is a cap by Lemma 2.3.4." We argue directly instead, as in the acute
`Acute.capH_supportFn_limit`.

* The limit `K` is compact and convex, lies in the strip, and has top support one.
* `|K| ≥ limsup |K_i| ≥ µ*_I ≥ M₀ > 0`, so `K` contains a disc `B(c, r)`.
* Let `z ∈ P` satisfy `z · u_ψ ≤ h_K(ψ)` for all `ψ ∈ J`. Then `z_λ = (1 − λ)z + λc` satisfies
  every constraint of `J` with margin `λr`. Since `h_{K_i} → h_K` uniformly and the sampled
  normals of `K_i` lie in `J`, `z_λ ∈ K_i` for large `i`, hence `z_λ ∈ K`. Let `λ ↓ 0`.

## Main statements

* `cap2023 : Cap2023`, from `ObtuseParameters` and `ObtuseLower` (for `µ*_I > 0`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

namespace C2023

variable {Ks : ℕ → Set ℝ²} {K : Set ℝ²}

/-- A limit of compact sets inside a closed set lies in it. -/
theorem subset_of_limit {C : Set ℝ²} (hC : IsClosed C) (hKs : ∀ i, IsCompact (Ks i))
    (hne : ∀ i, (Ks i).Nonempty) (hK : IsCompact K) (hKne : K.Nonempty) (hsub : ∀ i, Ks i ⊆ C)
    (ht : Tendsto (fun i => hausdorffDist (Ks i) K) atTop (𝓝 0)) : K ⊆ C := by
  intro p hp
  rw [← hC.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨i, hi⟩ := ((tendsto_order.1 ht).2 ε hε).exists
  obtain ⟨q, hq, hd⟩ := exists_dist_lt_of_hausdorffDist_lt' hp hi
    (hausdorffEDist_ne_top_of_isCompact (hKs i) hK (hne i) hKne)
  exact ⟨q, hsub i hq, by rw [dist_comm]; exact hd⟩

/-- A point lying in `K_i` for infinitely many `i` lies in the limit. -/
theorem mem_of_frequently (hKs : ∀ i, IsCompact (Ks i)) (hne : ∀ i, (Ks i).Nonempty)
    (hK : IsCompact K) (hKne : K.Nonempty)
    (ht : Tendsto (fun i => hausdorffDist (Ks i) K) atTop (𝓝 0)) {z : ℝ²}
    (hz : ∀ᶠ i in atTop, z ∈ Ks i) : z ∈ K := by
  rw [hK.isClosed.mem_iff_infDist_zero hKne]
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) infDist_nonneg
  obtain ⟨i, hi, hzi⟩ := (((tendsto_order.1 ht).2 ε hε).and hz).exists
  have := infDist_le_hausdorffDist_of_mem hzi
    (hausdorffEDist_ne_top_of_isCompact (hKs i) hK (hne i) hKne)
  linarith

end C2023

open C2023 in
/-- **The limit is a cap** (proof of Theorem 20.2.3(a)). -/
theorem cap2023 (po : ObtuseParameters) (hl : ObtuseLower) : Cap2023 := by
  intro θ h0 h1 K hseq
  have hθ : 0 < θ := by linarith [pi_pos]
  obtain ⟨k, Ks, εs, -, hpoly, ht, hmu, -, -, -⟩ := hseq.seq
  have hK := hseq.compact
  have hKne := hseq.nonempty
  have hKs : ∀ i, IsCompact (Ks i) := fun i => (hpoly i).1.isCompact
  have hne : ∀ i, (Ks i).Nonempty := fun i => (hpoly i).1.nonempty
  have hconv : Convex ℝ K := convex_of_tendsto_hausdorffDist (fun i => (hpoly i).1.convex)
    (fun i => (hKs i).isBounded) hne hK.isClosed hK.isBounded ht
  have hstrip : K ⊆ Hstrip :=
    subset_of_limit isClosed_Hstrip hKs hne hK hKne (fun i => (hpoly i).1.subset) ht
  have hsupp : ∀ ψ, ∀ ε > 0, ∀ᶠ i in atTop,
      |supportFn (Ks i) ψ - supportFn K ψ| < ε := fun ψ ε hε => by
    filter_upwards [(tendsto_order.1 ht).2 ε hε] with i hi
    exact (abs_supportFn_sub_le_hausdorffDist (hKs i) hK (hne i) hKne ψ).trans_lt hi
  have htop : supportFn K (π / 2) = 1 := by
    by_contra hne'
    have hpos : 0 < |1 - supportFn K (π / 2)| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne'))
    obtain ⟨i, hi⟩ := (hsupp (π / 2) _ hpos).exists
    rw [(hpoly i).1.supp_top] at hi
    exact lt_irrefl _ hi
  -- the limit has positive area
  have hT : 0 < Tarea θc := lt_of_le_of_lt (sqrt_nonneg _)
    bounds1527.2.2.1
  have hvol : volume K ≠ 0 := by
    intro h0'
    obtain ⟨i, hi⟩ := (eventually_volume_le_of_tendsto_hausdorffDist hKs hne hK hKne ht
      (half_pos hT)).exists
    rw [h0', ENNReal.toReal_zero, zero_add] at hi
    have hle : ENNReal.ofReal (Tarea θc) ≤ volume (Ks i) :=
      (P2052.tear_le_muI po hl h0 h1).trans ((hmu i).trans (measure_mono sdiff_subset))
    have := (ENNReal.ofReal_le_iff_le_toReal (hKs i).measure_lt_top.ne).1 hle
    linarith
  obtain ⟨c, hc⟩ := interior_nonempty_of_volume_ne_zero hconv hvol
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  have hcball : ∀ ψ, ⟪c, u ψ⟫ + r / 2 ≤ supportFn K ψ := fun ψ => by
    have hm : c + (r / 2) • u ψ ∈ K := interior_subset (hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_u, mul_one,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith))
    have := le_supportFn hK hm ψ
    rwa [inner_add_left, real_inner_smul_left, inner_u_u, mul_one] at this
  have hcK : c ∈ K := interior_subset hc
  refine ⟨hconv, hK, hKne, hstrip, htop, ?_⟩
  ext z
  refine ⟨fun hz => ⟨hstrip hz, mem_iInter₂.2 fun ψ _ => le_supportFn hK hz ψ⟩, fun hz => ?_⟩
  obtain ⟨hzS, hzJ⟩ := hz
  rw [mem_iInter₂] at hzJ
  -- the shrunken points `z_λ` lie in `K`
  have hzl : ∀ l : ℝ, 0 < l → l ≤ 1 → (1 - l) • z + l • c ∈ K := by
    intro l hl0 hl1
    refine mem_of_frequently hKs hne hK hKne ht ?_
    filter_upwards [(tendsto_order.1 ht).2 (l * (r / 2)) (by positivity)] with i hi
    rw [(hpoly i).2]
    refine ⟨convex_Hstrip hzS (hstrip hcK) (by linarith) hl0.le (by ring), ?_⟩
    rw [mem_iInter₂]
    intro ψ hψ
    have hψJ := R2031.diamond_subset hθ hψ
    show ⟪(1 - l) • z + l • c, u ψ⟫ ≤ supportFn (Ks i) ψ
    have h1' : ⟪z, u ψ⟫ ≤ supportFn K ψ := hzJ ψ hψJ
    have h2' := hcball ψ
    have h3' := abs_le.1 ((abs_supportFn_sub_le_hausdorffDist (hKs i) hK (hne i) hKne ψ))
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith
  rw [← hK.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  set D := ‖c - z‖ + 1 with hD
  have hD0 : 0 < D := by positivity
  set l := min 1 (ε / (2 * D)) with hl
  have hl0 : 0 < l := lt_min one_pos (by positivity)
  refine ⟨(1 - l) • z + l • c, hzl l hl0 (min_le_left _ _), ?_⟩
  have e : z - ((1 - l) • z + l • c) = l • (z - c) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos hl0, norm_sub_rev]
  have hlD : l * D ≤ ε / 2 := by
    calc l * D ≤ ε / (2 * D) * D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD0.le
      _ = ε / 2 := by field_simp
  nlinarith [norm_nonneg (c - z)]

end AngledSofa.Obtuse.PatternI.C2076
