import SofaProof.Obtuse.PatternI.C2076Cap2023
import SofaProof.Obtuse.PatternI.C2076Usc2023
import SofaProof.Obtuse.PatternI.Ch20Ext
import SofaProof.Acute.Eq12PenSelect

/-!
# Lemma 12.2.3 (penalized selection) in its obtuse version

This is the version used in the proof of Proposition 20.3.1: `ω = θ`, `A_n(K) = |K ∖ N_n(K)|`
and `M = µ*_I`, for `π/2 < θ ≤ θc` and a cap `K*` with `A(K*) = µ*_I`. We follow the printed
proof of Lemma 12.2.3.

* **Comparison polygon.** `compO θ n K* = C_n`, the polygon cap of `K*` on `Θ_n`. It has the
  sampled supports of `K*`, so `P_n(C_n) = 0` (`penaltyO_compO`). It contains `K*` and uses only
  a subset of its wedges, so `A_n(C_n) ≥ A(K*) = µ*_I` (`areaI_le_areaN_compO`). Refinement only
  adds constraints, so `K* ⊆ C_n ⊆ C_4` (`compO_anti`).
* **Compactness.** A Hausdorff limit `L` of polygon caps with `|K_i| ≥ µ*_I > 0` contains a disc.
  The end strips and the supporting half-planes of `L` at the limiting normals then cut out
  exactly `L` (`mem_limit`): the sampled normals for a fixed mesh (`isPolyCapO_limit`) and the
  full arc `J` for refining meshes (`isCapI_limit`).
* **Upper semicontinuity.** On a fixed mesh the strict inequalities of each limiting sampled
  wedge persist under uniform convergence of supports (`eventually_mem_wedge`), and every point
  outside `L` is eventually outside the polygons, so `limsup A_n(K_i) ≤ A_n(L)`
  (`eventually_areaN_le`). On refining meshes this is `usc2023`.
* **Existence** on a fixed mesh: `exists_isPenalMaxO`.
* **Identification.** Every choice of maximizers converges to `K*` (`tendsto_of_isPenalMaxO`).
  A subsequential limit `L` is a cap with `µ*_I ≤ limsup A_n(K_n) ≤ A(L) ≤ µ*_I`, so
  `P_n(K_n) → 0`, the supports of `L` and `K*` agree on `J`, and `L = K*`.
* `lem1223O : Lem1223O`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

namespace L1223

variable {θ : ℝ} {n : ℕ}

theorem two_le_pow (k : ℕ) : 2 ≤ 2 ^ (k + 2) :=
  calc 2 ≤ 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ## The penalty -/

theorem penaltyO_nonneg (hθ : 0 ≤ θ) (n : ℕ) (Kstar K : Set ℝ²) : 0 ≤ penaltyO θ n Kstar K :=
  penaltyθ_nonneg (θ := θ) (ω := θ) hθ n Kstar K

theorem areaN_ne_top {K : Set ℝ²} (hKc : IsCompact K) : areaN θ n K ≠ ⊤ := by
  unfold areaN
  exact ne_top_of_le_ne_top hKc.measure_lt_top.ne (measure_mono sdiff_subset)

theorem areaN_le_volume (K : Set ℝ²) : areaN θ n K ≤ volume K := by
  unfold areaN
  exact measure_mono sdiff_subset

theorem muI_ne_top {Kstar : Set ℝ²} (hK : IsCapI θ Kstar) (harea : areaI θ Kstar = muI θ) :
    muI θ ≠ ⊤ := by
  rw [← harea]
  unfold areaI
  exact ne_top_of_le_ne_top hK.isCompact.measure_lt_top.ne (measure_mono sdiff_subset)

/-! ## The comparison polygon -/

/-- The comparison polygon `C_n = P ∩ ⋂_{ψ ∈ Θ⋄_n} H_K(ψ)` of `K` on `Θ_n` (proof of
Lemma 12.2.3). We write it as `C⁺_0`, raising a normal outside `Θ⋄_n` by zero. -/
def compO (θ : ℝ) (n : ℕ) (K : Set ℝ²) : Set ℝ² := raiseO θ n K (2 * π) 0

theorem two_pi_ne : 2 * π ≠ π / 2 := by
  have := pi_pos; intro h; linarith

theorem compO_eq (θ : ℝ) (n : ℕ) (K : Set ℝ²) :
    compO θ n K = Hstrip ∩ ⋂ ψ ∈ diamondO θ n, hpLe ψ (supportFn K ψ) := by
  simp only [compO, raiseO, ite_self, add_zero]

variable {K : Set ℝ²}

theorem compO_isPolyCap (h0 : π / 2 < θ) (h1 : θ < π) (hn : 2 ≤ n) (hK : IsCapI θ K) :
    IsPolyCapO θ n (compO θ n K) :=
  R2031.raise_isPolyCap h0 h1 hn hK le_rfl two_pi_ne

theorem subset_compO (hK : IsCapI θ K) : K ⊆ compO θ n K := R2031.subset_raise hK le_rfl

/-- `C_n` has the sampled supports of `K`. -/
theorem supp_compO (h0 : π / 2 < θ) (h1 : θ < π) (hn : 2 ≤ n) (hK : IsCapI θ K) {ψ : ℝ}
    (hψ : ψ ∈ diamondO θ n) : supportFn (compO θ n K) ψ = supportFn K ψ := by
  unfold compO
  by_cases h : ψ = 2 * π
  · subst h
    have := R2031.supp_raise_le h0 h1 hn hK (le_refl (0 : ℝ)) hψ
    exact le_antisymm (by linarith [this.2]) this.1
  · exact R2031.supp_raise_ne h0 h1 hn hK le_rfl hψ h

theorem diamondO_mono {m : ℕ} (h : meshO θ n ⊆ meshO θ m) : diamondO θ n ⊆ diamondO θ m := by
  rintro ψ ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hψ)
  · exact Or.inl (Or.inl ⟨t, h ht, rfl⟩)
  · exact Or.inl (Or.inr ⟨t, h ht, rfl⟩)
  · exact Or.inr hψ

/-- Refinement only adds constraints. -/
theorem compO_anti {m : ℕ} (h : meshO θ n ⊆ meshO θ m) (K : Set ℝ²) :
    compO θ m K ⊆ compO θ n K := by
  rw [compO_eq, compO_eq]
  intro p hp
  exact ⟨hp.1, mem_iInter₂.2 fun ψ hψ => mem_iInter₂.1 hp.2 ψ (diamondO_mono h hψ)⟩

theorem nicheN_compO (h0 : π / 2 < θ) (h1 : θ < π) (hn : 2 ≤ n) (hK : IsCapI θ K) :
    nicheN θ n (compO θ n K) = nicheN θ n K := by
  unfold nicheN
  exact iUnion₂_congr fun t ht =>
    wedgeS_congr (supp_compO h0 h1 hn hK (Or.inl (Or.inl ⟨t, ht, rfl⟩)))
      (supp_compO h0 h1 hn hK (Or.inl (Or.inr ⟨t, ht, rfl⟩)))

theorem nicheN_subset_nicheI (hθ : 0 < θ) (K : Set ℝ²) : nicheN θ n K ⊆ nicheI θ K := by
  intro p hp
  obtain ⟨t, ht, hw⟩ := mem_iUnion₂.1 hp
  have := R2031.mem_mesh hθ ht
  exact mem_iUnion₂.2 ⟨t, ⟨this.1.le, this.2.le⟩, hw⟩

/-- `A_n(C_n) ≥ A(K)`: `C_n` contains `K` and uses only a subset of its wedges. -/
theorem areaI_le_areaN_compO (h0 : π / 2 < θ) (h1 : θ < π) (hn : 2 ≤ n) (hK : IsCapI θ K) :
    areaI θ K ≤ areaN θ n (compO θ n K) := by
  have hθ : 0 < θ := by linarith [pi_pos]
  unfold areaI areaN
  rw [nicheN_compO h0 h1 hn hK]
  exact measure_mono (sdiff_subset_sdiff (subset_compO hK) (nicheN_subset_nicheI hθ K))

/-- `P_n(C_n) = 0`. -/
theorem penaltyO_compO (h0 : π / 2 < θ) (h1 : θ < π) (hn : 2 ≤ n) (hK : IsCapI θ K) :
    penaltyO θ n K (compO θ n K) = 0 := by
  unfold penaltyO
  rw [Finset.sum_eq_zero, mul_zero]
  intro t ht
  rw [supp_compO h0 h1 hn hK (Or.inl (Or.inl ⟨t, ht, rfl⟩)),
    supp_compO h0 h1 hn hK (Or.inl (Or.inr ⟨t, ht, rfl⟩))]
  ring

/-! ## Limits of polygon caps -/

section Limit

variable {Ks : ℕ → Set ℝ²} {L : Set ℝ²}

theorem tendsto_supportFn_of_limit (hKs : ∀ i, IsCompact (Ks i)) (hne : ∀ i, (Ks i).Nonempty)
    (hLc : IsCompact L) (hLne : L.Nonempty)
    (ht : Tendsto (fun i => hausdorffDist (Ks i) L) atTop (𝓝 0)) (s : ℝ) :
    Tendsto (fun i => supportFn (Ks i) s) atTop (𝓝 (supportFn L s)) := by
  have hb : ∀ i, |supportFn (Ks i) s - supportFn L s| ≤ hausdorffDist (Ks i) L := fun i =>
    abs_supportFn_sub_le_hausdorffDist (hKs i) hLc (hne i) hLne s
  have := squeeze_zero_norm' (Eventually.of_forall fun i => by
    rw [Real.norm_eq_abs]; exact hb i) ht
  exact tendsto_sub_nhds_zero_iff.1 this

/-- A Hausdorff limit of sets of area at least `c > 0` has positive area. -/
theorem volume_ne_zero_of_limit (hKs : ∀ i, IsCompact (Ks i)) (hne : ∀ i, (Ks i).Nonempty)
    (hLc : IsCompact L) (hLne : L.Nonempty)
    (ht : Tendsto (fun i => hausdorffDist (Ks i) L) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hv : ∀ i, c ≤ (volume (Ks i)).toReal) : volume L ≠ 0 := by
  intro h0
  obtain ⟨i, hi⟩ :=
    (eventually_volume_le_of_tendsto_hausdorffDist hKs hne hLc hLne ht (half_pos hc)).exists
  rw [h0, ENNReal.toReal_zero, zero_add] at hi
  linarith [hv i]

/-- **The claim in the proof of Lemma 12.2.3.** Let `K_i = P ∩ ⋂_{ψ ∈ D_i} H_{K_i}(ψ)` converge to
a convex body `L ⊆ P` of positive area. A point `z ∈ P` with `z · u_ψ ≤ h_L(ψ)` for every
`ψ ∈ D_i` and every `i` lies in `L`. (Move `z` a positive fraction of the way toward an interior
point of `L`: the new point satisfies every inequality with a uniform margin, so it lies in every
late `K_i`, hence in `L`. Let the fraction decrease to zero.) -/
theorem mem_limit {D : ℕ → Set ℝ} (hKs : ∀ i, IsCompact (Ks i)) (hne : ∀ i, (Ks i).Nonempty)
    (hD : ∀ i, Ks i = Hstrip ∩ ⋂ ψ ∈ D i, hpLe ψ (supportFn (Ks i) ψ))
    (hLc : IsCompact L) (hLne : L.Nonempty) (hLconv : Convex ℝ L) (hLS : L ⊆ Hstrip)
    (hvol : volume L ≠ 0) (ht : Tendsto (fun i => hausdorffDist (Ks i) L) atTop (𝓝 0))
    {z : ℝ²} (hzS : z ∈ Hstrip) (hz : ∀ i, ∀ ψ ∈ D i, ⟪z, u ψ⟫ ≤ supportFn L ψ) : z ∈ L := by
  obtain ⟨c, hc⟩ := interior_nonempty_of_volume_ne_zero hLconv hvol
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  have hcball : ∀ ψ, ⟪c, u ψ⟫ + r / 2 ≤ supportFn L ψ := fun ψ => by
    have hm : c + (r / 2) • u ψ ∈ L := interior_subset (hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_u, mul_one,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith))
    have := le_supportFn hLc hm ψ
    rwa [inner_add_left, real_inner_smul_left, inner_u_u, mul_one] at this
  have hcL : c ∈ L := interior_subset hc
  -- the shrunken points `z_λ` lie in `L`
  have hzl : ∀ l : ℝ, 0 < l → l ≤ 1 → (1 - l) • z + l • c ∈ L := by
    intro l hl0 hl1
    refine C2023.mem_of_frequently hKs hne hLc hLne ht ?_
    filter_upwards [(tendsto_order.1 ht).2 (l * (r / 2)) (by positivity)] with i hi
    rw [hD i]
    refine ⟨convex_Hstrip hzS (hLS hcL) (by linarith) hl0.le (by ring), ?_⟩
    rw [mem_iInter₂]
    intro ψ hψ
    show ⟪(1 - l) • z + l • c, u ψ⟫ ≤ supportFn (Ks i) ψ
    have h1' : ⟪z, u ψ⟫ ≤ supportFn L ψ := hz i ψ hψ
    have h2' := hcball ψ
    have h3' := abs_le.1 ((abs_supportFn_sub_le_hausdorffDist (hKs i) hLc (hne i) hLne ψ))
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith
  rw [← hLc.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  set D' := ‖c - z‖ + 1 with hD'
  have hD0 : 0 < D' := by positivity
  set l := min 1 (ε / (2 * D')) with hl
  have hl0 : 0 < l := lt_min one_pos (by positivity)
  refine ⟨(1 - l) • z + l • c, hzl l hl0 (min_le_left _ _), ?_⟩
  have e : z - ((1 - l) • z + l • c) = l • (z - c) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos hl0, norm_sub_rev]
  have hlD : l * D' ≤ ε / 2 := by
    calc l * D' ≤ ε / (2 * D') * D' := mul_le_mul_of_nonneg_right (min_le_right _ _) hD0.le
      _ = ε / 2 := by field_simp
  nlinarith [norm_nonneg (c - z)]

/-- **Compactness, refining meshes**: a Hausdorff limit of polygon caps that is a convex body of
positive area is a cap. -/
theorem isCapI_limit (hθ : 0 < θ) {ns : ℕ → ℕ} (hpoly : ∀ i, IsPolyCapO θ (ns i) (Ks i))
    (hLc : IsCompact L) (hLne : L.Nonempty) (hLconv : Convex ℝ L) (hvol : volume L ≠ 0)
    (ht : Tendsto (fun i => hausdorffDist (Ks i) L) atTop (𝓝 0)) : IsCapI θ L := by
  have hKs : ∀ i, IsCompact (Ks i) := fun i => (hpoly i).1.isCompact
  have hne : ∀ i, (Ks i).Nonempty := fun i => (hpoly i).1.nonempty
  have hLS : L ⊆ Hstrip :=
    C2023.subset_of_limit isClosed_Hstrip hKs hne hLc hLne (fun i => (hpoly i).1.subset) ht
  have htop : supportFn L (π / 2) = 1 := by
    have h := tendsto_supportFn_of_limit hKs hne hLc hLne ht (π / 2)
    have h' : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (supportFn L (π / 2))) :=
      h.congr fun i => (hpoly i).1.supp_top
    exact tendsto_nhds_unique h' tendsto_const_nhds
  refine ⟨hLconv, hLc, hLne, hLS, htop, ?_⟩
  ext z
  refine ⟨fun hz => ⟨hLS hz, mem_iInter₂.2 fun ψ _ => le_supportFn hLc hz ψ⟩, fun hz => ?_⟩
  exact mem_limit hKs hne (fun i => (hpoly i).2) hLc hLne hLconv hLS hvol ht hz.1
    fun i ψ hψ => mem_iInter₂.1 hz.2 ψ (R2031.diamond_subset hθ hψ)

/-- **Compactness, fixed mesh**: a Hausdorff limit of polygon caps on `Θ_n` that is a convex body
of positive area is a polygon cap on `Θ_n`. -/
theorem isPolyCapO_limit (hθ : 0 < θ) (hpoly : ∀ i, IsPolyCapO θ n (Ks i))
    (hLc : IsCompact L) (hLne : L.Nonempty) (hLconv : Convex ℝ L) (hvol : volume L ≠ 0)
    (ht : Tendsto (fun i => hausdorffDist (Ks i) L) atTop (𝓝 0)) : IsPolyCapO θ n L := by
  have hKs : ∀ i, IsCompact (Ks i) := fun i => (hpoly i).1.isCompact
  have hne : ∀ i, (Ks i).Nonempty := fun i => (hpoly i).1.nonempty
  have hcap : IsCapI θ L := isCapI_limit (ns := fun _ => n) hθ hpoly hLc hLne hLconv hvol ht
  refine ⟨hcap, ?_⟩
  ext z
  refine ⟨fun hz => ⟨hcap.subset hz, mem_iInter₂.2 fun ψ _ => le_supportFn hLc hz ψ⟩,
    fun hz => ?_⟩
  exact mem_limit hKs hne (fun i => (hpoly i).2) hLc hLne hLconv hcap.subset hvol ht hz.1
    fun i ψ hψ => mem_iInter₂.1 hz.2 ψ hψ

/-! ## Upper semicontinuity on a fixed mesh -/

/-- The strict inequalities of a limiting wedge persist under uniform convergence of supports. -/
theorem eventually_mem_wedge (hKs : ∀ i, IsCompact (Ks i)) (hne : ∀ i, (Ks i).Nonempty)
    (hLc : IsCompact L) (hLne : L.Nonempty)
    (ht : Tendsto (fun i => hausdorffDist (Ks i) L) atTop (𝓝 0)) {t : ℝ} {p : ℝ²}
    (hQ : p ∈ wedgeS θ L t) : ∀ᶠ i in atTop, p ∈ wedgeS θ (Ks i) t := by
  have hQ1 : ⟪p, u (al θ t)⟫ < supportFn L (al θ t) - 1 := hQ.1
  have hQ2 : ⟪p, u (be t)⟫ < supportFn L (be t) - 1 := hQ.2
  set g : ℝ := min (supportFn L (al θ t) - 1 - ⟪p, u (al θ t)⟫)
      (supportFn L (be t) - 1 - ⟪p, u (be t)⟫) with hg
  have hg0 : 0 < g := lt_min (by linarith) (by linarith)
  have hg1 : g ≤ supportFn L (al θ t) - 1 - ⟪p, u (al θ t)⟫ := min_le_left _ _
  have hg2 : g ≤ supportFn L (be t) - 1 - ⟪p, u (be t)⟫ := min_le_right _ _
  filter_upwards [(tendsto_order.1 ht).2 g hg0] with i hi
  have ha := abs_le.1 (abs_supportFn_sub_le_hausdorffDist (hKs i) hLc (hne i) hLne (al θ t))
  have hb := abs_le.1 (abs_supportFn_sub_le_hausdorffDist (hKs i) hLc (hne i) hLne (be t))
  refine ⟨?_, ?_⟩
  · show ⟪p, u (al θ t)⟫ < supportFn (Ks i) (al θ t) - 1
    linarith [ha.1]
  · show ⟪p, u (be t)⟫ < supportFn (Ks i) (be t) - 1
    linarith [hb.1]

/-- **Upper semicontinuity on a fixed mesh** (proof of Lemma 12.2.3):
`A_n(K_i) ≤ A_n(L) + ε` eventually, for every `ε > 0`. -/
theorem eventually_areaN_le (hKs : ∀ i, IsCompact (Ks i)) (hne : ∀ i, (Ks i).Nonempty)
    (hLc : IsCompact L) (hLne : L.Nonempty)
    (ht : Tendsto (fun i => hausdorffDist (Ks i) L) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, (areaN θ n (Ks i)).toReal ≤ (areaN θ n L).toReal + ε := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hLc.isBounded
  set B : Set ℝ² := closedBall (0 : ℝ²) (R + 1) with hB
  have hBfin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hLB : L ⊆ B := fun q hq => by
    rw [hB, mem_closedBall, dist_zero_right]; linarith [hR q hq]
  set A : Set ℝ² := L \ nicheN θ n L with hA
  set As : ℕ → Set ℝ² := fun i => Ks i \ nicheN θ n (Ks i) with hAs
  have hAm : MeasurableSet A :=
    hLc.isClosed.measurableSet.diff (U2023.isOpen_nicheN θ n L).measurableSet
  have hAsm : ∀ i, MeasurableSet (As i) := fun i =>
    (hKs i).isClosed.measurableSet.diff (U2023.isOpen_nicheN _ _ _).measurableSet
  have hAB : A ⊆ B := sdiff_subset.trans hLB
  have hMfin : volume (B \ A) ≠ ⊤ := ne_top_of_le_ne_top hBfin (measure_mono sdiff_subset)
  have hNsfin : ∀ i, volume (B \ As i) ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top hBfin (measure_mono sdiff_subset)
  have hmem : ∀ p ∈ B \ A, ∀ᶠ i in atTop, p ∈ B \ As i := by
    intro p hp
    by_cases hpL : p ∈ L
    · have hpN : p ∈ nicheN θ n L := by
        by_contra h; exact hp.2 ⟨hpL, h⟩
      obtain ⟨t, htm, hQ⟩ := mem_iUnion₂.1 hpN
      filter_upwards [eventually_mem_wedge hKs hne hLc hLne ht hQ] with i hi
      exact ⟨hp.1, fun h => h.2 (mem_iUnion₂.2 ⟨t, htm, hi⟩)⟩
    · filter_upwards [U2023.eventually_not_mem hLc hLne hKs hne ht hpL] with i hi
      exact ⟨hp.1, fun h => hi h.1⟩
  have hfinA : volume A ≠ ⊤ := ne_top_of_le_ne_top hBfin (measure_mono hAB)
  filter_upwards [eventually_le_volume_of_eventually_mem hMfin hNsfin hmem hε,
    U2023.eventually_subset_ball hR hLc hLne hKs hne ht] with i h1 h2
  have hAsB : As i ⊆ B := sdiff_subset.trans h2
  have hfinAs : volume (As i) ≠ ⊤ := ne_top_of_le_ne_top hBfin (measure_mono hAsB)
  rw [measure_sdiff hAB hAm.nullMeasurableSet hfinA,
    measure_sdiff hAsB (hAsm i).nullMeasurableSet hfinAs,
    ENNReal.toReal_sub_of_le (measure_mono hAB) hBfin,
    ENNReal.toReal_sub_of_le (measure_mono hAsB) hBfin] at h1
  change (volume (As i)).toReal ≤ (volume A).toReal + ε
  linarith

end Limit

/-! ## Existence on a fixed mesh -/

/-- **Lemma 12.2.3, existence on a fixed mesh** (obtuse version). If the closed disc
`B = B̄(0, R)` contains the comparison polygon `C_n`, then `A_n − P_n` attains its maximum among
the polygon caps on `Θ_n` in `B`. -/
theorem exists_isPenalMaxO (h0 : π / 2 < θ) (h1 : θ < π) (hn : 2 ≤ n) {Kstar : Set ℝ²}
    (hK : IsCapI θ Kstar) (harea : areaI θ Kstar = muI θ) {R : ℝ}
    (hC : compO θ n Kstar ⊆ closedBall 0 R) :
    ∃ K, IsPenalMaxO θ n Kstar (closedBall 0 R) K := by
  classical
  have hθ : 0 < θ := by linarith [pi_pos]
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ h1
  set B : Set ℝ² := closedBall 0 R with hBdef
  set F : Set ℝ² → ℝ := fun K => (areaN θ n K).toReal - penaltyO θ n Kstar K with hF
  set Cn := compO θ n Kstar with hCn
  have hCpoly : IsPolyCapO θ n Cn := compO_isPolyCap h0 h1 hn hK
  have hmufin := muI_ne_top hK harea
  have hmu0 : 0 < (muI θ).toReal := ENNReal.toReal_pos (muI_pos hsin.ne').ne' hmufin
  set M := F Cn with hM
  have hMmu : (muI θ).toReal ≤ M := by
    rw [hM, hF]
    simp only
    rw [hCn, penaltyO_compO h0 h1 hn hK, sub_zero]
    refine ENNReal.toReal_mono (areaN_ne_top hCpoly.1.isCompact) ?_
    rw [← harea]; exact areaI_le_areaN_compO h0 h1 hn hK
  have hpen0 : ∀ K, 0 ≤ penaltyO θ n Kstar K := fun K => penaltyO_nonneg hθ.le n _ K
  set S : Set ℝ := {v | ∃ K, IsPolyCapO θ n K ∧ K ⊆ B ∧ M ≤ F K ∧ F K = v} with hS
  have hSne : S.Nonempty := ⟨M, Cn, hCpoly, hC, le_rfl, rfl⟩
  have hBfin : volume B ≠ ⊤ := (isCompact_closedBall (0 : ℝ²) R).measure_lt_top.ne
  have hFle : ∀ K, IsPolyCapO θ n K → K ⊆ B → F K ≤ (volume B).toReal := by
    intro K hK' hKB
    have h1 : (areaN θ n K).toReal ≤ (volume K).toReal :=
      ENNReal.toReal_mono hK'.1.isCompact.measure_lt_top.ne (areaN_le_volume K)
    have h2 : (volume K).toReal ≤ (volume B).toReal :=
      ENNReal.toReal_mono hBfin (measure_mono hKB)
    have := hpen0 K
    simp only [hF]
    linarith
  have hbdd : BddAbove S := by
    refine ⟨(volume B).toReal, fun v hv => ?_⟩
    obtain ⟨K, hK', hKB, -, rfl⟩ := hv
    exact hFle K hK' hKB
  set A' := sSup S with hA'
  have hMA : M ≤ A' := le_csSup hbdd ⟨Cn, hCpoly, hC, le_rfl, rfl⟩
  -- a maximizing sequence
  have hseq : ∀ j : ℕ, ∃ K : Set ℝ², IsPolyCapO θ n K ∧ K ⊆ B ∧ M ≤ F K ∧
      A' - 1 / ((j : ℝ) + 1) < F K := by
    intro j
    have hlt : A' - 1 / ((j : ℝ) + 1) < A' := by
      have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      linarith
    obtain ⟨v, hvS, hvlt⟩ := exists_lt_of_lt_csSup hSne hlt
    obtain ⟨K, hK', hKB, hMK, rfl⟩ := hvS
    exact ⟨K, hK', hKB, hMK, hvlt⟩
  choose Ks hKs hKB hKM hKlt using hseq
  -- Blaschke selection
  obtain ⟨L, φ, hφ, hLc, hLne, hLconv, hLB, hLtend⟩ :=
    exists_tendsto_hausdorffDist (K := Ks) (fun j => (hKs j).1.isCompact)
      (fun j => (hKs j).1.nonempty) (fun j => (hKs j).1.convex) hKB
  have hKsc : ∀ j, IsCompact (Ks (φ j)) := fun j => (hKs (φ j)).1.isCompact
  have hKsne : ∀ j, (Ks (φ j)).Nonempty := fun j => (hKs (φ j)).1.nonempty
  -- the limit has positive area
  have hvK : ∀ j, (muI θ).toReal ≤ (volume (Ks (φ j))).toReal := by
    intro j
    have h1 := hKM (φ j)
    have h2 := hpen0 (Ks (φ j))
    have h3 : (areaN θ n (Ks (φ j))).toReal ≤ (volume (Ks (φ j))).toReal :=
      ENNReal.toReal_mono (hKsc j).measure_lt_top.ne (areaN_le_volume _)
    simp only [hF] at h1
    linarith
  have hLvol : volume L ≠ 0 := volume_ne_zero_of_limit hKsc hKsne hLc hLne hLtend hmu0 hvK
  -- `L` is a polygon cap
  have hLpoly : IsPolyCapO θ n L :=
    isPolyCapO_limit hθ (fun j => hKs (φ j)) hLc hLne hLconv hLvol hLtend
  -- upper semicontinuity of the functional
  have hpenconv : Tendsto (fun j => penaltyO θ n Kstar (Ks (φ j))) atTop
      (𝓝 (penaltyO θ n Kstar L)) :=
    tendsto_penaltyθ (θ := θ) (ω := θ) (tendsto_supportFn_of_limit hKsc hKsne hLc hLne hLtend)
  have hFL : A' ≤ F L := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hlim1 : Tendsto (fun j : ℕ => A' - 1 / ((φ j : ℝ) + 1) +
        penaltyO θ n Kstar (Ks (φ j))) atTop (𝓝 (A' + penaltyO θ n Kstar L)) := by
      have h1 : Tendsto (fun j : ℕ => (1 : ℝ) / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      simpa using (tendsto_const_nhds.sub h1).add hpenconv
    have hle : A' + penaltyO θ n Kstar L ≤ (areaN θ n L).toReal + ε := by
      refine le_of_tendsto hlim1 ?_
      filter_upwards [eventually_areaN_le (n := n) hKsc hKsne hLc hLne hLtend hε] with j hj
      have := hKlt (φ j)
      simp only [hF] at this
      linarith
    simp only [hF]
    linarith
  -- the maximizer
  refine ⟨L, hLpoly, hLB, fun K' hK' hK'B => ?_⟩
  change F K' ≤ F L
  by_cases hK'M : M ≤ F K'
  · exact (le_csSup hbdd ⟨K', hK', hK'B, hK'M, rfl⟩).trans hFL
  · exact (not_le.1 hK'M).le.trans (hMA.trans hFL)

/-! ## `A_n(K_n) ≥ µ*_I` -/

/-- The comparison polygon gives `A_n(K_n) − P_n(K_n) ≥ A_n(C_n) − P_n(C_n) ≥ µ*_I`. -/
theorem muI_toReal_le (h0 : π / 2 < θ) (h1 : θ < π) (hn : 2 ≤ n) {Kstar : Set ℝ²}
    (hK : IsCapI θ Kstar) (harea : areaI θ Kstar = muI θ) {B : Set ℝ²}
    (hC : compO θ n Kstar ⊆ B) {K : Set ℝ²} (hP : IsPenalMaxO θ n Kstar B K) :
    (muI θ).toReal ≤ (areaN θ n K).toReal - penaltyO θ n Kstar K := by
  have hCp := compO_isPolyCap h0 h1 hn hK
  have h2 := hP.2.2 _ hCp hC
  rw [penaltyO_compO h0 h1 hn hK, sub_zero] at h2
  have h3 : (muI θ).toReal ≤ (areaN θ n (compO θ n Kstar)).toReal := by
    refine ENNReal.toReal_mono (areaN_ne_top hCp.1.isCompact) ?_
    rw [← harea]; exact areaI_le_areaN_compO h0 h1 hn hK
  linarith

/-- **`A_n(K_n) ≥ M`** with `M = µ*_I`. -/
theorem muI_le_areaN (h0 : π / 2 < θ) (h1 : θ < π) (hn : 2 ≤ n) {Kstar : Set ℝ²}
    (hK : IsCapI θ Kstar) (harea : areaI θ Kstar = muI θ) {B : Set ℝ²}
    (hC : compO θ n Kstar ⊆ B) {K : Set ℝ²} (hP : IsPenalMaxO θ n Kstar B K) :
    muI θ ≤ areaN θ n K := by
  have hθ : 0 < θ := by linarith [pi_pos]
  have h := muI_toReal_le h0 h1 hn hK harea hC hP
  have hp := penaltyO_nonneg hθ.le n Kstar K
  refine (ENNReal.toReal_le_toReal (muI_ne_top hK harea)
    (areaN_ne_top hP.1.1.isCompact)).1 ?_
  linarith

/-! ## Convergence to `K*` -/

/-- **Lemma 12.2.3, identification** (obtuse version). Let `B` be compact and contain every
comparison polygon `C_n`, `n = 2^{k+2}`. Then every choice of penalized maximizers `K_n` in `B`
converges to `K*` in the Hausdorff distance. -/
theorem tendsto_of_isPenalMaxO (h0 : π / 2 < θ) (h1 : θ ≤ θc) (hπ : θ < π) {Kstar : Set ℝ²}
    (hK : IsCapI θ Kstar) (harea : areaI θ Kstar = muI θ) {B : Set ℝ²} (hBc : IsCompact B)
    (hC : ∀ k : ℕ, compO θ (2 ^ (k + 2)) Kstar ⊆ B)
    {Ks : ℕ → Set ℝ²} (hKs : ∀ k, IsPenalMaxO θ (2 ^ (k + 2)) Kstar B (Ks k)) :
    Tendsto (fun k => hausdorffDist (Ks k) Kstar) atTop (𝓝 0) := by
  have hθ : 0 < θ := by linarith [pi_pos]
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ hπ
  have hmufin := muI_ne_top hK harea
  have hmu0 : 0 < (muI θ).toReal := ENNReal.toReal_pos (muI_pos hsin.ne').ne' hmufin
  have hval : ∀ k, (muI θ).toReal ≤ (areaN θ (2 ^ (k + 2)) (Ks k)).toReal -
      penaltyO θ (2 ^ (k + 2)) Kstar (Ks k) := fun k =>
    muI_toReal_le h0 hπ (two_le_pow k) hK harea (hC k) (hKs k)
  have hpen0 : ∀ (m : ℕ) K, 0 ≤ penaltyO θ m Kstar K := fun m K =>
    penaltyO_nonneg hθ.le m _ K
  obtain ⟨R, hR⟩ := hBc.isBounded.subset_closedBall 0
  -- argue by contradiction along a subsequence
  by_contra hnot
  have hfreq : ∃ ε > 0, ∃ᶠ k in atTop, ε ≤ hausdorffDist (Ks k) Kstar := by
    by_contra hno
    push Not at hno
    apply hnot
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hno ε hε)
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
    exact hN k hk
  obtain ⟨ε, hε, hfr⟩ := hfreq
  obtain ⟨ψ, hψ, hψε⟩ := Filter.extraction_of_frequently_atTop hfr
  obtain ⟨L, φ, hφ, hLc, hLne, hLconv, -, hlim⟩ :=
    exists_tendsto_hausdorffDist (K := fun j => Ks (ψ j)) (fun j => (hKs (ψ j)).1.1.isCompact)
      (fun j => (hKs (ψ j)).1.1.nonempty) (fun j => (hKs (ψ j)).1.1.convex)
      (fun j => ((hKs (ψ j)).2.1).trans hR)
  set κ : ℕ → ℕ := fun j => ψ (φ j) with hκ
  have hκmono : StrictMono κ := hψ.comp hφ
  have hpoly : ∀ j, IsPolyCapO θ (2 ^ (κ j + 2)) (Ks (κ j)) := fun j => (hKs (κ j)).1
  have hKsc : ∀ j, IsCompact (Ks (κ j)) := fun j => (hpoly j).1.isCompact
  have hKsne : ∀ j, (Ks (κ j)).Nonempty := fun j => (hpoly j).1.nonempty
  have hlim' : Tendsto (fun j => hausdorffDist (Ks (κ j)) L) atTop (𝓝 0) := hlim
  -- the limit is a cap
  have hvK : ∀ j, (muI θ).toReal ≤ (volume (Ks (κ j))).toReal := by
    intro j
    have h1 := hval (κ j)
    have h2 := hpen0 (2 ^ (κ j + 2)) (Ks (κ j))
    have h3 : (areaN θ (2 ^ (κ j + 2)) (Ks (κ j))).toReal ≤ (volume (Ks (κ j))).toReal :=
      ENNReal.toReal_mono (hKsc j).measure_lt_top.ne (areaN_le_volume _)
    linarith
  have hLvol : volume L ≠ 0 := volume_ne_zero_of_limit hKsc hKsne hLc hLne hlim' hmu0 hvK
  have hLcap : IsCapI θ L := isCapI_limit hθ hpoly hLc hLne hLconv hLvol hlim'
  -- `µ*_I ≤ limsup A_n(K_n) ≤ A(L) ≤ µ*_I`, so the penalties tend to zero
  have husc := usc2023 θ h0 h1 κ (fun j => Ks (κ j)) L hκmono hpoly hLcap hlim'
  have hAL : areaI θ L ≤ muI θ := by
    rw [muI_eq_iSup_areaI hsin hθ.le]
    exact le_iSup₂ (f := fun K (_ : IsCapI θ K) => areaI θ K) L hLcap
  have hpen : Tendsto (fun j => penaltyO θ (2 ^ (κ j + 2)) Kstar (Ks (κ j))) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun j =>
      lt_of_lt_of_le ha (hpen0 _ _), fun a ha => ?_⟩
    have hlt : limsup (fun j => areaN θ (2 ^ (κ j + 2)) (Ks (κ j))) atTop <
        muI θ + ENNReal.ofReal a :=
      (husc.trans hAL).trans_lt (ENNReal.lt_add_right hmufin (ENNReal.ofReal_pos.2 ha).ne')
    filter_upwards [eventually_lt_of_limsup_lt hlt] with j hj
    have h2 := ENNReal.toReal_strict_mono
      (ENNReal.add_ne_top.2 ⟨hmufin, ENNReal.ofReal_ne_top⟩) hj
    rw [ENNReal.toReal_add hmufin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha.le] at h2
    have h1 := hval (κ j)
    linarith
  -- the mesh sums of the discrepancy tend to zero
  set nn : ℕ → ℕ := fun j => 2 ^ (κ j + 2) with hnn
  have hnmono : StrictMono nn := fun i j hij =>
    Nat.pow_lt_pow_right (by norm_num) (by have := hκmono hij; omega)
  have hg0 : ∀ t, 0 ≤ discθ θ Kstar L t := fun t => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmesh : Tendsto (fun j => θ / nn j * ∑ t ∈ uniformAngles θ (nn j), discθ θ Kstar L t)
      atTop (𝓝 0) := by
    have hup : Tendsto (fun j => 2 * penaltyO θ (nn j) Kstar (Ks (κ j)) +
        4 * θ * hausdorffDist (Ks (κ j)) L ^ 2) atTop (𝓝 0) := by
      have := (hpen.const_mul 2).add ((hlim'.pow 2).const_mul (4 * θ))
      simpa using this
    refine squeeze_zero (fun j => mul_nonneg (div_nonneg hθ.le (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun t _ => hg0 t)) (fun j => ?_) hup
    exact meshSum_discθ_le hθ.le (nn j) (hKsc j) hLc (hKsne j) hLne
  have hgc : Continuous (discθ θ Kstar L) := by
    have h1 := continuous_supportFn hLc hLne
    have h2 := continuous_supportFn hK.isCompact hK.nonempty
    have hal : Continuous (al θ) := by unfold al; fun_prop
    have hbe : Continuous be := by unfold be; fun_prop
    unfold discθ
    exact (((h1.comp hal).sub (h2.comp hal)).pow 2).add (((h1.comp hbe).sub (h2.comp hbe)).pow 2)
  have hzero := eq_zero_of_tendsto_meshSum hθ hgc hg0 hnmono.tendsto_atTop hmesh
  -- the supports agree on `J`, so `L = K*`
  have hsupp : ∀ ψ' ∈ Jθ θ, supportFn L ψ' = supportFn Kstar ψ' := by
    intro ψ' hψ'
    obtain ⟨hlo, hhi⟩ := hψ'
    rcases le_total ψ' (π / 2) with hle | hle
    · have ht : ψ' - (π / 2 - θ) ∈ Icc 0 θ := ⟨by linarith, by linarith⟩
      have h := hzero _ ht
      have e : al θ (ψ' - (π / 2 - θ)) = ψ' := by simp only [al]; ring
      unfold discθ at h
      rw [e] at h
      have hsq : (supportFn L ψ' - supportFn Kstar ψ') ^ 2 = 0 := by
        have := sq_nonneg (supportFn L ψ' - supportFn Kstar ψ')
        have := sq_nonneg (supportFn L (be (ψ' - (π / 2 - θ))) -
          supportFn Kstar (be (ψ' - (π / 2 - θ))))
        linarith
      exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq)
    · have ht : ψ' - π / 2 ∈ Icc 0 θ := ⟨by linarith, by linarith⟩
      have h := hzero _ ht
      have e : be (ψ' - π / 2) = ψ' := by simp only [be]; ring
      unfold discθ at h
      rw [e] at h
      have hsq : (supportFn L ψ' - supportFn Kstar ψ') ^ 2 = 0 := by
        have := sq_nonneg (supportFn L ψ' - supportFn Kstar ψ')
        have := sq_nonneg (supportFn L (al θ (ψ' - π / 2)) -
          supportFn Kstar (al θ (ψ' - π / 2)))
        linarith
      exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq)
  have hLeq : L = Kstar := by
    refine hLcap.eq_iInter.trans (Eq.trans ?_ hK.eq_iInter.symm)
    congr 1
    exact iInter₂_congr fun ψ' hψ' => by rw [hsupp ψ' hψ']
  -- contradiction
  rw [hLeq] at hlim'
  have hbad : ∀ j, ε ≤ hausdorffDist (Ks (κ j)) Kstar := fun j => hψε (φ j)
  have := ge_of_tendsto' hlim' hbad
  linarith

end L1223

open L1223 in
/-- **Lemma 12.2.3** (penalized selection) in its obtuse version (`ω = θ`,
`A_n(K) = |K ∖ N_n(K)|`, `M = µ*_I`), as used in the proof of Proposition 20.3.1. The box is a
closed disc `B` about the origin containing `C_4` in its interior; refinement gives
`K* ⊆ C_n ⊆ C_4`. -/
theorem lem1223O : Lem1223O := by
  intro θ h0 h1 Kstar hK harea
  have hπ : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hC4c : IsCompact (compO θ 4 Kstar) :=
    (compO_isPolyCap h0 hπ (by norm_num) hK).1.isCompact
  obtain ⟨R, hR⟩ := hC4c.isBounded.subset_ball 0
  have hC : ∀ k : ℕ, compO θ (2 ^ (k + 2)) Kstar ⊆ closedBall 0 R := fun k =>
    ((compO_anti (uniformAngles_four_subset θ k) Kstar).trans hR).trans ball_subset_closedBall
  refine ⟨closedBall 0 R, isCompact_closedBall 0 R, ?_, fun k => ?_, fun Ks hKs => ⟨?_, ?_⟩⟩
  · exact ((subset_compO hK).trans hR).trans ball_subset_interior_closedBall
  · exact exists_isPenalMaxO h0 hπ (two_le_pow k) hK harea (hC k)
  · exact tendsto_of_isPenalMaxO h0 h1 hπ hK harea (isCompact_closedBall 0 R) hC hKs
  · exact fun k => muI_le_areaN h0 hπ (two_le_pow k) hK harea (hC k) (hKs k)

end AngledSofa.Obtuse.PatternI.C2076
