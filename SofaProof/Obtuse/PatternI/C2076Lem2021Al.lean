import SofaProof.Obtuse.PatternI.C2076Lem2021Geo

/-!
# Lemma 20.2.1 (first variation) for the sides with normals `α(t)`

Let `K` be a polygon cap on `Θ_n`, `δ = θ/n`, satisfying (20.4), and let `t ∈ Θ_n`. Write
`α = α(t)`, `a = h_K(α)`, `b = h_K(β(t))`, `q = q_K(t)`, `N = N_n(K)`. The printed proof moves the
outer `α`-wall out by `η`, writes `C⁺ = C⁺_η`, and overestimates the new niche by
`N⁺ = N ∪ W⁺`, `W⁺ = {z : z · u_α < a − 1 + η, z · u_β < b − 1}` (`wPlus`). Then
`|(C⁺ ∖ K) ∖ N⁺| − |K ∩ (N⁺ ∖ N)| ≤ A_n(C⁺) − A_n(K)` (`var_ineq`).

* **Gain along the exposed side.** Over every compact part `D` of the exposed open side, the
  rectangle `{x u_α + σ v_α : a < x ≤ a + η, σ ∈ D}` lies in `(C⁺ ∖ K) ∖ N⁺` for small `η`
  (`gain_incl`). The exposed length is at most the length of the exposed open side
  (`expLenN_le`).
* **Loss along the inner ray.** In the coordinates `z = (a − 1 + ζ) u_α + y v_α`, a point of
  `K ∩ (W⁺ ∖ N)` has `0 ≤ ζ < η`, `y` bounded, `y < q · v_α + η |c|/s`, and `y` outside every
  compact set of parameters whose ray points lie in a neighboring open wedge (`loss`). This gives
  `|K ∩ (N⁺ ∖ N)| ≤ η (H¹(U_t) + γ)` for small `η`. If the apex is below the floor, `W⁺` misses
  the strip for small `η` and the loss is zero (`low`).

The printed proof passes to the limit with Fatou's lemma; we use inner regularity of Lebesgue
measure instead (`finish` in `C2076Lem2021Geo.lean`).

## Main statements

* `al_main`: Lemma 20.2.1 for the sides with normals `α(t)`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.L2021

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal
open R2031

variable {θ : ℝ} {n : ℕ} {K : Set ℝ²} {t : ℝ}

/-- `W⁺ = {z : z · u_α(t) < a(t) − 1 + η, z · u_β(t) < b(t) − 1}`. -/
def wPlus (θ : ℝ) (K : Set ℝ²) (t η : ℝ) : Set ℝ² :=
  {z | ⟪z, u (al θ t)⟫ < supportFn K (al θ t) - 1 + η ∧ ⟪z, u (be t)⟫ < supportFn K (be t) - 1}

theorem continuous_inner_u (ψ : ℝ) : Continuous fun z : ℝ² => ⟪z, u ψ⟫ :=
  continuous_id.inner continuous_const

theorem isOpen_wPlus (θ : ℝ) (K : Set ℝ²) (t η : ℝ) : IsOpen (wPlus θ K t η) :=
  (isOpen_lt (continuous_inner_u _) continuous_const).inter
    (isOpen_lt (continuous_inner_u _) continuous_const)

theorem isOpen_nicheN' (θ : ℝ) (n : ℕ) (K : Set ℝ²) : IsOpen (nicheN θ n K) :=
  isOpen_biUnion fun w _ => isOpen_wedgeS θ K w

theorem al_mem_diamond (ht : t ∈ meshO θ n) : al θ t ∈ diamondO θ n := Or.inl (Or.inl ⟨t, ht, rfl⟩)

theorem be_mem_diamond (ht : t ∈ meshO θ n) : be t ∈ diamondO θ n := Or.inl (Or.inr ⟨t, ht, rfl⟩)

theorem be_ne_al (hθ : 0 < θ) {w : ℝ} (hw : w ∈ meshO θ n) (ht : t ∈ meshO θ n) :
    be w ≠ al θ t := fun h => by
  have := al_lt (mem_mesh hθ ht).2; have := lt_be (mem_mesh hθ hw).1; linarith

theorem diamondO_finite (θ : ℝ) (n : ℕ) : (diamondO θ n).Finite :=
  (((meshO θ n).finite_toSet.image _).union ((meshO θ n).finite_toSet.image _)).union
    (finite_singleton _)

theorem inner_u_neg_pi_div_two' (p : ℝ²) : ⟪p, u (-(π / 2))⟫ = -p 1 := by
  rw [inner_u_decomp, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two]; ring

theorem cos_al_pos (hπ : θ < π) (ht : 0 < t) (ht' : t < θ) : 0 < cos (al θ t) :=
  cos_pos_of_mem_Ioo ⟨by simp only [al]; linarith, by simp only [al]; linarith⟩

/-! ## The variation inequality -/

/-- The sampled niche of `C⁺_η` lies in `N ∪ W⁺`. -/
theorem niche_raise_subset (h0 : π / 2 < θ) (hπ : θ < π) (hn : 2 ≤ n) (hK : IsCapI θ K)
    (ht : t ∈ meshO θ n) {η : ℝ} (hη : 0 ≤ η) :
    nicheN θ n (raiseO θ n K (al θ t) η) ⊆ nicheN θ n K ∪ wPlus θ K t η := by
  have hθ : 0 < θ := by linarith [pi_pos]
  intro z hz
  simp only [nicheN, mem_iUnion] at hz
  obtain ⟨w, hw, hzw⟩ := hz
  have hb := supp_raise_ne h0 hπ hn hK hη (be_mem_diamond hw) (be_ne_al hθ hw ht)
  rcases eq_or_ne w t with rfl | hwt
  · right
    obtain ⟨-, hle⟩ := supp_raise_le h0 hπ hn hK hη (al_mem_diamond (n := n) hw)
    obtain ⟨h1, h2⟩ := hzw
    change ⟪z, u (al θ w)⟫ < _ at h1
    change ⟪z, u (be w)⟫ < _ at h2
    rw [hb] at h2
    exact ⟨by linarith, h2⟩
  · left
    have ha := supp_raise_ne h0 hπ hn hK hη (ψ₀ := al θ t) (al_mem_diamond hw)
      (fun h => hwt (by simp only [al] at h; linarith))
    refine mem_iUnion₂.2 ⟨w, hw, ?_⟩
    rwa [wedgeS_congr ha hb] at hzw

/-- `|(C⁺ ∖ K) ∖ N⁺| − |K ∩ (N⁺ ∖ N)| ≤ A_n(C⁺) − A_n(K)`. -/
theorem var_ineq (h0 : π / 2 < θ) (hπ : θ < π) (hn : 2 ≤ n) (hK : IsCapI θ K)
    (ht : t ∈ meshO θ n) {η : ℝ} (hη : 0 ≤ η) :
    (volume ((raiseO θ n K (al θ t) η \ K) \ (nicheN θ n K ∪ wPlus θ K t η))).toReal -
        (volume (K ∩ (wPlus θ K t η \ nicheN θ n K))).toReal ≤
      (areaN θ n (raiseO θ n K (al θ t) η)).toReal - (areaN θ n K).toReal := by
  set C := raiseO θ n K (al θ t) η
  set N := nicheN θ n K
  set W := wPlus θ K t η
  have hKC : K ⊆ C := subset_raise hK hη
  have hCc : IsCompact C := isCompact_raise h0 hπ hn K (al θ t) η
  have hCfin : volume C ≠ ∞ := hCc.measure_lt_top.ne
  have hmK : MeasurableSet K := hK.isCompact.isClosed.measurableSet
  have hmN : MeasurableSet N := (isOpen_nicheN' θ n K).measurableSet
  have hmW : MeasurableSet W := (isOpen_wPlus θ K t η).measurableSet
  have e1 : volume (C \ (N ∪ W)) = volume (K \ (N ∪ W)) + volume ((C \ K) \ (N ∪ W)) := by
    have : C \ (N ∪ W) = K \ (N ∪ W) ∪ (C \ K) \ (N ∪ W) := by
      ext z; constructor
      · rintro ⟨hz, hz'⟩
        by_cases hk : z ∈ K
        exacts [Or.inl ⟨hk, hz'⟩, Or.inr ⟨⟨hz, hk⟩, hz'⟩]
      · rintro (⟨hk, hz'⟩ | ⟨⟨hz, -⟩, hz'⟩)
        exacts [⟨hKC hk, hz'⟩, ⟨hz, hz'⟩]
    rw [this, measure_union (Set.disjoint_left.2 fun z h1 h2 => h2.1.2 h1.1)
      ((hCc.isClosed.measurableSet.diff hmK).diff (hmN.union hmW))]
  have e2 : volume (K \ N) = volume (K \ (N ∪ W)) + volume (K ∩ (W \ N)) := by
    have : K \ N = K \ (N ∪ W) ∪ K ∩ (W \ N) := by
      ext z; constructor
      · rintro ⟨hk, hz'⟩
        by_cases hw : z ∈ W
        exacts [Or.inr ⟨hk, hw, hz'⟩, Or.inl ⟨hk, fun h => h.elim hz' hw⟩]
      · rintro (⟨hk, hz'⟩ | ⟨hk, -, hz'⟩)
        exacts [⟨hk, fun h => hz' (Or.inl h)⟩, ⟨hk, hz'⟩]
    rw [this, measure_union (Set.disjoint_left.2 fun z h1 h2 => h1.2 (Or.inr h2.2.1))
      (hmK.inter (hmW.diff hmN))]
  have hA : volume (C \ (N ∪ W)) ≤ areaN θ n C :=
    measure_mono (sdiff_subset_sdiff_right (niche_raise_subset h0 hπ hn hK ht hη))
  have hfin : ∀ X ⊆ C, volume X ≠ ∞ := fun X hX => ne_top_of_le_ne_top hCfin (measure_mono hX)
  have hAfin : areaN θ n C ≠ ∞ := hfin _ sdiff_subset
  have hX := hfin (K \ (N ∪ W)) (sdiff_subset.trans hKC)
  have hG := hfin ((C \ K) \ (N ∪ W)) (sdiff_subset.trans sdiff_subset)
  have hL := hfin (K ∩ (W \ N)) (inter_subset_left.trans hKC)
  have h1 := ENNReal.toReal_mono hAfin hA
  rw [e1, ENNReal.toReal_add hX hG] at h1
  have h2 : (areaN θ n K).toReal = (volume (K \ (N ∪ W))).toReal + (volume (K ∩ (W \ N))).toReal := by
    rw [areaN, ← ENNReal.toReal_add hX hL, ← e2]
  linarith

/-! ## Gain along the exposed side -/

/-- The parameters `σ ∈ (e⁻, e⁺)` of the exposed open side `a u_α + σ v_α ∉ cl N`. -/
def expSet (θ : ℝ) (n : ℕ) (K : Set ℝ²) (t : ℝ) : Set ℝ :=
  {σ | σ ∈ Ioo (edgeMin K (al θ t)) (edgeMax K (al θ t)) ∧
    rot (al θ t) !₂[supportFn K (al θ t), σ] ∉ closure (nicheN θ n K)}

theorem isOpen_expSet (θ : ℝ) (n : ℕ) (K : Set ℝ²) (t : ℝ) : IsOpen (expSet θ n K t) :=
  isOpen_Ioo.inter (isClosed_closure.isOpen_compl.preimage (continuous_rot_mk_right _ _))

theorem volume_expSet_ne_top : volume (expSet θ n K t) ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    (measure_mono fun _ h => h.1)

theorem rot_edgeMin (K : Set ℝ²) (ψ : ℝ) : rot ψ !₂[supportFn K ψ, edgeMin K ψ] = vtxM K ψ := by
  rw [rot_mk]; rfl

theorem rot_edgeMax (K : Set ℝ²) (ψ : ℝ) : rot ψ !₂[supportFn K ψ, edgeMax K ψ] = vtxP K ψ := by
  rw [rot_mk]; rfl

/-- `σ^exp ≤ |{σ ∈ (e⁻, e⁺) : a u_α + σ v_α ∉ cl N}|`. -/
theorem expLenN_le (hK : IsCapI θ K) :
    expLenN θ n K {al θ t} ≤ volume (expSet θ n K t) := by
  set α := al θ t
  set p : ℝ → ℝ² := fun σ => rot α !₂[supportFn K α, σ]
  have hsub : normPre K {α} \ closure (nicheN θ n K) ⊆
      p '' (expSet θ n K t ∪ {edgeMin K α, edgeMax K α}) := by
    rintro z ⟨hz, hzN⟩
    simp only [normPre, mem_singleton_iff, iUnion_iUnion_eq_left] at hz
    have e := eq_of_mem_edge hz
    have h1 := edgeMin_le_inner_v hK.isCompact hz
    have h2 := inner_v_le_edgeMax hK.isCompact hz
    have hpz : p ⟪z, v α⟫ = z := by simp only [p]; rw [rot_mk]; exact e.symm
    refine ⟨⟪z, v α⟫, ?_, hpz⟩
    rcases eq_or_lt_of_le h1 with h | h
    · exact Or.inr (Or.inl h.symm)
    rcases eq_or_lt_of_le h2 with h' | h'
    · exact Or.inr (Or.inr h')
    exact Or.inl ⟨⟨h, h'⟩, by show p ⟪z, v α⟫ ∉ _; rw [hpz]; exact hzN⟩
  calc expLenN θ n K {α} ≤ μH[1] (p '' (expSet θ n K t ∪ {edgeMin K α, edgeMax K α})) :=
        measure_mono hsub
    _ = volume (expSet θ n K t ∪ {edgeMin K α, edgeMax K α}) := hausdorffMeasure_line_image _ _ _
    _ ≤ volume (expSet θ n K t) + volume ({edgeMin K α, edgeMax K α} : Set ℝ) :=
        measure_union_le _ _
    _ = volume (expSet θ n K t) := by
        rw [((finite_singleton _).insert _).measure_zero volume, add_zero]

/-- For `ψ ∈ Θ⋄_n ∖ {α}`, the line `ℓ(ψ)` is not parallel to the side, or moving along `u_α`
does not increase `z · u_ψ`. -/
theorem hw_of (h0 : π / 2 < θ) (hπ : θ < π) (ht : t ∈ meshO θ n) {ψ : ℝ}
    (hψ : ψ ∈ diamondO θ n) (hne : ψ ≠ al θ t) :
    ⟪v (al θ t), u ψ⟫ ≠ 0 ∨ ⟪u (al θ t), u ψ⟫ ≤ 0 := by
  have hθ : 0 < θ := by linarith [pi_pos]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [inner_v_u_eq_sin] at h1
  rw [inner_u_u_eq_cos, show al θ t - ψ = -(ψ - al θ t) by ring, cos_neg] at h2
  have hsq := sin_sq_add_cos_sq (ψ - al θ t)
  rw [h1] at hsq
  have hc1 : cos (ψ - al θ t) = 1 := by nlinarith
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hc1
  have hJ := diamond_subset hθ hψ
  have htm := mem_mesh hθ ht
  have hJa := al_mem_Jθ (θ := θ) ⟨htm.1.le, htm.2.le⟩
  simp only [Jθ, mem_Icc] at hJ hJa
  have hk1 : (k : ℝ) < 1 := by
    by_contra h; push Not at h; nlinarith [pi_pos]
  have hk2 : (-1 : ℝ) < k := by
    by_contra h; push Not at h; nlinarith [pi_pos]
  have hk0 : k = 0 := by
    have : k < 1 := by exact_mod_cast hk1
    have : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0] at hk
  simp at hk
  exact hne (by linarith)

/-- **Gain along the exposed side.** For a compact set `D` of exposed parameters, the rectangle
`{x u_α + σ v_α : a < x ≤ a + η, σ ∈ D}` lies in `(C⁺_η ∖ K) ∖ (N ∪ W⁺)` for small `η > 0`. -/
theorem gain_incl (h0 : π / 2 < θ) (hπ : θ < π) (hK : IsPolyCapO θ n K) (ht : t ∈ meshO θ n)
    {D : Set ℝ} (hDc : IsCompact D) (hDE : D ⊆ expSet θ n K t) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), rot (al θ t) '' rect (Ioc (supportFn K (al θ t))
        (supportFn K (al θ t) + η)) D ⊆
      (raiseO θ n K (al θ t) η \ K) \ (nicheN θ n K ∪ wPlus θ K t η) := by
  have hθ : 0 < θ := by linarith [pi_pos]
  set α := al θ t with hα
  set a := supportFn K α with ha
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · filter_upwards with η
    rintro _ ⟨p, ⟨-, hp⟩, -⟩
    exact absurd hp (notMem_empty _)
  have hKc := hK.1.isCompact
  have hKne := hK.1.nonempty
  set s0 := sInf D
  set s1 := sSup D
  have hs0 : s0 ∈ D := hDc.sInf_mem hDne
  have hs1 : s1 ∈ D := hDc.sSup_mem hDne
  have hDI : D ⊆ Icc s0 s1 := fun σ hσ => ⟨csInf_le hDc.bddBelow hσ, le_csSup hDc.bddAbove hσ⟩
  have he0 : edgeMin K α < s0 := (hDE hs0).1.1
  have he1 : s1 < edgeMax K α := (hDE hs1).1.2
  have hM : rot α !₂[a, edgeMin K α] ∈ K := by rw [rot_edgeMin]; exact vtxM_mem hKc hKne α
  have hP : rot α !₂[a, edgeMax K α] ∈ K := by rw [rot_edgeMax]; exact vtxP_mem hKc hKne α
  have hcons : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ ψ ∈ diamondO θ n, ψ ≠ α → ∀ σ ∈ Icc s0 s1,
      ∀ ζ ∈ Icc 0 κ, ⟪rot α !₂[a + ζ, σ], u ψ⟫ ≤ supportFn K ψ := by
    rw [eventually_all_finite (diamondO_finite θ n)]
    intro ψ hψ
    by_cases hψα : ψ = α
    · filter_upwards with κ h
      exact absurd hψα h
    · filter_upwards [slack (le_supportFn hKc hM ψ) (le_supportFn hKc hP ψ) he0 he1
        (hw_of h0 hπ ht hψ hψα)] with κ hκ _
      exact hκ
  have hfloor : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ σ ∈ Icc s0 s1, ∀ ζ ∈ Icc 0 κ,
      ⟪rot α !₂[a + ζ, σ], u (-(π / 2))⟫ ≤ 0 := by
    refine slack ?_ ?_ he0 he1 (Or.inl ?_)
    · rw [inner_u_neg_pi_div_two']; linarith [(hK.1.subset hM).1]
    · rw [inner_u_neg_pi_div_two']; linarith [(hK.1.subset hP).1]
    · have htm := mem_mesh hθ ht
      rw [inner_v_u_eq_sin, show -(π / 2) - α = -(α + π / 2) by ring, sin_neg, sin_add_pi_div_two]
      exact neg_ne_zero.2 (cos_al_pos hπ htm.1 htm.2).ne'
  obtain ⟨r, hr, hthick⟩ := (hDc.image (continuous_rot_mk_right α a)).exists_thickening_subset_open
    isClosed_closure.isOpen_compl (by rintro _ ⟨σ, hσ, rfl⟩; exact (hDE hσ).2)
  have hα2 : π / 2 ≠ α := (al_lt (mem_mesh hθ ht).2).ne'
  filter_upwards [hcons, hfloor, Ioo_mem_nhdsGT (lt_min hr one_pos)] with η hc hf hη
  intro z hz
  rw [mem_rot_rect] at hz
  obtain ⟨⟨hx1, hx2⟩, hyD⟩ := hz
  set x := ⟪z, u α⟫ with hx
  set y := ⟪z, v α⟫ with hy
  have hz_eq : z = rot α !₂[a + (x - a), y] := by rw [add_sub_cancel]; exact eq_rot_mk α z
  have hζ : x - a ∈ Icc 0 η := ⟨by linarith, by linarith⟩
  have hyI := hDI hyD
  have hη1 : η < 1 := hη.2.trans_le (min_le_right _ _)
  have hηr : η < r := hη.2.trans_le (min_le_left _ _)
  refine ⟨⟨⟨⟨?_, ?_⟩, mem_iInter₂.2 fun ψ hψ => ?_⟩, ?_⟩, ?_⟩
  · have := hf y hyI (x - a) hζ
    rw [← hz_eq, inner_u_neg_pi_div_two'] at this
    linarith
  · have := hc (π / 2) (Or.inr rfl) hα2 y hyI (x - a) hζ
    rwa [← hz_eq, inner_u_pi_div_two, hK.1.supp_top] at this
  · show ⟪z, u ψ⟫ ≤ supportFn K ψ + if ψ = α then η else 0
    split_ifs with h
    · rw [h]; linarith
    · rw [add_zero, hz_eq]; exact hc ψ hψ h y hyI (x - a) hζ
  · intro hzK
    have := le_supportFn hKc hzK α
    linarith
  · rintro (hzN | hzW)
    · have hmem : z ∈ Metric.thickening r ((fun σ => rot α !₂[a, σ]) '' D) := by
        rw [Metric.mem_thickening_iff]
        refine ⟨rot α !₂[a, y], ⟨y, hyD, rfl⟩, ?_⟩
        rw [hz_eq, dist_rot_mk_left, show a + (x - a) - a = x - a by ring,
          abs_of_nonneg hζ.1]
        linarith
      exact hthick hmem (subset_closure hzN)
    · have := hzW.1
      linarith

/-! ## Loss along the inner ray -/

/-- The neighboring open wedges `⋃_{u ∈ Θ'_t} W_K(u)`. -/
def nbrs (θ : ℝ) (n : ℕ) (K : Set ℝ²) (t : ℝ) : Set ℝ² :=
  ⋃ w ∈ meshO θ n, ⋃ (_ : w = t - θ / n ∨ w = t + θ / n), wedgeS θ K w

/-- `U_t = {λ ≥ 0 : r_t(λ) ∉ W_K(u) for all u ∈ Θ'_t}`, `r_t(λ) = q_K(t) − λ v_α(t)`. -/
def Uset (θ : ℝ) (n : ℕ) (K : Set ℝ²) (t : ℝ) : Set ℝ :=
  {l | 0 ≤ l ∧ ∀ w ∈ meshO θ n, (w = t - θ / n ∨ w = t + θ / n) →
    innerC θ K t - l • v (al θ t) ∉ wedgeS θ K w}

theorem isOpen_nbrs (θ : ℝ) (n : ℕ) (K : Set ℝ²) (t : ℝ) : IsOpen (nbrs θ n K t) :=
  isOpen_biUnion fun w _ => isOpen_iUnion fun _ => isOpen_wedgeS θ K w

theorem nbrs_subset (θ : ℝ) (n : ℕ) (K : Set ℝ²) (t : ℝ) : nbrs θ n K t ⊆ nicheN θ n K := by
  intro z hz
  simp only [nbrs, mem_iUnion] at hz
  obtain ⟨w, hw, -, hz⟩ := hz
  exact mem_iUnion₂.2 ⟨w, hw, hz⟩

theorem mem_Uset {l : ℝ} :
    l ∈ Uset θ n K t ↔ 0 ≤ l ∧ innerC θ K t - l • v (al θ t) ∉ nbrs θ n K t := by
  simp only [Uset, nbrs, mem_ofPred_eq, mem_iUnion, exists_prop, not_exists, not_and]

theorem isClosed_Uset (θ : ℝ) (n : ℕ) (K : Set ℝ²) (t : ℝ) : IsClosed (Uset θ n K t) := by
  have : Uset θ n K t = Ici 0 ∩ (fun l : ℝ => innerC θ K t - l • v (al θ t)) ⁻¹' (nbrs θ n K t)ᶜ := by
    ext l; rw [mem_Uset]; rfl
  rw [this]
  exact isClosed_Ici.inter ((isOpen_nbrs θ n K t).isClosed_compl.preimage (by fun_prop))

/-- `r_t(λ) = (a − 1) u_α + (q · v_α − λ) v_α`. -/
theorem innerC_sub_eq (h0 : π / 2 < θ) (hπ : θ < π) (l : ℝ) :
    innerC θ K t - l • v (al θ t) =
      rot (al θ t) !₂[supportFn K (al θ t) - 1, ⟪innerC θ K t, v (al θ t)⟫ - l] := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have h2 : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
    have := cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    nlinarith
  rw [rot_mk, ← inner_innerC_u_al hs hc, sub_smul]
  conv_lhs => rw [decomp_u_v (al θ t) (innerC θ K t)]
  abel

theorem sin_pos' (h0 : π / 2 < θ) (hπ : θ < π) : 0 < sin θ :=
  sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ

theorem one_add_cos_ne (h0 : π / 2 < θ) (hπ : θ < π) : 1 + cos θ ≠ 0 := by
  have h2 : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have := cos_sq (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at this
  nlinarith

/-- `z · u_β = (z · u_α) c + (z · v_α) s`. -/
theorem inner_u_be_frame (z : ℝ²) :
    ⟪z, u (be t)⟫ = ⟪z, u (al θ t)⟫ * cos θ + ⟪z, v (al θ t)⟫ * sin θ := by
  conv_lhs => rw [eq_rot_mk (al θ t) z]
  rw [inner_rot_mk, inner_u_al_u_be, inner_v_al_u_be]

/-- **Loss along the inner ray.** For every `γ > 0` and small `η > 0`,
`|K ∩ (W⁺ ∖ N)| ≤ η (H¹(U_t) + γ)`. -/
theorem loss (h0 : π / 2 < θ) (hπ : θ < π) (hK : IsPolyCapO θ n K) (ht : t ∈ meshO θ n)
    {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), volume (K ∩ (wPlus θ K t η \ nicheN θ n K)) ≤
      ENNReal.ofReal η * (volume (Uset θ n K t) + ENNReal.ofReal γ) := by
  have hs := sin_pos' h0 hπ
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith [pi_pos])
  set α := al θ t with hα
  set a := supportFn K α with ha
  set q := innerC θ K t with hq
  set qv := ⟪q, v α⟫ with hqv
  obtain ⟨R, hR⟩ := hK.1.isCompact.isBounded.exists_norm_le
  set U' : Set ℝ := (fun y => qv - y) ⁻¹' Uset θ n K t with hU'
  have hUm : MeasurableSet (Uset θ n K t) := (isClosed_Uset θ n K t).measurableSet
  have hmeas : Measurable fun y : ℝ => qv - y := measurable_const.sub measurable_id
  have hU'vol : volume U' = volume (Uset θ n K t) :=
    (Measure.measurePreserving_sub_left volume qv).measure_preimage hUm.nullMeasurableSet
  set V' : Set ℝ := Icc (-R) qv \ U' with hV'
  have hV'm : MeasurableSet V' := measurableSet_Icc.diff (hUm.preimage hmeas)
  have hV'fin : volume V' ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono sdiff_subset)
  have hγ2 : 0 < γ / 2 := by linarith
  obtain ⟨F, hFV, hFc, hFvol⟩ :=
    hV'm.exists_isCompact_sdiff_lt hV'fin (ENNReal.ofReal_pos.2 hγ2).ne'
  have hFO : (fun y => rot α !₂[a - 1, y]) '' F ⊆ nbrs θ n K t := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hyI, hyU⟩ := hFV hy
    have hyU' : ¬ (qv - y ∈ Uset θ n K t) := hyU
    rw [mem_Uset] at hyU'
    push Not at hyU'
    have := hyU' (by linarith [hyI.2])
    rwa [innerC_sub_eq h0 hπ, sub_sub_cancel] at this
  obtain ⟨ρ, hρ, hthick⟩ := (hFc.image (continuous_rot_mk_right α (a - 1))).exists_thickening_subset_open
    (isOpen_nbrs θ n K t) hFO
  set k := -cos θ / sin θ with hk
  have hk0 : 0 ≤ k := div_nonneg (by linarith) hs.le
  have hgap : 0 < γ / 2 / (k + 1) := div_pos hγ2 (by linarith)
  have hqu : ⟪q, u α⟫ = a - 1 := inner_innerC_u_al hs.ne' (one_add_cos_ne h0 hπ) K t
  have hqb : ⟪q, u (be t)⟫ = supportFn K (be t) - 1 :=
    inner_innerC_u_be hs.ne' (one_add_cos_ne h0 hπ) K t
  have hqb' : supportFn K (be t) - 1 = (a - 1) * cos θ + qv * sin θ := by
    rw [← hqb, inner_u_be_frame, hqu]
  filter_upwards [Ioo_mem_nhdsGT (lt_min hρ hgap)] with η hη
  have hη0 : 0 < η := hη.1
  have hηρ : η < ρ := hη.2.trans_le (min_le_left _ _)
  have hηk : η * k ≤ γ / 2 := by
    have := hη.2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at this
    nlinarith
  have hsub : K ∩ (wPlus θ K t η \ nicheN θ n K) ⊆
      rot α '' rect (Ico (a - 1) (a - 1 + η)) (Icc (-R) (qv + η * k) \ F) := by
    rintro z ⟨hzK, ⟨hzW1, hzW2⟩, hzN⟩
    rw [mem_rot_rect]
    set x := ⟪z, u α⟫ with hx
    set y := ⟪z, v α⟫ with hy
    have hx1 : a - 1 ≤ x := by
      by_contra hlt
      push Not at hlt
      exact hzN (mem_iUnion₂.2 ⟨t, ht, ⟨hlt, hzW2⟩⟩)
    have hy1 : -R ≤ y := by
      have h1 := abs_real_inner_le_norm z (v α)
      rw [norm_v, mul_one] at h1
      linarith [(abs_le.1 h1).1, hR z hzK]
    have hy2 : y ≤ qv + η * k := by
      rw [inner_u_be_frame, hqb'] at hzW2
      have h1 : (x - (a - 1)) * cos θ ≥ η * cos θ :=
        mul_le_mul_of_nonpos_right (by linarith) hc.le
      have h2 : y * sin θ ≤ (qv + η * k) * sin θ := by
        have : η * k * sin θ = -(η * cos θ) := by rw [hk]; field_simp
        nlinarith
      exact le_of_mul_le_mul_right h2 hs
    refine ⟨⟨hx1, hzW1⟩, ⟨hy1, hy2⟩, fun hyF => hzN (nbrs_subset θ n K t (hthick ?_))⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨rot α !₂[a - 1, y], ⟨y, hyF, rfl⟩, ?_⟩
    conv_lhs => rw [eq_rot_mk α z]
    rw [dist_rot_mk_left, abs_of_nonneg (by linarith)]
    linarith
  have hcover : Icc (-R) (qv + η * k) \ F ⊆ Ioc qv (qv + η * k) ∪ U' ∪ (V' \ F) := by
    rintro y ⟨⟨hy1, hy2⟩, hyF⟩
    by_cases hyq : qv < y
    · exact Or.inl (Or.inl ⟨hyq, hy2⟩)
    by_cases hyU : y ∈ U'
    · exact Or.inl (Or.inr hyU)
    · exact Or.inr ⟨⟨⟨hy1, not_lt.1 hyq⟩, hyU⟩, hyF⟩
  have hvol : volume (Icc (-R) (qv + η * k) \ F) ≤ volume (Uset θ n K t) + ENNReal.ofReal γ := by
    calc volume (Icc (-R) (qv + η * k) \ F)
        ≤ volume (Ioc qv (qv + η * k)) + volume U' + volume (V' \ F) :=
          (measure_mono hcover).trans ((measure_union_le _ _).trans
            (add_le_add_left (measure_union_le _ _) _))
      _ ≤ ENNReal.ofReal (γ / 2) + volume (Uset θ n K t) + ENNReal.ofReal (γ / 2) := by
          rw [Real.volume_Ioc, add_sub_cancel_left, hU'vol]
          gcongr
      _ = volume (Uset θ n K t) + ENNReal.ofReal γ := by
          rw [add_comm (ENNReal.ofReal _) _, add_assoc, ← ENNReal.ofReal_add hγ2.le hγ2.le,
            add_halves]
  calc volume (K ∩ (wPlus θ K t η \ nicheN θ n K))
      ≤ volume (rot α '' rect (Ico (a - 1) (a - 1 + η)) (Icc (-R) (qv + η * k) \ F)) :=
        measure_mono hsub
    _ = ENNReal.ofReal η * volume (Icc (-R) (qv + η * k) \ F) := by
        rw [volume_rot_rect, Real.volume_Ico, add_sub_cancel_left]
    _ ≤ ENNReal.ofReal η * (volume (Uset θ n K t) + ENNReal.ofReal γ) := by gcongr

/-- **No loss below the floor.** If `q_K(t) · e₂ < 0`, then `W⁺` misses `K` for small `η`. -/
theorem low (h0 : π / 2 < θ) (hπ : θ < π) (hK : IsPolyCapO θ n K) (ht : t ∈ meshO θ n)
    (hq : cornerH θ K t < 0) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), volume (K ∩ (wPlus θ K t η \ nicheN θ n K)) = 0 := by
  have hθ : 0 < θ := by linarith [pi_pos]
  have hs := sin_pos' h0 hπ
  have htm := mem_mesh hθ ht
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi htm.1 (by linarith)
  have hsθt : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsplit : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by
    rw [← sin_add]; ring_nf
  have hid : ∀ p : ℝ², p 1 * sin θ = sin t * ⟪p, u (al θ t)⟫ + sin (θ - t) * ⟪p, u (be t)⟫ := by
    intro p
    rw [inner_u_al, inner_u_be, hsplit]
    ring
  set q := innerC θ K t
  have hqu : ⟪q, u (al θ t)⟫ = supportFn K (al θ t) - 1 :=
    inner_innerC_u_al hs.ne' (one_add_cos_ne h0 hπ) K t
  have hqb : ⟪q, u (be t)⟫ = supportFn K (be t) - 1 :=
    inner_innerC_u_be hs.ne' (one_add_cos_ne h0 hπ) K t
  have hq' : q 1 < 0 := hq
  have hpos : 0 < -(q 1 * sin θ) := by nlinarith
  filter_upwards [Ioo_mem_nhdsGT hpos] with η hη
  refine measure_mono_null (fun z hz => ?_) measure_empty
  obtain ⟨hzK, ⟨hz1, hz2⟩, -⟩ := hz
  have h1 := hid z
  have h2 := hid q
  rw [hqu, hqb] at h2
  have hz0 : 0 ≤ z 1 := (hK.1.subset hzK).1
  have h3 : sin t * ⟪z, u (al θ t)⟫ < sin t * (supportFn K (al θ t) - 1 + η) :=
    mul_lt_mul_of_pos_left hz1 hst
  have h4 : sin (θ - t) * ⟪z, u (be t)⟫ < sin (θ - t) * (supportFn K (be t) - 1) :=
    mul_lt_mul_of_pos_left hz2 hsθt
  have h5 : sin t * η ≤ η := by nlinarith [sin_le_one t, hη.1]
  have : z 1 * sin θ < 0 := by nlinarith [hη.2]
  nlinarith

/-! ## Lemma 20.2.1 for the normals `α(t)` -/

/-- **Lemma 20.2.1** for the sides with normals `α(t)`: `σ^exp ≤ H¹(U_t) + εδ`, and
`σ^exp ≤ εδ` if `q_K(t) · e₂ < 0`. -/
theorem al_main {ε : ℝ} (h0 : π / 2 < θ) (hπ : θ < π) (hn : 2 ≤ n) (hK : IsPolyCapO θ n K)
    (hε : 0 ≤ ε) (hFV : FirstVar204 θ n ε K) (ht : t ∈ meshO θ n) :
    expLenN θ n K {al θ t} ≤ volume (Uset θ n K t) + ENNReal.ofReal (ε * (θ / n)) ∧
      (cornerH θ K t < 0 → expLenN θ n K {al θ t} ≤ ENNReal.ofReal (ε * (θ / n))) := by
  have hθ : 0 < θ := by linarith [pi_pos]
  have he : 0 ≤ ε * (θ / n) := mul_nonneg hε (div_nonneg hθ.le (Nat.cast_nonneg _))
  set G : ℝ → ℝ≥0∞ := fun η =>
    volume ((raiseO θ n K (al θ t) η \ K) \ (nicheN θ n K ∪ wPlus θ K t η)) with hG
  set L : ℝ → ℝ≥0∞ := fun η => volume (K ∩ (wPlus θ K t η \ nicheN θ n K)) with hL
  have hgain : ∀ γ > (0 : ℝ), ∃ d : ℝ≥0∞, d ≠ ∞ ∧ expLenN θ n K {al θ t} ≤ d + ENNReal.ofReal γ ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ENNReal.ofReal η * d ≤ G η := by
    intro γ hγ
    obtain ⟨D, hDE, hDc, hDvol⟩ := (isOpen_expSet θ n K t).measurableSet.exists_isCompact_sdiff_lt
      volume_expSet_ne_top (ENNReal.ofReal_pos.2 hγ).ne'
    refine ⟨volume D, ne_top_of_le_ne_top volume_expSet_ne_top (measure_mono hDE), ?_, ?_⟩
    · calc expLenN θ n K {al θ t} ≤ volume (expSet θ n K t) := expLenN_le hK.1
        _ ≤ volume (D ∪ (expSet θ n K t \ D)) := measure_mono (by
            intro x hx; by_cases h : x ∈ D; exacts [Or.inl h, Or.inr ⟨hx, h⟩])
        _ ≤ volume D + volume (expSet θ n K t \ D) := measure_union_le _ _
        _ ≤ volume D + ENNReal.ofReal γ := by gcongr
    · filter_upwards [gain_incl h0 hπ hK ht hDc hDE] with η hη
      calc ENNReal.ofReal η * volume D =
          volume (rot (al θ t) '' rect (Ioc (supportFn K (al θ t)) (supportFn K (al θ t) + η)) D) := by
            rw [volume_rot_rect, Real.volume_Ioc, add_sub_cancel_left]
        _ ≤ G η := measure_mono hη
  have hvar : ∀ ε' > ε * (θ / n), ∀ᶠ η in 𝓝[>] (0 : ℝ), (G η).toReal - (L η).toReal ≤ ε' * η := by
    intro ε' hε'
    filter_upwards [hFV t ht (al θ t) (Or.inl rfl) ε' hε', self_mem_nhdsWithin] with η hη hη0
    have hη0' : (0 : ℝ) < η := hη0
    have := var_ineq h0 hπ hn hK.1 ht hη0'.le
    rw [div_le_iff₀ hη0'] at hη
    simp only [hG, hL]
    linarith
  have hGfin : ∀ᶠ η in 𝓝[>] (0 : ℝ), G η ≠ ∞ := by
    filter_upwards with η
    exact ne_top_of_le_ne_top (isCompact_raise h0 hπ hn K (al θ t) η).measure_lt_top.ne
      (measure_mono (sdiff_subset.trans sdiff_subset))
  refine ⟨finish he hgain (fun γ hγ => loss h0 hπ hK ht hγ) hvar hGfin, fun hq => ?_⟩
  have := finish (Ub := 0) he hgain (fun γ hγ => by
    filter_upwards [low h0 hπ hK ht hq] with η hη
    simp only [hL, hη]; exact zero_le) hvar hGfin
  rwa [zero_add] at this

end AngledSofa.Obtuse.PatternI.C2076.L2021
