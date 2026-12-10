import SofaProof.Paper.Ch19L1944Cyc
import SofaProof.Obtuse.PatternII.Banach
import SofaProof.Acute.NicheArea

/-!
# The area formula (19.1) for the winding number

For a closed cycle `Γ = γ₁ ⋯ γₙ` of `C¹` arcs, the winding number `wind(Γ, ·)` is integrable and

  `∫ wind(Γ, z) dz = J(Γ) = ∑ᵢ ½ ∫ γᵢ × γᵢ'`,

which is (19.1) of the paper, used in the proof of Lemma 19.4.2. The proof slices the plane by
vertical lines: on the line `x = const` the winding number at `(x, y)` is the signed count of
crossings of the upward ray (`wind_vert`), so its integral in `y` is `-∑ Y · sign X'` over the
parameters where `X = x` (`slice`). The Banach indicatrix (`Obtuse.Banach.indicatrix`) integrates
this in `x` to `-∑ᵢ ∫ Yᵢ Xᵢ'`, and an integration by parts (`Arc.C1.J_eq`) together with the
closing condition identifies the result with `J(Γ)`.

Main declarations: `Arc.C1`, `Arc.J`, `Arc.seg_C1`, `Arc.seg_J`, `Arc.C1.of_hasDerivAt`,
`integral_wind`.
-/

noncomputable section

namespace AngledSofa.Wind

open Real Set Sofa Filter Topology Classical MeasureTheory
open scoped RealInnerProductSpace ENNReal NNReal

/-- A `C¹` arc: differentiable at every parameter of `[a, b]`, with continuous derivative. -/
structure Arc.C1 (c : Arc) : Prop where
  le : c.a ≤ c.b
  hd : ∀ t ∈ Icc c.a c.b, HasDerivAt c.γ (_root_.deriv c.γ t) t
  hc : ContinuousOn (_root_.deriv c.γ) (Icc c.a c.b)

/-- The signed area functional `J(γ) = ½ ∫ γ × γ'` of an arc. -/
def Arc.J (c : Arc) : ℝ := (1 / 2) * ∫ t in c.a..c.b, Acute.cross (c.γ t) (deriv c.γ t)

namespace Arc

variable {c : Arc}

theorem C1.good (h : c.C1) : c.Good :=
  ⟨h.le, fun t ht => (h.hd t ht).continuousAt.continuousWithinAt⟩

/-- An arc with a continuous derivative on `[a, b]` is `C¹`. -/
theorem C1.of_hasDerivAt {g : ℝ → ℝ²} (hab : c.a ≤ c.b)
    (hd : ∀ t ∈ Icc c.a c.b, HasDerivAt c.γ (g t) t) (hg : ContinuousOn g (Icc c.a c.b)) : c.C1 :=
  ⟨hab, fun t ht => (hd t ht).deriv.symm ▸ hd t ht,
    hg.congr fun t ht => (hd t ht).deriv⟩

theorem hasDerivAt_seg (x y : ℝ²) (t : ℝ) : HasDerivAt (seg x y).γ (y - x) t := by
  have h := ((hasDerivAt_id t).smul_const (y - x)).const_add x
  simp only [id, one_smul] at h
  exact h

theorem seg_C1 (x y : ℝ²) : (seg x y).C1 :=
  C1.of_hasDerivAt (g := fun _ => y - x) zero_le_one (fun t _ => hasDerivAt_seg x y t)
    continuousOn_const

/-- The functional `J` of a segment is `½ x × y`. -/
theorem seg_J (x y : ℝ²) : (seg x y).J = (1 / 2) * Acute.cross x y := by
  have hd : ∀ t, deriv (seg x y).γ t = y - x := fun t => (hasDerivAt_seg x y t).deriv
  have h : ∀ t, Acute.cross ((seg x y).γ t) (deriv (seg x y).γ t) = Acute.cross x y := fun t => by
    rw [hd]; simp only [seg, Acute.cross, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]; ring
  simp only [J, h, intervalIntegral.integral_const]
  simp [seg]

/-- The coordinate functions of an arc. -/
def X (c : Arc) (t : ℝ) : ℝ := c.γ t 0
def Y (c : Arc) (t : ℝ) : ℝ := c.γ t 1

theorem C1.hasDerivAt_coord (h : c.C1) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc c.a c.b) :
    HasDerivAt (fun s => c.γ s i) (deriv c.γ t i) t := by
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (h.hd t ht)

theorem C1.deriv_coord (h : c.C1) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc c.a c.b) :
    deriv (fun s => c.γ s i) t = deriv c.γ t i := (h.hasDerivAt_coord i ht).deriv

theorem C1.contOn_coord (h : c.C1) (i : Fin 2) : ContinuousOn (fun s => c.γ s i) (Icc c.a c.b) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn h.good.cont)

theorem C1.contOn_deriv_coord (h : c.C1) (i : Fin 2) :
    ContinuousOn (fun s => deriv c.γ s i) (Icc c.a c.b) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn h.hc)

theorem C1.lipschitz_coord (h : c.C1) (i : Fin 2) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun s => c.γ s i) (Icc c.a c.b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.contOn_deriv_coord i)
  refine ⟨Real.toNNReal M, ?_⟩
  refine (convex_Icc c.a c.b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t ht => (h.hasDerivAt_coord i ht).hasDerivWithinAt) fun t ht => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
  exact (hM t ht).trans (le_max_left _ _)

/-- Integration by parts: `J = ½ [XY]_a^b − ∫ Y X'`. -/
theorem C1.J_eq (h : c.C1) :
    c.J = (1 / 2) * (c.X c.b * c.Y c.b - c.X c.a * c.Y c.a) -
      ∫ t in c.a..c.b, c.Y t * deriv c.X t := by
  have hab := h.le
  have hX : ∀ t ∈ uIcc c.a c.b, HasDerivAt c.X (deriv c.γ t 0) t := fun t ht =>
    h.hasDerivAt_coord 0 (by rwa [uIcc_of_le hab] at ht)
  have hY : ∀ t ∈ uIcc c.a c.b, HasDerivAt c.Y (deriv c.γ t 1) t := fun t ht =>
    h.hasDerivAt_coord 1 (by rwa [uIcc_of_le hab] at ht)
  have hX' : IntervalIntegrable (fun t => deriv c.γ t 0) volume c.a c.b :=
    ((h.contOn_deriv_coord 0).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hY' : IntervalIntegrable (fun t => deriv c.γ t 1) volume c.a c.b :=
    ((h.contOn_deriv_coord 1).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hXc : ContinuousOn c.X (uIcc c.a c.b) := by rw [uIcc_of_le hab]; exact h.contOn_coord 0
  have hYc : ContinuousOn c.Y (uIcc c.a c.b) := by rw [uIcc_of_le hab]; exact h.contOn_coord 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hX hY hX' hY'
  have hdX : ∀ t ∈ Ioo c.a c.b, deriv c.X t = deriv c.γ t 0 := fun t ht =>
    (hX t (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self ht)).deriv
  have e1 : ∫ t in c.a..c.b, c.Y t * deriv c.X t = ∫ t in c.a..c.b, c.Y t * deriv c.γ t 0 := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hab] at ht
    rcases eq_or_lt_of_le ht.2 with he | hlt
    · rw [he, (hX c.b (by rw [uIcc_of_le hab]; exact ⟨hab, le_rfl⟩)).deriv]
    · rw [hdX t ⟨ht.1, hlt⟩]
  have hi1 : IntervalIntegrable (fun t => c.X t * deriv c.γ t 1) volume c.a c.b :=
    (hXc.mul ((h.contOn_deriv_coord 1).mono (by rw [uIcc_of_le hab]))).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t => c.Y t * deriv c.γ t 0) volume c.a c.b :=
    (hYc.mul ((h.contOn_deriv_coord 0).mono (by rw [uIcc_of_le hab]))).intervalIntegrable
  have e2 : ∫ t in c.a..c.b, Acute.cross (c.γ t) (deriv c.γ t) =
      (∫ t in c.a..c.b, c.X t * deriv c.γ t 1) - ∫ t in c.a..c.b, c.Y t * deriv c.γ t 0 := by
    rw [← intervalIntegral.integral_sub hi1 hi2]; rfl
  have e3 : ∫ t in c.a..c.b, deriv c.γ t 0 * c.Y t = ∫ t in c.a..c.b, c.Y t * deriv c.γ t 0 := by
    congr 1; funext t; ring
  rw [J, e2, hibp, e3, e1]
  ring


/-- The crossings of the vertical line `{p₁ = x}`. -/
def cr (c : Arc) (x : ℝ) : Set ℝ := Obtuse.crossings c.X c.a c.b x

/-- The one-dimensional area formula for the coordinates of a `C¹` arc. -/
theorem C1.indicatrix (h : c.C1) :
    (∀ᵐ x, Obtuse.IsRegularHeight c.X c.a c.b x) ∧
    Integrable (fun x => ∑ᶠ t ∈ c.cr x, c.Y t * (SignType.sign (deriv c.X t) : ℝ)) ∧
    ∫ t in c.a..c.b, c.Y t * deriv c.X t =
      ∫ x, ∑ᶠ t ∈ c.cr x, c.Y t * (SignType.sign (deriv c.X t) : ℝ) := by
  obtain ⟨C, hC⟩ := h.lipschitz_coord 0
  change LipschitzOnWith C c.X (Icc c.a c.b) at hC
  have hY : IntegrableOn c.Y (Icc c.a c.b) := (h.contOn_coord 1).integrableOn_Icc
  obtain ⟨h1, h2, h3⟩ := Obtuse.Banach.indicatrix hC h.le hY (Z := ∅) measure_empty
  exact ⟨h1.mono fun x hx => hx.1, h2, h3⟩

/-- Almost every vertical line meets a `C¹` arc an integrable number of times. -/
theorem C1.integrable_ncard (h : c.C1) :
    Integrable (fun x => ((c.cr x).ncard : ℝ)) := by
  obtain ⟨C, hC⟩ := h.lipschitz_coord 0
  change LipschitzOnWith C c.X (Icc c.a c.b) at hC
  have hm : Measurable fun t => (SignType.sign (deriv c.X t) : ℝ) :=
    Obtuse.Banach.measurable_sign.comp (measurable_deriv c.X)
  have hg : IntegrableOn (fun t => (SignType.sign (deriv c.X t) : ℝ)) (Icc c.a c.b) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]; exact Obtuse.Banach.abs_sign_le_one _
  obtain ⟨h1, h2, -⟩ := Obtuse.Banach.indicatrix hC h.le hg (Z := ∅) measure_empty
  refine h2.congr ?_
  filter_upwards [h1] with x hx
  obtain ⟨⟨hfin, hreg⟩, -⟩ := hx
  have : ∀ t ∈ c.cr x, (SignType.sign (deriv c.X t) : ℝ) * (SignType.sign (deriv c.X t) : ℝ) = 1 := by
    intro t ht
    rcases (hreg t ht).2.2.lt_or_gt with hl | hl
    · simp [sign_neg hl]
    · simp [sign_pos hl]
  change ∑ᶠ t ∈ c.cr x, _ = _
  have hfin' : (c.cr x).Finite := hfin
  rw [finsum_mem_congr rfl this, finsum_mem_eq_finite_toFinset_sum _ hfin', Finset.sum_const,
    Set.ncard_eq_toFinset_card _ hfin']
  simp

end Arc

/-! ## Vertical slices of the winding number -/

theorem finsum_sep_eq {S : Set ℝ} (hS : S.Finite) (P : ℝ → Prop) (f : ℝ → ℝ) :
    ∑ᶠ t ∈ {t ∈ S | P t}, f t = ∑ᶠ t ∈ S, if P t then f t else 0 := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (hS.subset (sep_subset _ _)),
    finsum_mem_eq_finite_toFinset_sum _ hS, ← Finset.sum_filter]
  congr 1; ext t; simp

theorem inner_u_pi_div_two' (p : ℝ²) : ⟪p, u (π / 2)⟫ = p 1 := by
  simp [inner_eq, u]

section Cycle

theorem integrable_ind_Ioc (l M : ℝ) : Integrable ((Ioc l M).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    measurableSet_Ioc


variable {n : ℕ} {C : Fin n → Arc}

theorem rayCross_vert (i : Fin n) (x y : ℝ) :
    rayCross (fun t => (C i).γ t - !₂[x, y]) (C i).a (C i).b = {t ∈ (C i).cr x | (C i).Y t < y} := by
  ext t
  simp only [rayCross, Arc.cr, Obtuse.crossings, Arc.X, Arc.Y, mem_ofPred_eq, PiLp.sub_apply]
  change (t ∈ Icc _ _ ∧ (C i).γ t 0 - x = 0 ∧ (C i).γ t 1 - y < 0) ↔
    ((t ∈ Icc _ _ ∧ (C i).γ t 0 = x) ∧ (C i).γ t 1 < y)
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by linarith, by linarith⟩

variable (hC : IsClosedCyc C) (h1 : ∀ i, (C i).C1)
include hC h1

/-- On a regular vertical line, the winding number counts signed crossings below the point. -/
theorem wind_vert {x y : ℝ} (hreg : ∀ i, Obtuse.IsRegularHeight (C i).X (C i).a (C i).b x)
    (hz : (!₂[x, y] : ℝ²) ∉ supp C) :
    wind C !₂[x, y] = ∑ i, ∑ᶠ t ∈ {t ∈ (C i).cr x | (C i).Y t < y},
      (SignType.sign (deriv (C i).X t) : ℝ) := by
  have hg : AllGood C := fun i => (h1 i).good
  rw [wind_eq_sum_ray hC hg hz (fun i t => deriv (C i).X t)]
  · simp only [rayCross_vert]
  · intro i; rw [rayCross_vert]; exact (hreg i).1.subset (sep_subset _ _)
  · intro i t ht; rw [rayCross_vert] at ht; exact ((hreg i).2 t ht.1).1
  · intro i t ht
    rw [rayCross_vert] at ht
    obtain ⟨-, hd, hne⟩ := (hreg i).2 t ht.1
    exact ⟨hd.sub_const x, hne⟩


/-- **One vertical slice.** On a regular vertical line, the winding number is integrable in the
height, with integral `−∑ᵢ ∑_{t ∈ cr_i(x)} Y_i(t) sgn X_i'(t)`. -/
theorem slice {M x : ℝ} (hM : ∀ i, ∀ t ∈ Icc (C i).a (C i).b, |(C i).Y t| ≤ M)
    (hreg : ∀ i, Obtuse.IsRegularHeight (C i).X (C i).a (C i).b x) :
    Integrable (fun y => wind C !₂[x, y]) ∧
    ∫ y, wind C !₂[x, y] = -∑ i, ∑ᶠ t ∈ (C i).cr x,
      (C i).Y t * (SignType.sign (deriv (C i).X t) : ℝ) ∧
    ∫ y, ‖wind C !₂[x, y]‖ ≤ 2 * M * ∑ i, (((C i).cr x).ncard : ℝ) := by
  have hg : AllGood C := fun i => (h1 i).good
  have hfin : ∀ i, ((C i).cr x).Finite := fun i => (hreg i).1
  set F : Fin n → Finset ℝ := fun i => (hfin i).toFinset
  have hF : ∀ i t, t ∈ F i ↔ t ∈ (C i).cr x := fun i t => (hfin i).mem_toFinset
  have hYM : ∀ i, ∀ t ∈ F i, |(C i).Y t| ≤ M := fun i t ht => hM i t ((hF i t).1 ht).1
  set s : Fin n → ℝ → ℝ := fun i t => (SignType.sign (deriv (C i).X t) : ℝ)
  set W : ℝ → ℝ := fun y => ∑ i, ∑ t ∈ F i, s i t * (Ioc ((C i).Y t) M).indicator 1 y
  have hfs : ∀ i (f : ℝ → ℝ), ∑ᶠ t ∈ (C i).cr x, f t = ∑ t ∈ F i, f t := fun i f =>
    finsum_mem_eq_finite_toFinset_sum _ (hfin i)
  have hsupp : ∀ y, (!₂[x, y] : ℝ²) ∈ supp C → ∃ i, ∃ t ∈ (C i).cr x, (C i).Y t = y := by
    intro y hy
    obtain ⟨i, t, ht, he⟩ := mem_iUnion.1 hy
    refine ⟨i, t, ⟨ht, ?_⟩, ?_⟩
    · show (C i).γ t 0 = x
      rw [he]; rfl
    · show (C i).γ t 1 = y
      rw [he]; rfl
  have hsep : ∀ i y, M < y → {t ∈ (C i).cr x | (C i).Y t < y} = (C i).cr x := by
    intro i y hy
    refine Set.sep_eq_self_iff_mem_true.2 fun t ht => ?_
    have := hM i t ht.1; have := le_abs_self ((C i).Y t); linarith
  -- the total signed count vanishes
  have hT : ∑ i, ∑ t ∈ F i, s i t = 0 := by
    have hz : (!₂[x, M + 1] : ℝ²) ∉ supp C := by
      intro h
      obtain ⟨i, t, ht, he⟩ := hsupp _ h
      have := hM i t ht.1
      rw [he] at this
      have := le_abs_self (M + 1); linarith
    have h0 := wind_eq_zero_of_half hC hg (z := !₂[x, M + 1]) (π / 2) (fun p hp => by
      obtain ⟨i, t, ht, he⟩ := mem_iUnion.1 hp
      rw [← he, inner_u_pi_div_two', PiLp.sub_apply]
      have := hM i t ht
      have h2 : (C i).γ t 1 ≤ M := (le_abs_self _).trans this
      change (C i).γ t 1 - (M + 1) < 0
      linarith)
    rw [wind_vert hC h1 hreg hz] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsep i (M + 1) (by linarith), hfs]
  have hWeq : ∀ y, (!₂[x, y] : ℝ²) ∉ supp C → wind C !₂[x, y] = W y := by
    intro y hz
    rw [wind_vert hC h1 hreg hz]
    by_cases hy : y ≤ M
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [finsum_sep_eq (hfin i), hfs]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : (C i).Y t < y
      · rw [if_pos ht, indicator_of_mem (show y ∈ Ioc ((C i).Y t) M from ⟨ht, hy⟩)]; simp [s]
      · rw [if_neg ht, indicator_of_notMem (fun h : y ∈ Ioc _ _ => ht h.1), mul_zero]
    · push Not at hy
      have hW0 : W y = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => ?_
        rw [indicator_of_notMem (fun h : y ∈ Ioc _ _ => by linarith [h.2]), mul_zero]
      rw [hW0, ← hT]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsep i y hy, hfs]
  have hEfin : {y | (!₂[x, y] : ℝ²) ∈ supp C}.Finite := by
    refine (Set.finite_iUnion fun i => (hfin i).image (C i).Y).subset fun y hy => ?_
    obtain ⟨i, t, ht, he⟩ := hsupp y hy
    exact mem_iUnion.2 ⟨i, t, ht, he⟩
  have hae : (fun y => wind C !₂[x, y]) =ᵐ[volume] W := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hEfin.measure_zero volume)] with y hy
    exact hWeq y hy
  have hWi : Integrable W :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ =>
      (integrable_ind_Ioc _ _).const_mul _
  have hint : ∀ i, ∀ t ∈ F i, ∫ y, (Ioc ((C i).Y t) M).indicator (1 : ℝ → ℝ) y = M - (C i).Y t :=
    fun i t ht => by
      rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc_of_le]
      have := hYM i t ht; have := le_abs_self ((C i).Y t); linarith
  refine ⟨hWi.congr hae.symm, ?_, ?_⟩
  · rw [integral_congr_ae hae, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ =>
      (integrable_ind_Ioc _ _).const_mul _]
    have : ∀ i, ∫ y, ∑ t ∈ F i, s i t * (Ioc ((C i).Y t) M).indicator 1 y =
        M * ∑ t ∈ F i, s i t - ∑ t ∈ F i, (C i).Y t * s i t := by
      intro i
      rw [integral_finsetSum _ fun t _ => (integrable_ind_Ioc _ _).const_mul _,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [integral_const_mul, hint i t ht]; ring
    simp_rw [this, hfs]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hT]
    ring
  · rw [integral_congr_ae (show (fun y => ‖wind C !₂[x, y]‖) =ᵐ[volume] fun y => ‖W y‖ from
      hae.mono fun y hy => by simp only at hy ⊢; rw [hy])]
    have hb : ∀ y, ‖W y‖ ≤ ∑ i, ∑ t ∈ F i, (Ioc ((C i).Y t) M).indicator (1 : ℝ → ℝ) y := by
      intro y
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      have h2 := indicator_nonneg (s := Ioc ((C i).Y t) M) (f := (1 : ℝ → ℝ))
        (fun _ _ => zero_le_one) y
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2]
      have h1' := Obtuse.Banach.abs_sign_le_one (deriv (C i).X t)
      nlinarith
    have hRi : Integrable fun y => ∑ i, ∑ t ∈ F i, (Ioc ((C i).Y t) M).indicator (1 : ℝ → ℝ) y :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ => integrable_ind_Ioc _ _
    refine (integral_mono hWi.norm hRi hb).trans ?_
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ => integrable_ind_Ioc _ _,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_finsetSum _ fun t _ => integrable_ind_Ioc _ _, Set.ncard_eq_toFinset_card _ (hfin i)]
    rw [show (((hfin i).toFinset.card : ℕ) : ℝ) = ∑ t ∈ F i, (1 : ℝ) by simp [F], Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [hint i t ht]
    have := hYM i t ht; have := neg_abs_le ((C i).Y t); linarith


/-- **(19.1): the area formula for the winding number.** For a closed cycle of `C¹` arcs, the
winding number is integrable and `∫ wind(Γ, z) dz = J(Γ) = ∑ᵢ ½ ∫ γᵢ × γᵢ'`. -/
theorem integral_wind : Integrable (wind C) ∧ ∫ z, wind C z = ∑ i, (C i).J := by
  have hg : AllGood C := fun i => (h1 i).good
  -- a bound for the heights
  choose Mi hMi using fun i => isCompact_Icc.exists_bound_of_continuousOn ((h1 i).contOn_coord 1)
  set M := ∑ i, |Mi i|
  have hM : ∀ i, ∀ t ∈ Icc (C i).a (C i).b, |(C i).Y t| ≤ M := by
    intro i t ht
    have h := hMi i t ht
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |Mi j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  have hreg : ∀ᵐ x, ∀ i, Obtuse.IsRegularHeight (C i).X (C i).a (C i).b x :=
    ae_all_iff.2 fun i => (h1 i).indicatrix.1
  set f : ℝ × ℝ → ℝ := fun q => wind C (Acute.toProdN.symm q)
  have hfm : Measurable f := (measurable_wind hC hg).comp Acute.toProdN.symm.measurable
  have hfx : ∀ x y, f (x, y) = wind C !₂[x, y] := fun x y => rfl
  have hN : Integrable fun x => 2 * M * ∑ i, (((C i).cr x).ncard : ℝ) :=
    (integrable_finsetSum _ fun i _ => (h1 i).integrable_ncard).const_mul _
  have hfi : Integrable f (volume.prod volume) := by
    refine (integrable_prod_iff hfm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hreg] with x hx
      exact (slice hC h1 hM hx).1
    · refine hN.mono' hfm.aestronglyMeasurable.norm.integral_prod_right' ?_
      filter_upwards [hreg] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (slice hC h1 hM hx).2.2
  have hmp : MeasurePreserving Acute.toProdN.symm (volume : Measure (ℝ × ℝ)) volume :=
    Acute.toProdN_measurePreserving.symm
  have hwi : Integrable (wind C) := by
    rw [← hmp.integrable_comp_emb Acute.toProdN.symm.measurableEmbedding, Measure.volume_eq_prod]
    exact hfi
  refine ⟨hwi, ?_⟩
  rw [← hmp.integral_comp' (wind C), Measure.volume_eq_prod]
  change ∫ q, f q ∂(volume.prod volume) = _
  rw [integral_prod f hfi]
  have hS : (fun x => ∫ y, f (x, y)) =ᵐ[volume] fun x => -∑ i, ∑ᶠ t ∈ (C i).cr x,
      (C i).Y t * (SignType.sign (deriv (C i).X t) : ℝ) := by
    filter_upwards [hreg] with x hx
    exact (slice hC h1 hM hx).2.1
  rw [integral_congr_ae hS, integral_neg,
    integral_finsetSum _ fun i _ => (h1 i).indicatrix.2.1]
  simp_rw [fun i => ((h1 i).indicatrix.2.2).symm]
  simp_rw [fun i => (h1 i).J_eq]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h0 := sum_last_sub_first hC (fun w => w 0 * w 1)
  simp only [Arc.last, Arc.first] at h0
  have h0' : ∑ i, ((C i).X (C i).b * (C i).Y (C i).b - (C i).X (C i).a * (C i).Y (C i).a) = 0 :=
    h0
  rw [h0']; ring

end Cycle

end AngledSofa.Wind
