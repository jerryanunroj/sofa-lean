import SofaProof.Obtuse.PatternI.Ch20Ext
import SofaProof.Obtuse.PatternI.Ch20Floor
import SofaProof.ThreeSofa.Assembly3
import SofaProof.ThreeSofa.Niche

/-!
# The translation step of the proof of Theorem 20.9.4

We reduce `Step2065` to the statement of Lemmas 20.6.4 and 20.6.5 (`Lem2065`), Lemma 20.9.3,
a floor point of `G_θ` and the connectedness of `G_θ` (`step2065_of`). This is the fourth
paragraph of the proof of Theorem 20.9.4.

* `gobtuse_preconnected`: `G_θ` is connected (Proposition 13.3.5). On `[θ₂, θc]` this needs
  nothing more (`ThreeSofa.assemblyConclusion_on`). On `(π/2, θ₂)` it needs the five-phase
  curve facts `FiveSofa.ObtuseSigma`, an existing input of the assembly.
* `step_core`: a separated set `S` that is the support of its area measure gives
  `S_ε = L ∪ (R + ε v_{ν₀})` in `S_I` (Lemma 20.6.5). The two pieces stay disjoint, so the area
  is unchanged and `S_ε` is disconnected. Also `Jv(S_ε) = Jv(S) + ε |R| cos ν₀ > Jv(S)`,
  because `R` is nonempty and relatively open, hence of positive area.
* The reflected case reflects, applies `step_core`, and reflects back. Reflection preserves
  `S_I`, area, `Jv`, interval projections and the support property.
* `normalize_Jv`: closing gaps and translating up (as in `normalize`) gives a member of the
  family with no smaller `Jv`. It is not a translate of `G_θ`: otherwise Lemma 20.9.3 makes the
  disconnected `S_ε` a translate of the connected `G_θ`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

/-! ## Lemmas 20.6.4 and 20.6.5 -/

/-- The piece `R = S ∩ {(z − q) · u_α(w) ≥ 0}` of (20.8). -/
def pieceR (θ : ℝ) (S : Set ℝ²) (w : ℝ) : Set ℝ² :=
  S ∩ {z | 0 ≤ ⟪z - innerC θ S w, u (al θ w)⟫}

/-- The piece `L = S ∩ {(z − q) · u_β(w) ≥ 0}` of (20.8). -/
def pieceL (θ : ℝ) (S : Set ℝ²) (w : ℝ) : Set ℝ² :=
  S ∩ {z | 0 ≤ ⟪z - innerC θ S w, u (be w)⟫}

/-- The separation (20.8) at the time `w` with normal `ν`. -/
def SepAt (θ : ℝ) (S : Set ℝ²) (w ν : ℝ) : Prop :=
  (pieceR θ S w).Nonempty ∧ (pieceL θ S w).Nonempty ∧ 0 < ν ∧ ν < π / 2 ∧ al θ w < ν ∧
    ν < be w ∧ supportFn (pieceR θ S w) ν = supportFn S ν ∧
    supportFn (pieceL θ S w) ν = supportFn S ν ∧ supportFn S ν < ⟪innerC θ S w, u ν⟫

theorem separation_iff {θ : ℝ} {S : Set ℝ²} :
    Separation θ S ↔ ∃ w ∈ Icc 0 θ, ∃ ν, SepAt θ S w ν := Iff.rfl

/-- **Lemmas 20.6.4 and 20.6.5** (for `Θ = [0, θ]`, `π/2 < θ ≤ θc`). Under the separation
(20.8), the pieces `R` and `L` are disjoint and cover `S` (Lemma 20.6.4). With `γ = π − θ` and
`ν₀ = max(ν, π/2 − γ)`, for all sufficiently small `ε > 0` the set
`S_ε = L ∪ (R + ε v_{ν₀})` lies in `S_I` (Lemma 20.6.5; its area and moment identities are
proved in `step_core`). -/
def Lem2065 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ S ∈ classI θ, (∃ a b : ℝ, projX S = Icc a b) →
    ∀ w ∈ Icc 0 θ, ∀ ν : ℝ, SepAt θ S w ν →
      (Disjoint (pieceR θ S w) (pieceL θ S w) ∧ S ⊆ pieceR θ S w ∪ pieceL θ S w) ∧
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        pieceL θ S w ∪ (· + ε • v (max ν (θ - π / 2))) '' pieceR θ S w ∈ classI θ

/-! ## Connectedness of `G_θ` -/

/-- **`G_θ` is connected** (Proposition 13.3.5), given the five-phase curve facts below `θ₂`. -/
theorem gobtuse_preconnected (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ) :
    ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → IsPreconnected (Gobtuse θ) := by
  intro θ h0 hc
  rcases lt_or_ge θ θ₂ with h | h
  · obtain ⟨a, b, D⟩ := hσ θ h0 h
    rw [Gobtuse_of_lt h, obtuseFivePhaseSofa]
    exact D.isConnected.isPreconnected
  · have hβ : θ ≤ Theta3.β := hc.trans (Theta3.θc_lt_β' ThreePhaseMatch.g3StrictAnti).le
    obtain ⟨hgt, hlt, -⟩ := ThreePhaseMatch.mem_range_bounds (ThreeSofa.mem_range_of_le h hβ)
    have hs := ThreePhaseMatch.threePhaseAngle_spec hgt hlt
    rw [Gobtuse_of_le h]
    exact (ThreeSofa.assemblyConclusion_on (Theta3.θc_lt_β' ThreePhaseMatch.g3StrictAnti).le θ _
      h hc hs (ThreeSofa.sweptNiche_on' θ _ h hc hs)).1

/-! ## Reflection -/

/-- The reflection `(x, y) ↦ (−x, y)`. -/
def rho (z : ℝ²) : ℝ² := !₂[-z 0, z 1]

@[simp] theorem rho_zero (z : ℝ²) : rho z 0 = -z 0 := by simp [rho]
@[simp] theorem rho_one (z : ℝ²) : rho z 1 = z 1 := by simp [rho]

theorem rho_rho (z : ℝ²) : rho (rho z) = z := by
  ext i; fin_cases i <;> simp

theorem rho_sub (a b : ℝ²) : rho a - rho b = rho (a - b) := by
  ext i; fin_cases i <;> simp; ring

theorem reflectX_eq (S : Set ℝ²) : reflectX S = rho '' S := rfl

theorem lipschitz_rho : LipschitzWith 1 rho := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, rho_zero, rho_one, Real.dist_eq]
  rw [show -p 0 - -q 0 = -(p 0 - q 0) by ring, abs_neg]

theorem continuous_rho : Continuous rho := lipschitz_rho.continuous

theorem rho_image_rho (A : Set ℝ²) : rho '' (rho '' A) = A := by
  rw [image_image]; simp [rho_rho]

theorem volume_rho_image (A : Set ℝ²) : volume (rho '' A) = volume A := by
  refine le_antisymm (volume_image_le_of_lipschitz_one lipschitz_rho A) ?_
  have := volume_image_le_of_lipschitz_one lipschitz_rho (rho '' A)
  rwa [rho_image_rho] at this

theorem inner_rho_nv (z : ℝ²) (γ : ℝ) : ⟪rho z, nv γ⟫ = ⟪z, nv (-γ)⟫ := by
  rw [inner_nv, inner_nv, sin_neg, cos_neg, rho_zero, rho_one]; ring

theorem reflect_mem_classI {θ : ℝ} (hs : sin θ ≠ 0) {S : Set ℝ²} (hS : S ∈ classI θ) :
    reflectX S ∈ classI θ := by
  obtain ⟨hc, hP, hfit⟩ := hS
  refine ⟨hc.image continuous_rho, ?_, fun t ht => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    simpa [Hstrip] using hP hz
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp [reflectX]⟩
  have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hW := (exists_subset_hallAt_iff_wb hs hc hne).1 (hfit (θ - t) ht')
  refine (exists_subset_hallAt_iff_wb hs (hc.image continuous_rho) (hne.image _)).2 ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [sub_sub_cancel] at hW
  rcases hW p hp with h | h
  · right
    rintro _ ⟨r, hr, rfl⟩
    rw [rho_sub, inner_rho_nv, neg_neg]
    exact h r hr
  · left
    rintro _ ⟨r, hr, rfl⟩
    rw [rho_sub, inner_rho_nv]
    exact h r hr

theorem Jv_reflect (S : Set ℝ²) : Jv (reflectX S) = Jv S := by
  have hm : Measurable rho := continuous_rho.measurable
  have hmap : Measure.map rho (volume.restrict S) = volume.restrict (rho '' S) := by
    ext B hB
    rw [Measure.map_apply hm hB, Measure.restrict_apply (hm hB), Measure.restrict_apply hB,
      ← volume_rho_image (rho ⁻¹' B ∩ S)]
    congr 1
    rw [inter_comm (rho ⁻¹' B), image_inter_preimage, inter_comm]
  unfold Jv
  rw [reflectX_eq, ← hmap, integral_map hm.aemeasurable
    (by fun_prop : Continuous fun z : ℝ² => z 1).aestronglyMeasurable]
  simp only [rho_one]

theorem projX_reflect {S : Set ℝ²} {a b : ℝ} (h : projX S = Icc a b) :
    projX (reflectX S) = Icc (-b) (-a) := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have : z 0 ∈ Icc a b := h ▸ ⟨z, hz, rfl⟩
    refine ⟨?_, ?_⟩ <;> simp <;> linarith [this.1, this.2]
  · intro hx
    have : -x ∈ projX S := h ▸ ⟨by linarith [hx.2], by linarith [hx.1]⟩
    obtain ⟨z, hz, hz0⟩ := this
    exact ⟨rho z, ⟨z, hz, rfl⟩, by simp [hz0]⟩

theorem isAreaSupport_reflect {S : Set ℝ²} (h : IsAreaSupport S) : IsAreaSupport (reflectX S) := by
  rintro _ ⟨z, hz, rfl⟩ U hU hzU
  have hpos := h z hz (rho ⁻¹' U) (hU.preimage continuous_rho) hzU
  rw [← volume_rho_image] at hpos
  refine hpos.trans_le (measure_mono ?_)
  rintro _ ⟨y, ⟨hyU, hyS⟩, rfl⟩
  exact ⟨hyU, y, hyS, rfl⟩

/-! ## Closing gaps and translating up, tracking `Jv` -/

/-- A disconnected maximizer gives a member of the family `OtherMax` with no smaller `Jv`
(close the gaps by Lemma 20.1.1, translate up; Lemma 20.9.3 and the connectedness of `G_θ`
exclude `G_θ`). -/
theorem normalize_Jv (h2093 : Lem2093) {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) (hπ : θ < π)
    (hfloor : ∃ p ∈ Gobtuse θ, p 1 = 0) (hconn : IsPreconnected (Gobtuse θ))
    {X : Set ℝ²} (hX : X ∈ classI θ) (hne : X.Nonempty) (hmax : volume X = muI θ)
    (hdis : ¬ IsPreconnected X) : ∃ T, OtherMax θ T ∧ Jv X ≤ Jv T := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ).ne'
  have hXc := hX.1
  have hXP := hX.2.1
  set φ := phiS X
  have hmono := phiS_monotone hXc
  have hlip := phiS_lipschitz hXc
  obtain ⟨hvol₁, hproj₁⟩ := lem2011b X hXc hne hXP
  set S₁ := hcontr φ '' X with hS₁
  have hS₁I : S₁ ∈ classI θ := hcontr_mem_relaxed hs hmono hlip hX
  have hS₁c : IsCompact S₁ := hS₁I.1
  have hS₁P : S₁ ⊆ Hstrip := hS₁I.2.1
  have hS₁ne : S₁.Nonempty := hne.image _
  have hJ₁ : Jv S₁ = Jv X := Jv_hcontr hXc hne hXP
  obtain ⟨p, hp, hpmax⟩ := hS₁c.exists_isMaxOn hS₁ne
    ((by fun_prop : Continuous fun z : ℝ² => z 1).continuousOn)
  set hgt := p 1 with hhgt
  have hp01 := hS₁P hp
  simp only [Hstrip, mem_ofPred_eq] at hp01
  set v : ℝ² := !₂[0, 1 - hgt] with hv
  set T := (· + v) '' S₁ with hT
  have hTP : T ⊆ Hstrip := by
    rintro _ ⟨z, hz, rfl⟩
    have hz01 := hS₁P hz
    have hzp : z 1 ≤ hgt := hpmax hz
    simp only [Hstrip, mem_ofPred_eq, PiLp.add_apply, hv, Matrix.cons_val_one,
      Matrix.cons_val_zero] at hz01 ⊢
    constructor <;> linarith
  have hTI : T ∈ classI θ := translate_mem_classI hS₁I _ hTP
  have hprojT : projX T = Icc 0 (volume (projX X)).toReal := by
    rw [hT, hv, projX_translate, hS₁, hproj₁]
  have hTvol : volume T = muI θ := by rw [hT, volume_translate, hS₁, hvol₁, hmax]
  have hTJ : Jv X ≤ Jv T := by
    rw [hT, Jv_translate hS₁c, hJ₁]
    have h1 : 0 ≤ v 1 := by simp [hv]; linarith [hp01.2]
    have := mul_nonneg h1 (ENNReal.toReal_nonneg (a := volume S₁))
    linarith
  refine ⟨T, ⟨hTI, hTvol, ?_, ?_, ⟨_, _, hprojT⟩, ?_⟩, hTJ⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz2 := hTP ⟨z, hz, rfl⟩
    have hzx : (z + v) 0 ∈ projX T := ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hprojT] at hzx
    have hspan := lem2012a θ h0 hπ T hTI _ _ hprojT
    simp only [Hstrip, mem_ofPred_eq] at hz2
    exact ⟨hzx.1, by linarith [hzx.2], hz2.1, hz2.2⟩
  · exact ⟨p + v, ⟨p, hp, rfl⟩, by simp [hv, hhgt]⟩
  · rintro ⟨x, hx⟩
    obtain ⟨V, hV, hV0⟩ := hfloor
    have hVT : V + !₂[x, 0] ∈ T := by rw [hx]; exact ⟨V, hV, rfl⟩
    obtain ⟨w, hw, hw'⟩ := hVT
    have hw01 := hS₁P hw
    simp only [Hstrip, mem_ofPred_eq] at hw01
    have hw1 : w 1 + (1 - hgt) = 0 := by
      have := congrArg (fun z : ℝ² => z 1) hw'
      simpa [hV0, hv] using this
    have hg1 : hgt = 1 := by linarith
    have hS₁eq : S₁ = (· + !₂[x, 0]) '' Gobtuse θ := by
      have e : T = S₁ := by
        rw [hT, hv, hg1, sub_self]
        have : (fun z : ℝ² => z + !₂[(0 : ℝ), 0]) = id := by
          funext z; ext i; fin_cases i <;> simp
        rw [this, image_id]
      rw [← e, hx]
    obtain ⟨x', hx'⟩ := h2093 θ h0 hc X hX φ hmono hlip ⟨x, hS₁eq.symm.subset⟩
    exact hdis (hx' ▸ hconn.image _ (continuous_add_const _).continuousOn)

/-! ## The translated set `S_ε` -/

theorem norm_v (t : ℝ) : ‖v t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Sofa.v, sin_sq_add_cos_sq]

/-- **The translation step** (Lemma 20.6.5 with its area and moment identities): a separated
set that is the support of its area measure yields a disconnected member of `S_I` of the same
area and strictly larger `Jv`. -/
theorem step_core (h2065 : Lem2065) {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) (hπ : θ < π)
    {S : Set ℝ²} (hS : S ∈ classI θ) (hint : ∃ a b : ℝ, projX S = Icc a b)
    (hsupp : IsAreaSupport S) (hsep : Separation θ S) :
    ∃ X ∈ classI θ, volume X = volume S ∧ Jv S < Jv X ∧ ¬ IsPreconnected X ∧ X.Nonempty := by
  obtain ⟨w, hw, ν, hsepw⟩ := separation_iff.1 hsep
  obtain ⟨⟨hdisj, hcover⟩, ε₀, hε₀, hfeas⟩ := h2065 θ h0 hc S hS hint w hw ν hsepw
  obtain ⟨hRne, hLne, hν0, hν1, -, -, -, -, -⟩ := hsepw
  set R := pieceR θ S w with hR
  set L := pieceL θ S w with hL
  have hSc := hS.1
  have hRcl : IsClosed R := hSc.isClosed.inter
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const))
  have hLcl : IsClosed L := hSc.isClosed.inter
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const))
  have hRc : IsCompact R := hSc.of_isClosed_subset hRcl inter_subset_left
  have hLc : IsCompact L := hSc.of_isClosed_subset hLcl inter_subset_left
  have hSRL : S = R ∪ L :=
    Subset.antisymm hcover (union_subset inter_subset_left inter_subset_left)
  -- the separation distance
  obtain ⟨⟨r₀, l₀⟩, ⟨hr₀, hl₀⟩, hmin⟩ := (hRc.prod hLc).exists_isMinOn (hRne.prod hLne)
    (continuous_dist.continuousOn)
  set δ := dist r₀ l₀
  have hδ : 0 < δ := dist_pos.2 fun h => hdisj.ne_of_mem hr₀ hl₀ h
  set ν₀ := max ν (θ - π / 2)
  have hν₀0 : 0 < ν₀ := lt_max_of_lt_left hν0
  have hν₀1 : ν₀ < π / 2 := max_lt hν1 (by linarith)
  have hcos : 0 < cos ν₀ := cos_pos_of_mem_Ioo ⟨by linarith, hν₀1⟩
  set ε := min (ε₀ / 2) (δ / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεε : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  have hεδ : ε < δ := (min_le_right _ _).trans_lt (by linarith)
  set d : ℝ² := ε • v ν₀
  have hd : ‖d‖ = ε := by rw [norm_smul, norm_v, mul_one, Real.norm_of_nonneg hε.le]
  set R' := (· + d) '' R
  have hR'c : IsCompact R' := hRc.image (continuous_add_const d)
  set X := L ∪ R'
  have hXI : X ∈ classI θ := hfeas ε hε hεε
  have hdisj' : Disjoint L R' := by
    rw [Set.disjoint_left]
    rintro l hl ⟨r, hr, rfl⟩
    have h1 : dist r (r + d) = ε := by rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hd]
    have h2 : δ ≤ dist r (r + d) := by
      have := hmin (show (r, r + d) ∈ R ×ˢ L from ⟨hr, hl⟩)
      exact this
    linarith
  have hvolR : volume R' = volume R := volume_translate _ _
  -- `R` has positive area
  have hRpos : 0 < volume R := by
    obtain ⟨z, hz⟩ := hRne
    have hzL : z ∉ L := fun h => hdisj.ne_of_mem hz h rfl
    have h := hsupp z hz.1 Lᶜ hLcl.isOpen_compl hzL
    refine h.trans_le (measure_mono fun y ⟨hyL, hyS⟩ => ?_)
    rcases (hcover hyS) with h' | h'
    · exact h'
    · exact absurd h' hyL
  have hRfin : volume R ≠ ∞ := hRc.measure_lt_top.ne
  refine ⟨X, hXI, ?_, ?_, ?_, ⟨_, Or.inl hLne.some_mem⟩⟩
  · rw [hSRL, measure_union hdisj' hR'c.measurableSet, hvolR, union_comm,
      measure_union hdisj.symm hRc.measurableSet, add_comm]
  · have hiR : IntegrableOn (fun z : ℝ² => z 1) R :=
      (by fun_prop : Continuous fun z : ℝ² => z 1).continuousOn.integrableOn_compact hRc
    have hiL : IntegrableOn (fun z : ℝ² => z 1) L :=
      (by fun_prop : Continuous fun z : ℝ² => z 1).continuousOn.integrableOn_compact hLc
    have hiR' : IntegrableOn (fun z : ℝ² => z 1) R' :=
      (by fun_prop : Continuous fun z : ℝ² => z 1).continuousOn.integrableOn_compact hR'c
    have hJS : Jv S = Jv R + Jv L := by
      rw [hSRL]; exact setIntegral_union hdisj hLc.measurableSet hiR hiL
    have hJX : Jv X = Jv L + Jv R' := setIntegral_union hdisj' hR'c.measurableSet hiL hiR'
    have hJR' : Jv R' = Jv R + d 1 * (volume R).toReal := Jv_translate hRc d
    have hd1 : d 1 = ε * cos ν₀ := by simp [d, Sofa.v]
    have hpos : 0 < d 1 * (volume R).toReal := by
      rw [hd1]
      exact mul_pos (mul_pos hε hcos) (ENNReal.toReal_pos hRpos.ne' hRfin)
    rw [hJS, hJX, hJR']
    linarith
  · intro hconn
    obtain ⟨z, hz⟩ := (isPreconnected_closed_iff.1 hconn) L R' hLcl hR'c.isClosed subset_rfl
      ⟨_, Or.inl hLne.some_mem, hLne.some_mem⟩
      (let ⟨r, hr⟩ := hRne; ⟨r + d, Or.inr ⟨r, hr, rfl⟩, ⟨r, hr, rfl⟩⟩)
    exact hdisj'.ne_of_mem hz.2.1 hz.2.2 rfl

/-- **The translation step of the proof of Theorem 20.9.4** (`Step2065`), from Lemmas 20.6.4 and
20.6.5, Lemma 20.9.3, a floor point of `G_θ` and the connectedness of `G_θ`
(Proposition 13.3.5). -/
theorem step2065_of (h2065 : Lem2065) (h2093 : Lem2093)
    (hfloor : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∃ p ∈ Gobtuse θ, p 1 = 0)
    (hconn : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → IsPreconnected (Gobtuse θ)) : Step2065 := by
  intro θ h0 hc S hS hsupp hsep
  have hπ : θ < π := hc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ).ne'
  obtain ⟨hSI, hSvol, -, -, ⟨a, b, hab⟩, -⟩ := hS
  rcases hsep with h | h
  · obtain ⟨X, hX, hXv, hXJ, hXd, hXne⟩ := step_core h2065 h0 hc hπ hSI ⟨a, b, hab⟩ hsupp h
    obtain ⟨T, hT, hTJ⟩ := normalize_Jv h2093 h0 hc hπ (hfloor θ h0 hc) (hconn θ h0 hc) hX hXne
      (hXv.trans hSvol) hXd
    exact ⟨T, hT, hXJ.trans_le hTJ⟩
  · obtain ⟨X, hX, hXv, hXJ, hXd, hXne⟩ := step_core h2065 h0 hc hπ (reflect_mem_classI hs hSI)
      ⟨-b, -a, projX_reflect hab⟩ (isAreaSupport_reflect hsupp) h
    set Y := reflectX X
    have hY : Y ∈ classI θ := reflect_mem_classI hs hX
    have hYv : volume Y = muI θ := by
      rw [show Y = rho '' X from rfl, volume_rho_image, hXv, reflectX_eq, volume_rho_image, hSvol]
    have hYJ : Jv S < Jv Y := by
      rw [show Y = reflectX X from rfl, Jv_reflect X]
      rw [Jv_reflect S] at hXJ
      exact hXJ
    have hYd : ¬ IsPreconnected Y := fun hc' => hXd (by
      have := hc'.image rho continuous_rho.continuousOn
      rwa [show Y = rho '' X from rfl, rho_image_rho] at this)
    obtain ⟨T, hT, hTJ⟩ := normalize_Jv h2093 h0 hc hπ (hfloor θ h0 hc) (hconn θ h0 hc) hY
      (hXne.image _) hYv hYd
    exact ⟨T, hT, hYJ.trans_le hTJ⟩

end AngledSofa.Obtuse.PatternI
