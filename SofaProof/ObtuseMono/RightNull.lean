import SofaProof.AcuteMono.RA.Area

/-!
# The five-phase sofa for `θ ≤ π / 2` is strictly inside its constraints almost everywhere

Let `0 < θ ≤ π / 2` and constants with `FivePhaseSpec` and the height bound of
Proposition A.5.1.  A point `p` of the five-phase sofa `K \ N(K)` satisfies the constraints
`a_t(p) ≤ 0`, `b_t(p) ≤ 0` of the cap and `¬ (a_t(p) < -1 ∧ b_t(p) < -1)` of the wedges for all
`t ∈ [0, θ]`.  Off a null set `exc`, all of them hold strictly (`strict_of_mem`):

* a cap constraint can be tight only on the frontier of the convex cap, which is null;
* if a wedge constraint is tight at `p`, moving `p` down puts it into the open wedge, unless `p`
  lies on one of the two lines `a_0 = -1`, `b_θ = -1`.  By the vertical slice description of
  the niche (Proposition 10.6.6 (iii), `RA.Setup.mem_niche_iff`), `p` then lies on the graph of
  the niche height `σ`, which is null since `σ` is integrable.

This is the geometric input for the right limit of the obtuse five-phase area at `π / 2`
(`ObtuseMono.RightLimit`).
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology MeasureTheory FivePhase FiveSofa

/-! ## Null sets in the plane -/

/-- A non-vertical line `a x + b y = c`, `a ≠ 0`, is null. -/
theorem volume_line {a b c : ℝ} (ha : a ≠ 0) :
    volume {p : EuclideanSpace ℝ (Fin 2) | a * p 0 + b * p 1 = c} = 0 := by
  have hm : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | a * p 0 + b * p 1 = c} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [OnePhase.volume_eq_lintegral_horiz hm]
  have : ∀ y : ℝ, {x : ℝ | !₂[x, y] ∈ {p : EuclideanSpace ℝ (Fin 2) | a * p 0 + b * p 1 = c}} =
      {(c - b * y) / a} := by
    intro y
    ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · intro h; field_simp; linarith
    · intro h; rw [h]; field_simp; ring
  simp_rw [this, Real.volume_singleton, lintegral_zero]

/-- The graph of an almost everywhere measurable function over an interval is null. -/
theorem volume_graph {σ : ℝ → ℝ} {a b : ℝ} (hσ : AEMeasurable σ (volume.restrict (Ioo a b))) :
    volume {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ioo a b ∧ p 1 = σ (p 0)} = 0 := by
  set G := {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ioo a b ∧ p 1 = σ (p 0)}
  have hbound : ∀ ε : ℝ, 0 < ε → volume G ≤ ENNReal.ofReal (2 * ε) * volume (Ioo a b) := by
    intro ε hε
    rw [← OnePhase.toProd_measurePreserving.symm.measure_preimage_equiv G]
    have hsub : OnePhase.toProd.symm ⁻¹' G ⊆
        regionBetween (fun x => σ x - ε) (fun x => σ x + ε) (Ioo a b) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have e0 : (OnePhase.toProd.symm (x, y)) 0 = x := rfl
      have e1 : (OnePhase.toProd.symm (x, y)) 1 = y := rfl
      rw [e0] at hx
      rw [e0, e1] at hy
      exact ⟨hx, by linarith, by linarith⟩
    calc volume (OnePhase.toProd.symm ⁻¹' G)
        ≤ volume (regionBetween (fun x => σ x - ε) (fun x => σ x + ε) (Ioo a b)) :=
          measure_mono hsub
      _ = ∫⁻ x in Ioo a b, ENNReal.ofReal (((fun x => σ x + ε) - fun x => σ x - ε) x) := by
          rw [Measure.volume_eq_prod]
          exact volume_regionBetween_eq_lintegral (hσ.sub_const ε) (hσ.add_const ε)
            measurableSet_Ioo
      _ = ENNReal.ofReal (2 * ε) * volume (Ioo a b) := by
          simp only [Pi.sub_apply, show ∀ x, σ x + ε - (σ x - ε) = 2 * ε from fun x => by ring]
          rw [setLIntegral_const]
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal (2 * ε) * volume (Ioo a b)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (2 * ε)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝 0) := by
        have h := ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using h
      simpa using (ENNReal.tendsto_ofReal this)
    have := ENNReal.Tendsto.mul_const h1 (Or.inr (measure_Ioo_lt_top (μ := (volume : Measure ℝ)) (a := a) (b := b)).ne)
    simpa using this
  exact le_antisymm (ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => hbound ε hε))
    bot_le

/-! ## The exceptional set -/

/-- The exceptional set of the five-phase sofa: the frontier of the cap, the graph of the niche
height over its support, and the two lines `a_0 = -1`, `b_θ = -1`. -/
def exc (θ φ ψ lam : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  frontier (cap θ (fivePhaseArm θ φ ψ lam)) ∪
    {p | p 0 ∈ Ioo (ED1 θ (fivePhaseArm θ φ ψ lam) 0) (EB1 θ (fivePhaseArm θ φ ψ lam) θ) ∧
      p 1 = RA.Setup.sigH θ φ ψ lam (p 0)} ∪
    {p | aval θ (fivePhaseArm θ φ ψ lam) 0 (p 0) (p 1) = -1} ∪
    {p | bval θ (fivePhaseArm θ φ ψ lam) θ (p 0) (p 1) = -1}

theorem coord_add_smul (p v : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) (i : Fin 2) :
    (p + ε • v) i = p i + ε * v i := by
  simp [PiLp.add_apply, PiLp.smul_apply]

section Strict

variable {θ φ ψ lam : ℝ} (S : RA.Setup θ φ ψ lam)
include S

local notation "𝔣" => fivePhaseArm θ φ ψ lam

theorem volume_exc : volume (exc θ φ ψ lam) = 0 := by
  have hs : sin θ ≠ 0 := (RA.sin_pos' S.h0 S.h1).ne'
  refine measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_
  · exact (convex_cap θ 𝔣).addHaar_frontier volume
  · exact volume_graph ((S.integral_sigH.1.mono_set Ioo_subset_Icc_self).aemeasurable)
  · have : {p : EuclideanSpace ℝ (Fin 2) | aval θ 𝔣 0 (p 0) (p 1) = -1} =
        {p | sin θ * p 0 + cos θ * p 1 =
          -1 + Y1 θ 𝔣 0 * sin θ + Y2 θ 𝔣 0 * cos θ} := by
      ext p
      simp only [mem_ofPred_eq, aval, sub_zero]
      constructor <;> intro h <;> linarith
    rw [this]
    exact volume_line hs
  · have : {p : EuclideanSpace ℝ (Fin 2) | bval θ 𝔣 θ (p 0) (p 1) = -1} =
        {p | -sin θ * p 0 + cos θ * p 1 =
          -1 - Y1 θ 𝔣 θ * sin θ + Y2 θ 𝔣 θ * cos θ} := by
      ext p
      simp only [mem_ofPred_eq, bval]
      constructor <;> intro h <;> linarith
    rw [this]
    exact volume_line (neg_ne_zero.mpr hs)

/-- **Off the exceptional set, a point of the sofa satisfies all constraints strictly.** -/
theorem strict_of_mem (hH : FiveHeight θ φ ψ lam) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ fivePhaseSofa θ φ ψ lam) (hE : p ∉ exc θ φ ψ lam) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    aval θ 𝔣 t (p 0) (p 1) < 0 ∧ bval θ 𝔣 t (p 0) (p 1) < 0 ∧
      (-1 < aval θ 𝔣 t (p 0) (p 1) ∨ -1 < bval θ 𝔣 t (p 0) (p 1)) := by
  obtain ⟨hcap, hw⟩ := (S.mem_sofa_iff p).mp hp
  have hpint : p ∈ interior (cap θ 𝔣) := by
    rw [← self_sdiff_frontier]
    exact ⟨hcap, fun h => hE (Or.inl (Or.inl (Or.inl h)))⟩
  have hnhds : cap θ 𝔣 ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp hpint
  have hev : ∀ v : EuclideanSpace ℝ (Fin 2), ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧
      InCap θ 𝔣 (p 0 + ε * v 0) (p 1 + ε * v 1) := by
    intro v
    have hc : Tendsto (fun ε : ℝ => p + ε • v) (𝓝 0) (𝓝 p) := by
      have : Continuous (fun ε : ℝ => p + ε • v) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [(hc.mono_left nhdsWithin_le_nhds).eventually hnhds, self_mem_nhdsWithin]
      with ε h1 h2
    refine ⟨h2, ?_⟩
    have : InCap θ 𝔣 ((p + ε • v) 0) ((p + ε • v) 1) := h1
    rwa [coord_add_smul, coord_add_smul] at this
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    have h0 : aval θ 𝔣 t (p 0) (p 1) = 0 := le_antisymm (hcap.2.2 t ht).1 (not_lt.mp h)
    obtain ⟨ε, hε, hc⟩ := (hev !₂[sin (θ - t), cos (θ - t)]).exists
    have h1 := (hc.2.2 t ht).1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1
    rw [aval_sub θ 𝔣 t _ _ (p 0) (p 1), h0] at h1
    nlinarith [sin_sq_add_cos_sq (θ - t)]
  · by_contra h
    have h0 : bval θ 𝔣 t (p 0) (p 1) = 0 := le_antisymm (hcap.2.2 t ht).2 (not_lt.mp h)
    obtain ⟨ε, hε, hc⟩ := (hev !₂[-sin t, cos t]).exists
    have h1 := (hc.2.2 t ht).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1
    rw [bval_sub θ 𝔣 t _ _ (p 0) (p 1), h0] at h1
    nlinarith [sin_sq_add_cos_sq t]
  · by_contra h
    push Not at h
    obtain ⟨ha, hb⟩ := h
    have hca := RA.cos_sub_nonneg_of_mem S.h0 S.h1 ht
    have hcb := RA.cos_nonneg_of_mem' S.h0 S.h1 ht
    -- moving down enters the open wedge
    have hdown : ∀ ε : ℝ, 0 < ε → InWedge θ 𝔣 t (p 0) (p 1 + ε * -1) := by
      intro ε hε
      constructor
      · rw [aval_sub θ 𝔣 t _ _ (p 0) (p 1)]
        rcases ha.lt_or_eq with ha' | ha'
        · nlinarith [mul_nonneg hε.le hca]
        · have ht0 : 0 < t := by
            rcases ht.1.lt_or_eq with h' | h'
            · exact h'
            · exfalso; subst h'; exact hE (Or.inl (Or.inr ha'))
          nlinarith [mul_pos hε (RA.cos_sub_pos_of_mem S.h0 S.h1 ht ht0)]
      · rw [bval_sub θ 𝔣 t _ _ (p 0) (p 1)]
        rcases hb.lt_or_eq with hb' | hb'
        · nlinarith [mul_nonneg hε.le hcb]
        · have ht1 : t < θ := by
            rcases ht.2.lt_or_eq with h' | h'
            · exact h'
            · exfalso; rw [h'] at hb'; exact hE (Or.inr hb')
          nlinarith [mul_pos hε (RA.cos_pos_of_mem S.h0 S.h1 ht ht1)]
    have hniche : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p 0 ∈ Ioo (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ) ∧
        p 1 + ε * -1 < RA.Setup.sigH θ φ ψ lam (p 0) := by
      filter_upwards [hev !₂[0, -1]] with ε ⟨hε, hc⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, add_zero] at hc
      have := (S.mem_niche_iff hH (p 0) (p 1 + ε * -1)).mp
        ⟨hc, fun h' => h'.2 t ht (hdown ε hε)⟩
      exact ⟨this.1, this.2.2⟩
    obtain ⟨ε, hx, -⟩ := hniche.exists
    have hnot := (S.mem_niche_iff hH (p 0) (p 1)).not.mp (fun h' => h'.2 ⟨hcap, hw⟩)
    have hge : RA.Setup.sigH θ φ ψ lam (p 0) ≤ p 1 := by
      by_contra h'
      exact hnot ⟨hx, hcap.1, not_le.mp h'⟩
    have hle : p 1 ≤ RA.Setup.sigH θ φ ψ lam (p 0) := by
      have hT : Tendsto (fun ε : ℝ => p 1 + ε * -1) (𝓝[>] 0) (𝓝 (p 1)) := by
        have : Continuous (fun ε : ℝ => p 1 + ε * -1) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto hT (hniche.mono fun ε h => h.2.le)
    exact hE (Or.inl (Or.inl (Or.inr ⟨hx, le_antisymm hle hge⟩)))

end Strict

end AngledSofa.ObtuseMono
