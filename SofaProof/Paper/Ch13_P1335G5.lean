import SofaProof.Paper.Ch13_P1335G4

/-!
# Proposition 13.3.5 as printed: the area (13.4)

Under the printed hypotheses (`HypP`), the set `S = K \ (N ∪ b°)` has area
`∫_0^θ ρ_β (1 + cos t) dt` (`HypP.volume_sofaJ`).  As in the area paragraph of the proof:

* `|K| = 2 ∫_0^1 (M/2 - c(y)) dy`, by horizontal slices of the convex cap (Lemma 13.3.3), and
  the substitution `y = c_β₂(t)` (`HypP.cap_integral`);
* `|N| = J(Σ ∪ b)` by the winding-number area formula (19.1) (`Wind.integral_wind`), since the
  winding number of the cycle `Σ ∪ b` is the indicator of `N` (`HypP.wind_N`); here
  `J(γ) = ½ ∫ γ × γ'`, which an integration by parts turns into `∫ (x - M/2) dy` along the cycle
  (the boundary terms telescope); by the symmetry of `Σ` this is twice the tail integral plus
  twice the half-core integral of `Ch13_P1335Area.lean`;
* `b°` is null (it lies on `∂K`, and `K` is convex);
* the identity of the area paragraph (`HypP.area_identity`) then gives (13.4).
-/

noncomputable section

namespace AngledSofa.Ch13.P1335

open Real Set Filter Topology MeasureTheory FiveSofa ObtuseMono Bornology Metric
open AngledSofa.Wind

set_option linter.unusedSectionVars false

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The boundary term of the integration by parts. -/
def greenF (m : ℝ) (p : E2) : ℝ := m * p 1 - 1 / 2 * (p 0 * p 1)

/-- **`J` of a coordinate arc, integrated by parts**:
`J = ∫ (X - m) Y' + [m Y - X Y / 2]`. -/
theorem ptArc_J {X Y X' Y' : ℝ → ℝ} {a b : ℝ} (hX : ∀ s, HasDerivAt X (X' s) s)
    (hY : ∀ s, HasDerivAt Y (Y' s) s) (hX' : Continuous X') (hY' : Continuous Y') (m : ℝ) :
    (ptArc X Y a b).J = (∫ t in a..b, (X t - m) * Y' t) +
      (greenF m (ptArc X Y a b).last - greenF m (ptArc X Y a b).first) := by
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun s => (hX s).continuousAt
  have hYc : Continuous Y := continuous_iff_continuousAt.2 fun s => (hY s).continuousAt
  have hd : ∀ t, deriv (ptArc X Y a b).γ t = pt (X' t) (Y' t) := fun t =>
    (hasDerivAt_pt (hX t) (hY t)).deriv
  have hcross : ∀ t, Acute.cross ((ptArc X Y a b).γ t) (deriv (ptArc X Y a b).γ t) =
      X t * Y' t - Y t * X' t := fun t => by
    rw [hd]; simp [Acute.cross, ptArc]
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun x _ => hX x) (fun x _ => hY x) (hX'.intervalIntegrable _ _) (hY'.intervalIntegrable _ _)
  have i1 : IntervalIntegrable (fun t => X t * Y' t) volume a b :=
    (hXc.mul hY').intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => Y t * X' t) volume a b :=
    (hYc.mul hX').intervalIntegrable _ _
  have e2 : ∫ t in a..b, Y t * X' t = ∫ t in a..b, X' t * Y t :=
    intervalIntegral.integral_congr fun t _ => by ring
  have e3 : ∫ t in a..b, (X t - m) * Y' t = (∫ t in a..b, X t * Y' t) - m * (Y b - Y a) := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hY x)
      (hY'.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub i1 ((hY'.const_mul m).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun t _ => by ring
  simp only [Arc.J, hcross]
  change (1 : ℝ) / 2 * ∫ t in a..b, (X t * Y' t - Y t * X' t) = _
  rw [intervalIntegral.integral_sub i1 i2, e2, e3]
  simp only [greenF, Arc.last, Arc.first, ptArc, pt_zero, pt_one]
  rw [ibp]
  ring

namespace HypP

variable {θ : ℝ} {f f' : ℝ → ℝ} {φ ψ : ℝ} {Sb : Set ℝ} (H : HypP θ f f' φ ψ Sb)
include H

/-! ### `|N| = J(Σ ∪ b)` -/

theorem wind_eq_indicator :
    wind (sbCyc θ φ ψ f) = (insideOf (sigma θ φ ψ f ∪ base θ f)).indicator 1 := by
  funext z
  by_cases hz : z ∈ insideOf (sigma θ φ ψ f ∪ base θ f)
  · rw [indicator_of_mem hz, H.wind_N.1 z hz]; rfl
  · rw [indicator_of_notMem hz]
    by_cases hJ : z ∈ sigma θ φ ψ f ∪ base θ f
    · rw [← H.supp_sbCyc] at hJ; exact wind_of_mem hJ
    · rcases (Jordan.compl_eq_inside_union_outside _).subset hJ with h | h
      · exact absurd h hz
      · exact H.jordan_J.2.1 z h

theorem volume_inside :
    volume (insideOf (sigma θ φ ψ f ∪ base θ f)) =
      ENNReal.ofReal (∑ i, (sbCyc θ φ ψ f i).J) ∧ 0 ≤ ∑ i, (sbCyc θ φ ψ f i).J := by
  have h := (integral_wind H.sbCyc_closed H.sbCyc_C1).2
  have hm : MeasurableSet (insideOf (sigma θ φ ψ f ∪ base θ f)) :=
    H.split.open_in.measurableSet
  rw [H.wind_eq_indicator, integral_indicator_one hm] at h
  have hfin : volume (insideOf (sigma θ φ ψ f ∪ base θ f)) ≠ ⊤ :=
    H.split.bdd_in.measure_lt_top.ne
  rw [← h, measureReal_def]
  exact ⟨(ENNReal.ofReal_toReal hfin).symm, ENNReal.toReal_nonneg⟩

/-! ### `J(Σ ∪ b)` -/

/-- The phase-I tail integral `∫_0^φ (M/2 - x) dy`. -/
def tailI (θ φ : ℝ) (f : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..φ, (Mid θ f / 2 - dX1 θ f t) * (sin t / 2)

/-- The phase-II tail integral `∫_φ^ψ (M/2 - x) dy`. -/
def tailII (θ φ ψ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in φ..ψ, (Mid θ f / 2 - dX2 θ φ f t) * ((1 - Fa θ f t) / 2 * sin t)

/-- The core integral `∫_φ^{θ-φ} (q₁ - M/2) dq₂`. -/
def coreG (θ φ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in φ..(θ - φ), (Q1 θ f t - Mid θ f / 2) * (Ga θ f t * sin (θ - t) - Fa θ f t * sin t)

theorem J_arcs : ∀ i, (sbCyc θ φ ψ f i).J =
    (![0, tailI θ φ f, tailII θ φ ψ f, coreG θ φ f, tailII θ φ ψ f, tailI θ φ f] : Fin 6 → ℝ) i +
      (greenF (Mid θ f / 2) (sbCyc θ φ ψ f i).last -
        greenF (Mid θ f / 2) (sbCyc θ φ ψ f i).first) := by
  have hf := H.hf
  have hF := continuous_Fa' (θ := θ) hf
  set m := Mid θ f / 2
  intro i
  fin_cases i
  · change (Arc.seg (sbP θ f) (sbQ θ f)).J = 0 + (greenF m (Arc.seg (sbP θ f) (sbQ θ f)).last -
      greenF m (Arc.seg (sbP θ f) (sbQ θ f)).first)
    rw [Arc.seg_J, Arc.seg_last, Arc.seg_first]
    have hP : sbP θ f 1 = 0 := by rw [H.sbP_eq]; simp
    have hQ : sbQ θ f 1 = 0 := by rw [H.sbQ_eq]; simp
    simp only [Acute.cross, greenF, hP, hQ]; ring
  · change (ptArc (fun s => Mid θ f - dX1 θ f s) dY1 0 φ).J = tailI θ φ f + _
    rw [ptArc_J (X' := fun s => -(cos s / 2)) (Y' := fun s => sin s / 2)
      (fun s => (hasDerivAt_dX1 θ f s).const_sub _) hasDerivAt_dY1 (by fun_prop) (by fun_prop) m]
    congr 1
    exact intervalIntegral.integral_congr fun t _ => by simp only [m]; ring
  · change (ptArc (fun s => Mid θ f - dX2 θ φ f s) (dY2 θ φ f) φ ψ).J = tailII θ φ ψ f + _
    rw [ptArc_J (X' := fun s => -((1 - Fa θ f s) / 2 * cos s))
      (fun s => (hasDerivAt_dX2 hf s).const_sub _) (hasDerivAt_dY2 hf) (by fun_prop)
      (by fun_prop) m]
    congr 1
    exact intervalIntegral.integral_congr fun t _ => by simp only [m]; ring
  · change (ptArc (Q1 θ f) (Q2 θ f) φ (θ - φ)).J = coreG θ φ f + _
    rw [ptArc_J (hasDerivAt_Q1 H.hs.ne' hf) (hasDerivAt_Q2 H.hs.ne' hf)
      (by have := continuous_Ga (θ := θ) hf; fun_prop)
      (by have := continuous_Ga (θ := θ) hf; fun_prop) m]
    rfl
  · change (ptArc (fun s => dX2 θ φ f (-s)) (fun s => dY2 θ φ f (-s)) (-ψ) (-φ)).J =
      tailII θ φ ψ f + _
    rw [ptArc_J (X := fun s => dX2 θ φ f (-s)) (Y := fun s => dY2 θ φ f (-s))
      (X' := fun s => (1 - Fa θ f (-s)) / 2 * cos (-s) * -1)
      (Y' := fun s => (1 - Fa θ f (-s)) / 2 * sin (-s) * -1)
      (fun s => (hasDerivAt_dX2 hf (-s)).comp s (hasDerivAt_neg s))
      (fun s => (hasDerivAt_dY2 hf (-s)).comp s (hasDerivAt_neg s))
      (by have := hF.comp continuous_neg; fun_prop)
      (by have := hF.comp continuous_neg; fun_prop) m]
    congr 1
    rw [intervalIntegral.integral_comp_neg
      (fun s => (dX2 θ φ f s - m) * ((1 - Fa θ f s) / 2 * sin s * -1)), neg_neg, neg_neg]
    exact intervalIntegral.integral_congr fun t _ => by simp only [m]; ring
  · change (ptArc (fun s => dX1 θ f (-s)) (fun s => dY1 (-s)) (-φ) 0).J = tailI θ φ f + _
    rw [ptArc_J (X := fun s => dX1 θ f (-s)) (Y := fun s => dY1 (-s))
      (X' := fun s => cos (-s) / 2 * -1) (Y' := fun s => sin (-s) / 2 * -1)
      (fun s => (hasDerivAt_dX1 θ f (-s)).comp s (hasDerivAt_neg s))
      (fun s => (hasDerivAt_dY1 (-s)).comp s (hasDerivAt_neg s)) (by fun_prop) (by fun_prop) m]
    congr 1
    rw [intervalIntegral.integral_comp_neg (fun s => (dX1 θ f s - m) * (sin s / 2 * -1)), neg_neg,
      neg_zero]
    exact intervalIntegral.integral_congr fun t _ => by simp only [m]; ring

theorem sum_J : ∑ i, (sbCyc θ φ ψ f i).J = 2 * (tailI θ φ f + tailII θ φ ψ f) + coreG θ φ f := by
  rw [Finset.sum_congr rfl fun i _ => H.J_arcs i, Finset.sum_add_distrib,
    sum_last_sub_first H.sbCyc_closed, add_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

/-- The tail: `∫_0^φ + ∫_φ^ψ` is the tail integral `∫_0^ψ (1 - ρ_β) sin t (M/2 - E_D₁)`. -/
theorem tailI_add_tailII : tailI θ φ f + tailII θ φ ψ f =
    ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t * (Mid θ f / 2 - ED1 θ f t) := by
  have i1 := H.D.intervalIntegrable_one_sub_rhoB_mul
    (w := fun t => sin t * (Mid θ f / 2 - ED1 θ f t))
    (by have := continuous_ED1 (θ := θ) H.hf; fun_prop) H.mem0 ⟨H.hφ.le, by linarith [H.hφm, H.hφ]⟩
  have i2 := H.D.intervalIntegrable_one_sub_rhoB_mul
    (w := fun t => sin t * (Mid θ f / 2 - ED1 θ f t))
    (by have := continuous_ED1 (θ := θ) H.hf; fun_prop) ⟨H.hφ.le, by linarith [H.hφm, H.hφ]⟩
    H.memψ
  have e : ∀ t, (1 - rhoB θ φ ψ f t) * sin t * (Mid θ f / 2 - ED1 θ f t) =
      (1 - rhoB θ φ ψ f t) * (sin t * (Mid θ f / 2 - ED1 θ f t)) := fun t => by ring
  simp only [e]
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, tailI, tailII]
  congr 1
  · refine integral_congr_Ioo H.hφ.le fun t ht => ?_
    rw [H.D.rhoB_I ht.2, H.dX1_eq (Ioo_subset_Icc_self ht)]; ring
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le H.hφψ.le] at ht
    rw [H.D.rhoB_II ht.1 ht.2, H.dX2_eq ht]; ring

/-- The core: by the symmetry `q(θ - t) = (M - q₁(t), q₂(t))`, the whole core integral is twice the
half-core integral. -/
theorem coreG_eq : coreG θ φ f = 2 * ∫ t in (θ / 2)..(θ - φ),
    -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t) := by
  set g : ℝ → ℝ := fun t =>
    (Q1 θ f t - Mid θ f / 2) * (Ga θ f t * sin (θ - t) - Fa θ f t * sin t)
  have hg : Continuous g := by
    have := continuous_Q1 (θ := θ) H.hf; have := continuous_Ga (θ := θ) H.hf
    have := continuous_Fa' (θ := θ) H.hf
    fun_prop
  have hsym : ∀ t, g (θ - t) = g t := fun t => by
    simp only [g, H.Q1_refl, Ga_eq, sub_sub_cancel]
    ring
  have e1 : ∫ t in φ..(θ / 2), g t = ∫ t in (θ / 2)..(θ - φ), g t := by
    have := intervalIntegral.integral_comp_sub_left (a := θ / 2) (b := θ - φ) g θ
    rw [show θ - (θ - φ) = φ by ring, show θ - θ / 2 = θ / 2 by ring] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun t _ => (hsym t)
  rw [coreG, ← intervalIntegral.integral_add_adjacent_intervals (b := θ / 2)
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _), e1, two_mul]
  congr 1 <;> exact intervalIntegral.integral_congr fun t _ => by simp only [g]; ring

/-! ### `|K|` -/

theorem volume_cap :
    volume (cap θ f) = ENNReal.ofReal (2 * ∫ t in (0 : ℝ)..θ,
      rhoB θ φ ψ f t * sin t * (Mid θ f / 2 - Cb1 θ f t)) := by
  obtain ⟨hR, eR⟩ := H.cap_integral
  rw [OnePhase.volume_eq_lintegral_horiz H.D.isCompact_cap.isClosed.measurableSet]
  have hae : (fun y => volume {x : ℝ | !₂[x, y] ∈ cap θ f}) =ᵐ[volume]
      (Ico 0 1).indicator (fun y => ENNReal.ofReal (2 * (Mid θ f / 2 - capLeft θ f y))) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with y hy1
    simp only [mem_compl_iff, mem_singleton_iff] at hy1
    have hmem : ∀ x : ℝ, (!₂[x, y] ∈ cap θ f ↔ InCap θ f x y) := fun x => by simp [cap]
    by_cases hy : y ∈ Ico 0 1
    · rw [indicator_of_mem hy]
      have : {x : ℝ | !₂[x, y] ∈ cap θ f} = Icc (capLeft θ f y) (Mid θ f - capLeft θ f y) := by
        ext x; rw [mem_ofPred_eq, hmem, H.inCap_iff hy]; rfl
      rw [this, Real.volume_Icc]
      congr 1; ring
    · rw [indicator_of_notMem hy]
      have : {x : ℝ | !₂[x, y] ∈ cap θ f} = ∅ := by
        ext x
        simp only [hmem, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hy0, hy1', -⟩
        exact hy ⟨hy0, lt_of_le_of_ne hy1' hy1⟩
      rw [this, measure_empty]
  have hi : IntegrableOn (fun y => 2 * (Mid θ f / 2 - capLeft θ f y)) (Icc 0 1) := hR.const_mul 2
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ico,
    ← ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ico_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ico).mpr
        (Filter.Eventually.of_forall fun y hy => by
          show (0 : ℝ) ≤ 2 * (Mid θ f / 2 - capLeft θ f y)
          have := H.capLeft_le hy
          have := H.hℓ
          rw [H.Mid_eq]; linarith)),
    ← integral_Icc_eq_integral_Ico, integral_const_mul, eR]

/-! ### `|S|` -/

theorem baseO_subset_frontier : baseO θ f ⊆ frontier (cap θ f) := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := (H.mem_baseO_iff p).1 hp
  rw [H.frontier_cap_eq, capCurve]
  refine Or.inl (Or.inr ?_)
  rw [H.D.botEdge_eq H.hℓ0]
  simp only [mem_ofPred_eq, mem_Icc, H.Cb1_θ, H.Ca1_0]
  exact ⟨h1, by linarith [H.hℓ], by linarith [H.hℓ]⟩

theorem volume_baseO : volume (baseO θ f) = 0 :=
  measure_mono_null H.baseO_subset_frontier ((convex_cap θ f).addHaar_frontier volume)

/-- **The area formula (13.4)** (Proposition 13.3.5): `|S| = ∫_0^θ ρ_β (1 + cos t) dt`. -/
theorem volume_sofaJ :
    volume (sofaJ θ φ ψ f) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * (1 + cos t)) := by
  set N := insideOf (sigma θ φ ψ f ∪ base θ f)
  have hNK : N ∪ baseO θ f ⊆ cap θ f :=
    union_subset (H.inside_subset_interior.trans interior_subset)
      (H.baseO_subset_frontier.trans H.frontier_cap_subset)
  have hNb : volume (N ∪ baseO θ f) = volume N :=
    le_antisymm ((measure_union_le _ _).trans (by rw [H.volume_baseO, add_zero]))
      (measure_mono subset_union_left)
  have hmeas : NullMeasurableSet (N ∪ baseO θ f) volume :=
    H.split.open_in.measurableSet.nullMeasurableSet.union
      (NullMeasurableSet.of_null H.volume_baseO)
  obtain ⟨hN, hJ0⟩ := H.volume_inside
  have hfin : volume (N ∪ baseO θ f) ≠ ⊤ := by
    rw [hNb]; exact H.split.bdd_in.measure_lt_top.ne
  rw [sofaJ, measure_sdiff hNK hmeas hfin, hNb, hN, H.volume_cap,
    ← ENNReal.ofReal_sub _ hJ0, H.sum_J, H.tailI_add_tailII, H.coreG_eq,
    H.D.integral_rhoBeta_mul (fun t => 1 + cos t), ← H.area_identity]
  congr 1
  ring

end HypP

end AngledSofa.Ch13.P1335
