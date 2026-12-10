import SofaProof.Obtuse.PatternI.C2076Exp2023SeqPt
import SofaProof.Obtuse.PatternI.C2076Exp2023Abs
import SofaProof.Acute.Conc96Core
import SofaProof.Obtuse.PatternI.Ch20Ext

/-!
# Theorem 20.2.3(b): common pieces of the assembly

* The densities `ρ_α`, `ρ_β`: the pointwise bound of Theorem 20.2.3(b), truncated at the
  uniform bound `M`. They are written with `sF_r = q · v_α − e⁺_K(α)` in place of
  `sF = q · v_α − e⁻_K(α)`. The two agree off a countable set, and `sF_r` is measurable.
* The removal of the margin `η` around the interval `[a, b]`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.E2023

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-- The density on the `α`-sides. -/
def rhoA (θ : ℝ) (K : Set ℝ²) (M t : ℝ) : ℝ :=
  min M (lawRaw (armG θ K t) (sFr θ K t / sin θ) (cornerH θ K t))

/-- The density on the `β`-sides. -/
def rhoB (θ : ℝ) (K : Set ℝ²) (M t : ℝ) : ℝ :=
  min M (lawRaw (sFr θ K t / sin θ) (armG θ K t) (cornerH θ K t))

theorem measurable_lawRaw {G F q : ℝ → ℝ} (hG : Measurable G) (hF : Measurable F)
    (hq : Measurable q) : Measurable fun t => lawRaw (G t) (F t) (q t) := by
  have hA : Measurable fun t => lawAbs (G t) := by
    unfold lawAbs
    exact (hG.abs).max (((measurable_const.add hG.abs)).div_const _)
  have hP : Measurable fun t => lawPlus (G t) := by
    unfold lawPlus
    exact (hG.max measurable_const).max ((measurable_const.add (hG.max measurable_const)).div_const _)
  unfold lawRaw
  refine Measurable.ite (measurableSet_lt hq measurable_const) measurable_const ?_
  refine hA.min (Measurable.min ?_ ?_)
  · exact Measurable.ite (measurableSet_lt hF measurable_const)
      (hG.neg.max measurable_const) hA
  · exact Measurable.ite (measurableSet_lt measurable_const hF) hP hA

section Meas

variable (hK : IsCompact K) (hne : K.Nonempty)
include hK hne

theorem measurable_sFr : Measurable (sFr θ K) := by
  unfold sFr
  exact ((Conc96.continuous_innerC hK hne θ).inner (continuous_v.comp (by unfold al; fun_prop))).measurable.sub
    ((measurable_edgeMax hK hne).comp (by unfold al; fun_prop))

theorem measurable_armG : Measurable (armG θ K) := by
  unfold armG
  refine Measurable.div_const ?_ _
  exact ((measurable_edgeMax hK hne).comp (by unfold be; fun_prop)).sub
    ((Conc96.continuous_innerC hK hne θ).inner (continuous_v.comp (by unfold be; fun_prop))).measurable

theorem measurable_cornerH : Measurable (cornerH θ K) := by
  unfold cornerH
  exact ((PiLp.continuous_apply 2 _ 1).comp (Conc96.continuous_innerC hK hne θ)).measurable

theorem measurable_rhoA (M : ℝ) : Measurable (rhoA θ K M) :=
  measurable_const.min (measurable_lawRaw (measurable_armG hK hne)
    ((measurable_sFr hK hne).div_const _) (measurable_cornerH hK hne))

theorem measurable_rhoB (M : ℝ) : Measurable (rhoB θ K M) :=
  measurable_const.min (measurable_lawRaw ((measurable_sFr hK hne).div_const _)
    (measurable_armG hK hne) (measurable_cornerH hK hne))

end Meas

theorem rhoA_nonneg {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : 0 ≤ rhoA θ K M t :=
  le_min hM (lawRaw_nonneg _ _ _)

theorem rhoB_nonneg {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : 0 ≤ rhoB θ K M t :=
  le_min hM (lawRaw_nonneg _ _ _)

theorem rhoA_le (M t : ℝ) : rhoA θ K M t ≤ M := min_le_left _ _

theorem rhoB_le (M t : ℝ) : rhoB θ K M t ≤ M := min_le_left _ _

/-- Combining the uniform bound and the pointwise bound. -/
theorem le_min_bound {m : ℝ≥0∞} {M r η δ : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (h1 : m ≤ ENNReal.ofReal (M * δ)) (h2 : m ≤ ENNReal.ofReal ((r + η) * δ)) :
    m ≤ ENNReal.ofReal ((min M r + η) * δ) := by
  rcases min_choice M r with h | h <;> rw [h]
  · exact h1.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  · exact h2

/-- The cell bound in `ℝ≥0∞`: `m ≤ (ρ + η) δ` gives `m/δ ≤ ρ + η`. -/
theorem div_le_of_le_ofReal {m : ℝ≥0∞} {r η δ : ℝ} (hr : 0 ≤ r) (hη : 0 < η)
    (h : m ≤ ENNReal.ofReal ((r + η) * δ)) :
    m / ENNReal.ofReal δ ≤ ENNReal.ofReal r + ENNReal.ofReal η := by
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_add hr hη.le, ← ENNReal.ofReal_mul (by linarith)]
  exact h

/-- **Removing the margin.** If `V ≤ ∫_{a-η}^{b+η} ρ` for all small `η > 0`, with
`0 ≤ ρ ≤ M` measurable, then `V ≤ ∫_a^b ρ`. -/
theorem le_of_margin {V : ℝ≥0∞} {ρ : ℝ → ℝ} {M a b η0 : ℝ} (hρm : Measurable ρ)
    (hρ0 : ∀ t, 0 ≤ ρ t) (hρM : ∀ t, ρ t ≤ M) (hη0 : 0 < η0)
    (h : ∀ η, 0 < η → η < η0 → V ≤ ENNReal.ofReal (∫ t in (a - η)..(b + η), ρ t)) :
    V ≤ ENNReal.ofReal (∫ t in a..b, ρ t) := by
  have hM : 0 ≤ M := (hρ0 0).trans (hρM 0)
  have hbd : ∀ t, |ρ t| ≤ M := fun t => by rw [abs_of_nonneg (hρ0 t)]; exact hρM t
  have hii : ∀ x y, IntervalIntegrable ρ volume x y := intervalIntegrable_of_bdd hρm hbd
  have hside : ∀ x y, x ≤ y → ∫ t in x..y, ρ t ≤ M * (y - x) := by
    intro x y hxy
    have := intervalIntegral.integral_mono_on hxy (hii x y) intervalIntegrable_const
      (fun t _ => hρM t)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hsplit : ∀ η, 0 < η → ∫ t in (a - η)..(b + η), ρ t ≤
      (∫ t in a..b, ρ t) + 2 * M * η := by
    intro η hη
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii (a - η) a) (hii a (b + η)),
      ← intervalIntegral.integral_add_adjacent_intervals (hii a b) (hii b (b + η))]
    have h1 := hside (a - η) a (by linarith)
    have h2 := hside b (b + η) (by linarith)
    nlinarith
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set η := min (η0 / 2) (ε / (2 * M + 1)) with hη
  have hηpos : 0 < η := lt_min (half_pos hη0) (div_pos (by exact_mod_cast hε) (by linarith))
  have hηlt : η < η0 := (min_le_left _ _).trans_lt (half_lt_self hη0)
  have hMη : 2 * M * η ≤ ε := by
    have : η ≤ ε / (2 * M + 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at this
    nlinarith [hηpos]
  calc V ≤ ENNReal.ofReal (∫ t in (a - η)..(b + η), ρ t) := h η hηpos hηlt
    _ ≤ ENNReal.ofReal ((∫ t in a..b, ρ t) + 2 * M * η) :=
        ENNReal.ofReal_le_ofReal (hsplit η hηpos)
    _ ≤ ENNReal.ofReal (∫ t in a..b, ρ t) + ENNReal.ofReal (2 * M * η) := ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal (∫ t in a..b, ρ t) + ε := by
        gcongr
        rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
        simpa using hMη

theorem expLen_mono {V W : Set ℝ} (h : V ⊆ W) : expLen θ K V ≤ expLen θ K W := by
  unfold expLen normPre
  exact measure_mono (sdiff_subset_sdiff_left (biUnion_subset_biUnion_left h))

theorem al_image_Ioo (x y : ℝ) : al θ '' Ioo x y = Ioo (al θ x) (al θ y) := by
  have : al θ = fun t => t + (π / 2 - θ) := rfl
  rw [this, image_add_const_Ioo]

theorem be_image_Ioo (x y : ℝ) : be '' Ioo x y = Ioo (be x) (be y) := by
  have : be = fun t => t + π / 2 := rfl
  rw [this, image_add_const_Ioo]

/-- The interior of the limit cap is nonempty: it has positive area. -/
theorem interior_nonempty_of_area (hK : IsCapI θ K) (h0 : π / 2 < θ) (hπ : θ < π)
    (harea : areaI θ K = muI θ) : (interior K).Nonempty := by
  refine interior_nonempty_of_volume hK.convex hK.isCompact ?_
  have := muI_pos (sin_ne_zero' h0 hπ)
  rw [← harea] at this
  exact this.trans_le (measure_mono sdiff_subset)

end AngledSofa.Obtuse.PatternI.C2076.E2023
