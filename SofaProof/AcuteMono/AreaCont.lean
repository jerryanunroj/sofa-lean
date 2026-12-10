import SofaProof.AcuteMono.Joint
import SofaProof.AcuteMono.DomConv
import SofaProof.FiveSofa.Area

/-!
# Continuity of the five-phase area in the angle and the constants

`FiveSofa.fivePhaseArea θ φ ψ λ` is a sum of interval integrals whose integrands are built from
the five-phase arm `fivePhaseArm θ φ ψ λ`, a function of `t` that is piecewise given by
elementary expressions and `linODE` solutions, with breakpoints at `φ`, `θ - ψ`, `θ - φ`.
We prove that the area is continuous, jointly in `q = (θ, φ, ψ, λ)`, at every `q₀` with
`0 < θ₀ < π` (`continuousAt_fivePhaseArea`): off the finitely many breakpoints of `q₀` and their
reflections, every integrand is continuous in `q` at `q₀`, and all of them are bounded
uniformly for `q` near `q₀`, so dominated convergence applies (`DomConv`).
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory FivePhase FiveSofa

/-- The parameter space: `q = (θ, φ, ψ, λ)`. -/
abbrev Par := ℝ × ℝ × ℝ × ℝ

/-- The arm at the parameter `q`. -/
def armQ (q : Par) : ℝ → ℝ := fivePhaseArm q.1 q.2.1 q.2.2.1 q.2.2.2

/-! ## The branches, jointly continuous -/

section Branch

set_option linter.unusedSectionVars false

variable {X : Type*} [TopologicalSpace X] {θ : X → ℝ} (hθ : Continuous θ)
  (hs : ∀ p, sin (θ p) ≠ 0) (hc2 : ∀ p, cos (θ p / 2) ≠ 0)
include hθ hs hc2

theorem continuous_tan_half' : Continuous fun p => tan (θ p / 2) :=
  continuousOn_tan.comp_continuous (by fun_prop) hc2

theorem continuous_fI' {lam t : X → ℝ} (hl : Continuous lam) (ht : Continuous t) :
    Continuous fun p => fI (θ p) (lam p) (t p) := by
  unfold fI
  exact (Continuous.div (by fun_prop) (by fun_prop) fun p => mul_ne_zero two_ne_zero (hs p)).add
    (by fun_prop)

theorem continuous_gI' {lam t : X → ℝ} (hl : Continuous lam) (ht : Continuous t) :
    Continuous fun p => gI (θ p) (lam p) (t p) := by
  unfold gI
  refine Continuous.add (Continuous.sub (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
    fun p => mul_ne_zero two_ne_zero (hs p))) (by fun_prop)

theorem continuous_fMid' {φ lam t : X → ℝ} (hφ : Continuous φ) (hl : Continuous lam)
    (ht : Continuous t) : Continuous fun p => fMid (θ p) (φ p) (lam p) (t p) := by
  unfold fMid
  have htan := continuous_tan_half' hθ hs hc2
  refine continuous_linODE_param' (continuous_cot hθ hs) ?_ hφ
    (continuous_fI' hθ hs hc2 hl hφ) ht
  change Continuous fun q : X × ℝ => tan (θ q.1 / 2) / sin (θ q.1)
  exact Continuous.div (htan.comp continuous_fst) (by fun_prop) fun q => hs q.1

theorem continuous_fIV' {φ ψ lam t : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hl : Continuous lam) (ht : Continuous t) :
    Continuous fun p => fIV (θ p) (φ p) (ψ p) (lam p) (t p) := by
  unfold fIV
  have htan := continuous_tan_half' hθ hs hc2
  refine continuous_linODE_param' (continuous_cot hθ hs) ?_ (by fun_prop)
    (continuous_fMid' hθ hs hc2 hφ hl (by fun_prop)) ht
  have hM : Continuous fun q : X × ℝ => fMid (θ q.1) (φ q.1) (lam q.1) (θ q.1 - q.2) :=
    continuous_fMid' (hθ.comp continuous_fst) (fun q => hs q.1) (fun q => hc2 q.1)
      (hφ.comp continuous_fst) (hl.comp continuous_fst) (by fun_prop)
  change Continuous fun q : X × ℝ =>
    (fMid (θ q.1) (φ q.1) (lam q.1) (θ q.1 - q.2) + tan (θ q.1 / 2)) / (2 * sin (θ q.1)) - 1 / 2
  refine Continuous.sub (Continuous.div (hM.add (htan.comp continuous_fst)) (by fun_prop)
    fun q => mul_ne_zero two_ne_zero (hs q.1)) continuous_const

end Branch

/-! ## Measurability and local integrability in the time variable -/

theorem continuous_fIV_t (θ φ ψ lam : ℝ) : Continuous (fIV θ φ ψ lam) := by
  unfold fIV
  have := continuous_fMid θ φ lam
  exact FivePhase.continuous_linODE _ (by fun_prop) _ _

/-- A continuous majorant of the arm. -/
def armMaj (q : Par) (t : ℝ) : ℝ :=
  |fI q.1 q.2.2.2 t| + |fMid q.1 q.2.1 q.2.2.2 t| + |fIV q.1 q.2.1 q.2.2.1 q.2.2.2 t| +
    |gI q.1 q.2.2.2 (q.1 - t)|

theorem continuous_armMaj (q : Par) : Continuous (armMaj q) := by
  have h2 := continuous_fMid q.1 q.2.1 q.2.2.2
  have h3 := continuous_fIV_t q.1 q.2.1 q.2.2.1 q.2.2.2
  unfold armMaj fI gI
  fun_prop

theorem abs_armQ_le (q : Par) (t : ℝ) : |armQ q t| ≤ armMaj q t := by
  unfold armQ fivePhaseArm armMaj
  have := abs_nonneg (fI q.1 q.2.2.2 t)
  have := abs_nonneg (fMid q.1 q.2.1 q.2.2.2 t)
  have := abs_nonneg (fIV q.1 q.2.1 q.2.2.1 q.2.2.2 t)
  have := abs_nonneg (gI q.1 q.2.2.2 (q.1 - t))
  split_ifs <;> linarith

theorem measurable_armQ (q : Par) : Measurable (armQ q) := by
  have h2 := continuous_fMid q.1 q.2.1 q.2.2.2
  have h3 := continuous_fIV_t q.1 q.2.1 q.2.2.1 q.2.2.2
  unfold armQ fivePhaseArm
  refine Measurable.ite measurableSet_Iic (by unfold fI; fun_prop)
    (Measurable.ite measurableSet_Iic h2.measurable (Measurable.ite measurableSet_Iic
      h3.measurable (by unfold gI; fun_prop)))

/-- The integrand of `Y1`. -/
def y1d (q : Par) (x : ℝ) : ℝ := armQ q (q.1 - x) * cos (q.1 - x) + armQ q x * cos x

/-- The integrand of `Y2`. -/
def y2d (q : Par) (x : ℝ) : ℝ := armQ q (q.1 - x) * sin (q.1 - x) - armQ q x * sin x

theorem measurable_y1d (q : Par) : Measurable (y1d q) := by
  have h := measurable_armQ q
  unfold y1d
  exact ((h.comp (measurable_const.sub measurable_id)).mul (by fun_prop)).add (h.mul (by fun_prop))

theorem measurable_y2d (q : Par) : Measurable (y2d q) := by
  have h := measurable_armQ q
  unfold y2d
  exact ((h.comp (measurable_const.sub measurable_id)).mul (by fun_prop)).sub (h.mul (by fun_prop))

theorem intervalIntegrable_of_maj {f g : ℝ → ℝ} (hf : Measurable f) (hg : Continuous g)
    (hle : ∀ x, |f x| ≤ g x) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (hg.intervalIntegrable a b).mono_fun' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hle x)

theorem intervalIntegrable_y1d (q : Par) (a b : ℝ) : IntervalIntegrable (y1d q) volume a b := by
  refine intervalIntegrable_of_maj (measurable_y1d q)
    (g := fun x => armMaj q (q.1 - x) + armMaj q x)
    ((continuous_armMaj q).comp (by fun_prop) |>.add (continuous_armMaj q)) (fun x => ?_) a b
  unfold y1d
  have h1 := abs_armQ_le q (q.1 - x)
  have h2 := abs_armQ_le q x
  calc |armQ q (q.1 - x) * cos (q.1 - x) + armQ q x * cos x|
      ≤ |armQ q (q.1 - x)| * 1 + |armQ q x| * 1 := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
          exact mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
    _ ≤ _ := by linarith

theorem intervalIntegrable_y2d (q : Par) (a b : ℝ) : IntervalIntegrable (y2d q) volume a b := by
  refine intervalIntegrable_of_maj (measurable_y2d q)
    (g := fun x => armMaj q (q.1 - x) + armMaj q x)
    ((continuous_armMaj q).comp (by fun_prop) |>.add (continuous_armMaj q)) (fun x => ?_) a b
  unfold y2d
  have h1 := abs_armQ_le q (q.1 - x)
  have h2 := abs_armQ_le q x
  calc |armQ q (q.1 - x) * sin (q.1 - x) - armQ q x * sin x|
      ≤ |armQ q (q.1 - x)| * 1 + |armQ q x| * 1 := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
          exact mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)
    _ ≤ _ := by linarith

theorem Y1_eq' (q : Par) (t : ℝ) :
    Y1 q.1 (armQ q) t = tan (q.1 / 2) - (∫ x in (0 : ℝ)..t, y1d q x) / sin q.1 := by
  simp [Y1, outerCorner, y1d]

theorem Y2_eq' (q : Par) (t : ℝ) :
    Y2 q.1 (armQ q) t = 1 + (∫ x in (0 : ℝ)..t, y2d q x) / sin q.1 := by
  simp [Y2, outerCorner, y2d]

theorem continuous_Y1_t (q : Par) : Continuous (Y1 q.1 (armQ q)) := by
  have := intervalIntegral.continuous_primitive (intervalIntegrable_y1d q) 0
  simp only [funext (Y1_eq' q)]
  fun_prop

theorem continuous_Y2_t (q : Par) : Continuous (Y2 q.1 (armQ q)) := by
  have := intervalIntegral.continuous_primitive (intervalIntegrable_y2d q) 0
  simp only [funext (Y2_eq' q)]
  fun_prop

/-! ## Continuity at a point with `0 < θ < π` -/

/-- The open set `0 < θ < π` in `Par × ℝ`. -/
def Opn : Set (Par × ℝ) := {p | 0 < p.1.1 ∧ p.1.1 < π}

theorem isOpen_Opn : IsOpen Opn :=
  (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
    (isOpen_lt (continuous_fst.comp continuous_fst) continuous_const)

theorem Opn_sin (p : Opn) : sin (p : Par × ℝ).1.1 ≠ 0 :=
  (sin_pos_of_pos_of_lt_pi p.2.1 p.2.2).ne'

theorem Opn_cos (p : Opn) : cos ((p : Par × ℝ).1.1 / 2) ≠ 0 :=
  (cos_pos_of_mem_Ioo ⟨by linarith [p.2.1, pi_pos], by linarith [p.2.2]⟩).ne'

/-- From continuity on the subtype `Opn` to continuity on `Opn`. -/
theorem continuousOn_Opn {F : Par × ℝ → ℝ}
    (h : Continuous fun p : Opn => F p) : ContinuousOn F Opn :=
  continuousOn_iff_continuous_domRestrict.mpr h

private theorem cO :
    Continuous (fun p : Opn => (p : Par × ℝ).1.1) ∧
    Continuous (fun p : Opn => (p : Par × ℝ).1.2.1) ∧
    Continuous (fun p : Opn => (p : Par × ℝ).1.2.2.1) ∧
    Continuous (fun p : Opn => (p : Par × ℝ).1.2.2.2) ∧
    Continuous (fun p : Opn => (p : Par × ℝ).2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> fun_prop

theorem continuousOn_fI_O :
    ContinuousOn (fun p : Par × ℝ => fI p.1.1 p.1.2.2.2 p.2) Opn := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := cO
  exact continuousOn_Opn (continuous_fI' h1 Opn_sin Opn_cos h4 h5)

theorem continuousOn_fMid_O :
    ContinuousOn (fun p : Par × ℝ => fMid p.1.1 p.1.2.1 p.1.2.2.2 p.2) Opn := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := cO
  exact continuousOn_Opn (continuous_fMid' h1 Opn_sin Opn_cos h2 h4 h5)

theorem continuousOn_fIV_O :
    ContinuousOn (fun p : Par × ℝ => fIV p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) Opn := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := cO
  exact continuousOn_Opn (continuous_fIV' h1 Opn_sin Opn_cos h2 h3 h4 h5)

theorem continuousOn_gI_O :
    ContinuousOn (fun p : Par × ℝ => gI p.1.1 p.1.2.2.2 (p.1.1 - p.2)) Opn := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := cO
  exact continuousOn_Opn (continuous_gI' h1 Opn_sin Opn_cos h4 (h1.sub h5))

/-- A four-way piecewise function is continuous at a point off its breakpoints. -/
theorem continuousAt_ite4 {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    {u c1 c2 c3 b1 b2 b3 b4 : Y → ℝ} (hu : ContinuousAt u y₀) (hc1 : ContinuousAt c1 y₀)
    (hc2 : ContinuousAt c2 y₀) (hc3 : ContinuousAt c3 y₀) (h1 : u y₀ ≠ c1 y₀)
    (h2 : u y₀ ≠ c2 y₀) (h3 : u y₀ ≠ c3 y₀) (hb1 : ContinuousAt b1 y₀)
    (hb2 : ContinuousAt b2 y₀) (hb3 : ContinuousAt b3 y₀) (hb4 : ContinuousAt b4 y₀) :
    ContinuousAt (fun y => if u y ≤ c1 y then b1 y else if u y ≤ c2 y then b2 y
      else if u y ≤ c3 y then b3 y else b4 y) y₀ := by
  rcases h1.lt_or_gt with h1 | h1
  · refine hb1.congr ((hu.eventually_lt hc1 h1).mono fun y hy => ?_)
    simp only [if_pos hy.le]
  have e1 := hc1.eventually_lt hu h1
  rcases h2.lt_or_gt with h2 | h2
  · refine hb2.congr ((e1.and (hu.eventually_lt hc2 h2)).mono fun y hy => ?_)
    simp only [if_neg (not_le.mpr hy.1), if_pos hy.2.le]
  have e2 := hc2.eventually_lt hu h2
  rcases h3.lt_or_gt with h3 | h3
  · refine hb3.congr (((e1.and e2).and (hu.eventually_lt hc3 h3)).mono fun y hy => ?_)
    simp only [if_neg (not_le.mpr hy.1.1), if_neg (not_le.mpr hy.1.2), if_pos hy.2.le]
  have e3 := hc3.eventually_lt hu h3
  refine hb4.congr (((e1.and e2).and e3).mono fun y hy => ?_)
  simp only [if_neg (not_le.mpr hy.1.1), if_neg (not_le.mpr hy.1.2), if_neg (not_le.mpr hy.2)]

theorem abs_rhoA_le (θ φ ψ lam t : ℝ) :
    |rhoA θ φ ψ lam t| ≤ 1 + |Ga θ (fivePhaseArm θ φ ψ lam) t| := by
  have h0 := abs_nonneg (Ga θ (fivePhaseArm θ φ ψ lam) t)
  unfold rhoA
  split_ifs
  · simp only [abs_zero]; linarith
  · linarith
  · rw [abs_div, abs_two]
    have := abs_add_le (1 : ℝ) (Ga θ (fivePhaseArm θ φ ψ lam) t)
    rw [abs_one] at this
    linarith
  · norm_num; linarith

theorem measurable_Ga_refl (q : Par) :
    Measurable fun t => Ga q.1 (armQ q) (q.1 - t) := by
  have h := measurable_armQ q
  unfold Ga
  exact ((h.comp (measurable_const.sub (measurable_const.sub measurable_id))).sub
    measurable_const).div_const _

theorem measurable_Ga (q : Par) : Measurable fun t => Ga q.1 (armQ q) t := by
  have h := measurable_armQ q
  unfold Ga
  exact ((h.comp (measurable_const.sub measurable_id)).sub measurable_const).div_const _

theorem measurable_rhoA (q : Par) : Measurable fun t => rhoA q.1 q.2.1 q.2.2.1 q.2.2.2 t := by
  have hG := measurable_Ga q
  unfold rhoA
  exact Measurable.ite measurableSet_Iic measurable_const (Measurable.ite measurableSet_Iic hG
    (Measurable.ite measurableSet_Iic ((measurable_const.add hG).div_const _) measurable_const))

/-- The breakpoints of `q₀` and their reflections. -/
def bad (q₀ : Par) : Set ℝ := {q₀.2.1, q₀.2.2.1, q₀.1 - q₀.2.2.1, q₀.1 - q₀.2.1}

theorem ae_not_bad (q₀ : Par) : ∀ᵐ t, t ∉ bad q₀ :=
  measure_eq_zero_iff_ae_notMem.mp
    ((((Set.finite_singleton _).insert _).insert _).insert _ |>.measure_zero _)

theorem not_bad {q₀ : Par} {t : ℝ} (ht : t ∉ bad q₀) :
    t ≠ q₀.2.1 ∧ t ≠ q₀.2.2.1 ∧ t ≠ q₀.1 - q₀.2.2.1 ∧ t ≠ q₀.1 - q₀.2.1 := by
  simp only [bad, mem_insert_iff, mem_singleton_iff, not_or] at ht
  exact ht

/-! ## Bounds near a parameter -/

/-- `G` is bounded for `|t| ≤ 5` uniformly in `q` near `q₀`. -/
def EvB (q₀ : Par) (G : Par → ℝ → ℝ) : Prop := ∃ C, ∀ᶠ q in 𝓝 q₀, ∀ t, |t| ≤ 5 → |G q t| ≤ C

section EvB

variable {q₀ : Par} {G H : Par → ℝ → ℝ}

theorem EvB.add (hG : EvB q₀ G) (hH : EvB q₀ H) : EvB q₀ fun q t => G q t + H q t := by
  obtain ⟨C, hC⟩ := hG
  obtain ⟨D, hD⟩ := hH
  refine ⟨C + D, (hC.and hD).mono fun q h t ht => ?_⟩
  exact (abs_add_le _ _).trans (add_le_add (h.1 t ht) (h.2 t ht))

theorem EvB.sub (hG : EvB q₀ G) (hH : EvB q₀ H) : EvB q₀ fun q t => G q t - H q t := by
  obtain ⟨C, hC⟩ := hG
  obtain ⟨D, hD⟩ := hH
  refine ⟨C + D, (hC.and hD).mono fun q h t ht => ?_⟩
  exact (abs_sub _ _).trans (add_le_add (h.1 t ht) (h.2 t ht))

theorem EvB.mul (hG : EvB q₀ G) (hH : EvB q₀ H) : EvB q₀ fun q t => G q t * H q t := by
  obtain ⟨C, hC⟩ := hG
  obtain ⟨D, hD⟩ := hH
  refine ⟨C * D, (hC.and hD).mono fun q h t ht => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h.1 t ht) (h.2 t ht) (abs_nonneg _) ((abs_nonneg _).trans (h.1 t ht))

theorem EvB.of_le (hH : EvB q₀ H) (hle : ∀ q t, |G q t| ≤ |H q t|) : EvB q₀ G := by
  obtain ⟨C, hC⟩ := hH
  exact ⟨C, hC.mono fun q h t ht => (hle q t).trans (h t ht)⟩

theorem evB_const (c : ℝ) : EvB q₀ fun _ _ => c := ⟨|c|, Eventually.of_forall fun _ _ _ => le_rfl⟩

theorem evB_of_continuousAt {g : Par → ℝ} (hg : ContinuousAt g q₀) : EvB q₀ fun q _ => g q :=
  ⟨|g q₀| + 1, ((continuous_abs.continuousAt.comp hg).eventually
    (gt_mem_nhds (lt_add_one |g q₀|))).mono fun _ h _ _ => h.le⟩

theorem evB_cos (a : Par → ℝ → ℝ) : EvB q₀ fun q t => cos (a q t) :=
  ⟨1, Eventually.of_forall fun _ _ _ => abs_cos_le_one _⟩

theorem evB_sin (a : Par → ℝ → ℝ) : EvB q₀ fun q t => sin (a q t) :=
  ⟨1, Eventually.of_forall fun _ _ _ => abs_sin_le_one _⟩

theorem evB_primitive {g : Par → ℝ → ℝ} (hg : EvB q₀ g) :
    EvB q₀ fun q t => ∫ x in (0 : ℝ)..t, g q x := by
  obtain ⟨C, hC⟩ := hg
  refine ⟨C * 5, hC.mono fun q h t ht => ?_⟩
  show |∫ x in (0 : ℝ)..t, g q x| ≤ C * 5
  have := norm_intervalIntegral_le_of_bound (x := 0) h (by norm_num) ht
  rw [Real.norm_eq_abs, sub_zero] at this
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (h 0 (by simp))
  exact this.trans (mul_le_mul_of_nonneg_left ht hC0)

theorem EvB.abs (hG : EvB q₀ G) : EvB q₀ fun q t => |G q t| :=
  hG.of_le fun _ _ => (abs_abs _).le

end EvB

theorem continuousAt_integral {q₀ : Par} {G : Par → ℝ → ℝ} {a b : Par → ℝ}
    (ha : ContinuousAt a q₀) (hb : ContinuousAt b q₀) (ha5 : |a q₀| < 5) (hb5 : |b q₀| < 5)
    (hm : ∀ q, Measurable (G q)) (hB : EvB q₀ G)
    (hc : ∀ t, t ∉ bad q₀ → |t| < 5 → ContinuousAt (fun q => G q t) q₀) :
    ContinuousAt (fun q => ∫ t in a q..b q, G q t) q₀ := by
  obtain ⟨C, hC⟩ := hB
  have h5 : ∀ᵐ t : ℝ, t ∉ ({5, -5} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (((Set.finite_singleton _).insert _).measure_zero _)
  refine tendsto_intervalIntegral_dom ha hb ha5 hb5
    (Eventually.of_forall fun q => (hm q).aestronglyMeasurable) hC
    (((ae_not_bad q₀).and h5).mono fun t ht h => hc t ht.1 ?_)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
  rcases h.lt_or_eq with h' | h'
  · exact h'
  · exfalso
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 5) |>.mp h' with e | e
    · exact ht.2.1 e
    · exact ht.2.2 e

section Point

variable {q₀ : Par} (hq₀ : 0 < q₀.1 ∧ q₀.1 < π)
include hq₀

theorem continuousAt_branch {F : Par × ℝ → ℝ} (hF : ContinuousOn F Opn) {u : Par → ℝ}
    (hu : ContinuousAt u q₀) : ContinuousAt (fun q => F (q, u q)) q₀ :=
  ((hF.continuousAt (isOpen_Opn.mem_nhds (show (q₀, u q₀) ∈ Opn from hq₀))).comp
    (f := fun q => (q, u q)) (continuousAt_id.prodMk hu))

/-- **The arm is continuous in the parameters** at a time off the breakpoints. -/
theorem continuousAt_armQ {u : Par → ℝ} (hu : ContinuousAt u q₀) (h1 : u q₀ ≠ q₀.2.1)
    (h2 : u q₀ ≠ q₀.1 - q₀.2.2.1) (h3 : u q₀ ≠ q₀.1 - q₀.2.1) :
    ContinuousAt (fun q => armQ q (u q)) q₀ := by
  have hθ : ContinuousAt (fun q : Par => q.1) q₀ := continuous_fst.continuousAt
  have hφ : ContinuousAt (fun q : Par => q.2.1) q₀ := by fun_prop
  have hψ : ContinuousAt (fun q : Par => q.2.2.1) q₀ := by fun_prop
  exact continuousAt_ite4 hu hφ (hθ.sub hψ) (hθ.sub hφ) h1 h2 h3
    (continuousAt_branch hq₀ continuousOn_fI_O hu) (continuousAt_branch hq₀ continuousOn_fMid_O hu)
    (continuousAt_branch hq₀ continuousOn_fIV_O hu) (continuousAt_branch hq₀ continuousOn_gI_O hu)

/-- Continuity of `tan (θ / 2)` and `1 / sin θ` at `θ₀`. -/
theorem continuousAt_tan_half : ContinuousAt (fun q : Par => tan (q.1 / 2)) q₀ := by
  have hc : cos (q₀.1 / 2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hq₀.1, pi_pos], by linarith [hq₀.2]⟩).ne'
  exact (continuousAt_tan.mpr hc).comp (f := fun q : Par => q.1 / 2) (by fun_prop)

theorem sin_ne₀ : sin q₀.1 ≠ 0 := (sin_pos_of_pos_of_lt_pi hq₀.1 hq₀.2).ne'

theorem continuousAt_inv_sin : ContinuousAt (fun q : Par => (sin q.1)⁻¹) q₀ :=
  ((continuous_sin.comp continuous_fst).continuousAt).inv₀ (sin_ne₀ hq₀)

/-- `G = (g - τ)/s` at the parameter `q` is continuous in `q` at a time whose reflection is
off the breakpoints. -/
theorem continuousAt_Ga {u : Par → ℝ} (hu : ContinuousAt u q₀) (h1 : q₀.1 - u q₀ ≠ q₀.2.1)
    (h2 : q₀.1 - u q₀ ≠ q₀.1 - q₀.2.2.1) (h3 : q₀.1 - u q₀ ≠ q₀.1 - q₀.2.1) :
    ContinuousAt (fun q => Ga q.1 (armQ q) (u q)) q₀ := by
  have ha := continuousAt_armQ hq₀ (u := fun q => q.1 - u q)
    ((continuous_fst.continuousAt).sub hu) h1 h2 h3
  unfold Ga
  simp only [div_eq_mul_inv]
  exact (ha.sub (continuousAt_tan_half hq₀)).mul
    ((continuous_sin.comp continuous_fst).continuousAt.inv₀ (sin_ne₀ hq₀))

theorem continuousAt_Fa {u : Par → ℝ} (hu : ContinuousAt u q₀) (h1 : u q₀ ≠ q₀.2.1)
    (h2 : u q₀ ≠ q₀.1 - q₀.2.2.1) (h3 : u q₀ ≠ q₀.1 - q₀.2.1) :
    ContinuousAt (fun q => Fa q.1 (armQ q) (u q)) q₀ := by
  have ha := continuousAt_armQ hq₀ hu h1 h2 h3
  unfold Fa
  simp only [div_eq_mul_inv]
  exact (ha.sub (continuousAt_tan_half hq₀)).mul
    ((continuous_sin.comp continuous_fst).continuousAt.inv₀ (sin_ne₀ hq₀))

/-- **`ρ_α` is continuous in the parameters** at a time off the breakpoints and their
reflections. -/
theorem continuousAt_rhoA {u : Par → ℝ} (hu : ContinuousAt u q₀) (h1 : u q₀ ≠ q₀.2.1)
    (h2 : u q₀ ≠ q₀.1 - q₀.2.2.1) (h3 : u q₀ ≠ q₀.1 - q₀.2.1) (h1' : q₀.1 - u q₀ ≠ q₀.2.1)
    (h2' : q₀.1 - u q₀ ≠ q₀.1 - q₀.2.2.1) (h3' : q₀.1 - u q₀ ≠ q₀.1 - q₀.2.1) :
    ContinuousAt (fun q => rhoA q.1 q.2.1 q.2.2.1 q.2.2.2 (u q)) q₀ := by
  have hθ : ContinuousAt (fun q : Par => q.1) q₀ := continuous_fst.continuousAt
  have hφ : ContinuousAt (fun q : Par => q.2.1) q₀ := by fun_prop
  have hψ : ContinuousAt (fun q : Par => q.2.2.1) q₀ := by fun_prop
  have hG := continuousAt_Ga hq₀ hu h1' h2' h3'
  exact continuousAt_ite4 hu hφ (hθ.sub hψ) (hθ.sub hφ) h1 h2 h3 continuousAt_const hG
    ((continuousAt_const.add hG).div_const 2) continuousAt_const

/-- **A uniform bound on the arm** for `q` near `q₀` and `|t| ≤ 20`. -/
theorem exists_bound_armQ : ∃ C, ∀ᶠ q in 𝓝 q₀, ∀ t, |t| ≤ 20 → |armQ q t| ≤ C := by
  set r := min q₀.1 (π - q₀.1) / 2 with hr
  have hr0 : 0 < r := by
    rw [hr]; exact half_pos (lt_min hq₀.1 (by linarith [hq₀.2]))
  have hr1 : r < q₀.1 := by rw [hr]; linarith [min_le_left q₀.1 (π - q₀.1), hq₀.1]
  have hr2 : r < π - q₀.1 := by
    rw [hr]; linarith [min_le_right q₀.1 (π - q₀.1), hq₀.2]
  set K := Metric.closedBall q₀ r ×ˢ Icc (-20 : ℝ) 20 with hK
  have hKc : IsCompact K := (isCompact_closedBall q₀ r).prod isCompact_Icc
  have hKO : K ⊆ Opn := by
    rintro ⟨q, t⟩ ⟨hq, -⟩
    have : dist q.1 q₀.1 ≤ r :=
      (by rw [Prod.dist_eq]; exact le_max_left _ _ : dist q.1 q₀.1 ≤ dist q q₀).trans
        (Metric.mem_closedBall.mp hq)
    rw [Real.dist_eq, abs_le] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨C1, h1⟩ := hKc.exists_bound_of_continuousOn (continuousOn_fI_O.mono hKO)
  obtain ⟨C2, h2⟩ := hKc.exists_bound_of_continuousOn (continuousOn_fMid_O.mono hKO)
  obtain ⟨C3, h3⟩ := hKc.exists_bound_of_continuousOn (continuousOn_fIV_O.mono hKO)
  obtain ⟨C4, h4⟩ := hKc.exists_bound_of_continuousOn (continuousOn_gI_O.mono hKO)
  refine ⟨|C1| + |C2| + |C3| + |C4|,
    Filter.eventually_of_mem (Metric.ball_mem_nhds q₀ hr0) fun q hq t ht => ?_⟩
  have hm : ((q, t) : Par × ℝ) ∈ K :=
    ⟨Metric.ball_subset_closedBall hq, abs_le.mp ht⟩
  have e1 := (h1 _ hm).trans (le_abs_self C1)
  have e2 := (h2 _ hm).trans (le_abs_self C2)
  have e3 := (h3 _ hm).trans (le_abs_self C3)
  have e4 := (h4 _ hm).trans (le_abs_self C4)
  simp only [Real.norm_eq_abs] at e1 e2 e3 e4
  have := abs_nonneg C1
  have := abs_nonneg C2
  have := abs_nonneg C3
  have := abs_nonneg C4
  unfold armQ fivePhaseArm
  split_ifs <;> linarith

theorem ev_abs_fst : ∀ᶠ q in 𝓝 q₀, |q.1| ≤ 10 := by
  have h : ContinuousAt (fun q : Par => |q.1|) q₀ := by fun_prop
  have h4 : |q₀.1| < 10 := by rw [abs_lt]; constructor <;> linarith [hq₀.1, hq₀.2, pi_lt_four]
  exact (h.eventually (gt_mem_nhds h4)).mono fun _ h => h.le

theorem evB_armQ : EvB q₀ fun q t => armQ q t := by
  obtain ⟨C, hC⟩ := exists_bound_armQ hq₀
  exact ⟨C, hC.mono fun q h t ht => h t (by linarith)⟩

theorem evB_armQ_refl : EvB q₀ fun q t => armQ q (q.1 - t) := by
  obtain ⟨C, hC⟩ := exists_bound_armQ hq₀
  refine ⟨C, (hC.and (ev_abs_fst hq₀)).mono fun q h t ht => h.1 _ ?_⟩
  calc |q.1 - t| ≤ |q.1| + |t| := abs_sub _ _
    _ ≤ 20 := by linarith [h.2]

theorem evB_inv_sin : EvB q₀ fun q _ => (sin q.1)⁻¹ :=
  evB_of_continuousAt (continuousAt_inv_sin hq₀)

theorem evB_tan : EvB q₀ fun q _ => tan (q.1 / 2) :=
  evB_of_continuousAt (continuousAt_tan_half hq₀)

theorem evB_y1d : EvB q₀ y1d :=
  ((evB_armQ_refl hq₀).mul (evB_cos _)).add ((evB_armQ hq₀).mul (evB_cos _))

theorem evB_y2d : EvB q₀ y2d :=
  ((evB_armQ_refl hq₀).mul (evB_sin _)).sub ((evB_armQ hq₀).mul (evB_sin _))

theorem evB_Y1 : EvB q₀ fun q t => Y1 q.1 (armQ q) t := by
  have := (evB_tan hq₀).sub ((evB_primitive (evB_y1d hq₀)).mul (evB_inv_sin hq₀))
  refine this.of_le fun q t => le_of_eq ?_
  rw [Y1_eq', div_eq_mul_inv _ (sin q.1)]

theorem evB_Y2 : EvB q₀ fun q t => Y2 q.1 (armQ q) t := by
  have := (evB_const 1).add ((evB_primitive (evB_y2d hq₀)).mul (evB_inv_sin hq₀))
  refine this.of_le fun q t => le_of_eq ?_
  rw [Y2_eq', div_eq_mul_inv _ (sin q.1)]

theorem evB_Ga : EvB q₀ fun q t => Ga q.1 (armQ q) t := by
  have := ((evB_armQ_refl hq₀).sub (evB_tan hq₀)).mul (evB_inv_sin hq₀)
  refine this.of_le fun q t => le_of_eq ?_
  rw [Ga, div_eq_mul_inv _ (sin q.1)]

theorem evB_Ga_refl : EvB q₀ fun q t => Ga q.1 (armQ q) (q.1 - t) := by
  have := ((evB_armQ hq₀).sub (evB_tan hq₀)).mul (evB_inv_sin hq₀)
  refine this.of_le fun q t => le_of_eq ?_
  rw [Ga, div_eq_mul_inv _ (sin q.1), sub_sub_cancel]

theorem evB_Fa : EvB q₀ fun q t => Fa q.1 (armQ q) t := by
  have := ((evB_armQ hq₀).sub (evB_tan hq₀)).mul (evB_inv_sin hq₀)
  refine this.of_le fun q t => le_of_eq ?_
  rw [Fa, div_eq_mul_inv _ (sin q.1)]

theorem evB_rhoA : EvB q₀ fun q t => rhoA q.1 q.2.1 q.2.2.1 q.2.2.2 t :=
  ((evB_const 1).add (evB_Ga hq₀).abs).of_le fun _ _ => (abs_rhoA_le _ _ _ _ _).trans
    (le_abs_self _)

theorem evB_rhoA_refl : EvB q₀ fun q t => rhoA q.1 q.2.1 q.2.2.1 q.2.2.2 (q.1 - t) :=
  ((evB_const 1).add (evB_Ga_refl hq₀).abs).of_le fun _ _ => (abs_rhoA_le _ _ _ _ _).trans
    (le_abs_self _)

/-! ## Continuity of the ingredients off the bad set -/

section Off

variable {t : ℝ} (ht : t ∉ bad q₀)
include ht

theorem cA_t : ContinuousAt (fun q => armQ q t) q₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := not_bad ht
  exact continuousAt_armQ hq₀ continuousAt_const h1 h3 h4

theorem cA_refl : ContinuousAt (fun q => armQ q (q.1 - t)) q₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := not_bad ht
  refine continuousAt_armQ hq₀ (u := fun q => q.1 - t) (by fun_prop) ?_ ?_ ?_ <;>
    · intro h; try simp only at h
      first | exact h4 (by linarith) | exact h2 (by linarith) | exact h1 (by linarith)

theorem cGa_t : ContinuousAt (fun q => Ga q.1 (armQ q) t) q₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := not_bad ht
  refine continuousAt_Ga hq₀ (u := fun _ => t) continuousAt_const ?_ ?_ ?_ <;>
    · intro h; try simp only at h
      first | exact h4 (by linarith) | exact h2 (by linarith) | exact h1 (by linarith)

theorem cGa_refl : ContinuousAt (fun q => Ga q.1 (armQ q) (q.1 - t)) q₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := not_bad ht
  refine continuousAt_Ga hq₀ (u := fun q => q.1 - t) (by fun_prop) ?_ ?_ ?_ <;>
    · intro h; try simp only at h
      first | exact h1 (by linarith) | exact h3 (by linarith) | exact h4 (by linarith)

theorem cFa_t : ContinuousAt (fun q => Fa q.1 (armQ q) t) q₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := not_bad ht
  exact continuousAt_Fa hq₀ continuousAt_const h1 h3 h4

theorem cRho_t : ContinuousAt (fun q => rhoA q.1 q.2.1 q.2.2.1 q.2.2.2 t) q₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := not_bad ht
  refine continuousAt_rhoA hq₀ (u := fun _ => t) continuousAt_const h1 h3 h4 ?_ ?_ ?_ <;>
    · intro h; try simp only at h
      first | exact h4 (by linarith) | exact h2 (by linarith) | exact h1 (by linarith)

theorem cRho_refl : ContinuousAt (fun q => rhoA q.1 q.2.1 q.2.2.1 q.2.2.2 (q.1 - t)) q₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := not_bad ht
  refine continuousAt_rhoA hq₀ (u := fun q => q.1 - t) (by fun_prop) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · intro h; try simp only at h
      first | exact h4 (by linarith) | exact h2 (by linarith) | exact h1 (by linarith) | exact h3 (by linarith)

theorem cy1d : ContinuousAt (fun q => y1d q t) q₀ := by
  unfold y1d
  exact ((cA_refl hq₀ ht).mul (by fun_prop)).add ((cA_t hq₀ ht).mul continuousAt_const)

theorem cy2d : ContinuousAt (fun q => y2d q t) q₀ := by
  unfold y2d
  exact ((cA_refl hq₀ ht).mul (by fun_prop)).sub ((cA_t hq₀ ht).mul continuousAt_const)

end Off

theorem continuousAt_Y1 {u : Par → ℝ} (hu : ContinuousAt u q₀) (hu5 : |u q₀| < 5) :
    ContinuousAt (fun q => Y1 q.1 (armQ q) (u q)) q₀ := by
  simp only [Y1_eq']
  have hI := continuousAt_integral (G := y1d) (a := fun _ => 0) continuousAt_const hu
    (by norm_num) hu5 measurable_y1d (evB_y1d hq₀) fun t ht _ => cy1d hq₀ ht
  exact (continuousAt_tan_half hq₀).sub
    (hI.div (continuous_sin.comp continuous_fst).continuousAt (sin_ne₀ hq₀))

theorem continuousAt_Y2 {u : Par → ℝ} (hu : ContinuousAt u q₀) (hu5 : |u q₀| < 5) :
    ContinuousAt (fun q => Y2 q.1 (armQ q) (u q)) q₀ := by
  simp only [Y2_eq']
  have hI := continuousAt_integral (G := y2d) (a := fun _ => 0) continuousAt_const hu
    (by norm_num) hu5 measurable_y2d (evB_y2d hq₀) fun t ht _ => cy2d hq₀ ht
  exact continuousAt_const.add
    (hI.div (continuous_sin.comp continuous_fst).continuousAt (sin_ne₀ hq₀))

theorem evB_Ca1 : EvB q₀ fun q t => Ca1 q.1 (armQ q) t :=
  (evB_Y1 hq₀).add ((evB_armQ hq₀).mul (evB_cos _))

theorem evB_ED2 : EvB q₀ fun q t => ED2 q.1 (armQ q) t :=
  ((evB_Y2 hq₀).sub ((evB_armQ_refl hq₀).mul (evB_sin _))).sub (evB_cos _)

theorem evB_Q2 : EvB q₀ fun q t => Q2 q.1 (armQ q) t :=
  (evB_Y2 hq₀).sub ((evB_cos _).add ((evB_tan hq₀).mul (evB_sin _)))

theorem evB_EB2 : EvB q₀ fun q t => EB2 q.1 (armQ q) t :=
  ((evB_Y2 hq₀).sub ((evB_armQ hq₀).mul (evB_sin _))).sub (evB_cos _)

/-- **Continuity of the five-phase area** in `q = (θ, φ, ψ, λ)` at every `q₀` with
`0 < θ₀ < π` and `0 ≤ φ₀, ψ₀ ≤ θ₀`. -/
theorem continuousAt_fivePhaseArea (hφ : 0 ≤ q₀.2.1 ∧ q₀.2.1 ≤ q₀.1)
    (hψ : 0 ≤ q₀.2.2.1 ∧ q₀.2.2.1 ≤ q₀.1) :
    ContinuousAt (fun q : Par => fivePhaseArea q.1 q.2.1 q.2.2.1 q.2.2.2) q₀ := by
  have hπ := pi_lt_four
  have hθ : ContinuousAt (fun q : Par => q.1) q₀ := continuous_fst.continuousAt
  have hφc : ContinuousAt (fun q : Par => q.2.1) q₀ := by fun_prop
  have hψc : ContinuousAt (fun q : Par => q.2.2.1) q₀ := by fun_prop
  have b : ∀ x : ℝ, 0 ≤ x → x < 4 → |x| < 5 := fun x h0 h1 => by
    rw [abs_lt]; constructor <;> linarith
  have b0 : |(0 : ℝ)| < 5 := by norm_num
  have bθ := b _ hq₀.1.le (by linarith [hq₀.2])
  have bφ := b _ hφ.1 (by linarith [hq₀.2])
  have bψ := b _ hψ.1 (by linarith [hq₀.2])
  have bθφ := b (q₀.1 - q₀.2.1) (by linarith) (by linarith [hq₀.2])
  have bθψ := b (q₀.1 - q₀.2.2.1) (by linarith) (by linarith [hq₀.2])
  have mY1 : ∀ q : Par, Measurable (Y1 q.1 (armQ q)) := fun q => (continuous_Y1_t q).measurable
  have mY2 : ∀ q : Par, Measurable (Y2 q.1 (armQ q)) := fun q => (continuous_Y2_t q).measurable
  -- the cap term
  have I1 := continuousAt_integral (a := fun q : Par => q.2.1) (b := fun q : Par => q.1)
    (G := fun q t => rhoA q.1 q.2.1 q.2.2.1 q.2.2.2 t * sin (q.1 - t) * Ca1 q.1 (armQ q) t)
    hφc hθ bφ bθ
    (fun q => ((measurable_rhoA q).mul (by fun_prop)).mul ((mY1 q).add
      ((measurable_armQ q).mul (by fun_prop))))
    (((evB_rhoA hq₀).mul (evB_sin _)).mul (evB_Ca1 hq₀))
    (fun t ht h5 => ((cRho_t hq₀ ht).mul (by fun_prop)).mul
      ((continuousAt_Y1 hq₀ continuousAt_const h5).add ((cA_t hq₀ ht).mul (by fun_prop))))
  -- the axis of symmetry
  have IM : ContinuousAt (fun q : Par => Mid q.1 (armQ q)) q₀ :=
    (continuousAt_Y1 hq₀ continuousAt_const b0).add (continuousAt_Y1 hq₀ hθ bθ)
  -- the `D`-tail
  have I2 := continuousAt_integral (a := fun _ : Par => (0 : ℝ)) (b := fun q : Par => q.2.2.1)
    (G := fun q t => (1 - rhoA q.1 q.2.1 q.2.2.1 q.2.2.2 (q.1 - t)) * cos t * ED2 q.1 (armQ q) t)
    continuousAt_const hψc b0 bψ
    (fun q => ((measurable_const.sub ((measurable_rhoA q).comp
      (measurable_const.sub measurable_id))).mul (by fun_prop)).mul
      (((mY2 q).sub (((measurable_armQ q).comp (measurable_const.sub measurable_id)).mul
        (by fun_prop))).sub (by fun_prop)))
    ((((evB_const 1).sub (evB_rhoA_refl hq₀)).mul (evB_cos _)).mul (evB_ED2 hq₀))
    (fun t ht h5 => ((continuousAt_const.sub (cRho_refl hq₀ ht)).mul continuousAt_const).mul
      (((continuousAt_Y2 hq₀ continuousAt_const h5).sub
        ((cA_refl hq₀ ht).mul continuousAt_const)).sub continuousAt_const))
  -- the reversed core
  have I3 := continuousAt_integral (a := fun q : Par => q.2.1) (b := fun q : Par => q.1 - q.2.1)
    (G := fun q t => (Ga q.1 (armQ q) t * cos (q.1 - t) + Fa q.1 (armQ q) t * cos t) *
      Q2 q.1 (armQ q) t)
    hφc (hθ.sub hφc) bφ bθφ
    (fun q => (((measurable_Ga q).mul (by fun_prop)).add
      ((((measurable_armQ q).sub measurable_const).div_const _).mul (by fun_prop))).mul
      ((mY2 q).sub (by fun_prop)))
    ((((evB_Ga hq₀).mul (evB_cos _)).add ((evB_Fa hq₀).mul (evB_cos _))).mul (evB_Q2 hq₀))
    (fun t ht h5 => (((cGa_t hq₀ ht).mul (by fun_prop)).add
      ((cFa_t hq₀ ht).mul continuousAt_const)).mul
      ((continuousAt_Y2 hq₀ continuousAt_const h5).sub
        (continuousAt_const.add ((continuousAt_tan_half hq₀).mul continuousAt_const))))
  -- the `B`-tail
  have I4 := continuousAt_integral (a := fun q : Par => q.1 - q.2.2.1) (b := fun q : Par => q.1)
    (G := fun q t => (1 - rhoA q.1 q.2.1 q.2.2.1 q.2.2.2 t) * cos (q.1 - t) *
      EB2 q.1 (armQ q) t)
    (hθ.sub hψc) hθ bθψ bθ
    (fun q => ((measurable_const.sub (measurable_rhoA q)).mul (by fun_prop)).mul
      (((mY2 q).sub ((measurable_armQ q).mul (by fun_prop))).sub (by fun_prop)))
    ((((evB_const 1).sub (evB_rhoA hq₀)).mul (evB_cos _)).mul (evB_EB2 hq₀))
    (fun t ht h5 => ((continuousAt_const.sub (cRho_t hq₀ ht)).mul (by fun_prop)).mul
      (((continuousAt_Y2 hq₀ continuousAt_const h5).sub
        ((cA_t hq₀ ht).mul (by fun_prop))).sub (by fun_prop)))
  exact ((continuousAt_const.mul I1).sub IM).sub ((I2.add I3).add I4)

end Point

end AngledSofa.AcuteMono
