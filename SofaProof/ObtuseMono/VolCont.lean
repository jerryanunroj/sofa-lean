import SofaProof.AcuteMono.DomConv
import SofaProof.FiveSofa.Frame
import SofaProof.OnePhase.Area
import SofaProof.Obtuse.GobtuseMem
import SofaProof.ObtuseMono.RightLimit

/-!
# Continuity of the area of the sofas `sofaOfArm Θ F` along a family

Let `θ ↦ (Θ θ, F θ)` be a family of angles and arm lengths near `θ₀`, with `0 < Θ θ₀ < π`, such
that the arms are continuous, uniformly bounded, and jointly continuous in `(θ, t)` at `(θ₀, u)`
for almost every `u` (`ArmFamily`).  If the frontier of the limit sofa is null, then the areas
of the sofas `sofaOfArm (Θ θ) (F θ)` tend to the area of the limit sofa
(`ArmFamily.tendsto_volume`).

The proof is a dominated convergence for the indicators, with the description `K \ N(K)` of
`mem_sofaOfArm_iff'`:

* the outer corner `(Y1, Y2)` is jointly continuous in `(θ, s)` at the time `t = s Θ(θ)`
  (dominated convergence for the defining integrals, `continuousAt_Y1s`);
* a point outside the limit sofa violates a cap or wedge constraint strictly, and so do nearby
  sofas;
* an interior point of the limit sofa satisfies all constraints strictly
  (`strict_of_mem_interior`): a tight cap constraint is broken by moving along the normal, and a
  tight wedge constraint by moving along `-(n_a + n_b)`, which decreases both wedge functionals at
  the rate `1 + cos θ > 0`.  By compactness in the time this persists for nearby sofas;
* the sofas near `θ₀` lie in a fixed box.
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology MeasureTheory FiveSofa

/-! ## Strictness at interior points -/

theorem coord_add_smul' (p v : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) (i : Fin 2) :
    (p + ε • v) i = p i + ε * v i := by
  simp [PiLp.add_apply, PiLp.smul_apply]

/-- **An interior point of a sofa satisfies every constraint strictly.** -/
theorem strict_of_mem_interior {θ : ℝ} {f : ℝ → ℝ} (h0 : 0 < θ) (hπ : θ < π)
    (hf : Continuous f) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ interior (sofaOfArm θ f))
    {t : ℝ} (ht : t ∈ Icc 0 θ) :
    aval θ f t (p 0) (p 1) < 0 ∧ bval θ f t (p 0) (p 1) < 0 ∧
      (-1 < aval θ f t (p 0) (p 1) ∨ -1 < bval θ f t (p 0) (p 1)) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  have hnhds : sofaOfArm θ f ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp hp
  have hev : ∀ v : EuclideanSpace ℝ (Fin 2), ∃ ε : ℝ, 0 < ε ∧
      InCap θ f (p 0 + ε * v 0) (p 1 + ε * v 1) ∧
      ∀ t ∈ Icc 0 θ, ¬ InWedge θ f t (p 0 + ε * v 0) (p 1 + ε * v 1) := by
    intro v
    have hc : Tendsto (fun ε : ℝ => p + ε • v) (𝓝 0) (𝓝 p) := by
      have : Continuous (fun ε : ℝ => p + ε • v) := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨ε, h1, h2⟩ := ((hc.mono_left nhdsWithin_le_nhds).eventually hnhds |>.and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have := (mem_sofaOfArm_iff' h0 hs hf _).mp h1
    rw [coord_add_smul', coord_add_smul'] at this
    exact ⟨ε, h2, this⟩
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    obtain ⟨ε, hε, hc, -⟩ := hev !₂[sin (θ - t), cos (θ - t)]
    have h1 := (hc.2.2 t ht).1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    rw [aval_sub θ f t _ _ (p 0) (p 1)] at h1
    nlinarith [sin_sq_add_cos_sq (θ - t)]
  · by_contra h
    obtain ⟨ε, hε, hc, -⟩ := hev !₂[-sin t, cos t]
    have h1 := (hc.2.2 t ht).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    rw [bval_sub θ f t _ _ (p 0) (p 1)] at h1
    nlinarith [sin_sq_add_cos_sq t]
  · by_contra h
    push Not at h
    obtain ⟨ha, hb⟩ := h
    obtain ⟨ε, hε, -, hw⟩ := hev !₂[-sin (θ - t) + sin t, -cos (θ - t) - cos t]
    apply hw t ht
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hcos : cos θ = cos (θ - t) * cos t - sin (θ - t) * sin t := by
      rw [← cos_add, sub_add_cancel]
    have hc1 : 0 < 1 + cos θ := by
      have := cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
      rw [cos_pi] at this
      linarith
    constructor
    · rw [aval_sub θ f t _ _ (p 0) (p 1)]
      nlinarith [sin_sq_add_cos_sq (θ - t), mul_pos hε hc1]
    · rw [bval_sub θ f t _ _ (p 0) (p 1)]
      nlinarith [sin_sq_add_cos_sq t, mul_pos hε hc1]

/-! ## Families of arms -/

/-- The clamp of `s` to `[0, 1]`. -/
def cl (s : ℝ) : ℝ := max 0 (min s 1)

theorem continuous_cl : Continuous cl := continuous_const.max (continuous_id.min continuous_const)

theorem cl_mem (s : ℝ) : cl s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem cl_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : cl s = s := by
  rw [cl, min_eq_left hs.2, max_eq_right hs.1]

/-- A family of arms near `θ₀`: continuous, uniformly bounded, and jointly continuous at
`(θ₀, u)` for almost every `u`. -/
structure ArmFamily (θ₀ : ℝ) (Θ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  hΘ : ContinuousAt Θ θ₀
  h0 : 0 < Θ θ₀
  hπ : Θ θ₀ < π
  hF : ∀ᶠ θ in 𝓝 θ₀, Continuous (F θ)
  hB : ∃ C, ∀ᶠ θ in 𝓝 θ₀, ∀ x, |x| ≤ 10 → |F θ x| ≤ C
  hC : ∀ᵐ u, ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (θ₀, u)

/-- The integrand of `Y1`. -/
def g1 (Θ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (θ x : ℝ) : ℝ :=
  F θ (Θ θ - x) * cos (Θ θ - x) + F θ x * cos x

/-- The integrand of `Y2`. -/
def g2 (Θ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (θ x : ℝ) : ℝ :=
  F θ (Θ θ - x) * sin (Θ θ - x) - F θ x * sin x

theorem Y1_eq_g1 (Θ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (θ t : ℝ) :
    Y1 (Θ θ) (F θ) t = tan (Θ θ / 2) - (∫ x in (0 : ℝ)..t, g1 Θ F θ x) / sin (Θ θ) := by
  simp [Y1, outerCorner, g1]

theorem Y2_eq_g2 (Θ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (θ t : ℝ) :
    Y2 (Θ θ) (F θ) t = 1 + (∫ x in (0 : ℝ)..t, g2 Θ F θ x) / sin (Θ θ) := by
  simp [Y2, outerCorner, g2]

namespace ArmFamily

variable {θ₀ : ℝ} {Θ : ℝ → ℝ} {F : ℝ → ℝ → ℝ} (A : ArmFamily θ₀ Θ F)
include A

theorem ev_Θ : ∀ᶠ θ in 𝓝 θ₀, 0 < Θ θ ∧ Θ θ < π := A.hΘ.eventually (Ioo_mem_nhds A.h0 A.hπ)

theorem sin_pos₀ : 0 < sin (Θ θ₀) := sin_pos_of_pos_of_lt_pi A.h0 A.hπ

theorem cos_half_ne : cos (Θ θ₀ / 2) ≠ 0 :=
  (cos_pos_of_mem_Ioo ⟨by linarith [A.h0, pi_pos], by linarith [A.hπ]⟩).ne'

omit A in
theorem continuousAt_F_comp {X : Type*} [TopologicalSpace X] {x₀ : X} {a b : X → ℝ}
    (ha : ContinuousAt a x₀) (hb : ContinuousAt b x₀) (ha₀ : a x₀ = θ₀)
    (hu : ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (θ₀, b x₀)) :
    ContinuousAt (fun x => F (a x) (b x)) x₀ := by
  show ContinuousAt ((fun z : ℝ × ℝ => F z.1 z.2) ∘ fun x => (a x, b x)) x₀
  exact hu.comp_of_eq (ha.prodMk hb) (by rw [ha₀])

theorem hmeas_ev {g : (ℝ → ℝ) → ℝ → ℝ → ℝ}
    (hg : ∀ θ, Continuous (F θ) → Continuous (g (F θ) θ)) (s₀ : ℝ) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (θ₀, s₀), AEStronglyMeasurable (g (F z.1) z.1) volume :=
  ((continuous_fst.tendsto (θ₀, s₀)).eventually A.hF).mono fun z hz =>
    (hg z.1 hz).aestronglyMeasurable

theorem ev_bound : ∃ C, ∀ᶠ θ in 𝓝 θ₀, ∀ x, |x| ≤ 5 →
    |F θ (Θ θ - x)| ≤ C ∧ |F θ x| ≤ C := by
  obtain ⟨C, hC⟩ := A.hB
  refine ⟨C, ?_⟩
  filter_upwards [hC, A.ev_Θ] with θ h1 h2 x hx
  refine ⟨h1 _ ?_, h1 _ (by linarith)⟩
  have : |Θ θ - x| ≤ |Θ θ| + |x| := abs_sub _ _
  rw [abs_of_pos h2.1] at this
  linarith [h2.2, pi_lt_four]

theorem ae_cont : ∀ᵐ x : ℝ, ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (θ₀, x) ∧
    ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (θ₀, Θ θ₀ - x) := by
  have h2 := (Measure.measurePreserving_sub_left volume (Θ θ₀)).quasiMeasurePreserving.ae A.hC
  filter_upwards [A.hC, h2] with x h1 h2
  exact ⟨h1, h2⟩

theorem continuousAt_g1 {x : ℝ} (h1 : ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (θ₀, x))
    (h2 : ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (θ₀, Θ θ₀ - x)) :
    ContinuousAt (fun θ => g1 Θ F θ x) θ₀ := by
  have e1 := continuousAt_F_comp (a := id) (b := fun θ => Θ θ - x) continuousAt_id
    (A.hΘ.sub continuousAt_const) rfl h2
  have e2 := continuousAt_F_comp (a := id) (b := fun _ => x) continuousAt_id
    continuousAt_const rfl h1
  have hΘ := A.hΘ
  unfold g1
  simp only [id] at e1 e2
  fun_prop

theorem continuousAt_g2 {x : ℝ} (h1 : ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (θ₀, x))
    (h2 : ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (θ₀, Θ θ₀ - x)) :
    ContinuousAt (fun θ => g2 Θ F θ x) θ₀ := by
  have e1 := continuousAt_F_comp (a := id) (b := fun θ => Θ θ - x) continuousAt_id
    (A.hΘ.sub continuousAt_const) rfl h2
  have e2 := continuousAt_F_comp (a := id) (b := fun _ => x) continuousAt_id
    continuousAt_const rfl h1
  have hΘ := A.hΘ
  unfold g2
  simp only [id] at e1 e2
  fun_prop

theorem tendsto_b (s₀ : ℝ) : Tendsto (fun z : ℝ × ℝ => cl z.2 * Θ z.1) (𝓝 (θ₀, s₀))
    (𝓝 (cl s₀ * Θ θ₀)) :=
  ((continuous_cl.tendsto s₀).comp (continuous_snd.tendsto (θ₀, s₀))).mul
    (A.hΘ.tendsto.comp (continuous_fst.tendsto (θ₀, s₀)))

theorem abs_b₀ (s₀ : ℝ) : |cl s₀ * Θ θ₀| < 5 := by
  have h := cl_mem s₀
  rw [abs_of_nonneg (mul_nonneg h.1 A.h0.le)]
  nlinarith [A.hπ, pi_lt_four, h.1, h.2, A.h0]

theorem continuousAt_I1 (s₀ : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => ∫ x in (0 : ℝ)..cl z.2 * Θ z.1, g1 Θ F z.1 x) (θ₀, s₀) := by
  obtain ⟨C, hC⟩ := A.ev_bound
  refine AcuteMono.tendsto_intervalIntegral_dom (R := 5) (C := 2 * C) tendsto_const_nhds (A.tendsto_b s₀)
    (by norm_num) (A.abs_b₀ s₀)
    (A.hmeas_ev (g := fun f θ x => f (Θ θ - x) * cos (Θ θ - x) + f x * cos x)
      (fun θ hθ => by fun_prop) s₀) ?_ ?_
  · filter_upwards [(continuous_fst.tendsto (θ₀, s₀)).eventually hC] with z hz x hx
    obtain ⟨h1, h2⟩ := hz x hx
    unfold g1
    calc |F z.1 (Θ z.1 - x) * cos (Θ z.1 - x) + F z.1 x * cos x|
        ≤ |F z.1 (Θ z.1 - x)| * 1 + |F z.1 x| * 1 := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
            exact mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
      _ ≤ 2 * C := by linarith
  · filter_upwards [A.ae_cont] with x hx _
    exact (A.continuousAt_g1 hx.1 hx.2).tendsto.comp (continuous_fst.tendsto (θ₀, s₀))

theorem continuousAt_I2 (s₀ : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => ∫ x in (0 : ℝ)..cl z.2 * Θ z.1, g2 Θ F z.1 x) (θ₀, s₀) := by
  obtain ⟨C, hC⟩ := A.ev_bound
  refine AcuteMono.tendsto_intervalIntegral_dom (R := 5) (C := 2 * C) tendsto_const_nhds (A.tendsto_b s₀)
    (by norm_num) (A.abs_b₀ s₀)
    (A.hmeas_ev (g := fun f θ x => f (Θ θ - x) * sin (Θ θ - x) - f x * sin x)
      (fun θ hθ => by fun_prop) s₀) ?_ ?_
  · filter_upwards [(continuous_fst.tendsto (θ₀, s₀)).eventually hC] with z hz x hx
    obtain ⟨h1, h2⟩ := hz x hx
    unfold g2
    calc |F z.1 (Θ z.1 - x) * sin (Θ z.1 - x) - F z.1 x * sin x|
        ≤ |F z.1 (Θ z.1 - x)| * 1 + |F z.1 x| * 1 := by
          refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
            exact mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)
      _ ≤ 2 * C := by linarith
  · filter_upwards [A.ae_cont] with x hx _
    exact (A.continuousAt_g2 hx.1 hx.2).tendsto.comp (continuous_fst.tendsto (θ₀, s₀))

theorem continuousAt_Θz (s₀ : ℝ) : ContinuousAt (fun z : ℝ × ℝ => Θ z.1) (θ₀, s₀) :=
  A.hΘ.comp_of_eq continuous_fst.continuousAt rfl

theorem continuousAt_Y1s (s₀ : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => Y1 (Θ z.1) (F z.1) (cl z.2 * Θ z.1)) (θ₀, s₀) := by
  simp only [Y1_eq_g1]
  have hΘ := A.continuousAt_Θz s₀
  have ht : ContinuousAt (fun z : ℝ × ℝ => tan (Θ z.1 / 2)) (θ₀, s₀) :=
    (continuousAt_tan.mpr A.cos_half_ne).comp_of_eq (hΘ.div_const 2) rfl
  exact ht.sub ((A.continuousAt_I1 s₀).div (continuous_sin.continuousAt.comp_of_eq hΘ rfl)
    A.sin_pos₀.ne')

theorem continuousAt_Y2s (s₀ : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => Y2 (Θ z.1) (F z.1) (cl z.2 * Θ z.1)) (θ₀, s₀) := by
  simp only [Y2_eq_g2]
  have hΘ := A.continuousAt_Θz s₀
  exact continuousAt_const.add ((A.continuousAt_I2 s₀).div
    (continuous_sin.continuousAt.comp_of_eq hΘ rfl) A.sin_pos₀.ne')

theorem continuousAt_As (s₀ x y : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => aval (Θ z.1) (F z.1) (cl z.2 * Θ z.1) x y) (θ₀, s₀) := by
  have h1 := A.continuousAt_Y1s s₀
  have h2 := A.continuousAt_Y2s s₀
  have hΘ := A.continuousAt_Θz s₀
  have hc : ContinuousAt (fun z : ℝ × ℝ => cl z.2) (θ₀, s₀) :=
    (continuous_cl.comp continuous_snd).continuousAt
  have hT : ContinuousAt (fun z : ℝ × ℝ => Θ z.1 - cl z.2 * Θ z.1) (θ₀, s₀) := hΘ.sub (hc.mul hΘ)
  have hs := continuous_sin.continuousAt.comp hT
  have hco := continuous_cos.continuousAt.comp hT
  unfold aval
  exact ((continuousAt_const.sub h1).mul hs).add ((continuousAt_const.sub h2).mul hco)

theorem continuousAt_Bs (s₀ x y : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => bval (Θ z.1) (F z.1) (cl z.2 * Θ z.1) x y) (θ₀, s₀) := by
  have h1 := A.continuousAt_Y1s s₀
  have h2 := A.continuousAt_Y2s s₀
  have hΘ := A.continuousAt_Θz s₀
  have hc : ContinuousAt (fun z : ℝ × ℝ => cl z.2) (θ₀, s₀) :=
    (continuous_cl.comp continuous_snd).continuousAt
  have hT : ContinuousAt (fun z : ℝ × ℝ => cl z.2 * Θ z.1) (θ₀, s₀) := hc.mul hΘ
  have hs := continuous_sin.continuousAt.comp hT
  have hco := continuous_cos.continuousAt.comp hT
  unfold bval
  exact (((continuousAt_const.sub h1).mul hs).neg).add ((continuousAt_const.sub h2).mul hco)

end ArmFamily

namespace ArmFamily

variable {θ₀ : ℝ} {Θ : ℝ → ℝ} {F : ℝ → ℝ → ℝ} (A : ArmFamily θ₀ Θ F)
include A

theorem mem_iff_ev : ∀ᶠ θ in 𝓝 θ₀, ∀ p : EuclideanSpace ℝ (Fin 2),
    (p ∈ sofaOfArm (Θ θ) (F θ) ↔ InCap (Θ θ) (F θ) (p 0) (p 1) ∧
      ∀ t ∈ Icc 0 (Θ θ), ¬ InWedge (Θ θ) (F θ) t (p 0) (p 1)) := by
  filter_upwards [A.ev_Θ, A.hF] with θ h1 h2 p
  exact mem_sofaOfArm_iff' h1.1 (sin_pos_of_pos_of_lt_pi h1.1 h1.2).ne' h2 p

theorem mem_iff₀ (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ sofaOfArm (Θ θ₀) (F θ₀) ↔ InCap (Θ θ₀) (F θ₀) (p 0) (p 1) ∧
      ∀ t ∈ Icc 0 (Θ θ₀), ¬ InWedge (Θ θ₀) (F θ₀) t (p 0) (p 1) :=
  A.mem_iff_ev.self_of_nhds p

/-- A time of the limit sofa as a fraction of the angle. -/
theorem frac {t : ℝ} (ht : t ∈ Icc 0 (Θ θ₀)) :
    t / Θ θ₀ ∈ Icc (0 : ℝ) 1 ∧ cl (t / Θ θ₀) * Θ θ₀ = t := by
  have h : t / Θ θ₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 A.h0.le, (div_le_one A.h0).mpr ht.2⟩
  exact ⟨h, by rw [cl_of_mem h, div_mul_cancel₀ _ A.h0.ne']⟩

omit A in
theorem cl_mul_mem {θ : ℝ} (hθ : 0 < Θ θ) (s : ℝ) : cl s * Θ θ ∈ Icc 0 (Θ θ) :=
  ⟨mul_nonneg (cl_mem s).1 hθ.le, by nlinarith [(cl_mem s).2, (cl_mem s).1]⟩

theorem fixed_A {s₀ x y : ℝ} :
    ContinuousAt (fun θ => aval (Θ θ) (F θ) (cl s₀ * Θ θ) x y) θ₀ :=
  ContinuousAt.comp (f := fun θ : ℝ => (θ, s₀))
    (g := fun z : ℝ × ℝ => aval (Θ z.1) (F z.1) (cl z.2 * Θ z.1) x y)
    (A.continuousAt_As s₀ x y) (continuousAt_id.prodMk continuousAt_const)

theorem fixed_B {s₀ x y : ℝ} :
    ContinuousAt (fun θ => bval (Θ θ) (F θ) (cl s₀ * Θ θ) x y) θ₀ :=
  ContinuousAt.comp (f := fun θ : ℝ => (θ, s₀))
    (g := fun z : ℝ × ℝ => bval (Θ z.1) (F z.1) (cl z.2 * Θ z.1) x y)
    (A.continuousAt_Bs s₀ x y) (continuousAt_id.prodMk continuousAt_const)

/-- **A point outside the limit sofa is eventually outside.** -/
theorem eventually_not_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ sofaOfArm (Θ θ₀) (F θ₀)) :
    ∀ᶠ θ in 𝓝 θ₀, p ∉ sofaOfArm (Θ θ) (F θ) := by
  rw [A.mem_iff₀] at hp
  have hev := A.mem_iff_ev.and A.ev_Θ
  by_cases hc : InCap (Θ θ₀) (F θ₀) (p 0) (p 1)
  · have : ∃ t ∈ Icc 0 (Θ θ₀), InWedge (Θ θ₀) (F θ₀) t (p 0) (p 1) := by
      by_contra h
      push Not at h
      exact hp ⟨hc, h⟩
    obtain ⟨t, ht, hw1, hw2⟩ := this
    obtain ⟨hs, e⟩ := A.frac ht
    rw [← e] at hw1 hw2
    have e1 := (A.fixed_A (s₀ := t / Θ θ₀) (x := p 0) (y := p 1)).eventually (gt_mem_nhds hw1)
    have e2 := (A.fixed_B (s₀ := t / Θ θ₀) (x := p 0) (y := p 1)).eventually (gt_mem_nhds hw2)
    filter_upwards [hev, e1, e2] with θ h1 h2 h3 hmem
    rw [h1.1] at hmem
    exact hmem.2 _ (cl_mul_mem h1.2.1 _) ⟨h2, h3⟩
  · by_cases hy0 : 0 ≤ p 1
    · by_cases hy1 : p 1 ≤ 1
      · have : ∃ t ∈ Icc 0 (Θ θ₀), 0 < aval (Θ θ₀) (F θ₀) t (p 0) (p 1) ∨
            0 < bval (Θ θ₀) (F θ₀) t (p 0) (p 1) := by
          by_contra h
          push Not at h
          exact hc ⟨hy0, hy1, h⟩
        obtain ⟨t, ht, hab⟩ := this
        obtain ⟨hs, e⟩ := A.frac ht
        rw [← e] at hab
        rcases hab with ha | hb
        · have e1 := (A.fixed_A (s₀ := t / Θ θ₀) (x := p 0) (y := p 1)).eventually
            (lt_mem_nhds ha)
          filter_upwards [hev, e1] with θ h1 h2 hmem
          rw [h1.1] at hmem
          exact absurd (hmem.1.2.2 _ (cl_mul_mem h1.2.1 _)).1 (not_le.mpr h2)
        · have e1 := (A.fixed_B (s₀ := t / Θ θ₀) (x := p 0) (y := p 1)).eventually
            (lt_mem_nhds hb)
          filter_upwards [hev, e1] with θ h1 h2 hmem
          rw [h1.1] at hmem
          exact absurd (hmem.1.2.2 _ (cl_mul_mem h1.2.1 _)).2 (not_le.mpr h2)
      · filter_upwards [hev] with θ h1 hmem
        rw [h1.1] at hmem
        exact hy1 hmem.1.2.1
    · filter_upwards [hev] with θ h1 hmem
      rw [h1.1] at hmem
      exact hy0 hmem.1.1

/-- **An interior point of the limit sofa is eventually inside.** -/
theorem eventually_mem {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ interior (sofaOfArm (Θ θ₀) (F θ₀))) :
    ∀ᶠ θ in 𝓝 θ₀, p ∈ sofaOfArm (Θ θ) (F θ) := by
  have hF₀ : Continuous (F θ₀) := A.hF.self_of_nhds
  have hcap := ((A.mem_iff₀ p).mp (interior_subset hp)).1
  let P : ℝ → ℝ → Prop := fun θ s =>
    aval (Θ θ) (F θ) (cl s * Θ θ) (p 0) (p 1) < 0 ∧ bval (Θ θ) (F θ) (cl s * Θ θ) (p 0) (p 1) < 0 ∧
      (-1 < aval (Θ θ) (F θ) (cl s * Θ θ) (p 0) (p 1) ∨
        -1 < bval (Θ θ) (F θ) (cl s * Θ θ) (p 0) (p 1))
  have hP : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 (θ₀, s), P z.1 z.2 := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := strict_of_mem_interior A.h0 A.hπ hF₀ hp (cl_mul_mem A.h0 s)
    have c1 := (A.continuousAt_As s (p 0) (p 1)).eventually (gt_mem_nhds h1)
    have c2 := (A.continuousAt_Bs s (p 0) (p 1)).eventually (gt_mem_nhds h2)
    rcases h3 with h3 | h3
    · have c3 := (A.continuousAt_As s (p 0) (p 1)).eventually (lt_mem_nhds h3)
      filter_upwards [c1, c2, c3] with z e1 e2 e3
      exact ⟨e1, e2, Or.inl e3⟩
    · have c3 := (A.continuousAt_Bs s (p 0) (p 1)).eventually (lt_mem_nhds h3)
      filter_upwards [c1, c2, c3] with z e1 e2 e3
      exact ⟨e1, e2, Or.inr e3⟩
  have hK := isCompact_Icc.eventually_forall_of_forall_eventually hP
  filter_upwards [hK, A.mem_iff_ev, A.ev_Θ] with θ hθ hmem hpos
  rw [hmem]
  have key : ∀ t ∈ Icc 0 (Θ θ), P θ (t / Θ θ) ∧ cl (t / Θ θ) * Θ θ = t := by
    intro t ht
    have h : t / Θ θ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hpos.1.le, (div_le_one hpos.1).mpr ht.2⟩
    exact ⟨hθ _ h, by rw [cl_of_mem h, div_mul_cancel₀ _ hpos.1.ne']⟩
  refine ⟨⟨hcap.1, hcap.2.1, fun t ht => ?_⟩, fun t ht hw => ?_⟩
  · obtain ⟨h, e⟩ := key t ht
    simp only [P, e] at h
    exact ⟨h.1.le, h.2.1.le⟩
  · obtain ⟨h, e⟩ := key t ht
    simp only [P, e] at h
    rcases h.2.2 with h' | h'
    · exact lt_asymm h' hw.1
    · exact lt_asymm h' hw.2

end ArmFamily

namespace ArmFamily

variable {θ₀ : ℝ} {Θ : ℝ → ℝ} {F : ℝ → ℝ → ℝ} (A : ArmFamily θ₀ Θ F)
include A

theorem continuousAt_end1 : ContinuousAt (fun θ => Y1 (Θ θ) (F θ) (Θ θ)) θ₀ := by
  have hcl : cl 1 = 1 := cl_of_mem ⟨zero_le_one, le_rfl⟩
  have := ContinuousAt.comp (f := fun θ : ℝ => (θ, (1 : ℝ)))
    (g := fun z : ℝ × ℝ => Y1 (Θ z.1) (F z.1) (cl z.2 * Θ z.1))
    (A.continuousAt_Y1s 1) (continuousAt_id.prodMk continuousAt_const)
  simpa [Function.comp_def, hcl] using this

theorem continuousAt_end2 : ContinuousAt (fun θ => Y2 (Θ θ) (F θ) (Θ θ)) θ₀ := by
  have hcl : cl 1 = 1 := cl_of_mem ⟨zero_le_one, le_rfl⟩
  have := ContinuousAt.comp (f := fun θ : ℝ => (θ, (1 : ℝ)))
    (g := fun z : ℝ × ℝ => Y2 (Θ z.1) (F z.1) (cl z.2 * Θ z.1))
    (A.continuousAt_Y2s 1) (continuousAt_id.prodMk continuousAt_const)
  simpa [Function.comp_def, hcl] using this

/-- **The sofas near `θ₀` lie in a fixed box.** -/
theorem eventually_subset_box : ∃ R, ∀ᶠ θ in 𝓝 θ₀, sofaOfArm (Θ θ) (F θ) ⊆ box R := by
  set σ := sin (Θ θ₀) / 2 with hσ
  have hσ0 : 0 < σ := by have := A.sin_pos₀; rw [hσ]; linarith
  have hs : ∀ᶠ θ in 𝓝 θ₀, σ < sin (Θ θ) := by
    have : ContinuousAt (fun θ => sin (Θ θ)) θ₀ := continuous_sin.continuousAt.comp A.hΘ
    exact this.eventually (lt_mem_nhds (by have := A.sin_pos₀; show σ < sin (Θ θ₀); linarith))
  set M := |Y1 (Θ θ₀) (F θ₀) (Θ θ₀)| + |Y2 (Θ θ₀) (F θ₀) (Θ θ₀)| + 2 with hM
  have e1 := A.continuousAt_end1.abs.eventually (Iio_mem_nhds (show
    |Y1 (Θ θ₀) (F θ₀) (Θ θ₀)| < M by rw [hM]; linarith [abs_nonneg (Y2 (Θ θ₀) (F θ₀) (Θ θ₀))]))
  have e2 := A.continuousAt_end2.abs.eventually (Iio_mem_nhds (show
    |Y2 (Θ θ₀) (F θ₀) (Θ θ₀)| < M by rw [hM]; linarith [abs_nonneg (Y1 (Θ θ₀) (F θ₀) (Θ θ₀))]))
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨(2 * M + 3) / σ, ?_⟩
  filter_upwards [A.mem_iff_ev, A.ev_Θ, hs, e1, e2] with θ hmem hpos hsin hb1 hb2 p hp
  rw [hmem] at hp
  obtain ⟨⟨hy0, hy1, hw⟩, -⟩ := hp
  have a0 := (hw 0 ⟨le_rfl, hpos.1.le⟩).1
  have bθ := (hw (Θ θ) ⟨hpos.1.le, le_rfl⟩).2
  set Θ' := Θ θ
  set f := F θ
  have hsn : sin Θ' ≠ 0 := (sin_pos_of_pos_of_lt_pi hpos.1 hpos.2).ne'
  have ha0 : aval Θ' f 0 (p 0) (p 1) = p 0 * sin Θ' + p 1 * cos Θ' - 1 := by
    rw [aval, Y1_zero, Y2_zero, sub_zero]
    linear_combination -(tan_half_mul_sin_add_cos hsn)
  rw [ha0] at a0
  unfold bval at bθ
  have hc1 := neg_one_le_cos Θ'
  have hc2 := cos_le_one Θ'
  have hyc : -1 ≤ p 1 * cos Θ' := by nlinarith
  refine mem_box ?_ (abs_le.mpr ⟨by linarith, hy1⟩)
  have hY1s : -|Y1 Θ' f Θ'| ≤ Y1 Θ' f Θ' * sin Θ' := by
    have : |Y1 Θ' f Θ' * sin Θ'| ≤ |Y1 Θ' f Θ'| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    linarith [neg_abs_le (Y1 Θ' f Θ' * sin Θ')]
  have hY2c : -(1 + |Y2 Θ' f Θ'|) ≤ (p 1 - Y2 Θ' f Θ') * cos Θ' := by
    have : |(p 1 - Y2 Θ' f Θ') * cos Θ'| ≤ 1 + |Y2 Θ' f Θ'| := by
      rw [abs_mul]
      calc |p 1 - Y2 Θ' f Θ'| * |cos Θ'| ≤ |p 1 - Y2 Θ' f Θ'| * 1 :=
            mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
        _ ≤ |p 1| + |Y2 Θ' f Θ'| := by rw [mul_one]; exact abs_sub _ _
        _ ≤ 1 + |Y2 Θ' f Θ'| := by rw [abs_of_nonneg hy0]; linarith
    linarith [neg_abs_le ((p 1 - Y2 Θ' f Θ') * cos Θ')]
  have hlow : -(2 * M + 1) ≤ p 0 * sin Θ' := by nlinarith
  have hup : p 0 * sin Θ' ≤ 2 := by linarith
  have hR : (2 * M + 3) / σ * σ = 2 * M + 3 := div_mul_cancel₀ _ hσ0.ne'
  rw [abs_le]
  constructor
  · by_contra h
    push Not at h
    have hneg : p 0 < 0 := by
      have : 0 ≤ (2 * M + 3) / σ := by positivity
      linarith
    have h1 := mul_lt_mul_of_neg_left hsin hneg
    have h2 : p 0 * σ < -((2 * M + 3) / σ) * σ := mul_lt_mul_of_pos_right h hσ0
    nlinarith
  · by_contra h
    push Not at h
    have hpos' : 0 < p 0 := lt_of_le_of_lt (by positivity) h
    have h1 := mul_lt_mul_of_pos_left hsin hpos'
    have h2 : (2 * M + 3) / σ * σ < p 0 * σ := mul_lt_mul_of_pos_right h hσ0
    nlinarith

/-- **Continuity of the area along the family**, given a null frontier of the limit sofa. -/
theorem tendsto_volume (hN : volume (frontier (sofaOfArm (Θ θ₀) (F θ₀))) = 0) :
    Tendsto (fun θ => volume (sofaOfArm (Θ θ) (F θ))) (𝓝 θ₀)
      (𝓝 (volume (sofaOfArm (Θ θ₀) (F θ₀)))) := by
  obtain ⟨R, hR⟩ := A.eventually_subset_box
  refine tendsto_measure_of_ae_tendsto_indicator (𝓝 θ₀)
    (isClosed_sofaOfArm _ _).measurableSet (fun θ => (isClosed_sofaOfArm _ _).measurableSet)
    (measurableSet_box R) (volume_box_ne_top R) hR ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with p hE
  by_cases hp : p ∈ sofaOfArm (Θ θ₀) (F θ₀)
  · have hint : p ∈ interior (sofaOfArm (Θ θ₀) (F θ₀)) := by
      rw [← self_sdiff_frontier]; exact ⟨hp, hE⟩
    filter_upwards [A.eventually_mem hint] with θ h
    exact iff_of_true h hp
  · filter_upwards [A.eventually_not_mem hp] with θ h
    exact iff_of_false h hp

end ArmFamily

end AngledSofa.ObtuseMono
