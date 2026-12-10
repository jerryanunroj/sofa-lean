import SofaProof.ObtuseMono.AreaSplit
import SofaProof.OnePhase.Area

/-!
# The area of a sofa from its niche boundary, by horizontal slices (Proposition 13.3.5, (13.4))

This is the area part of Proposition 13.3.5 (Assembly) for an arbitrary continuous arm `f` and
`0 < θ < π`, in the frame of `FiveSofa/Frame.lean`.  Nothing here assumes `θ < π / 2` or uses the
explicit form of the arm.  The hypotheses (`SliceHyp`) are

* the niche-boundary data `FiveSofa.SigmaData θ f φ ψ a b` (the geometric facts of the proof of
  Theorem 13.5.4: the junction, the heights, (N2), the common rectangle);
* the density table (13.3) of a balanced datum (Definition 13.3.1), in the form of the tail
  velocity `E_D' = (1 - ρ_β) u_t` off a countable set (Lemma 13.2.4(c)), with
  `ρ_β = rhoB θ φ ψ f`;
* `F > 0` on the core `[φ, θ - φ]`, so that `ρ_β ≥ 0` and the outer arc `c_β` descends;
* the initial value `f(0) = 1/s` of an arm-length function (Definition 13.2.3), so that
  `c_β(θ)` lies on the floor (Lemma 13.3.2).

The conclusion `SliceHyp.volume_eq` is the area formula (13.4):
`|sofaOfArm θ f| = ∫_0^θ ρ_β (1 + cos t) dt`.

The proof follows the paper, with horizontal slices in place of Green's theorem:

1. The cap: the slice of `K` at height `y` is `[c_β₁(σ(y)), M - c_β₁(σ(y))]`, where `σ(y)` is
   the time at which `c_β` has height `y`, because `c_β` supports the cap
   (Lemma 13.3.3, `bval_Cb_le`), and `c_β' = ρ_β v_β` (Lemma 13.2.4(a)).
2. The niche: by Lemma 8.5.5 ("The region swept by the wedges"; in Lean
   `FiveSofa.eq_Ioo_of_mem_closure` and the closure facts of `SigmaData`), the union of the
   wedges at height `y < H` is the open interval between the two halves of `Σ`
   (`wedgeSlice_eq_Ioo`), and it is empty above `H = q₂(θ/2)` (Lemma 13.2.6).
3. Cavalieri's principle and the substitutions `y = c_β₂(t)`, `y = E_D₂(t)`, `y = q₂(t)` turn
   the slice lengths into time integrals (`integral_subst_mono`, `integral_subst_anti`).
4. The identity of the area paragraph of Proposition 13.3.5: grouping the boundary terms
   traced at the same time and measuring them from `q(t)`, the balance law (13.3) cancels
   everything but `ρ_β` and the half-width `ℓ = ∫ ρ_β cos t` (Lemma 13.3.2).  Here it appears
   as an integration by parts in each of the three slice integrals (`area_identity`).
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology MeasureTheory FiveSofa

/-! ## Substitution and piecewise integrals -/

section Subst

/-- The image of an interval with a countable set removed is a.e. the image of the interval. -/
theorem image_diff_ae_eq {h : ℝ → ℝ} {a b : ℝ} {B : Set ℝ} (hB : B.Countable) :
    (h '' (Ioo a b \ B) : Set ℝ) =ᵐ[volume] h '' Icc a b := by
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · have : h '' (Ioo a b \ B) \ h '' Icc a b = ∅ := by
      rw [sdiff_eq_empty]
      exact image_mono (sdiff_subset.trans Ioo_subset_Icc_self)
    rw [this, measure_empty]
  · have hc : (h '' ({a, b} ∪ B)).Countable :=
      (((countable_singleton b).insert a).union hB).image h
    refine measure_mono_null (fun y hy => ?_) (hc.measure_zero volume)
    obtain ⟨⟨x, hx, rfl⟩, hy'⟩ := hy
    refine ⟨x, ?_, rfl⟩
    by_contra hn
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hn
    exact hy' ⟨x, ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hn.1.1), lt_of_le_of_ne hx.2 hn.1.2⟩, hn.2⟩, rfl⟩

theorem Ioo_diff_ae_eq_Icc {a b : ℝ} {B : Set ℝ} (hB : B.Countable) :
    (Ioo a b \ B : Set ℝ) =ᵐ[volume] Icc a b := by
  refine (ae_eq_set.2 ⟨?_, ?_⟩).trans Ioo_ae_eq_Icc
  · rw [sdiff_eq_empty.2 sdiff_subset, measure_empty]
  · exact measure_mono_null (fun x hx => by
      simp only [Set.mem_sdiff, not_and, not_not] at hx
      exact hx.2 hx.1) (hB.measure_zero volume)

/-- **Substitution along an increasing curve** with a derivative off a countable set. -/
theorem integral_subst_mono {h h' g : ℝ → ℝ} {a b : ℝ} {B : Set ℝ} (hB : B.Countable)
    (hab : a ≤ b) (hc : ContinuousOn h (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ B → HasDerivAt h (h' x) x) (hm : StrictMonoOn h (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hi : IntegrableOn h' (Icc a b)) :
    IntegrableOn (fun y => g (Function.invFunOn h (Icc a b) y)) (Icc (h a) (h b)) ∧
      ∫ y in Icc (h a) (h b), g (Function.invFunOn h (Icc a b) y) =
        ∫ t in a..b, h' t * g t := by
  set s := Ioo a b \ B
  have hs : MeasurableSet s := measurableSet_Ioo.diff hB.measurableSet
  have hss : s ⊆ Icc a b := sdiff_subset.trans Ioo_subset_Icc_self
  have hf' : ∀ x ∈ s, HasDerivWithinAt h (h' x) s x := fun x hx =>
    (hd x hx.1 hx.2).hasDerivWithinAt
  have hms : MonotoneOn h s := hm.monotoneOn.mono hss
  have himg : h '' Icc a b = Icc (h a) (h b) := hc.image_Icc_of_monotoneOn hab hm.monotoneOn
  have hae : (h '' s : Set ℝ) =ᵐ[volume] Icc (h a) (h b) := himg ▸ image_diff_ae_eq hB
  set G := fun y => g (Function.invFunOn h (Icc a b) y)
  have hGh : EqOn (fun x => h' x • G (h x)) (fun x => h' x * g x) s := fun x hx => by
    simp only [G, smul_eq_mul, hm.injOn.leftInvOn_invFunOn (hss hx)]
  have hint : IntegrableOn (fun x => h' x * g x) (Icc a b) := hi.mul_continuousOn hg isCompact_Icc
  constructor
  · rw [← integrableOn_congr_set_ae hae,
      integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn hs hf' hms]
    exact (hint.mono_set hss).congr_fun hGh.symm hs
  · rw [← setIntegral_congr_set hae, integral_image_eq_integral_deriv_smul_of_monotoneOn hs hf' hms,
      setIntegral_congr_fun hs hGh, setIntegral_congr_set (Ioo_diff_ae_eq_Icc hB),
      intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

/-- **Substitution along a decreasing curve** with a derivative off a countable set. -/
theorem integral_subst_anti {h h' g : ℝ → ℝ} {a b : ℝ} {B : Set ℝ} (hB : B.Countable)
    (hab : a ≤ b) (hc : ContinuousOn h (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ B → HasDerivAt h (h' x) x) (hm : StrictAntiOn h (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hi : IntegrableOn h' (Icc a b)) :
    IntegrableOn (fun y => g (Function.invFunOn h (Icc a b) y)) (Icc (h b) (h a)) ∧
      ∫ y in Icc (h b) (h a), g (Function.invFunOn h (Icc a b) y) =
        ∫ t in a..b, -h' t * g t := by
  set s := Ioo a b \ B
  have hs : MeasurableSet s := measurableSet_Ioo.diff hB.measurableSet
  have hss : s ⊆ Icc a b := sdiff_subset.trans Ioo_subset_Icc_self
  have hf' : ∀ x ∈ s, HasDerivWithinAt h (h' x) s x := fun x hx =>
    (hd x hx.1 hx.2).hasDerivWithinAt
  have hms : AntitoneOn h s := hm.antitoneOn.mono hss
  have himg : h '' Icc a b = Icc (h b) (h a) := hc.image_Icc_of_antitoneOn hab hm.antitoneOn
  have hae : (h '' s : Set ℝ) =ᵐ[volume] Icc (h b) (h a) := himg ▸ image_diff_ae_eq hB
  set G := fun y => g (Function.invFunOn h (Icc a b) y)
  have hGh : EqOn (fun x => (-h' x) • G (h x)) (fun x => -h' x * g x) s := fun x hx => by
    simp only [G, smul_eq_mul, hm.injOn.leftInvOn_invFunOn (hss hx)]
  have hint : IntegrableOn (fun x => -h' x * g x) (Icc a b) :=
    hi.neg.mul_continuousOn hg isCompact_Icc
  constructor
  · rw [← integrableOn_congr_set_ae hae,
      integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn hs hf' hms]
    exact (hint.mono_set hss).congr_fun hGh.symm hs
  · rw [← setIntegral_congr_set hae, integral_image_eq_integral_deriv_smul_of_antitoneOn hs hf' hms,
      setIntegral_congr_fun hs hGh, setIntegral_congr_set (Ioo_diff_ae_eq_Icc hB),
      intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

theorem ae_ne_real (b : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ b := by
  rw [ae_iff]; simp

/-- A function equal on `(a, b)` to a function continuous on `[a, b]` is interval integrable. -/
theorem intervalIntegrable_of_eqOn_Ioo {g k : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hk : ContinuousOn k (Icc a b)) (heq : ∀ x ∈ Ioo a b, g x = k x) :
    IntervalIntegrable g volume a b := by
  refine (hk.intervalIntegrable_of_Icc hab).congr_uIoo fun x hx => ?_
  rw [uIoo_of_le hab] at hx
  exact (heq x hx).symm

/-- Integrals of functions equal on the open interval. -/
theorem integral_congr_Ioo {g k : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (heq : ∀ x ∈ Ioo a b, g x = k x) : ∫ x in a..b, g x = ∫ x in a..b, k x := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hab]
  filter_upwards [ae_ne_real b] with x hxb hx
  exact heq x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩

/-- The fundamental theorem of calculus with a countable exceptional set, on `[a, b]`. -/
theorem integral_eq_sub_off {F F' : ℝ → ℝ} {a b : ℝ} {B : Set ℝ} (hB : B.Countable) (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b)) (hd : ∀ x ∈ Ioo a b, x ∉ B → HasDerivAt F (F' x) x)
    (hi : IntervalIntegrable F' volume a b) : ∫ x in a..b, F' x = F b - F a :=
  integral_eq_of_hasDerivAt_off_countable_of_le F F' hab hB hc (fun x hx => hd x hx.1 hx.2) hi

end Subst

/-! ## The hypotheses -/

/-- **The hypotheses of the area formula** (Proposition 13.3.5) for a continuous arm `f`:
the niche-boundary data `SigmaData` of Theorem 13.5.4, the density table (13.3) of a balanced
datum (Definition 13.3.1) in the form `E_D' = (1 - ρ_β) u_t` off a countable set
(Lemma 13.2.4(c)), `F > 0` on the core, and `f(0) = 1/s`. -/
structure SliceHyp (θ : ℝ) (f : ℝ → ℝ) (φ ψ a b : ℝ) (B : Set ℝ) : Prop where
  D : SigmaData θ f φ ψ a b
  hB : B.Countable
  hφψ : φ ≤ ψ
  hψχ : ψ ≤ θ - φ
  hED1 : ∀ t ∈ Ioo 0 θ, t ∉ B → HasDerivAt (ED1 θ f) ((1 - rhoB θ φ ψ f t) * cos t) t
  hED2 : ∀ t ∈ Ioo 0 θ, t ∉ B → HasDerivAt (ED2 θ f) ((1 - rhoB θ φ ψ f t) * sin t) t
  hF : ∀ t ∈ Icc φ (θ - φ), 0 < Fa θ f t
  hf0 : f 0 * sin θ = 1

namespace SliceHyp

variable {θ : ℝ} {f : ℝ → ℝ} {φ ψ a b : ℝ} {B : Set ℝ} (S : SliceHyp θ f φ ψ a b B)
include S

set_option linter.unusedSectionVars false

theorem hf : Continuous f := S.D.hf
theorem h0 : 0 < θ := S.D.h0
theorem hπ : θ < π := S.D.hπ
theorem hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi S.h0 S.hπ
theorem hφ : 0 < φ := S.D.hφ
theorem hφm : φ < θ / 2 := S.D.hφm
theorem χ_pos : 0 < θ - φ := by linarith [S.hφm, S.hφ]
theorem χ_lt : θ - φ < θ := by linarith [S.hφ]
theorem m_lt_χ : θ / 2 < θ - φ := by linarith [S.hφm]

/-! ### The density `ρ_β` -/

theorem rho_I {t : ℝ} (ht : t < φ) : rhoB θ φ ψ f t = 1 / 2 := by simp [rhoB, ht]

theorem rho_II {t : ℝ} (h1 : φ ≤ t) (h2 : t ≤ ψ) :
    rhoB θ φ ψ f t = (1 + Fa θ f t) / 2 := by
  simp [rhoB, not_lt.2 h1, h2]

theorem rho_III {t : ℝ} (h1 : ψ < t) (h2 : t ≤ θ - φ) : rhoB θ φ ψ f t = Fa θ f t := by
  simp [rhoB, not_lt.2 (S.hφψ.trans h1.le), not_le.2 h1, h2]

theorem rho_V {t : ℝ} (h1 : θ - φ < t) : rhoB θ φ ψ f t = 0 := by
  simp [rhoB, not_lt.2 (S.hφψ.trans (S.hψχ.trans h1.le)), not_le.2 (S.hψχ.trans_lt h1),
    not_le.2 h1]

theorem rho_nonneg (t : ℝ) : 0 ≤ rhoB θ φ ψ f t := by
  rcases lt_or_ge t φ with h | h
  · rw [S.rho_I h]; norm_num
  rcases le_or_gt t ψ with h' | h'
  · rw [S.rho_II h h']; linarith [S.hF t ⟨h, h'.trans S.hψχ⟩]
  rcases le_or_gt t (θ - φ) with h'' | h''
  · rw [S.rho_III h' h'']; exact (S.hF t ⟨h, h''⟩).le
  · rw [S.rho_V h'']

theorem rho_pos {t : ℝ} (ht : t ≤ θ - φ) : 0 < rhoB θ φ ψ f t := by
  rcases lt_or_ge t φ with h | h
  · rw [S.rho_I h]; norm_num
  rcases le_or_gt t ψ with h' | h'
  · rw [S.rho_II h h']; linarith [S.hF t ⟨h, h'.trans S.hψχ⟩]
  · rw [S.rho_III h' ht]; exact S.hF t ⟨h, ht⟩

theorem continuous_Fa' : Continuous (Fa θ f) := continuous_Fa S.hf

/-- `ρ_β w` is interval integrable on `[0, θ]` for continuous `w`. -/
theorem ii_rho_mul {w : ℝ → ℝ} (hw : Continuous w) :
    IntervalIntegrable (fun t => rhoB θ φ ψ f t * w t) volume 0 θ := by
  have hF := S.continuous_Fa'
  have h1 : IntervalIntegrable (fun t => rhoB θ φ ψ f t * w t) volume 0 φ :=
    intervalIntegrable_of_eqOn_Ioo (k := fun t => 1 / 2 * w t) S.hφ.le (by fun_prop)
      fun t ht => by rw [S.rho_I ht.2]
  have h2 : IntervalIntegrable (fun t => rhoB θ φ ψ f t * w t) volume φ ψ :=
    intervalIntegrable_of_eqOn_Ioo (k := fun t => (1 + Fa θ f t) / 2 * w t) S.hφψ
      (by fun_prop) fun t ht => by rw [S.rho_II ht.1.le ht.2.le]
  have h3 : IntervalIntegrable (fun t => rhoB θ φ ψ f t * w t) volume ψ (θ - φ) :=
    intervalIntegrable_of_eqOn_Ioo (k := fun t => Fa θ f t * w t) S.hψχ
      (by fun_prop) fun t ht => by rw [S.rho_III ht.1 ht.2.le]
  have h4 : IntervalIntegrable (fun t => rhoB θ φ ψ f t * w t) volume (θ - φ) θ :=
    intervalIntegrable_of_eqOn_Ioo (k := fun _ => 0) S.χ_lt.le
      (by fun_prop) fun t ht => by rw [S.rho_V ht.1, zero_mul]
  have := ((h1.trans h2).trans h3).trans h4
  exact this

theorem ii_rho_mul' {w : ℝ → ℝ} (hw : Continuous w) {x y : ℝ} (hx : x ∈ Icc 0 θ)
    (hy : y ∈ Icc 0 θ) : IntervalIntegrable (fun t => rhoB θ φ ψ f t * w t) volume x y :=
  (S.ii_rho_mul hw).mono_set (by
    rw [uIcc_of_le S.h0.le]
    exact uIcc_subset_Icc hx hy)

theorem ii_one_sub_rho_mul {w : ℝ → ℝ} (hw : Continuous w) {x y : ℝ} (hx : x ∈ Icc 0 θ)
    (hy : y ∈ Icc 0 θ) :
    IntervalIntegrable (fun t => (1 - rhoB θ φ ψ f t) * w t) volume x y := by
  have := (hw.intervalIntegrable x y).sub (S.ii_rho_mul' hw hx hy)
  refine this.congr fun t _ => ?_
  show w t - rhoB θ φ ψ f t * w t = _
  ring

theorem integrableOn_rho_mul {w : ℝ → ℝ} (hw : Continuous w) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ θ) :
    IntegrableOn (fun t => rhoB θ φ ψ f t * w t) (Icc x y) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
  exact S.ii_rho_mul' hw ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩

/-- **The balance law (13.3)** in integrated form: `ρ_β = (1 - ρ_β) 1_{[0,ψ]} + F 1_{[φ,θ-φ]}`. -/
theorem balance {w : ℝ → ℝ} (hw : Continuous w) :
    ∫ t in (0 : ℝ)..(θ - φ), rhoB θ φ ψ f t * w t =
      (∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * w t) + ∫ t in φ..(θ - φ), Fa θ f t * w t := by
  have hF := S.continuous_Fa'
  have hFw : Continuous fun t => Fa θ f t * w t := by fun_prop
  have m0 : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, S.h0.le⟩
  have mφ : φ ∈ Icc 0 θ := ⟨S.hφ.le, by linarith [S.hφm, S.h0]⟩
  have mψ : ψ ∈ Icc 0 θ := ⟨S.hφ.le.trans S.hφψ, S.hψχ.trans S.χ_lt.le⟩
  have mχ : θ - φ ∈ Icc 0 θ := ⟨S.χ_pos.le, S.χ_lt.le⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := φ) (S.ii_rho_mul' hw m0 mφ)
      (S.ii_rho_mul' hw mφ mχ),
    ← intervalIntegral.integral_add_adjacent_intervals (b := ψ) (S.ii_rho_mul' hw mφ mψ)
      (S.ii_rho_mul' hw mψ mχ),
    ← intervalIntegral.integral_add_adjacent_intervals (b := φ) (S.ii_one_sub_rho_mul hw m0 mφ)
      (S.ii_one_sub_rho_mul hw mφ mψ),
    ← intervalIntegral.integral_add_adjacent_intervals (b := ψ)
      (hFw.intervalIntegrable φ ψ) (hFw.intervalIntegrable ψ (θ - φ))]
  have e1 : ∫ t in (0 : ℝ)..φ, rhoB θ φ ψ f t * w t =
      ∫ t in (0 : ℝ)..φ, (1 - rhoB θ φ ψ f t) * w t :=
    integral_congr_Ioo S.hφ.le fun t ht => by rw [S.rho_I ht.2]; ring
  have e2 : ∫ t in φ..ψ, rhoB θ φ ψ f t * w t =
      ∫ t in φ..ψ, ((1 - rhoB θ φ ψ f t) * w t + Fa θ f t * w t) :=
    integral_congr_Ioo S.hφψ fun t ht => by rw [S.rho_II ht.1.le ht.2.le]; ring
  have e3 : ∫ t in ψ..(θ - φ), rhoB θ φ ψ f t * w t = ∫ t in ψ..(θ - φ), Fa θ f t * w t :=
    integral_congr_Ioo S.hψχ fun t ht => by rw [S.rho_III ht.1 ht.2.le]
  rw [e1, e2, e3, intervalIntegral.integral_add (S.ii_one_sub_rho_mul hw mφ mψ)
    (hFw.intervalIntegrable φ ψ)]
  ring

/-- `ρ_β = 0` after `θ - φ`. -/
theorem integral_rho_tail {w : ℝ → ℝ} :
    ∫ t in (θ - φ)..θ, rhoB θ φ ψ f t * w t = 0 := by
  rw [integral_congr_Ioo S.χ_lt.le (k := fun _ => 0) fun t ht => by rw [S.rho_V ht.1, zero_mul]]
  simp


/-! ### The outer arc `c_β` and the cap (Lemmas 13.2.4(a), 13.3.2, 13.3.3) -/

theorem Cb1_eq_ED1 (t : ℝ) : Cb1 θ f t = ED1 θ f t - sin t := by simp [ED1]

theorem Cb2_eq_ED2 (t : ℝ) : Cb2 θ f t = ED2 θ f t + cos t := by simp [ED2]

/-- `c_β' = ρ_β v_β` (Lemma 13.2.4(a)). -/
theorem hasDerivAt_Cb1 {t : ℝ} (ht : t ∈ Ioo 0 θ) (hB : t ∉ B) :
    HasDerivAt (Cb1 θ f) (-(rhoB θ φ ψ f t * cos t)) t := by
  have e : Cb1 θ f = fun t => ED1 θ f t - sin t := funext S.Cb1_eq_ED1
  rw [e]
  exact ((S.hED1 t ht hB).sub (hasDerivAt_sin t)).congr_deriv (by ring)

theorem hasDerivAt_Cb2 {t : ℝ} (ht : t ∈ Ioo 0 θ) (hB : t ∉ B) :
    HasDerivAt (Cb2 θ f) (-(rhoB θ φ ψ f t * sin t)) t := by
  have e : Cb2 θ f = fun t => ED2 θ f t + cos t := funext S.Cb2_eq_ED2
  rw [e]
  exact ((S.hED2 t ht hB).add (hasDerivAt_cos t)).congr_deriv (by ring)

theorem Cb2_zero : Cb2 θ f 0 = 1 := by simp [Cb2, Y2_zero]

theorem Cb2_self : Cb2 θ f θ = 0 := by
  rw [Cb2, Y2_self S.hf, sub_self, S.hf0, sub_self]

/-- `c_β` is at rest after `θ - φ`, so `c_β(θ - φ)` lies on the floor (Lemma 13.3.2). -/
theorem Cb2_χ : Cb2 θ f (θ - φ) = 0 := by
  have h := integral_eq_sub_off (F := Cb2 θ f) (F' := fun _ => 0) S.hB S.χ_lt.le
    (continuous_Cb2 S.hf).continuousOn (fun t ht hB => by
      have := S.hasDerivAt_Cb2 ⟨S.χ_pos.trans ht.1, ht.2⟩ hB
      rwa [S.rho_V ht.1, zero_mul, neg_zero] at this) intervalIntegrable_const
  rw [intervalIntegral.integral_zero, S.Cb2_self] at h
  linarith

theorem Cb2_sub {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ θ) :
    Cb2 θ f t - Cb2 θ f r = -∫ u in r..t, rhoB θ φ ψ f u * sin u := by
  rw [← intervalIntegral.integral_neg]
  exact (integral_eq_sub_off S.hB hrt (continuous_Cb2 S.hf).continuousOn
    (fun x hx hB => S.hasDerivAt_Cb2 ⟨hr.trans_lt hx.1, hx.2.trans_le ht⟩ hB)
    (S.ii_rho_mul' continuous_sin ⟨hr, hrt.trans ht⟩ ⟨hr.trans hrt, ht⟩).neg).symm

theorem Cb2_strictAnti : StrictAntiOn (Cb2 θ f) (Icc 0 (θ - φ)) := by
  intro r hr t ht hrt
  have hθ : t ≤ θ := ht.2.trans S.χ_lt.le
  have e := S.Cb2_sub hr.1 hrt.le hθ
  have : 0 < ∫ u in r..t, rhoB θ φ ψ f u * sin u :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (S.ii_rho_mul' continuous_sin ⟨hr.1, hrt.le.trans hθ⟩ ⟨hr.1.trans hrt.le, hθ⟩)
      (fun u hu => mul_pos (S.rho_pos (hu.2.le.trans ht.2))
        (sin_pos_of_pos_of_lt_pi (hr.1.trans_lt hu.1) (hu.2.trans_le hθ |>.trans S.hπ))) hrt
  linarith

/-- **The outer arc supports the cap** (Lemma 13.3.3): `B_t(c_β(r)) ≤ 0` for `t, r ∈ [0, θ]`. -/
theorem bval_Cb_le {t r : ℝ} (ht : t ∈ Icc 0 θ) (hr : r ∈ Icc 0 θ) :
    bval θ f t (Cb1 θ f r) (Cb2 θ f r) ≤ 0 := by
  set k := fun u => bval θ f t (Cb1 θ f u) (Cb2 θ f u)
  have hk : ∀ u ∈ Ioo 0 θ, u ∉ B → HasDerivAt k (rhoB θ φ ψ f u * sin (t - u)) u := fun u hu hB => by
    have h := ((S.hasDerivAt_Cb1 hu hB).sub_const (Y1 θ f t)).mul_const (sin t) |>.neg.add
      (((S.hasDerivAt_Cb2 hu hB).sub_const (Y2 θ f t)).mul_const (cos t))
    refine h.congr_deriv ?_
    rw [sin_sub]; ring
  have hkc : ContinuousOn k (Icc 0 θ) := by
    have := continuous_Cb1 (θ := θ) S.hf
    have := continuous_Cb2 (θ := θ) S.hf
    exact Continuous.continuousOn (by simp only [k, bval]; fun_prop)
  have hkt : k t = 0 := bval_Cb_self θ f t
  have hcs : Continuous fun u => sin (t - u) := by fun_prop
  rcases le_total r t with h | h
  · have e := integral_eq_sub_off (F := k) S.hB h (hkc.mono (Icc_subset_Icc hr.1 ht.2))
      (fun u hu hB => hk u ⟨hr.1.trans_lt hu.1, hu.2.trans_le ht.2⟩ hB)
      (S.ii_rho_mul' hcs hr ht)
    have : 0 ≤ ∫ u in r..t, rhoB θ φ ψ f u * sin (t - u) :=
      intervalIntegral.integral_nonneg h fun u hu => mul_nonneg (S.rho_nonneg u)
        (sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.2]) (by linarith [hu.1, hr.1, ht.2, S.hπ]))
    show k r ≤ 0
    linarith
  · have e := integral_eq_sub_off (F := k) S.hB h (hkc.mono (Icc_subset_Icc ht.1 hr.2))
      (fun u hu hB => hk u ⟨ht.1.trans_lt hu.1, hu.2.trans_le hr.2⟩ hB)
      (S.ii_rho_mul' hcs ht hr)
    have : ∫ u in t..r, rhoB θ φ ψ f u * sin (t - u) ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg h fun u hu => ?_
      have : sin (t - u) ≤ 0 := by
        rw [← neg_sub, sin_neg, neg_nonpos]
        exact sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1])
          (by linarith [hu.2, hr.2, ht.1, S.hπ])
      nlinarith [S.rho_nonneg u]
    show k r ≤ 0
    linarith

/-- The time at which `c_β` has height `y`. -/
def sig (θ : ℝ) (f : ℝ → ℝ) (φ y : ℝ) : ℝ := Function.invFunOn (Cb2 θ f) (Icc 0 (θ - φ)) y

/-- The left end of the slice of the cap at height `y`. -/
def capL (θ : ℝ) (f : ℝ → ℝ) (φ y : ℝ) : ℝ := Cb1 θ f (sig θ f φ y)

theorem image_Cb2 : Cb2 θ f '' Icc 0 (θ - φ) = Icc 0 1 := by
  rw [(continuous_Cb2 S.hf).continuousOn.image_Icc_of_antitoneOn S.χ_pos.le
    S.Cb2_strictAnti.antitoneOn, S.Cb2_χ, S.Cb2_zero]

theorem sig_spec {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    sig θ f φ y ∈ Icc 0 (θ - φ) ∧ Cb2 θ f (sig θ f φ y) = y := by
  rw [← S.image_Cb2] at hy
  exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩

theorem sig_pos {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < sig θ f φ y := by
  obtain ⟨h1, h2⟩ := S.sig_spec ⟨hy.1.le, hy.2.le⟩
  refine lt_of_le_of_ne h1.1 fun e => ?_
  rw [← e, S.Cb2_zero] at h2
  exact hy.2.ne h2.symm

/-- **The slices of the cap** (Lemma 13.3.3). -/
theorem inCap_iff {x y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    InCap θ f x y ↔ capL θ f φ y ≤ x ∧ x ≤ Mid θ f - capL θ f φ y := by
  obtain ⟨hr, hry⟩ := S.sig_spec ⟨hy.1.le, hy.2.le⟩
  set r := sig θ f φ y
  have hr0 := S.sig_pos hy
  have hrθ : r ∈ Icc 0 θ := ⟨hr.1, hr.2.trans S.χ_lt.le⟩
  have hsr : 0 < sin r := sin_pos_of_pos_of_lt_pi hr0 (hrθ.2.trans_lt S.hπ)
  have hb : ∀ x t, bval θ f t x y = bval θ f t (Cb1 θ f r) (Cb2 θ f r) - (x - Cb1 θ f r) * sin t :=
    fun x t => by rw [bval_sub θ f t x y (Cb1 θ f r) (Cb2 θ f r), hry, sub_self, zero_mul, add_zero]
  have key : ∀ x', (∀ t ∈ Icc 0 θ, bval θ f t x' y ≤ 0) ↔ capL θ f φ y ≤ x' := fun x' => by
    constructor
    · intro h
      have := h r hrθ
      rw [hb, bval_Cb_self, zero_sub] at this
      show Cb1 θ f r ≤ x'
      nlinarith
    · intro h t ht
      rw [hb]
      have := S.bval_Cb_le ht hrθ
      have := sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans S.hπ.le)
      have : Cb1 θ f r ≤ x' := h
      nlinarith
  have hmir : (∀ t ∈ Icc 0 θ, aval θ f t x y ≤ 0) ↔
      ∀ t ∈ Icc 0 θ, bval θ f t (Mid θ f - x) y ≤ 0 := by
    constructor
    · intro h t ht
      have := h (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rwa [aval_eq_bval S.hf, sub_sub_cancel] at this
    · intro h t ht
      rw [aval_eq_bval S.hf]
      exact h _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsplit : (∀ t ∈ Icc 0 θ, aval θ f t x y ≤ 0 ∧ bval θ f t x y ≤ 0) ↔
      (∀ t ∈ Icc 0 θ, aval θ f t x y ≤ 0) ∧ ∀ t ∈ Icc 0 θ, bval θ f t x y ≤ 0 :=
    ⟨fun h => ⟨fun t ht => (h t ht).1, fun t ht => (h t ht).2⟩,
      fun h t ht => ⟨h.1 t ht, h.2 t ht⟩⟩
  rw [InCap, hsplit, hmir, key, key]
  constructor
  · rintro ⟨-, -, h1, h2⟩; exact ⟨h2, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨hy.1.le, hy.2.le, by linarith, h1⟩


/-! ### The niche (Lemma 8.5.5) -/

open SigmaData in
/-- **The union of the wedges at height `y < H`** is the open interval between the two halves of
`Σ` (Lemma 8.5.5, "The region swept by the wedges"). -/
theorem wedgeSlice_eq_Ioo {y : ℝ} (hy : y ∈ Ico 0 (Q2 θ f (θ / 2))) :
    wedgeSlice θ f y = Ioo (σL θ f φ ψ y) (Mid θ f - σL θ f φ ψ y) := by
  have D := S.D
  have hL : σL θ f φ ψ y ∉ wedgeSlice θ f y := by
    rintro ⟨t, ht, hw⟩
    have := (D.ΓL_facts (D.σL_mem ⟨hy.1, hy.2.le⟩)).2.2 t ht
    simp only [pt_zero, pt_one] at this
    exact this hw
  have hR : Mid θ f - σL θ f φ ψ y ∉ wedgeSlice θ f y := fun h => hL (by
    simpa using mem_wedgeSlice_mirror S.hf h)
  have hT := isPreconnected_times (θ := θ) D.Q2_mono.monotoneOn (Q2_sub S.hs.ne' S.hf) y
  have hlt : σL θ f φ ψ y < Mid θ f - σL θ f φ ψ y := by have := D.σL_lt hy; linarith
  exact eq_Ioo_of_mem_closure (isPreconnected_wedgeSlice S.h0 S.hπ S.hf hy.1 hT) hlt hL hR
    (D.σL_mem_closure hy) (mem_closure_wedgeSlice_mirror S.hf (D.σL_mem_closure hy))

/-- No wedge reaches the height `H = q₂(θ/2)`: every wedge lies below its apex (Lemma 13.2.6). -/
theorem wedgeSlice_empty {y : ℝ} (hy : Q2 θ f (θ / 2) ≤ y) : wedgeSlice θ f y = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, ht, hw⟩ =>
    absurd (lt_Q2_of_inWedge S.h0 S.hπ ht hw) (not_lt.2 ((S.D.Q2_le_top ht).trans hy))

/-- **The slices of the sofa**: the slice of the cap minus the union of the wedges. -/
theorem slice_eq {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    {x : ℝ | !₂[x, y] ∈ sofaOfArm θ f} =
      Icc (capL θ f φ y) (Mid θ f - capL θ f φ y) \ wedgeSlice θ f y := by
  ext x
  have h := mem_sofaOfArm_iff' S.h0 S.hs.ne' S.hf (pt x y)
  simp only [pt_zero, pt_one] at h
  change pt x y ∈ sofaOfArm θ f ↔ _
  rw [h, S.inCap_iff hy]
  simp only [wedgeSlice, Set.mem_sdiff, mem_Icc, Set.mem_ofPred_eq, not_exists, not_and]

/-! ### Bounds on the slices -/

theorem H_pos : 0 < Q2 θ f (θ / 2) := S.D.ED2_pos.trans S.D.ED2_lt_top

theorem H_le_one : Q2 θ f (θ / 2) ≤ 1 := (S.D.boxQ (θ / 2) ⟨le_rfl, S.m_lt_χ.le⟩).2

theorem a_le_σL {y : ℝ} (hy : y ∈ Icc 0 (Q2 θ f (θ / 2))) : a ≤ SigmaData.σL θ f φ ψ y := by
  have := (S.D.ΓL_facts (S.D.σL_mem hy)).1
  simp only [pt_zero] at this
  exact this.1

theorem a_le_b : a ≤ b := by
  have := (S.D.ΓL_facts (S.D.σL_mem ⟨le_rfl, S.H_pos.le⟩)).1
  simp only [pt_zero] at this
  exact this.1.trans this.2

theorem capL_le_a {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : capL θ f φ y ≤ a :=
  ((S.inCap_iff hy).1 (S.D.rect a ⟨le_rfl, S.a_le_b⟩ y ⟨hy.1.le, hy.2.le⟩)).1

theorem a_le_half : a ≤ Mid θ f / 2 := by linarith [S.a_le_b, S.D.rect_mid]

theorem volume_Icc_sdiff_Ioo {c d e g : ℝ} (hce : c ≤ e) (heg : e ≤ g) (hgd : g ≤ d) :
    volume (Icc c d \ Ioo e g) = ENNReal.ofReal ((d - c) - (g - e)) := by
  rw [measure_sdiff (Ioo_subset_Icc_self.trans (Icc_subset_Icc hce hgd))
    measurableSet_Ioo.nullMeasurableSet measure_Ioo_lt_top.ne, Real.volume_Icc, Real.volume_Ioo,
    ← ENNReal.ofReal_sub (d - c) (by linarith : (0 : ℝ) ≤ g - e)]

/-- The length of the slice of the sofa at height `y`. -/
def len (θ : ℝ) (f : ℝ → ℝ) (φ ψ y : ℝ) : ℝ :=
  2 * (Mid θ f / 2 - capL θ f φ y) -
    2 * (Ico 0 (Q2 θ f (θ / 2))).indicator (fun y => Mid θ f / 2 - SigmaData.σL θ f φ ψ y) y

theorem slice_volume {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    volume {x : ℝ | !₂[x, y] ∈ sofaOfArm θ f} = ENNReal.ofReal (len θ f φ ψ y) := by
  rw [S.slice_eq hy, len]
  have hc := S.capL_le_a hy
  by_cases hH : y < Q2 θ f (θ / 2)
  · have hy' : y ∈ Ico 0 (Q2 θ f (θ / 2)) := ⟨hy.1.le, hH⟩
    rw [S.wedgeSlice_eq_Ioo hy', indicator_of_mem hy']
    have h1 := S.a_le_σL ⟨hy.1.le, hH.le⟩
    have h2 := S.D.σL_lt hy'
    rw [S.volume_Icc_sdiff_Ioo (by linarith) (by linarith) (by linarith)]
    congr 1; ring
  · rw [S.wedgeSlice_empty (not_lt.1 hH), sdiff_empty, Real.volume_Icc,
      indicator_of_notMem (fun h => hH h.2)]
    congr 1; ring

theorem len_nonneg {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : 0 ≤ len θ f φ ψ y := by
  have hc := S.capL_le_a hy
  have := S.a_le_half
  rw [len]
  by_cases hH : y < Q2 θ f (θ / 2)
  · rw [indicator_of_mem (show y ∈ Ico 0 (Q2 θ f (θ / 2)) from ⟨hy.1.le, hH⟩)]
    have := S.a_le_σL ⟨hy.1.le, hH.le⟩
    linarith
  · rw [indicator_of_notMem (fun h => hH h.2)]
    linarith

/-! ### The substitutions -/

theorem cap_integral :
    IntegrableOn (fun y => Mid θ f / 2 - capL θ f φ y) (Icc 0 1) ∧
      ∫ y in Icc (0 : ℝ) 1, (Mid θ f / 2 - capL θ f φ y) =
        ∫ t in (0 : ℝ)..(θ - φ), rhoB θ φ ψ f t * sin t * (Mid θ f / 2 - Cb1 θ f t) := by
  have h := integral_subst_anti (h := Cb2 θ f) (h' := fun t => -(rhoB θ φ ψ f t * sin t))
    (g := fun t => Mid θ f / 2 - Cb1 θ f t) S.hB S.χ_pos.le (continuous_Cb2 S.hf).continuousOn
    (fun x hx hB => S.hasDerivAt_Cb2 ⟨hx.1, hx.2.trans S.χ_lt⟩ hB) S.Cb2_strictAnti
    (Continuous.continuousOn (by have := continuous_Cb1 (θ := θ) S.hf; fun_prop))
    (S.integrableOn_rho_mul continuous_sin le_rfl S.χ_pos.le S.χ_lt.le).neg
  rw [S.Cb2_χ, S.Cb2_zero] at h
  simp only [neg_neg] at h
  exact h

open SigmaData in
theorem tail_integral :
    IntegrableOn (fun y => Mid θ f / 2 - ED1 θ f (xD θ f ψ y)) (Icc 0 (ED2 θ f ψ)) ∧
      ∫ y in Icc (0 : ℝ) (ED2 θ f ψ), (Mid θ f / 2 - ED1 θ f (xD θ f ψ y)) =
        ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t * (Mid θ f / 2 - ED1 θ f t) := by
  have hψ : ψ < θ := S.D.hψθ
  have hi : IntegrableOn (fun t => (1 - rhoB θ φ ψ f t) * sin t) (Icc 0 ψ) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le
      S.D.hψ.le]
    exact S.ii_one_sub_rho_mul continuous_sin ⟨le_rfl, S.h0.le⟩ ⟨S.D.hψ.le, hψ.le⟩
  have h := integral_subst_mono (h := ED2 θ f) (h' := fun t => (1 - rhoB θ φ ψ f t) * sin t)
    (g := fun t => Mid θ f / 2 - ED1 θ f t) S.hB S.D.hψ.le (continuous_ED2 S.hf).continuousOn
    (fun x hx hB => S.hED2 x ⟨hx.1, hx.2.trans hψ⟩ hB) S.D.ED2_mono
    (Continuous.continuousOn (by have := continuous_ED1 (θ := θ) S.hf; fun_prop)) hi
  rw [ED2_zero_gen] at h
  exact h

open SigmaData in
theorem core_integral :
    IntegrableOn (fun y => Mid θ f / 2 - Q1 θ f (xQ θ f φ y))
        (Icc (ED2 θ f ψ) (Q2 θ f (θ / 2))) ∧
      ∫ y in Icc (ED2 θ f ψ) (Q2 θ f (θ / 2)), (Mid θ f / 2 - Q1 θ f (xQ θ f φ y)) =
        ∫ t in (θ / 2)..(θ - φ),
          -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t) := by
  have hQ := continuous_Q2 (θ := θ) S.hf
  have h := integral_subst_anti (B := ∅) (h := Q2 θ f)
    (h' := fun t => Ga θ f t * sin (θ - t) - Fa θ f t * sin t)
    (g := fun t => Mid θ f / 2 - Q1 θ f t) countable_empty S.m_lt_χ.le hQ.continuousOn
    (fun x _ _ => hasDerivAt_Q2 S.hs.ne' S.hf x)
    (S.D.Q2_anti.mono (Icc_subset_Icc le_rfl S.χ_lt.le))
    (Continuous.continuousOn (by have := continuous_Q1 (θ := θ) S.hf; fun_prop))
    (Continuous.integrableOn_Icc (by
      have := continuous_Ga (θ := θ) S.hf; have := continuous_Fa (θ := θ) S.hf; fun_prop))
  rw [← S.D.junction2] at h
  exact h

open SigmaData in
theorem niche_integral :
    IntegrableOn (fun y => Mid θ f / 2 - σL θ f φ ψ y) (Icc 0 (Q2 θ f (θ / 2))) ∧
      ∫ y in Icc (0 : ℝ) (Q2 θ f (θ / 2)), (Mid θ f / 2 - σL θ f φ ψ y) =
        (∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t * (Mid θ f / 2 - ED1 θ f t)) +
        ∫ t in (θ / 2)..(θ - φ),
          -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t) := by
  obtain ⟨hTi, hTv⟩ := S.tail_integral
  obtain ⟨hCi, hCv⟩ := S.core_integral
  set E := ED2 θ f ψ
  set H := Q2 θ f (θ / 2)
  set g := fun y => Mid θ f / 2 - σL θ f φ ψ y
  have hgT : EqOn (fun y => Mid θ f / 2 - ED1 θ f (xD θ f ψ y)) g (Icc 0 E) := fun y hy => by
    simp only [g, σL]; rw [if_pos (show y ≤ ED2 θ f ψ from hy.2)]
  have hgC : EqOn (fun y => Mid θ f / 2 - Q1 θ f (xQ θ f φ y)) g (Ioc E H) := fun y hy => by
    simp only [g, σL]; rw [if_neg (not_le.2 (show ED2 θ f ψ < y from hy.1))]
  have hgTi : IntegrableOn g (Icc 0 E) := hTi.congr_fun hgT measurableSet_Icc
  have hgCi : IntegrableOn g (Ioc E H) :=
    (hCi.mono_set Ioc_subset_Icc_self).congr_fun hgC measurableSet_Ioc
  have hdisj : Disjoint (Icc 0 E) (Ioc E H) :=
    Set.disjoint_left.2 fun x h1 h2 => not_lt.2 h1.2 h2.1
  have hunion := Icc_union_Ioc_eq_Icc S.D.ED2_pos.le S.D.ED2_lt_top.le
  refine ⟨by rw [← hunion]; exact hgTi.union hgCi, ?_⟩
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hgTi hgCi,
    setIntegral_congr_fun measurableSet_Icc hgT.symm,
    setIntegral_congr_fun measurableSet_Ioc hgC.symm, ← integral_Icc_eq_integral_Ioc, hTv, hCv]

theorem integrableOn_len : IntegrableOn (len θ f φ ψ) (Ioo 0 1) := by
  have hc := (S.cap_integral.1.mono_set Ioo_subset_Icc_self).const_mul 2
  have hn := S.niche_integral.1
  have hind : IntegrableOn ((Ico 0 (Q2 θ f (θ / 2))).indicator
      (fun y => Mid θ f / 2 - SigmaData.σL θ f φ ψ y)) (Ioo 0 1) :=
    ((integrable_indicator_iff measurableSet_Ico).2 (hn.mono_set Ico_subset_Icc_self)).integrableOn
  exact hc.sub (hind.const_mul 2)

theorem integral_len :
    ∫ y in Ioo (0 : ℝ) 1, len θ f φ ψ y =
      2 * (∫ t in (0 : ℝ)..(θ - φ), rhoB θ φ ψ f t * sin t * (Mid θ f / 2 - Cb1 θ f t)) -
      2 * ((∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t * (Mid θ f / 2 - ED1 θ f t)) +
        ∫ t in (θ / 2)..(θ - φ),
          -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t)) := by
  obtain ⟨hci, hcv⟩ := S.cap_integral
  obtain ⟨hni, hnv⟩ := S.niche_integral
  have hind : IntegrableOn ((Ico 0 (Q2 θ f (θ / 2))).indicator
      (fun y => Mid θ f / 2 - SigmaData.σL θ f φ ψ y)) (Ioo 0 1) :=
    ((integrable_indicator_iff measurableSet_Ico).2 (hni.mono_set Ico_subset_Icc_self)).integrableOn
  have e : Ioo (0 : ℝ) 1 ∩ Ico 0 (Q2 θ f (θ / 2)) = Ioo 0 (Q2 θ f (θ / 2)) := by
    ext y
    simp only [mem_inter_iff, mem_Ioo, mem_Ico]
    constructor
    · rintro ⟨⟨h1, -⟩, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans_le S.H_le_one⟩, h1.le, h2⟩
  simp only [len]
  rw [integral_sub ((hci.mono_set Ioo_subset_Icc_self).const_mul 2) (hind.const_mul 2),
    integral_const_mul, integral_const_mul, setIntegral_indicator measurableSet_Ico, e,
    ← integral_Icc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo, hcv, hnv]

/-- **Cavalieri**: the area as an integral of slice lengths. -/
theorem volume_eq_integral_len :
    volume (sofaOfArm θ f) = ENNReal.ofReal (∫ y in Ioo (0 : ℝ) 1, len θ f φ ψ y) := by
  rw [OnePhase.volume_eq_lintegral_horiz (isClosed_sofaOfArm θ f).measurableSet]
  have hae : (fun y => volume {x : ℝ | !₂[x, y] ∈ sofaOfArm θ f}) =ᵐ[volume]
      (Ioo (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (len θ f φ ψ y)) := by
    filter_upwards [ae_ne_real 0, ae_ne_real 1] with y hy0 hy1
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hy, S.slice_volume hy]
    · rw [indicator_of_notMem hy]
      have : {x : ℝ | !₂[x, y] ∈ sofaOfArm θ f} = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        have := ((mem_sofaOfArm_iff' S.h0 S.hs.ne' S.hf (pt x y)).1 hx).1
        simp only [pt_zero, pt_one] at this
        exact hy ⟨lt_of_le_of_ne this.1 (Ne.symm hy0), lt_of_le_of_ne this.2.1 hy1⟩
      rw [this, measure_empty]
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal S.integrableOn_len
      ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun y hy =>
        S.len_nonneg hy))]


/-! ### The area identity (the area paragraph of Proposition 13.3.5)

The paper groups the boundary terms traced at the same time and measures them from `q(t)`.
In slice form this is an integration by parts in each of the three slice integrals, which
splits each of them into half of the symmetric form `(z - O) × z'` (`O = (x₀, 0)`) and a boundary
term; the boundary terms cancel at the junction `E_D(ψ) = q(θ - φ)` up to the half-width.
Writing `z - O = (z - q) + (q - O)`, the outer arc contributes `ρ_β (1 + w)`, where
`w = (q - O) · u_β` is `wq` (the outer contact is at distance one from the inner wall), the tail
contributes `-(1 - ρ_β) w` (it lies on the inner wall), and the core contributes `F w` after
symmetrization (Lemma 13.2.4(e)).  The balance law (13.3) cancels the `w` terms and leaves
`ρ_β` and the half-width `ℓ = ∫ ρ_β cos t` of Lemma 13.3.2. -/

/-- The coordinate `(q - O) · u_β = -(q₁ - x₀) sin t + q₂ cos t` of the inner corner. -/
def wq (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(Q1 θ f t - Mid θ f / 2) * sin t + Q2 θ f t * cos t

theorem continuous_wq : Continuous (wq θ f) := by
  have := continuous_Q1 (θ := θ) S.hf
  have := continuous_Q2 (θ := θ) S.hf
  unfold wq; fun_prop

/-- The outer contact is at distance one from the inner wall: `(c_β - q) · u_β = 1`. -/
theorem cb_id (t : ℝ) :
    -(Cb1 θ f t - Mid θ f / 2) * sin t + Cb2 θ f t * cos t = 1 + wq θ f t := by
  simp only [wq, Cb1, Q1, Cb2, Q2]
  linear_combination sin_sq_add_cos_sq t

/-- The tail lies on the inner wall: `(E_D - q) · u_β = 0`. -/
theorem ed_id (t : ℝ) :
    (ED1 θ f t - Mid θ f / 2) * sin t - ED2 θ f t * cos t = -wq θ f t := by
  simp only [wq, ED1, ED2, Cb1, Q1, Cb2, Q2]; ring

theorem wq_sub (t : ℝ) :
    wq θ f (θ - t) = (Q1 θ f t - Mid θ f / 2) * sin (θ - t) + Q2 θ f t * cos (θ - t) := by
  simp only [wq, Q1_sub S.hs.ne' S.hf, Q2_sub S.hs.ne' S.hf]; ring

/-- Symmetrization of the core: `∫_{θ/2}^{θ-φ} (k(t) + k(θ - t)) = ∫_φ^{θ-φ} k`. -/
theorem sym_sum {k : ℝ → ℝ} (hk : Continuous k) :
    ∫ t in (θ / 2)..(θ - φ), (k t + k (θ - t)) = ∫ t in φ..(θ - φ), k t := by
  have hk' : Continuous fun t => k (θ - t) := hk.comp (continuous_const.sub continuous_id)
  rw [intervalIntegral.integral_add (hk.intervalIntegrable _ _) (hk'.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left (fun t => k t) θ, sub_sub_cancel,
    show θ - θ / 2 = θ / 2 by ring, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hk.intervalIntegrable _ _)
      (hk.intervalIntegrable _ _)]

theorem mem0 : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, S.h0.le⟩
theorem memχ : θ - φ ∈ Icc 0 θ := ⟨S.χ_pos.le, S.χ_lt.le⟩
theorem memψ : ψ ∈ Icc 0 θ := ⟨S.D.hψ.le, S.D.hψθ.le⟩

/-- The cap integral by parts. -/
theorem A_eq :
    ∫ t in (0 : ℝ)..(θ - φ), rhoB θ φ ψ f t * sin t * (Mid θ f / 2 - Cb1 θ f t) =
      1 / 2 * (∫ t in (0 : ℝ)..(θ - φ), rhoB θ φ ψ f t * 1) +
      1 / 2 * (∫ t in (0 : ℝ)..(θ - φ), rhoB θ φ ψ f t * wq θ f t) +
      1 / 2 * (Mid θ f / 2 - Cb1 θ f 0) := by
  have hC1 := continuous_Cb1 (θ := θ) S.hf
  have hC2 := continuous_Cb2 (θ := θ) S.hf
  set kA := fun t => -(cos t * Cb2 θ f t) - (Cb1 θ f t - Mid θ f / 2) * sin t
  have hkA : Continuous kA := by simp only [kA]; fun_prop
  have hΦ := integral_eq_sub_off (F := fun t => (Cb1 θ f t - Mid θ f / 2) * Cb2 θ f t)
    (F' := fun t => rhoB θ φ ψ f t * kA t) S.hB S.χ_pos.le (by fun_prop)
    (fun x hx hB => (((S.hasDerivAt_Cb1 ⟨hx.1, hx.2.trans S.χ_lt⟩ hB).sub_const
      (Mid θ f / 2)).mul (S.hasDerivAt_Cb2 ⟨hx.1, hx.2.trans S.χ_lt⟩ hB)).congr_deriv
        (by simp only [kA]; ring))
    (S.ii_rho_mul' hkA S.mem0 S.memχ)
  simp only [S.Cb2_χ, S.Cb2_zero] at hΦ
  have e : ∫ t in (0 : ℝ)..(θ - φ), rhoB θ φ ψ f t * sin t * (Mid θ f / 2 - Cb1 θ f t) =
      ∫ t in (0 : ℝ)..(θ - φ), (1 / 2 * (rhoB θ φ ψ f t * 1) +
        1 / 2 * (rhoB θ φ ψ f t * wq θ f t) + 1 / 2 * (rhoB θ φ ψ f t * kA t)) :=
    intervalIntegral.integral_congr fun t _ => by
      simp only [kA]; linear_combination (rhoB θ φ ψ f t / 2) * S.cb_id t
  rw [e, intervalIntegral.integral_add (((S.ii_rho_mul' continuous_const S.mem0 S.memχ).const_mul
      _).add ((S.ii_rho_mul' S.continuous_wq S.mem0 S.memχ).const_mul _))
      ((S.ii_rho_mul' hkA S.mem0 S.memχ).const_mul _),
    intervalIntegral.integral_add ((S.ii_rho_mul' continuous_const S.mem0 S.memχ).const_mul _)
      ((S.ii_rho_mul' S.continuous_wq S.mem0 S.memχ).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hΦ]
  ring

/-- The tail integral by parts. -/
theorem B_eq :
    ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t * (Mid θ f / 2 - ED1 θ f t) =
      1 / 2 * (∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * wq θ f t) -
      1 / 2 * ((ED1 θ f ψ - Mid θ f / 2) * ED2 θ f ψ) := by
  have hE1 := continuous_ED1 (θ := θ) S.hf
  have hE2 := continuous_ED2 (θ := θ) S.hf
  set kB := fun t => cos t * ED2 θ f t + (ED1 θ f t - Mid θ f / 2) * sin t
  have hkB : Continuous kB := by simp only [kB]; fun_prop
  have hΨ := integral_eq_sub_off (F := fun t => (ED1 θ f t - Mid θ f / 2) * ED2 θ f t)
    (F' := fun t => (1 - rhoB θ φ ψ f t) * kB t) S.hB S.D.hψ.le (by fun_prop)
    (fun x hx hB => (((S.hED1 x ⟨hx.1, hx.2.trans S.D.hψθ⟩ hB).sub_const
      (Mid θ f / 2)).mul (S.hED2 x ⟨hx.1, hx.2.trans S.D.hψθ⟩ hB)).congr_deriv
        (by simp only [kB]; ring))
    (S.ii_one_sub_rho_mul hkB S.mem0 S.memψ)
  simp only [ED2_zero_gen, mul_zero, sub_zero] at hΨ
  have e : ∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t * (Mid θ f / 2 - ED1 θ f t) =
      ∫ t in (0 : ℝ)..ψ, (1 / 2 * ((1 - rhoB θ φ ψ f t) * wq θ f t) -
        1 / 2 * ((1 - rhoB θ φ ψ f t) * kB t)) :=
    intervalIntegral.integral_congr fun t _ => by
      simp only [kB]; linear_combination (-(1 - rhoB θ φ ψ f t) / 2) * S.ed_id t
  rw [e, intervalIntegral.integral_sub
      ((S.ii_one_sub_rho_mul S.continuous_wq S.mem0 S.memψ).const_mul _)
      ((S.ii_one_sub_rho_mul hkB S.mem0 S.memψ).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hΨ]

/-- The core integral by parts, symmetrized. -/
theorem C_eq :
    ∫ t in (θ / 2)..(θ - φ),
        -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t) =
      1 / 2 * (∫ t in φ..(θ - φ), Fa θ f t * wq θ f t) +
      1 / 2 * ((Q1 θ f (θ - φ) - Mid θ f / 2) * Q2 θ f (θ - φ)) := by
  have hQ1 := continuous_Q1 (θ := θ) S.hf
  have hQ2 := continuous_Q2 (θ := θ) S.hf
  have hF := continuous_Fa (θ := θ) S.hf
  have hG := continuous_Ga (θ := θ) S.hf
  have hw := S.continuous_wq
  set kL := fun t => (-(Ga θ f t * cos (θ - t)) - Fa θ f t * cos t) * Q2 θ f t +
    (Q1 θ f t - Mid θ f / 2) * (Ga θ f t * sin (θ - t) - Fa θ f t * sin t)
  have hkL : Continuous kL := by simp only [kL]; fun_prop
  have hΛ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (Q1 θ f t - Mid θ f / 2) * Q2 θ f t) (f' := kL)
    (fun x _ => (((hasDerivAt_Q1 S.hs.ne' S.hf x).sub_const (Mid θ f / 2)).mul
      (hasDerivAt_Q2 S.hs.ne' S.hf x)).congr_deriv (by simp only [kL]))
    (hkL.intervalIntegrable (θ / 2) (θ - φ))
  simp only [S.D.Q1_half, sub_self, zero_mul, sub_zero] at hΛ
  have hk : Continuous fun t => Fa θ f t * wq θ f t := by fun_prop
  have e : ∫ t in (θ / 2)..(θ - φ),
        -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t) =
      ∫ t in (θ / 2)..(θ - φ), (1 / 2 * (Fa θ f t * wq θ f t + Fa θ f (θ - t) * wq θ f (θ - t)) +
        1 / 2 * kL t) :=
    intervalIntegral.integral_congr fun t _ => by
      rw [S.wq_sub t, ← Ga_eq]; simp only [kL, wq]; ring
  have hk' : Continuous fun t => Fa θ f (θ - t) * wq θ f (θ - t) :=
    hk.comp (continuous_const.sub continuous_id)
  rw [e, intervalIntegral.integral_add
      (((hk.intervalIntegrable _ _).add (hk'.intervalIntegrable _ _)).const_mul _)
      ((hkL.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    S.sym_sum (k := fun t => Fa θ f t * wq θ f t) hk, hΛ]

/-- **The half-width** (Lemma 13.3.2): `ℓ = x₀ - c_β₁(0) = ∫ ρ_β cos t`. -/
theorem ell_eq : Mid θ f / 2 - Cb1 θ f 0 = ∫ t in (0 : ℝ)..(θ - φ), rhoB θ φ ψ f t * cos t := by
  have hF := continuous_Fa (θ := θ) S.hf
  have hG := continuous_Ga (θ := θ) S.hf
  have hE := integral_eq_sub_off (F := ED1 θ f) (F' := fun t => (1 - rhoB θ φ ψ f t) * cos t)
    S.hB S.D.hψ.le (continuous_ED1 S.hf).continuousOn
    (fun x hx hB => S.hED1 x ⟨hx.1, hx.2.trans S.D.hψθ⟩ hB)
    (S.ii_one_sub_rho_mul continuous_cos S.mem0 S.memψ)
  have hQ := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Q1 θ f)
    (f' := fun t => -(Ga θ f t * cos (θ - t)) - Fa θ f t * cos t)
    (fun x _ => hasDerivAt_Q1 S.hs.ne' S.hf x)
    ((by fun_prop : Continuous fun t => -(Ga θ f t * cos (θ - t)) - Fa θ f t * cos t).intervalIntegrable
      (θ / 2) (θ - φ))
  have hj : Continuous fun t => Fa θ f t * cos t := by fun_prop
  have hs := S.sym_sum hj
  have e : ∫ t in (θ / 2)..(θ - φ), (-(Ga θ f t * cos (θ - t)) - Fa θ f t * cos t) =
      -∫ t in (θ / 2)..(θ - φ), (Fa θ f t * cos t + Fa θ f (θ - t) * cos (θ - t)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ => by rw [← Ga_eq]; ring
  rw [e, hs] at hQ
  have hb := S.balance continuous_cos
  have h0 : Cb1 θ f 0 = ED1 θ f 0 := by rw [S.Cb1_eq_ED1, sin_zero, sub_zero]
  rw [S.D.Q1_half, ← S.D.junction1] at hQ
  linarith

/-- **The area identity**: the slice integrals give `∫_0^θ ρ_β (1 + cos t)`. -/
theorem area_identity :
    2 * (∫ t in (0 : ℝ)..(θ - φ), rhoB θ φ ψ f t * sin t * (Mid θ f / 2 - Cb1 θ f t)) -
      2 * ((∫ t in (0 : ℝ)..ψ, (1 - rhoB θ φ ψ f t) * sin t * (Mid θ f / 2 - ED1 θ f t)) +
        ∫ t in (θ / 2)..(θ - φ),
          -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t)) =
      ∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * (1 + cos t) := by
  rw [S.A_eq, S.B_eq, S.C_eq, ← S.D.junction1, ← S.D.junction2]
  have hb := S.balance S.continuous_wq
  have hl := S.ell_eq
  have h1 : Continuous fun t : ℝ => 1 + cos t := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := θ - φ)
      (S.ii_rho_mul' h1 S.mem0 S.memχ) (S.ii_rho_mul' h1 S.memχ ⟨S.h0.le, le_rfl⟩),
    S.integral_rho_tail, add_zero]
  have e : ∫ t in (0 : ℝ)..(θ - φ), rhoB θ φ ψ f t * (1 + cos t) =
      (∫ t in (0 : ℝ)..(θ - φ), rhoB θ φ ψ f t * 1) +
        ∫ t in (0 : ℝ)..(θ - φ), rhoB θ φ ψ f t * cos t := by
    rw [← intervalIntegral.integral_add (S.ii_rho_mul' continuous_const S.mem0 S.memχ)
      (S.ii_rho_mul' continuous_cos S.mem0 S.memχ)]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [e]
  linarith

/-- **The area formula (13.4)** (Proposition 13.3.5): `|sofaOfArm θ f| = ∫_0^θ ρ_β (1 + cos t)`. -/
theorem volume_eq :
    volume (sofaOfArm θ f) = ENNReal.ofReal (∫ t in (0 : ℝ)..θ, rhoB θ φ ψ f t * (1 + cos t)) := by
  rw [S.volume_eq_integral_len, S.integral_len, S.area_identity]

end SliceHyp

end AngledSofa.ObtuseMono
