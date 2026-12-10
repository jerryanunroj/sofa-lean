import SofaProof.FiveSofa.SliceAssembly

/-!
# Connectedness of a sofa from its niche boundary (Proposition 13.3.5 with Lemma 8.5.5)

For `0 < θ < π` and a continuous arm length `f`, let the niche boundary be
`Σ = E_D|[0, ψ] ∪ q|[φ, θ - φ] ∪ E_B|[θ - ψ, θ]` (introduced after Definition 13.3.1).  `SigmaData` collects the
geometric facts about `Σ` that the proof of Theorem 13.5.4 establishes, phrased with the
curves of `Frame.lean`:

* the junction `E_D(ψ) = q(θ - φ)` (the balanced datum, Definition 13.3.1);
* the heights: the tail rises strictly from the floor, tangentially at `t = 0` (its radius
  is `1/2` on phase I), and the apex height `q₂` rises strictly up to the midpoint `θ / 2`
  (Section 16.5, "The swept niche"; the "Height" part of Lemma 13.3.6);
* the tail lies strictly below the apex at the same time (`q - E_D = s G v_β` with `G > 0`);
* (N2) for the left half of `Σ` (the right half is its mirror image);
* the common rectangle `[a, b] × [0, 1]` of the cap, symmetric about the axis, contains `Σ`
  (Lemma 13.3.4 and Lemma 13.3.6);
* the left half of `Σ` lies strictly to the left of the axis below the top
  (Lemma 13.3.6 for the tail, simplicity (N1) for the core).

`SigmaData.isConnected` derives that `sofaOfArm θ f` is connected, by `isConnected_of_sweep`:
the two halves of `Σ` are the arcs `Γ_L`, `Γ_R`, and every point of `Σ` at height `y` is an end
of the slice at height `y` of a nearby wedge (the proof of Lemma 8.5.5).
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set Filter Topology

variable {θ : ℝ} {f : ℝ → ℝ}

theorem ED2_zero_gen (θ : ℝ) (f : ℝ → ℝ) : ED2 θ f 0 = 0 := by simp [ED2, Cb2, Y2_zero]

theorem mem_wedgeSlice_mirror (hf : Continuous f) {x y : ℝ} (h : x ∈ wedgeSlice θ f y) :
    Mid θ f - x ∈ wedgeSlice θ f y := by
  obtain ⟨t, ht, hw⟩ := h
  exact ⟨θ - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, (inWedge_mirror hf t x y).mp hw⟩

theorem mem_closure_wedgeSlice_mirror (hf : Continuous f) {x y : ℝ}
    (h : x ∈ closure (wedgeSlice θ f y)) : Mid θ f - x ∈ closure (wedgeSlice θ f y) :=
  map_mem_closure (continuous_const.sub continuous_id) h fun _ hz => mem_wedgeSlice_mirror hf hz

/-- The facts about the niche boundary `Σ` used to prove connectedness (see the module
docstring). -/
structure SigmaData (θ : ℝ) (f : ℝ → ℝ) (φ ψ a b : ℝ) : Prop where
  hf : Continuous f
  h0 : 0 < θ
  hπ : θ < π
  hφ : 0 < φ
  hφm : φ < θ / 2
  hψ : 0 < ψ
  hψθ : ψ < θ
  junction1 : ED1 θ f ψ = Q1 θ f (θ - φ)
  junction2 : ED2 θ f ψ = Q2 θ f (θ - φ)
  ED2_mono : StrictMonoOn (ED2 θ f) (Icc 0 ψ)
  Q2_mono : StrictMonoOn (Q2 θ f) (Icc 0 (θ / 2))
  ED2_deriv : HasDerivWithinAt (ED2 θ f) 0 (Ici 0) 0
  ED_below : ∀ x ∈ Ioo 0 ψ, ED2 θ f x < Q2 θ f x
  clearD : ∀ x ∈ Icc 0 ψ, ∀ t ∈ Icc 0 θ, ¬ InWedge θ f t (ED1 θ f x) (ED2 θ f x)
  clearQ : ∀ x ∈ Icc (θ / 2) (θ - φ), ∀ t ∈ Icc 0 θ, ¬ InWedge θ f t (Q1 θ f x) (Q2 θ f x)
  rect : ∀ x ∈ Icc a b, ∀ y ∈ Icc (0 : ℝ) 1, InCap θ f x y
  rect_mid : a + b = Mid θ f
  boxD : ∀ x ∈ Icc 0 ψ, ED1 θ f x ∈ Icc a b ∧ ED2 θ f x ≤ 1
  boxQ : ∀ x ∈ Icc (θ / 2) (θ - φ), Q1 θ f x ∈ Icc a b ∧ Q2 θ f x ≤ 1
  sideD : ∀ x ∈ Icc 0 ψ, ED1 θ f x < Mid θ f / 2
  sideQ : ∀ x ∈ Ioc (θ / 2) (θ - φ), Q1 θ f x < Mid θ f / 2

namespace SigmaData

/-- The time on the tail at height `y`. -/
def xD (θ : ℝ) (f : ℝ → ℝ) (ψ y : ℝ) : ℝ := Function.invFunOn (ED2 θ f) (Icc 0 ψ) y

/-- The time on the left half of the core at height `y`. -/
def xQ (θ : ℝ) (f : ℝ → ℝ) (φ y : ℝ) : ℝ := Function.invFunOn (Q2 θ f) (Icc (θ / 2) (θ - φ)) y

/-- The abscissa of the left half of `Σ` at height `y`. -/
def σL (θ : ℝ) (f : ℝ → ℝ) (φ ψ y : ℝ) : ℝ :=
  if y ≤ ED2 θ f ψ then ED1 θ f (xD θ f ψ y) else Q1 θ f (xQ θ f φ y)

/-- The left half of `Σ`: the `D`-tail and the left half of the core. -/
def ΓL (θ : ℝ) (f : ℝ → ℝ) (φ ψ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun x => pt (ED1 θ f x) (ED2 θ f x)) '' Icc 0 ψ ∪
    (fun x => pt (Q1 θ f x) (Q2 θ f x)) '' Icc (θ / 2) (θ - φ)

/-- The mirror image `(x, y) ↦ (M - x, y)`. -/
def mirror (θ : ℝ) (f : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pt (Mid θ f - p 0) (p 1)

variable {φ ψ a b : ℝ} (D : SigmaData θ f φ ψ a b)
include D

set_option linter.unusedSectionVars false

theorem hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi D.h0 D.hπ

theorem Q2_sym (t : ℝ) : Q2 θ f (θ - t) = Q2 θ f t := Q2_sub D.hs.ne' D.hf t

theorem Q2_anti : StrictAntiOn (Q2 θ f) (Icc (θ / 2) θ) := by
  intro x hx x' hx' hlt
  rw [← D.Q2_sym x, ← D.Q2_sym x']
  exact D.Q2_mono ⟨by linarith [hx'.2], by linarith [hx'.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

theorem Q2_le_top {t : ℝ} (ht : t ∈ Icc 0 θ) : Q2 θ f t ≤ Q2 θ f (θ / 2) := by
  have hm : θ / 2 ∈ Icc 0 (θ / 2) := ⟨by linarith [D.h0], le_rfl⟩
  rcases le_or_gt t (θ / 2) with h | h
  · exact D.Q2_mono.monotoneOn ⟨ht.1, h⟩ hm h
  · rw [← D.Q2_sym t]
    exact D.Q2_mono.monotoneOn ⟨by linarith [ht.2], by linarith⟩ hm (by linarith)

theorem ED2_pos : 0 < ED2 θ f ψ := by
  have := D.ED2_mono ⟨le_rfl, D.hψ.le⟩ ⟨D.hψ.le, le_rfl⟩ D.hψ
  rwa [ED2_zero_gen] at this

theorem ED2_mem {x : ℝ} (hx : x ∈ Icc 0 ψ) : 0 ≤ ED2 θ f x ∧ ED2 θ f x ≤ ED2 θ f ψ := by
  have h0 := D.ED2_mono.monotoneOn ⟨le_rfl, D.hψ.le⟩ hx hx.1
  rw [ED2_zero_gen] at h0
  exact ⟨h0, D.ED2_mono.monotoneOn hx ⟨D.hψ.le, le_rfl⟩ hx.2⟩

theorem mem_core {x : ℝ} (hx : x ∈ Icc (θ / 2) (θ - φ)) : x ∈ Icc (θ / 2) θ :=
  ⟨hx.1, by linarith [hx.2, D.hφ]⟩

theorem Q2_core {x : ℝ} (hx : x ∈ Icc (θ / 2) (θ - φ)) :
    ED2 θ f ψ ≤ Q2 θ f x ∧ Q2 θ f x ≤ Q2 θ f (θ / 2) := by
  rw [D.junction2]
  have hφ' : θ - φ ∈ Icc (θ / 2) θ := ⟨by linarith [D.hφm], by linarith [D.hφ]⟩
  exact ⟨D.Q2_anti.antitoneOn (D.mem_core hx) hφ' hx.2,
    D.Q2_anti.antitoneOn ⟨le_rfl, by linarith [D.h0]⟩ (D.mem_core hx) hx.1⟩

theorem ED2_lt_top : ED2 θ f ψ < Q2 θ f (θ / 2) := by
  rw [D.junction2]
  exact D.Q2_anti ⟨le_rfl, by linarith [D.h0]⟩ ⟨by linarith [D.hφm], by linarith [D.hφ]⟩
    (by linarith [D.hφm])

theorem Q1_half : Q1 θ f (θ / 2) = Mid θ f / 2 := by
  have := Q1_sub D.hs.ne' D.hf (θ / 2)
  rw [show θ - θ / 2 = θ / 2 by ring] at this
  linarith

theorem xD_spec {y : ℝ} (hy : y ∈ Icc 0 (ED2 θ f ψ)) :
    xD θ f ψ y ∈ Icc 0 ψ ∧ ED2 θ f (xD θ f ψ y) = y := by
  have hex : ∃ x ∈ Icc 0 ψ, ED2 θ f x = y := by
    have := intermediate_value_Icc D.hψ.le (continuous_ED2 (θ := θ) D.hf).continuousOn
    rw [ED2_zero_gen] at this
    exact this hy
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

theorem xQ_spec {y : ℝ} (hy : y ∈ Icc (ED2 θ f ψ) (Q2 θ f (θ / 2))) :
    xQ θ f φ y ∈ Icc (θ / 2) (θ - φ) ∧ Q2 θ f (xQ θ f φ y) = y := by
  have hex : ∃ x ∈ Icc (θ / 2) (θ - φ), Q2 θ f x = y := by
    have := intermediate_value_Icc' (show θ / 2 ≤ θ - φ by linarith [D.hφm])
      (continuous_Q2 (θ := θ) D.hf).continuousOn
    rw [← D.junction2] at this
    exact this hy
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

theorem continuous_mirror : Continuous (mirror θ f) := by
  unfold mirror pt; fun_prop

theorem isPreconnected_ΓL : IsPreconnected (ΓL θ f φ ψ) := by
  have h1 : IsPreconnected ((fun x => pt (ED1 θ f x) (ED2 θ f x)) '' Icc 0 ψ) :=
    isPreconnected_Icc.image _
      (continuous_pt (continuous_ED1 D.hf) (continuous_ED2 D.hf)).continuousOn
  have h2 : IsPreconnected ((fun x => pt (Q1 θ f x) (Q2 θ f x)) '' Icc (θ / 2) (θ - φ)) :=
    isPreconnected_Icc.image _
      (continuous_pt (continuous_Q1 D.hf) (continuous_Q2 D.hf)).continuousOn
  refine h1.union (pt (ED1 θ f ψ) (ED2 θ f ψ)) ⟨ψ, ⟨D.hψ.le, le_rfl⟩, rfl⟩ ?_ h2
  exact ⟨θ - φ, ⟨by linarith [D.hφm], le_rfl⟩, by rw [D.junction1, D.junction2]⟩

theorem σL_mem {y : ℝ} (hy : y ∈ Icc 0 (Q2 θ f (θ / 2))) :
    pt (σL θ f φ ψ y) y ∈ ΓL θ f φ ψ := by
  unfold σL
  split_ifs with h
  · obtain ⟨h1, h2⟩ := D.xD_spec ⟨hy.1, h⟩
    exact Or.inl ⟨_, h1, by simp only [h2]⟩
  · obtain ⟨h1, h2⟩ := D.xQ_spec ⟨(not_le.mp h).le, hy.2⟩
    exact Or.inr ⟨_, h1, by simp only [h2]⟩

theorem ΓL_facts {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ ΓL θ f φ ψ) :
    p 0 ∈ Icc a b ∧ p 1 ∈ Icc (0 : ℝ) 1 ∧ ∀ t ∈ Icc 0 θ, ¬ InWedge θ f t (p 0) (p 1) := by
  rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · simp only [pt_zero, pt_one]
    exact ⟨(D.boxD x hx).1, ⟨(D.ED2_mem hx).1, (D.boxD x hx).2⟩, D.clearD x hx⟩
  · simp only [pt_zero, pt_one]
    exact ⟨(D.boxQ x hx).1, ⟨D.ED2_pos.le.trans (D.Q2_core hx).1, (D.boxQ x hx).2⟩,
      D.clearQ x hx⟩

theorem σL_top : σL θ f φ ψ (Q2 θ f (θ / 2)) = Mid θ f / 2 := by
  unfold σL
  rw [if_neg (not_le.mpr D.ED2_lt_top)]
  obtain ⟨h1, h2⟩ := D.xQ_spec ⟨D.ED2_lt_top.le, le_rfl⟩
  have : xQ θ f φ (Q2 θ f (θ / 2)) = θ / 2 :=
    D.Q2_anti.injOn (D.mem_core h1) ⟨le_rfl, by linarith [D.h0]⟩ h2
  rw [this, D.Q1_half]

theorem σL_lt {y : ℝ} (hy : y ∈ Ico 0 (Q2 θ f (θ / 2))) : σL θ f φ ψ y < Mid θ f / 2 := by
  unfold σL
  split_ifs with h
  · exact D.sideD _ (D.xD_spec ⟨hy.1, h⟩).1
  · obtain ⟨h1, h2⟩ := D.xQ_spec ⟨(not_le.mp h).le, hy.2.le⟩
    refine D.sideQ _ ⟨lt_of_le_of_ne h1.1 fun e => ?_, h1.2⟩
    rw [← e] at h2
    exact absurd h2 (ne_of_gt hy.2)

/-- A core apex on the left half lies in the closure of the wedges at its height: it is the
limit of the left ends of the slices of the wedges at slightly earlier times. -/
theorem Q1_mem_closure {x : ℝ} (hx : x ∈ Ioc (θ / 2) (θ - φ)) :
    Q1 θ f x ∈ closure (wedgeSlice θ f (Q2 θ f x)) := by
  have hx' : x ∈ Ioo 0 θ := ⟨by linarith [hx.1, D.h0], by linarith [hx.2, D.hφ]⟩
  have hcont : ContinuousAt (fun t => Lw θ f t (Q2 θ f x)) x :=
    (continuousOn_Lw D.h0 D.hπ D.hf _).continuousAt (isOpen_Ioo.mem_nhds hx')
  have hval : Lw θ f x (Q2 θ f x) = Q1 θ f x := by simp [Lw]
  have hy : 0 ≤ Q2 θ f x := D.ED2_pos.le.trans (D.Q2_core ⟨hx.1.le, hx.2⟩).1
  refine mem_closure_of_tendsto_Lw D.h0 D.hπ D.hf hy (l := 𝓝[<] x)
    (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT hx.1] with t ht
  refine ⟨⟨by linarith [ht.1, D.h0], by linarith [ht.2, hx'.2]⟩, ?_⟩
  exact D.Q2_anti ⟨ht.1.le, by linarith [ht.2, hx'.2]⟩ ⟨hx.1.le, hx'.2.le⟩ ht.2

/-- The start of the tail is the limit of the left ends of the slices at the floor. -/
theorem ED1_zero_mem_closure : ED1 θ f 0 ∈ closure (wedgeSlice θ f 0) := by
  -- `E_D(t)₂ / sin t → 0` as `t → 0⁺`
  have hslope : Tendsto (fun t => ED2 θ f t / t) (𝓝[>] 0) (𝓝 0) := by
    have := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)).mp
      (D.ED2_deriv.mono Ioi_subset_Ici_self)
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp [slope_def_field, ED2_zero_gen, div_eq_inv_mul]
  have hsin : Tendsto (fun t : ℝ => sin t / t) (𝓝[>] 0) (𝓝 1) := by
    have := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)).mp
      ((hasDerivAt_sin 0).hasDerivWithinAt (s := Ioi 0))
    rw [cos_zero] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp [slope_def_field, div_eq_inv_mul]
  have hq : Tendsto (fun t => ED2 θ f t / sin t) (𝓝[>] 0) (𝓝 0) := by
    have := hslope.div hsin one_ne_zero
    rw [zero_div] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : t ≠ 0 := (mem_Ioi.mp ht).ne'
    simp only [Pi.div_apply]
    field_simp
  have hED1 : Tendsto (ED1 θ f) (𝓝[>] 0) (𝓝 (ED1 θ f 0)) :=
    ((continuous_ED1 D.hf).tendsto 0).mono_left nhdsWithin_le_nhds
  have hcos : Tendsto cos (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [← cos_zero]; exact (continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t => Lw θ f t 0) (𝓝[>] 0) (𝓝 (ED1 θ f 0)) := by
    have := hED1.sub (hq.mul hcos)
    rw [zero_mul, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT D.h0] with t ht
    rw [Lw_eq_of_bval D.h0 D.hπ ht (bval_ED_self θ f t)]
    ring
  refine mem_closure_of_tendsto_Lw D.h0 D.hπ D.hf le_rfl hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < θ / 2 by linarith [D.h0])] with t ht
  refine ⟨⟨ht.1, by linarith [ht.2, D.h0]⟩, ?_⟩
  have := D.Q2_mono ⟨le_rfl, by linarith [D.h0]⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  simpa [Q2, Y2_zero] using this

theorem σL_mem_closure {y : ℝ} (hy : y ∈ Ico 0 (Q2 θ f (θ / 2))) :
    σL θ f φ ψ y ∈ closure (wedgeSlice θ f y) := by
  unfold σL
  split_ifs with h
  · obtain ⟨h1, h2⟩ := D.xD_spec ⟨hy.1, h⟩
    set x := xD θ f ψ y
    rcases eq_or_lt_of_le h1.1 with e | hx0
    · rw [← e] at h2 ⊢
      rw [ED2_zero_gen] at h2
      rw [← h2]
      exact D.ED1_zero_mem_closure
    rcases eq_or_lt_of_le h1.2 with e | hxψ
    · rw [e] at h2 ⊢
      rw [← h2, D.junction1, D.junction2]
      exact D.Q1_mem_closure ⟨by linarith [D.hφm], le_rfl⟩
    · have hx : x ∈ Ioo 0 θ := ⟨hx0, hxψ.trans D.hψθ⟩
      have := Lw_mem_closure D.h0 D.hπ D.hf hx hy.1
        (h2 ▸ D.ED_below x ⟨hx0, hxψ⟩)
      rwa [Lw_eq_of_bval D.h0 D.hπ hx (bval_ED_self θ f x), h2, sub_self, zero_mul, zero_div,
        add_zero] at this
  · obtain ⟨h1, h2⟩ := D.xQ_spec ⟨(not_le.mp h).le, hy.2.le⟩
    have hx : xQ θ f φ y ∈ Ioc (θ / 2) (θ - φ) := ⟨lt_of_le_of_ne h1.1 fun e => by
      rw [← e] at h2; exact absurd h2 (ne_of_gt hy.2), h1.2⟩
    have := D.Q1_mem_closure hx
    rwa [h2] at this

/-- **The sofa is connected** (Proposition 13.3.5, topology). -/
theorem isConnected : IsConnected (sofaOfArm θ f) := by
  set H := Q2 θ f (θ / 2)
  have hH0 : 0 ≤ H := D.ED2_pos.le.trans D.ED2_lt_top.le
  refine isConnected_of_sweep (a := a) (b := b) D.h0 D.hπ D.hf (ΓL θ f φ ψ)
    (mirror θ f '' ΓL θ f φ ψ) (σL θ f φ ψ) (fun y => Mid θ f - σL θ f φ ψ y) hH0 D.isPreconnected_ΓL
    (D.isPreconnected_ΓL.image _ (D.continuous_mirror).continuousOn) ?_ D.rect ?_
    (fun y hy => D.σL_mem hy) ?_ D.Q2_mono.monotoneOn (fun t ht => D.Q2_le_top ht) ?_ ?_
  · simp only [H, D.σL_top]; ring
  · rintro p (hp | ⟨p', hp', rfl⟩)
    · exact D.ΓL_facts hp
    · obtain ⟨h1, h2, h3⟩ := D.ΓL_facts hp'
      simp only [mirror, pt_zero, pt_one]
      refine ⟨⟨by linarith [h1.2, D.rect_mid], by linarith [h1.1, D.rect_mid]⟩, h2,
        fun t ht hw => h3 (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_⟩
      have := (inWedge_mirror D.hf t _ _).mp hw
      rwa [sub_sub_cancel] at this
  · intro y hy
    exact ⟨_, D.σL_mem hy, by simp [mirror]⟩
  · intro y hy
    have := D.σL_lt hy
    linarith
  · intro y hy
    exact ⟨D.σL_mem_closure hy, mem_closure_wedgeSlice_mirror D.hf (D.σL_mem_closure hy)⟩

end SigmaData

end FiveSofa

end AngledSofa
