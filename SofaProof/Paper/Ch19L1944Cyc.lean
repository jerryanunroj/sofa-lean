import SofaProof.Paper.Ch19L1944Ray

/-!
# Closed chains of arcs and their winding numbers
-/

noncomputable section

namespace AngledSofa.Wind

open Real Set Sofa Filter Topology Classical MeasureTheory
open scoped RealInnerProductSpace

/-! ## Complex coordinates, continued -/

theorem toC_add (p q : ℝ²) : toC (p + q) = toC p + toC q := by apply Complex.ext <;> simp [toC]
theorem toC_sub (p q : ℝ²) : toC (p - q) = toC p - toC q := by apply Complex.ext <;> simp [toC]
theorem toC_neg (p : ℝ²) : toC (-p) = -toC p := by apply Complex.ext <;> simp [toC]
theorem toC_smul (c : ℝ) (p : ℝ²) : toC (c • p) = c * toC p := by
  apply Complex.ext <;> simp [toC]

theorem toC_of_eq_smul_u {p : ℝ²} {r x : ℝ} (h : p = r • u x) :
    toC p = (r : ℂ) * Complex.exp (x * Complex.I) := by
  rw [h, Complex.exp_mul_I]
  apply Complex.ext
  · simp [toC, u, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · simp [toC, u, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem eq_smul_u_of_toC {p : ℝ²} {r x : ℝ} (hr : 0 ≤ r)
    (h : toC p = (r : ℂ) * Complex.exp (x * Complex.I)) : p = ‖p‖ • u x := by
  have hn : ‖p‖ = r := by
    rw [← norm_toC, h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h0 h1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im] at h0 h1
  simp only [toC_re, toC_im] at h0 h1
  ring_nf at h0 h1
  ext i; fin_cases i
  · simp [u, hn, h0]
  · simp [u, hn, h1]

/-- **Products of lifts.** If `φ` lifts `f` and `g` stays in the slit plane, then
`φ + arg g` lifts `h = f g`. -/
theorem IsArgLift.mul {f h : ℝ → ℝ²} {g : ℝ → ℂ} {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : IsArgLift f a b φ) (hg : ContinuousOn g (Icc a b))
    (hs : ∀ t ∈ Icc a b, g t ∈ Complex.slitPlane)
    (hh : ∀ t ∈ Icc a b, toC (h t) = toC (f t) * g t) :
    IsArgLift h a b (fun t => φ t + Complex.arg (g t)) := by
  refine ⟨hφ.1.add fun t ht => ?_, fun t ht => ?_⟩
  · exact (Complex.continuousAt_arg (hs t ht)).comp_continuousWithinAt (hg t ht)
  · refine eq_smul_u_of_toC (r := ‖f t‖ * ‖g t‖) (by positivity) ?_
    rw [hh t ht, toC_of_eq_smul_u (hφ.2 t ht)]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (g t)]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring

/-! ## Arcs -/

/-- An arc: a map `γ` restricted to the parameter interval `[a, b]`. -/
structure Arc where
  γ : ℝ → ℝ²
  a : ℝ
  b : ℝ

namespace Arc

/-- The oriented segment from `x` to `y`. -/
def seg (x y : ℝ²) : Arc := ⟨fun s => x + s • (y - x), 0, 1⟩

/-- The trace of an arc. -/
def img (c : Arc) : Set ℝ² := c.γ '' Icc c.a c.b

def first (c : Arc) : ℝ² := c.γ c.a
def last (c : Arc) : ℝ² := c.γ c.b

/-- The change of the angle of `γ − z` along the arc. -/
def var (c : Arc) (z : ℝ²) : ℝ := angleVar (fun t => c.γ t - z) c.a c.b

/-- A continuous arc with `a ≤ b`. -/
structure Good (c : Arc) : Prop where
  le : c.a ≤ c.b
  cont : ContinuousOn c.γ (Icc c.a c.b)

@[simp] theorem seg_first (x y : ℝ²) : (seg x y).first = x := by simp [seg, first]
@[simp] theorem seg_last (x y : ℝ²) : (seg x y).last = y := by simp [seg, last]

theorem seg_good (x y : ℝ²) : (seg x y).Good :=
  ⟨zero_le_one, (continuous_const.add (continuous_id.smul continuous_const)).continuousOn⟩

theorem mem_img {c : Arc} {t : ℝ} (ht : t ∈ Icc c.a c.b) : c.γ t ∈ c.img := ⟨t, ht, rfl⟩

theorem isCompact_img {c : Arc} (hc : c.Good) : IsCompact c.img :=
  isCompact_Icc.image_of_continuousOn hc.cont

theorem first_mem_img {c : Arc} (hc : c.Good) : c.first ∈ c.img := mem_img ⟨le_rfl, hc.le⟩
theorem last_mem_img {c : Arc} (hc : c.Good) : c.last ∈ c.img := mem_img ⟨hc.le, le_rfl⟩

theorem sub_ne_zero_of_notMem {c : Arc} {z : ℝ²} (hz : z ∉ c.img) :
    ∀ t ∈ Icc c.a c.b, c.γ t - z ≠ 0 := fun t ht h => hz (by rw [← sub_eq_zero.1 h]; exact mem_img ht)

theorem cont_sub (c : Arc) (hc : c.Good) (z : ℝ²) :
    ContinuousOn (fun t => c.γ t - z) (Icc c.a c.b) := hc.cont.sub continuousOn_const

/-- The variation equals `F(last) − F(first)` up to a multiple of `2π`, for any angle
function `F`. -/
theorem var_eq_add_int {c : Arc} (hc : c.Good) {z : ℝ²} (hz : z ∉ c.img) {F : ℝ² → ℝ}
    (hF : ∀ w : ℝ², w ≠ 0 → w = ‖w‖ • u (F w)) :
    ∃ k : ℤ, c.var z = F (c.last - z) - F (c.first - z) + 2 * π * k := by
  obtain ⟨φ, hφ, hv⟩ := angleVar_eq_of_exists hc.le (c.cont_sub hc z) (sub_ne_zero_of_notMem hz)
  have h0 := sub_ne_zero_of_notMem hz
  obtain ⟨k₁, hk₁⟩ := exists_int_of_u_eq (u_eq_of_smul_eq (h0 _ ⟨hc.le, le_rfl⟩)
    (hφ.2 _ ⟨hc.le, le_rfl⟩) (hF _ (h0 _ ⟨hc.le, le_rfl⟩)))
  obtain ⟨k₂, hk₂⟩ := exists_int_of_u_eq (u_eq_of_smul_eq (h0 _ ⟨le_rfl, hc.le⟩)
    (hφ.2 _ ⟨le_rfl, hc.le⟩) (hF _ (h0 _ ⟨le_rfl, hc.le⟩)))
  refine ⟨k₁ - k₂, ?_⟩
  rw [var, hv, hk₁, hk₂, last, first]; push_cast; ring

end Arc

/-! ## Segments -/

theorem seg_ratio_slit {x y z : ℝ²} (hz : ∀ s ∈ Icc (0 : ℝ) 1, x + s • (y - x) ≠ z) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    1 + s * (toC (y - z) / toC (x - z) - 1) ∈ Complex.slitPlane := by
  have hx : toC (x - z) ≠ 0 := fun h => hz 0 ⟨le_rfl, zero_le_one⟩ (by
    rw [toC_eq_zero, sub_eq_zero] at h; simp [h])
  set c := toC (y - z) / toC (x - z)
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_lt_of_le hs.1 with hs0 | hs0
  · left; subst hs0; simp
  by_cases him : c.im = 0
  · left
    have hre : 0 < c.re := by
      by_contra hc; push Not at hc
      have hlt : 0 < 1 - c.re := by linarith
      set s₀ := 1 / (1 - c.re)
      have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
        rw [div_le_one hlt]; linarith⟩
      apply hz s₀ hs₀
      have hc : toC y - toC z = c * (toC x - toC z) := by
        rw [← toC_sub, ← toC_sub, div_mul_cancel₀ _ hx]
      have hcr : c = (c.re : ℂ) := Complex.ext (by simp) (by simp [him])
      have h1 : (s₀ : ℂ) * (c - 1) = -1 := by
        rw [hcr]; simp only [s₀]; push_cast
        have : (1 - (c.re : ℂ)) ≠ 0 := by exact_mod_cast hlt.ne'
        field_simp; ring
      have key : toC (x + s₀ • (y - x) - z) = 0 := by
        calc toC (x + s₀ • (y - x) - z)
            = (toC x - toC z) + s₀ * ((toC y - toC z) - (toC x - toC z)) := by
              rw [toC_sub, toC_add, toC_smul, toC_sub]; ring
          _ = (toC x - toC z) * (1 + s₀ * (c - 1)) := by rw [hc]; ring
          _ = 0 := by rw [h1]; ring
      exact sub_eq_zero.1 (toC_eq_zero.1 key)
    simp [him]
    nlinarith [hs.1, hs.2]
  · right
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_im, zero_mul, add_zero, zero_add, sub_zero]
    exact mul_ne_zero hs0.ne' him

theorem seg_img (x y : ℝ²) : (Arc.seg x y).img = (fun s : ℝ => x + s • (y - x)) '' Icc 0 1 := rfl

/-- **The angle along a segment.** If the segment `[x, y]` avoids `z`, the angle of the segment
seen from `z` is `arg((y − z)/(x − z))`. -/
theorem var_seg {x y z : ℝ²} (hz : z ∉ (Arc.seg x y).img) :
    (Arc.seg x y).var z = Complex.arg (toC (y - z) / toC (x - z)) := by
  have hz' : ∀ s ∈ Icc (0 : ℝ) 1, x + s • (y - x) ≠ z := fun s hs h => hz ⟨s, hs, h⟩
  have hx : toC (x - z) ≠ 0 := fun h => hz' 0 ⟨le_rfl, zero_le_one⟩ (by
    rw [toC_eq_zero, sub_eq_zero] at h; simp [h])
  set c := toC (y - z) / toC (x - z)
  set g : ℝ → ℂ := fun s => 1 + s * (c - 1)
  have hl0 : IsArgLift (fun _ : ℝ => x - z) 0 1 (fun _ => Complex.arg (toC (x - z))) :=
    ⟨continuousOn_const, fun _ _ => eq_norm_smul_u_arg _⟩
  have hl := hl0.mul (g := g) (h := fun s => (Arc.seg x y).γ s - z)
    (by fun_prop) (fun s hs => seg_ratio_slit hz' s hs) (fun s _ => by
      simp only [Arc.seg, g]
      have hc : toC y - toC z = c * (toC x - toC z) := by
        rw [← toC_sub, ← toC_sub, div_mul_cancel₀ _ hx]
      rw [toC_sub, toC_add, toC_smul, toC_sub, toC_sub]
      linear_combination (s : ℂ) * hc)
  have h0 := Arc.sub_ne_zero_of_notMem hz
  change angleVar (fun t => (Arc.seg x y).γ t - z) 0 1 = _
  rw [angleVar_eq zero_le_one h0 hl]
  simp [g]

theorem slit_seg_ratio {x y z : ℝ²} (hz : z ∉ (Arc.seg x y).img) :
    toC (y - z) / toC (x - z) ∈ Complex.slitPlane := by
  have := seg_ratio_slit (fun s hs h => hz ⟨s, hs, h⟩) 1 ⟨zero_le_one, le_rfl⟩
  simpa using this

theorem seg_img_symm (x y : ℝ²) : (Arc.seg y x).img = (Arc.seg x y).img := by
  rw [seg_img, seg_img]
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  · rintro ⟨s, hs, rfl⟩
    refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

/-- Reversing a segment reverses its angle. -/
theorem var_seg_symm {x y z : ℝ²} (hz : z ∉ (Arc.seg x y).img) :
    (Arc.seg y x).var z = -(Arc.seg x y).var z := by
  have hz' : z ∉ (Arc.seg y x).img := by rw [seg_img_symm]; exact hz
  rw [var_seg hz, var_seg hz']
  have hs := slit_seg_ratio hz
  rw [← inv_div, Complex.arg_inv, if_neg]
  intro hpi
  rw [Complex.arg_eq_pi_iff] at hpi
  rw [Complex.mem_slitPlane_iff] at hs
  rcases hs with h | h
  · linarith [hpi.1]
  · exact h hpi.2

/-- A segment avoiding `z` and contained in the slit plane relative to `z`: its angle is the
difference of principal arguments. -/
theorem var_seg_of_slit {x y z : ℝ²}
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, toC (x + s • (y - x) - z) ∈ Complex.slitPlane) :
    (Arc.seg x y).var z = Complex.arg (toC (y - z)) - Complex.arg (toC (x - z)) := by
  change angleVar (fun t => (Arc.seg x y).γ t - z) 0 1 = _
  rw [angleVar_of_slit (f := fun t => (Arc.seg x y).γ t - z) zero_le_one
    ((Arc.seg_good x y).cont.sub continuousOn_const) hs]
  simp [Arc.seg]

/-! ## Cycles -/

/-- The trace of a cycle of arcs. -/
def supp {n : ℕ} (C : Fin n → Arc) : Set ℝ² := ⋃ i, (C i).img

/-- A closed cycle: each arc ends where the next one starts. -/
def IsClosedCyc {n : ℕ} (C : Fin n → Arc) : Prop := ∀ i, (C i).last = (C (finRotate n i)).first

/-- A cycle of good arcs. -/
def AllGood {n : ℕ} (C : Fin n → Arc) : Prop := ∀ i, (C i).Good

/-- **The winding number** of a cycle about `z`: the total change of the angle of `p − z` along
the cycle, divided by `2π`. It is set to `0` on the trace (a null set in all our uses), where
the paper leaves it undefined. -/
def wind {n : ℕ} (C : Fin n → Arc) (z : ℝ²) : ℝ :=
  if z ∈ supp C then 0 else (∑ i, (C i).var z) / (2 * π)

theorem wind_of_notMem {n : ℕ} {C : Fin n → Arc} {z : ℝ²} (hz : z ∉ supp C) :
    wind C z = (∑ i, (C i).var z) / (2 * π) := by rw [wind, if_neg hz]

theorem wind_of_mem {n : ℕ} {C : Fin n → Arc} {z : ℝ²} (hz : z ∈ supp C) : wind C z = 0 := by
  rw [wind, if_pos hz]

theorem notMem_img_of_notMem_supp {n : ℕ} {C : Fin n → Arc} {z : ℝ²} (hz : z ∉ supp C) (i : Fin n) :
    z ∉ (C i).img := fun h => hz (mem_iUnion.2 ⟨i, h⟩)

/-- Telescoping along a closed cycle. -/
theorem sum_last_sub_first {n : ℕ} {C : Fin n → Arc} (hC : IsClosedCyc C) (F : ℝ² → ℝ) :
    ∑ i, (F (C i).last - F (C i).first) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  calc ∑ i, F (C i).last = ∑ i, F (C (finRotate n i)).first :=
        Finset.sum_congr rfl fun i _ => by rw [hC i]
    _ = _ := Equiv.sum_comp (finRotate n) (fun i => F (C i).first)

theorem wind_eq_of_var {n : ℕ} {C : Fin n → Arc} (hC : IsClosedCyc C) {z : ℝ²}
    (hz : z ∉ supp C) (F : ℝ² → ℝ) (N : Fin n → ℝ)
    (hv : ∀ i, (C i).var z = F ((C i).last - z) - F ((C i).first - z) + 2 * π * N i) :
    wind C z = ∑ i, N i := by
  rw [wind_of_notMem hz]
  have h := sum_last_sub_first hC (fun p => F (p - z))
  simp only [hv, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h, zero_add]
  field_simp

/-- **The winding number is an integer.** -/
theorem wind_int {n : ℕ} {C : Fin n → Arc} (hC : IsClosedCyc C) (hg : AllGood C) (z : ℝ²) :
    ∃ k : ℤ, wind C z = k := by
  by_cases hz : z ∈ supp C
  · exact ⟨0, by rw [wind_of_mem hz]; simp⟩
  choose k hk using fun i => Arc.var_eq_add_int (hg i) (notMem_img_of_notMem_supp hz i)
    (F := fun w => Complex.arg (toC w)) (fun w _ => eq_norm_smul_u_arg w)
  refine ⟨∑ i, k i, ?_⟩
  rw [wind_eq_of_var hC hz (fun w => Complex.arg (toC w)) (fun i => (k i : ℝ)) hk]
  push_cast; rfl

theorem isCompact_supp {n : ℕ} {C : Fin n → Arc} (hg : AllGood C) : IsCompact (supp C) :=
  isCompact_iUnion fun i => Arc.isCompact_img (hg i)

theorem isClosed_supp {n : ℕ} {C : Fin n → Arc} (hg : AllGood C) : IsClosed (supp C) :=
  (isCompact_supp hg).isClosed

/-- **Local constancy.** The winding number is constant near any point off the trace. -/
theorem wind_eventually_eq {n : ℕ} {C : Fin n → Arc} (hC : IsClosedCyc C) (hg : AllGood C)
    {z : ℝ²} (hz : z ∉ supp C) : ∀ᶠ z' in 𝓝 z, z' ∉ supp C ∧ wind C z' = wind C z := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isClosed_supp hg).isOpen_compl z hz
  filter_upwards [Metric.ball_mem_nhds z hδ] with z' hz'
  have hz'S : z' ∉ supp C := hball hz'
  refine ⟨hz'S, ?_⟩
  -- the ratio `(p − z')/(p − z)` has positive real part on the trace
  have hfar : ∀ p ∈ supp C, dist z' z < ‖p - z‖ := by
    intro p hp
    by_contra hc; push Not at hc
    exact hball (show p ∈ Metric.ball z δ by
      rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_le_of_lt hc (Metric.mem_ball.1 hz')) hp
  set R : ℝ² → ℂ := fun p => toC (p - z') / toC (p - z)
  have hRslit : ∀ p ∈ supp C, R p ∈ Complex.slitPlane := by
    intro p hp
    have hpz : toC (p - z) ≠ 0 := fun h => by
      rw [toC_eq_zero, sub_eq_zero] at h; exact hz (h ▸ hp)
    rw [Complex.mem_slitPlane_iff]; left
    have e : R p = 1 + toC (z - z') / toC (p - z) := by
      simp only [R]; field_simp; rw [toC_sub, toC_sub, toC_sub]; ring
    rw [e, Complex.add_re, Complex.one_re]
    have hb : ‖toC (z - z') / toC (p - z)‖ < 1 := by
      rw [norm_div, norm_toC, norm_toC, div_lt_one (norm_pos_iff.2 (fun h => hpz (toC_eq_zero.2 h)))]
      have := hfar p hp
      rwa [dist_eq_norm, ← norm_neg, neg_sub] at this
    have := Complex.abs_re_le_norm (toC (z - z') / toC (p - z))
    have := neg_abs_le (toC (z - z') / toC (p - z)).re
    linarith
  have hRcont : ∀ i, ContinuousOn (fun t => R ((C i).γ t)) (Icc (C i).a (C i).b) := by
    intro i
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (continuous_toC.comp_continuousOn ((hg i).cont.sub continuousOn_const))
    · exact (continuous_toC.comp_continuousOn ((hg i).cont.sub continuousOn_const))
    · intro t ht h
      rw [toC_eq_zero, sub_eq_zero] at h
      exact hz (h ▸ mem_iUnion.2 ⟨i, Arc.mem_img ht⟩)
  have hvar : ∀ i, (C i).var z' = (C i).var z +
      (Complex.arg (R (C i).last) - Complex.arg (R (C i).first)) := by
    intro i
    have hzi := notMem_img_of_notMem_supp hz i
    obtain ⟨φ, hφ, hv⟩ := angleVar_eq_of_exists (hg i).le ((C i).cont_sub (hg i) z)
      (Arc.sub_ne_zero_of_notMem hzi)
    have hl := hφ.mul (g := fun t => R ((C i).γ t)) (h := fun t => (C i).γ t - z') (hRcont i)
      (fun t ht => hRslit _ (mem_iUnion.2 ⟨i, Arc.mem_img ht⟩)) (fun t ht => by
        simp only [R]
        rw [mul_div_cancel₀]
        intro h; rw [toC_eq_zero, sub_eq_zero] at h
        exact hz (h ▸ mem_iUnion.2 ⟨i, Arc.mem_img ht⟩))
    rw [Arc.var, angleVar_eq (hg i).le (Arc.sub_ne_zero_of_notMem
      (notMem_img_of_notMem_supp hz'S i)) hl, Arc.var, hv, Arc.last, Arc.first]
    ring
  rw [wind_of_notMem hz'S, wind_of_notMem hz]
  simp only [hvar, Finset.sum_add_distrib]
  rw [sum_last_sub_first hC (fun p => Complex.arg (R p)), add_zero]

theorem continuousOn_wind {n : ℕ} {C : Fin n → Arc} (hC : IsClosedCyc C) (hg : AllGood C) :
    ContinuousOn (wind C) (supp C)ᶜ := by
  intro z hz
  refine (ContinuousAt.congr (f := fun _ => wind C z) continuousAt_const ?_).continuousWithinAt
  filter_upwards [wind_eventually_eq hC hg hz] with z' h
  exact h.2.symm

/-- The winding number is a measurable function. -/
theorem measurable_wind {n : ℕ} {C : Fin n → Arc} (hC : IsClosedCyc C) (hg : AllGood C) :
    Measurable (wind C) := by
  have hm : MeasurableSet (supp C)ᶜ := (isClosed_supp hg).isOpen_compl.measurableSet
  have : wind C = (supp C)ᶜ.piecewise (wind C) (fun _ => 0) := by
    funext z
    by_cases hz : z ∈ supp C
    · rw [Set.piecewise_eq_of_notMem _ _ _ (not_not.2 hz), wind_of_mem hz]
    · rw [Set.piecewise_eq_of_mem _ _ _ hz]
  rw [this]
  exact ContinuousOn.measurable_piecewise (continuousOn_wind hC hg) continuousOn_const hm

/-! ## Counting crossings of a ray -/

/-- **The winding number counts crossings.** If every arc meets the open negative vertical ray
below `z` only finitely often, at interior times where the first coordinate has a nonzero
derivative, then the winding number is the signed number of crossings. -/
theorem wind_eq_sum_ray {n : ℕ} {C : Fin n → Arc} (hC : IsClosedCyc C) (hg : AllGood C)
    {z : ℝ²} (hz : z ∉ supp C) (d : Fin n → ℝ → ℝ)
    (hfin : ∀ i, (rayCross (fun t => (C i).γ t - z) (C i).a (C i).b).Finite)
    (hin : ∀ i, rayCross (fun t => (C i).γ t - z) (C i).a (C i).b ⊆ Ioo (C i).a (C i).b)
    (hd : ∀ i, ∀ t ∈ rayCross (fun t => (C i).γ t - z) (C i).a (C i).b,
      HasDerivAt (fun s => ((C i).γ s - z) 0) (d i t) t ∧ d i t ≠ 0) :
    wind C z = ∑ i, ∑ᶠ t ∈ rayCross (fun t => (C i).γ t - z) (C i).a (C i).b,
      (SignType.sign (d i t) : ℝ) := by
  refine wind_eq_of_var hC hz argR _ fun i => ?_
  exact angleVar_ray (hg i).le ((C i).cont_sub (hg i) z)
    (Arc.sub_ne_zero_of_notMem (notMem_img_of_notMem_supp hz i)) (hfin i) (hin i) (hd i)

/-! ## Half-planes -/

theorem frame_apply0 (ψ : ℝ) (w : ℝ²) : frame ψ w 0 = w 0 * cos ψ + w 1 * sin ψ := by
  simp [frame, inner_eq, u]

theorem frame_apply1 (ψ : ℝ) (w : ℝ²) : frame ψ w 1 = -(w 0 * sin ψ) + w 1 * cos ψ := by
  simp [frame, inner_eq, v]

theorem frame_frame (ψ : ℝ) (w : ℝ²) : frame (-ψ) (frame ψ w) = w := by
  ext i; fin_cases i
  · show frame (-ψ) (frame ψ w) 0 = w 0
    rw [frame_apply0, frame_apply0, frame_apply1, cos_neg, sin_neg]
    linear_combination (w 0) * (cos_sq_add_sin_sq ψ)
  · show frame (-ψ) (frame ψ w) 1 = w 1
    rw [frame_apply1, frame_apply0, frame_apply1, cos_neg, sin_neg]
    linear_combination (w 1) * (cos_sq_add_sin_sq ψ)

theorem frame_neg (ψ : ℝ) (w : ℝ²) : frame ψ (-w) = -frame ψ w := by
  ext i; fin_cases i <;> simp [frame, inner_neg_left]

theorem frame_zero_coord (ψ : ℝ) (w : ℝ²) : frame ψ w 0 = ⟪w, u ψ⟫ := rfl
theorem frame_one_coord (ψ : ℝ) (w : ℝ²) : frame ψ w 1 = ⟪w, v ψ⟫ := rfl

/-- If the trace lies in an open half-plane `{⟪p − z, u_ψ⟫ < 0}`, the winding number about `z`
vanishes. -/
theorem wind_eq_zero_of_half {n : ℕ} {C : Fin n → Arc} (hC : IsClosedCyc C) (hg : AllGood C)
    {z : ℝ²} (ψ : ℝ) (h : ∀ p ∈ supp C, ⟪p - z, u ψ⟫ < 0) : wind C z = 0 := by
  have hz : z ∉ supp C := fun hz => by have := h z hz; simp at this
  have key : ∀ i, (C i).var z =
      (Complex.arg (toC (-frame ψ ((C i).last - z))) + π + ψ) -
        (Complex.arg (toC (-frame ψ ((C i).first - z))) + π + ψ) + 2 * π * 0 := by
    intro i
    have hcont : ContinuousOn (fun t => -frame ψ ((C i).γ t - z)) (Icc (C i).a (C i).b) := by
      have hf : Continuous (frame ψ) := by
        have : frame ψ = fun w => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![⟪w, u ψ⟫, ⟪w, v ψ⟫] := by
          funext w; ext i; fin_cases i <;> rfl
        rw [this]
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
      exact (hf.comp_continuousOn ((hg i).cont.sub continuousOn_const)).neg
    have hs : ∀ t ∈ Icc (C i).a (C i).b, toC (-frame ψ ((C i).γ t - z)) ∈ Complex.slitPlane := by
      intro t ht
      rw [Complex.mem_slitPlane_iff]; left
      simp only [toC_re, PiLp.neg_apply, frame_zero_coord]
      have := h _ (mem_iUnion.2 ⟨i, Arc.mem_img ht⟩)
      linarith
    have hl1 := (argLift_of_slit hcont hs).neg
    have hl2 := hl1.frame (ψ := fun _ => -ψ) continuousOn_const
    simp only [neg_neg, frame_frame] at hl2
    rw [Arc.var, angleVar_eq (hg i).le (Arc.sub_ne_zero_of_notMem (notMem_img_of_notMem_supp hz i))
      hl2, Arc.last, Arc.first]
    ring
  rw [wind_eq_of_var hC hz (fun w => Complex.arg (toC (-frame ψ w)) + π + ψ) (fun _ => 0) key]
  simp

/-! ## Triangles -/

/-- The triangle `x → y → w → x`. -/
def tri (x y w : ℝ²) : Fin 3 → Arc := ![Arc.seg x y, Arc.seg y w, Arc.seg w x]

theorem tri_closed (x y w : ℝ²) : IsClosedCyc (tri x y w) := by
  intro i; fin_cases i <;> simp [tri, finRotate_apply] <;> rfl

theorem tri_good (x y w : ℝ²) : AllGood (tri x y w) := by
  intro i; fin_cases i <;> exact Arc.seg_good _ _

theorem im_div_toC (p q : ℝ²) (hp : toC p ≠ 0) :
    (toC q / toC p).im = Acute.cross p q / ‖toC p‖ ^ 2 := by
  rw [Complex.div_im, Complex.normSq_eq_norm_sq]
  simp [Acute.cross]; ring

theorem arg_pos_of_cross_pos {p q : ℝ²} (hp : toC p ≠ 0) (h : 0 < Acute.cross p q) :
    0 < Complex.arg (toC q / toC p) ∧ Complex.arg (toC q / toC p) < π := by
  have him : 0 < (toC q / toC p).im := by
    rw [im_div_toC p q hp]; exact div_pos h (by positivity)
  refine ⟨?_, Complex.arg_lt_pi_iff.2 (Or.inr him.ne')⟩
  rcases (Complex.arg_nonneg_iff.2 him.le).lt_or_eq with h' | h'
  · exact h'
  · exfalso
    have := (Complex.arg_eq_zero_iff.1 h'.symm).2
    linarith

theorem arg_nonneg_of_cross_nonneg {p q : ℝ²} (hp : toC p ≠ 0) (h : 0 ≤ Acute.cross p q) :
    0 ≤ Complex.arg (toC q / toC p) := by
  rw [Complex.arg_nonneg_iff, im_div_toC p q hp]; positivity

theorem arg_nonpos_of_cross_nonpos {p q : ℝ²} (hp : toC p ≠ 0)
    (hs : toC q / toC p ∈ Complex.slitPlane) (h : Acute.cross p q ≤ 0) :
    Complex.arg (toC q / toC p) ≤ 0 := by
  rcases h.lt_or_eq with h | h
  · refine (Complex.arg_neg_iff.2 ?_).le
    rw [im_div_toC p q hp]; exact div_neg_of_neg_of_pos h (by
      have : 0 < ‖toC p‖ := norm_pos_iff.2 hp
      positivity)
  · have h2 : (toC q / toC p).im = 0 := by rw [im_div_toC p q hp, h, zero_div]
    rw [Complex.mem_slitPlane_iff] at hs
    rcases hs with hs | hs
    · exact (Complex.arg_eq_zero_iff.2 ⟨hs.le, h2⟩).le
    · exact absurd h2 hs

theorem mem_supp_tri_x (x y w : ℝ²) : x ∈ supp (tri x y w) :=
  mem_iUnion.2 ⟨0, by simpa [tri] using Arc.first_mem_img (Arc.seg_good x y)⟩
theorem mem_supp_tri_y (x y w : ℝ²) : y ∈ supp (tri x y w) :=
  mem_iUnion.2 ⟨1, by simpa [tri] using Arc.first_mem_img (Arc.seg_good y w)⟩
theorem mem_supp_tri_w (x y w : ℝ²) : w ∈ supp (tri x y w) :=
  mem_iUnion.2 ⟨2, by simpa [tri] using Arc.first_mem_img (Arc.seg_good w x)⟩

/-- The winding number of a triangle as a sum of three arguments. -/
theorem wind_tri_eq {x y w z : ℝ²} (hz : z ∉ supp (tri x y w)) :
    wind (tri x y w) z = (Complex.arg (toC (y - z) / toC (x - z)) +
      Complex.arg (toC (w - z) / toC (y - z)) + Complex.arg (toC (x - z) / toC (w - z))) / (2 * π) := by
  rw [wind_of_notMem hz, Fin.sum_univ_three]
  have h0 := notMem_img_of_notMem_supp hz 0
  have h1 := notMem_img_of_notMem_supp hz 1
  have h2 := notMem_img_of_notMem_supp hz 2
  simp only [tri] at h0 h1 h2 ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h0 h1 h2 ⊢
  rw [var_seg h0, var_seg h1, var_seg h2]

theorem toC_sub_ne {p z : ℝ²} (h : p ≠ z) : toC (p - z) ≠ 0 := fun h' =>
  h (sub_eq_zero.1 (toC_eq_zero.1 h'))

theorem tri_slits {x y w z : ℝ²} (hz : z ∉ supp (tri x y w)) :
    toC (y - z) / toC (x - z) ∈ Complex.slitPlane ∧ toC (w - z) / toC (y - z) ∈ Complex.slitPlane ∧
      toC (x - z) / toC (w - z) ∈ Complex.slitPlane := by
  have h0 := notMem_img_of_notMem_supp hz 0
  have h1 := notMem_img_of_notMem_supp hz 1
  have h2 := notMem_img_of_notMem_supp hz 2
  simp only [tri, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  exact ⟨slit_seg_ratio h0, slit_seg_ratio h1, slit_seg_ratio h2⟩

theorem arg_lt_pi_of_slit {c : ℂ} (h : c ∈ Complex.slitPlane) : Complex.arg c < π := by
  rw [Complex.mem_slitPlane_iff] at h
  exact Complex.arg_lt_pi_iff.2 (h.imp le_of_lt id)

/-- **A counterclockwise triangle** winds once around its interior points. -/
theorem wind_tri_eq_one {x y w z : ℝ²} (hz : z ∉ supp (tri x y w))
    (h1 : 0 < Acute.cross (x - z) (y - z)) (h2 : 0 < Acute.cross (y - z) (w - z))
    (h3 : 0 < Acute.cross (w - z) (x - z)) : wind (tri x y w) z = 1 := by
  have hx := toC_sub_ne (fun h : x = z => hz (by rw [← h]; exact mem_supp_tri_x x y w))
  have hy := toC_sub_ne (fun h : y = z => hz (by rw [← h]; exact mem_supp_tri_y x y w))
  have hw := toC_sub_ne (fun h : w = z => hz (by rw [← h]; exact mem_supp_tri_w x y w))
  have a1 := arg_pos_of_cross_pos hx h1
  have a2 := arg_pos_of_cross_pos hy h2
  have a3 := arg_pos_of_cross_pos hw h3
  obtain ⟨k, hk⟩ := wind_int (tri_closed x y w) (tri_good x y w) z
  have he := wind_tri_eq hz
  rw [hk] at he
  have hpi := pi_pos
  rw [eq_div_iff (by positivity)] at he
  have hlo : (0 : ℝ) < k * (2 * π) := by linarith
  have hhi : (k : ℝ) * (2 * π) < 3 * π := by linarith
  have : k = 1 := by
    rcases lt_trichotomy k 1 with h | h | h
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
      nlinarith
    · exact h
    · have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      nlinarith
  rw [hk, this]; simp

/-- **A clockwise triangle** winds `−1` times around its interior points. -/
theorem wind_tri_eq_neg_one {x y w z : ℝ²} (hz : z ∉ supp (tri x y w))
    (h1 : Acute.cross (x - z) (y - z) < 0) (h2 : Acute.cross (y - z) (w - z) < 0)
    (h3 : Acute.cross (w - z) (x - z) < 0) : wind (tri x y w) z = -1 := by
  have hx := toC_sub_ne (fun h : x = z => hz (by rw [← h]; exact mem_supp_tri_x x y w))
  have hy := toC_sub_ne (fun h : y = z => hz (by rw [← h]; exact mem_supp_tri_y x y w))
  have hw := toC_sub_ne (fun h : w = z => hz (by rw [← h]; exact mem_supp_tri_w x y w))
  obtain ⟨s1, s2, s3⟩ := tri_slits hz
  have a1 := arg_nonpos_of_cross_nonpos hx s1 h1.le
  have a2 := arg_nonpos_of_cross_nonpos hy s2 h2.le
  have a3 := arg_nonpos_of_cross_nonpos hw s3 h3.le
  have b1 : Complex.arg (toC (y - z) / toC (x - z)) ≠ 0 := by
    intro h; have := Complex.arg_eq_zero_iff.1 h
    rw [im_div_toC _ _ hx] at this
    have hpos : 0 < ‖toC (x - z)‖ ^ 2 := by have := norm_pos_iff.2 hx; positivity
    rw [div_eq_zero_iff] at this; rcases this.2 with h' | h' <;> linarith
  have c1 := Complex.neg_pi_lt_arg (toC (y - z) / toC (x - z))
  have c2 := Complex.neg_pi_lt_arg (toC (w - z) / toC (y - z))
  have c3 := Complex.neg_pi_lt_arg (toC (x - z) / toC (w - z))
  obtain ⟨k, hk⟩ := wind_int (tri_closed x y w) (tri_good x y w) z
  have he := wind_tri_eq hz
  rw [hk] at he
  have hpi := pi_pos
  rw [eq_div_iff (by positivity)] at he
  have hlo : -(3 * π) < (k : ℝ) * (2 * π) := by linarith
  have hhi : (k : ℝ) * (2 * π) < 0 := by
    have := lt_of_le_of_ne a1 b1; linarith
  have : k = -1 := by
    rcases lt_trichotomy k (-1) with h | h | h
    · have : (k : ℝ) ≤ -2 := by exact_mod_cast (by omega : k ≤ -2)
      nlinarith
    · exact h
    · have : (0 : ℝ) ≤ k := by exact_mod_cast (by omega : 0 ≤ k)
      nlinarith
  rw [hk, this]; simp

/-- **A triangle** does not wind around a point on the outer side of one of its edge lines. -/
theorem wind_tri_eq_zero {x y w z : ℝ²} (hz : z ∉ supp (tri x y w))
    (hle : Acute.cross (x - z) (y - z) ≤ 0 ∨ Acute.cross (y - z) (w - z) ≤ 0 ∨
      Acute.cross (w - z) (x - z) ≤ 0)
    (hge : 0 ≤ Acute.cross (x - z) (y - z) ∨ 0 ≤ Acute.cross (y - z) (w - z) ∨
      0 ≤ Acute.cross (w - z) (x - z)) : wind (tri x y w) z = 0 := by
  have hx := toC_sub_ne (fun h : x = z => hz (by rw [← h]; exact mem_supp_tri_x x y w))
  have hy := toC_sub_ne (fun h : y = z => hz (by rw [← h]; exact mem_supp_tri_y x y w))
  have hw := toC_sub_ne (fun h : w = z => hz (by rw [← h]; exact mem_supp_tri_w x y w))
  obtain ⟨s1, s2, s3⟩ := tri_slits hz
  have c1 := Complex.neg_pi_lt_arg (toC (y - z) / toC (x - z))
  have c2 := Complex.neg_pi_lt_arg (toC (w - z) / toC (y - z))
  have c3 := Complex.neg_pi_lt_arg (toC (x - z) / toC (w - z))
  have d1 := arg_lt_pi_of_slit s1
  have d2 := arg_lt_pi_of_slit s2
  have d3 := arg_lt_pi_of_slit s3
  obtain ⟨k, hk⟩ := wind_int (tri_closed x y w) (tri_good x y w) z
  have he := wind_tri_eq hz
  rw [hk] at he
  have hpi := pi_pos
  rw [eq_div_iff (by positivity)] at he
  have hhi : (k : ℝ) * (2 * π) < 2 * π := by
    rcases hle with h | h | h
    · have := arg_nonpos_of_cross_nonpos hx s1 h; linarith
    · have := arg_nonpos_of_cross_nonpos hy s2 h; linarith
    · have := arg_nonpos_of_cross_nonpos hw s3 h; linarith
  have hlo : -(2 * π) < (k : ℝ) * (2 * π) := by
    rcases hge with h | h | h
    · have := arg_nonneg_of_cross_nonneg hx h; linarith
    · have := arg_nonneg_of_cross_nonneg hy h; linarith
    · have := arg_nonneg_of_cross_nonneg hw h; linarith
  have : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith
    · exact h
    · have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith
  rw [hk, this]; simp

/-! ## Finitely many simple zeros -/

/-- A continuous function on `[a, b]` whose zeros are all simple has finitely many zeros. -/
theorem zeroSet_finite {h : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn h (Icc a b))
    (hd : ∀ t ∈ zeroSet h a b, ∃ d, HasDerivAt h d t ∧ d ≠ 0) : (zeroSet h a b).Finite := by
  have hcl : IsClosed (zeroSet h a b) := by
    have := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
    exact this
  refine (isCompact_Icc.of_isClosed_subset hcl (fun t ht => ht.1)).finite ?_
  rw [isDiscrete_iff_nhdsNE]
  intro t ht
  obtain ⟨d, hd, hd0⟩ := hd t ht
  rw [Filter.inf_principal_eq_bot]
  have hne : ∀ᶠ s in 𝓝[≠] t, h s ≠ h t := hd.eventually_ne hd0
  filter_upwards [hne] with s hs hsS
  exact hs (by rw [show h s = 0 from hsS.2, show h t = 0 from ht.2])

end AngledSofa.Wind
