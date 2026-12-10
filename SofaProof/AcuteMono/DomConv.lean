import Mathlib

/-!
# Dominated convergence for interval integrals with moving endpoints

A uniformly bounded family of measurable integrands that converges almost everywhere has
convergent integrals, also when the endpoints of integration move. This is the analytic tool
behind the continuity of the five-phase area in the angle and the cuts (`AreaCont`).
-/

noncomputable section

namespace AngledSofa.AcuteMono

open Real Set Filter Topology MeasureTheory

theorem abs_le_of_mem_uIoc {x y R t : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) (ht : t ∈ uIoc x y) :
    |t| ≤ R := by
  have h1 := ht.1
  have h2 := ht.2
  rw [abs_le] at hx hy ⊢
  rcases le_total x y with h | h
  · rw [max_eq_right h] at h2; rw [min_eq_left h] at h1
    constructor <;> linarith
  · rw [max_eq_left h] at h2; rw [min_eq_right h] at h1
    constructor <;> linarith

theorem intervalIntegrable_of_bound {f : ℝ → ℝ} {R C x y : ℝ}
    (hf : AEStronglyMeasurable f volume) (hb : ∀ t, |t| ≤ R → |f t| ≤ C)
    (hx : |x| ≤ R) (hy : |y| ≤ R) : IntervalIntegrable f volume x y := by
  refine (intervalIntegrable_const (c := C)).mono_fun' hf.restrict ?_
  refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht => ?_)
  have : |t| ≤ R := abs_le_of_mem_uIoc hx hy ht
  simpa [Real.norm_eq_abs] using hb t this

theorem norm_intervalIntegral_le_of_bound {f : ℝ → ℝ} {R C x y : ℝ}
    (hb : ∀ t, |t| ≤ R → |f t| ≤ C) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    ‖∫ t in x..y, f t‖ ≤ C * |y - x| := by
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  have : |t| ≤ R := abs_le_of_mem_uIoc hx hy ht
  simpa [Real.norm_eq_abs] using hb t this

/-- **Dominated convergence with moving endpoints.** -/
theorem tendsto_intervalIntegral_dom {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → ℝ → ℝ} {F₀ : ℝ → ℝ} {a b : ι → ℝ} {a₀ b₀ R C : ℝ}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (ha₀ : |a₀| < R) (hb₀ : |b₀| < R)
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable (F i) volume)
    (hbound : ∀ᶠ i in l, ∀ t, |t| ≤ R → |F i t| ≤ C)
    (hlim : ∀ᵐ t, |t| ≤ R → Tendsto (fun i => F i t) l (𝓝 (F₀ t))) :
    Tendsto (fun i => ∫ t in a i..b i, F i t) l (𝓝 (∫ t in a₀..b₀, F₀ t)) := by
  have hR : ∀ᶠ i in l, |a i| < R ∧ |b i| < R :=
    ((continuous_abs.tendsto a₀).comp ha |>.eventually (gt_mem_nhds ha₀)).and
      ((continuous_abs.tendsto b₀).comp hb |>.eventually (gt_mem_nhds hb₀))
  have hsplit : ∀ᶠ i in l, ∫ t in a i..b i, F i t =
      (∫ t in a i..a₀, F i t) + (∫ t in a₀..b₀, F i t) + ∫ t in b₀..b i, F i t := by
    filter_upwards [hR, hmeas, hbound] with i hi hm hB
    have I : ∀ x y, |x| ≤ R → |y| ≤ R → IntervalIntegrable (F i) volume x y :=
      fun x y hx hy => intervalIntegrable_of_bound hm hB hx hy
    rw [intervalIntegral.integral_add_adjacent_intervals (I _ _ hi.1.le ha₀.le)
        (I _ _ ha₀.le hb₀.le),
      intervalIntegral.integral_add_adjacent_intervals (I _ _ hi.1.le hb₀.le)
        (I _ _ hb₀.le hi.2.le)]
  have hmid : Tendsto (fun i => ∫ t in a₀..b₀, F i t) l (𝓝 (∫ t in a₀..b₀, F₀ t)) := by
    have hsub : ∀ t ∈ uIoc a₀ b₀, |t| ≤ R := fun t ht => abs_le_of_mem_uIoc ha₀.le hb₀.le ht
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (hmeas.mono fun i h => h.restrict) ?_ intervalIntegrable_const ?_
    · filter_upwards [hbound] with i hi
      exact Eventually.of_forall fun t ht => by
        simpa [Real.norm_eq_abs] using hi t (hsub t ht)
    · filter_upwards [hlim] with t ht h using ht (hsub t h)
  have hside : ∀ {c : ι → ℝ} {c₀ : ℝ}, Tendsto c l (𝓝 c₀) → |c₀| < R →
      Tendsto (fun i => ∫ t in c₀..c i, F i t) l (𝓝 0) := by
    intro c c₀ hc hc₀
    have hR' : ∀ᶠ i in l, |c i| < R :=
      (continuous_abs.tendsto c₀).comp hc |>.eventually (gt_mem_nhds hc₀)
    have hlim0 : Tendsto (fun i => C * |c i - c₀|) l (𝓝 0) := by
      have : Tendsto (fun i => C * |c i - c₀|) l (𝓝 (C * |c₀ - c₀|)) :=
        ((continuous_abs.tendsto _).comp (hc.sub_const c₀)).const_mul C
      simpa using this
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [hR', hbound] with i hi hB
    exact norm_intervalIntegral_le_of_bound hB hc₀.le hi.le
  have hside' : Tendsto (fun i => ∫ t in a i..a₀, F i t) l (𝓝 0) := by
    have := (hside ha ha₀).neg
    simp only [neg_zero] at this
    refine this.congr fun i => ?_
    rw [intervalIntegral.integral_symm (a i) a₀, neg_neg]
  have := (hside'.add hmid).add (hside hb hb₀)
  simp only [zero_add, add_zero] at this
  exact this.congr' (hsplit.mono fun i h => h.symm)

end AngledSofa.AcuteMono
