import Mathlib

/-!
# Section 20.8: one-dimensional comparison tools

Generic facts about absolutely continuous functions on an interval, used by the ODE arguments of
Lemmas 20.8.3 and 20.8.4 and Propositions 20.8.5 and 20.8.6.

* `ac_le_of_deriv_nonneg`, `ac_lt_of_deriv_pos`, and the reversed forms: the fundamental
  theorem of calculus with an a.e. sign on the derivative.
* `exists_last_nonpos`, `exists_first_nonpos`: the last (first) point of a closed sublevel set.
* `barrier_weak`, `barrier_strict`: a function whose derivative is negative where it is
  positive (or where an auxiliary continuous function is positive) cannot cross zero.
* `ac_exp_mul`, `hasDerivAt_exp_mul`: exponential weights.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.P2086

open Real Set MeasureTheory Filter Topology
open scoped Interval

variable {f u : ℝ → ℝ} {a b : ℝ}

/-- An a.e. statement on `Ioo a b` gives the same statement a.e. for the restriction to
`Ioc a b`. -/
lemma ae_restrict_Ioc_of_Ioo {P : ℝ → Prop} (h : ∀ᵐ x, x ∈ Ioo a b → P x) :
    ∀ᵐ x ∂(volume.restrict (Ioc a b)), P x := by
  refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  exact h

/-- The fundamental theorem of calculus with a nonnegative a.e. derivative. -/
lemma ac_le_of_deriv_nonneg (hf : AbsolutelyContinuousOnInterval f a b) (hab : a ≤ b)
    (h : ∀ᵐ x, x ∈ Ioo a b → 0 ≤ deriv f x) : f a ≤ f b := by
  have hI := hf.integral_deriv_eq_sub
  have : 0 ≤ ∫ x in a..b, deriv f x := by
    rw [intervalIntegral.integral_of_le hab]
    exact integral_nonneg_of_ae (ae_restrict_Ioc_of_Ioo h)
  linarith

/-- The fundamental theorem of calculus with a nonpositive a.e. derivative. -/
lemma ac_le_of_deriv_nonpos (hf : AbsolutelyContinuousOnInterval f a b) (hab : a ≤ b)
    (h : ∀ᵐ x, x ∈ Ioo a b → deriv f x ≤ 0) : f b ≤ f a := by
  have hI := hf.integral_deriv_eq_sub
  have : ∫ x in a..b, deriv f x ≤ 0 := by
    rw [intervalIntegral.integral_of_le hab]
    exact integral_nonpos_of_ae (ae_restrict_Ioc_of_Ioo h)
  linarith

/-- The fundamental theorem of calculus with a positive a.e. derivative. -/
lemma ac_lt_of_deriv_pos (hf : AbsolutelyContinuousOnInterval f a b) (hab : a < b)
    (h : ∀ᵐ x, x ∈ Ioo a b → 0 < deriv f x) : f a < f b := by
  rw [← sub_pos, ← hf.integral_deriv_eq_sub]
  have h0 : 0 ≤ᵐ[volume.restrict (Ι a b)] deriv f := by
    rw [uIoc_of_le hab.le]
    filter_upwards [ae_restrict_Ioc_of_Ioo h] with x hx using hx.le
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' h0 hf.intervalIntegrable_deriv]
  refine ⟨hab, ?_⟩
  have hsub : Ioc a b ≤ᵐ[volume] (Function.support (deriv f) ∩ Ioc a b : Set ℝ) := by
    have h' := (ae_restrict_iff' measurableSet_Ioc).1 (ae_restrict_Ioc_of_Ioo h)
    filter_upwards [h'] with x hx hxI
    exact ⟨(hx hxI).ne', hxI⟩
  calc (0 : ENNReal) < volume (Ioc a b) := by simp [hab]
    _ ≤ _ := measure_mono_ae hsub

/-- The fundamental theorem of calculus with a negative a.e. derivative. -/
lemma ac_lt_of_deriv_neg (hf : AbsolutelyContinuousOnInterval f a b) (hab : a < b)
    (h : ∀ᵐ x, x ∈ Ioo a b → deriv f x < 0) : f b < f a := by
  have hn : AbsolutelyContinuousOnInterval (fun x => -f x) a b := hf.fun_neg
  have := ac_lt_of_deriv_pos hn hab (by
    filter_upwards [h] with x hx hxI
    rw [deriv.fun_neg]; linarith [hx hxI])
  linarith

/-- An a.e. derivative given by `HasDerivAt` identifies `deriv`. -/
lemma ae_deriv_eq {g : ℝ → ℝ} {s : Set ℝ} (h : ∀ᵐ x, x ∈ s → HasDerivAt f (g x) x) :
    ∀ᵐ x, x ∈ s → deriv f x = g x := by
  filter_upwards [h] with x hx hxs using (hx hxs).deriv

/-- The last point of a closed sublevel set: if `u a ≤ 0`, there is a last `c ∈ [a, b]` with
`u c ≤ 0`, and `u > 0` on `(c, b]`. -/
lemma exists_last_nonpos (hab : a ≤ b) (hu : ContinuousOn u (Icc a b)) (ha : u a ≤ 0) :
    ∃ c ∈ Icc a b, u c ≤ 0 ∧ ∀ t ∈ Ioc c b, 0 < u t := by
  set S := Icc a b ∩ u ⁻¹' Iic 0 with hS
  have hcl : IsClosed S := hu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hco : IsCompact S := isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  have hne : S.Nonempty := ⟨a, ⟨left_mem_Icc.2 hab, ha⟩⟩
  obtain ⟨c, hcS, hcg⟩ := hco.exists_isGreatest hne
  refine ⟨c, hcS.1, hcS.2, fun t ht => ?_⟩
  by_contra hlt
  push Not at hlt
  have : t ≤ c := hcg ⟨⟨(hcS.1.1.trans ht.1.le), ht.2⟩, hlt⟩
  linarith [ht.1]

/-- The first point of a closed sublevel set: if `u b ≤ 0`, there is a first `c ∈ [a, b]` with
`u c ≤ 0`, and `u > 0` on `[a, c)`. -/
lemma exists_first_nonpos (hab : a ≤ b) (hu : ContinuousOn u (Icc a b)) (hb : u b ≤ 0) :
    ∃ c ∈ Icc a b, u c ≤ 0 ∧ ∀ t ∈ Ico a c, 0 < u t := by
  set S := Icc a b ∩ u ⁻¹' Iic 0 with hS
  have hcl : IsClosed S := hu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hco : IsCompact S := isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  have hne : S.Nonempty := ⟨b, ⟨right_mem_Icc.2 hab, hb⟩⟩
  obtain ⟨c, hcS, hcg⟩ := hco.exists_isLeast hne
  refine ⟨c, hcS.1, hcS.2, fun t ht => ?_⟩
  by_contra hlt
  push Not at hlt
  have : c ≤ t := hcg ⟨⟨ht.1, (ht.2.le.trans hcS.1.2)⟩, hlt⟩
  linarith [ht.2]

/-- **Weak barrier.** If `φ a ≤ 0` and `φ' ≤ 0` a.e. where `φ > 0`, then `φ ≤ 0` on `[a, b]`. -/
lemma barrier_weak {φ : ℝ → ℝ} (hab : a ≤ b) (hφ : AbsolutelyContinuousOnInterval φ a b)
    (h0 : φ a ≤ 0) (hd : ∀ᵐ t, t ∈ Ioo a b → 0 < φ t → deriv φ t ≤ 0) :
    ∀ t ∈ Icc a b, φ t ≤ 0 := by
  intro t1 ht1
  by_contra hpos
  push Not at hpos
  have hc : ContinuousOn φ (Icc a t1) :=
    (hφ.continuousOn.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc le_rfl ht1.2))
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_last_nonpos ht1.1 hc h0
  have hct : c < t1 := lt_of_le_of_ne hc1.2 (by rintro rfl; linarith)
  have hac : AbsolutelyContinuousOnInterval φ c t1 :=
    hφ.mono (by rw [uIcc_of_le hab, uIcc_of_le hct.le]; exact Icc_subset_Icc hc1.1 ht1.2)
  have := ac_le_of_deriv_nonpos hac hct.le (by
    filter_upwards [hd] with x hx hxI
    exact hx ⟨hc1.1.trans_lt hxI.1, hxI.2.trans_le ht1.2⟩ (hc3 x ⟨hxI.1, hxI.2.le⟩))
  linarith

/-- **Strict barrier.** Let `u` be continuous. If `φ a ≤ 0`, `φ < 0` wherever `u ≤ 0`, and
`φ' < 0` a.e. where `u > 0`, then `φ < 0` on `(a, b]`. -/
lemma barrier_strict {φ : ℝ → ℝ} (hab : a ≤ b) (hφ : AbsolutelyContinuousOnInterval φ a b)
    (hu : ContinuousOn u (Icc a b)) (h0 : φ a ≤ 0) (hz : ∀ t ∈ Icc a b, u t ≤ 0 → φ t < 0)
    (hd : ∀ᵐ t, t ∈ Ioo a b → 0 < u t → deriv φ t < 0) : ∀ t ∈ Ioc a b, φ t < 0 := by
  intro t1 ht1
  have ht1' : t1 ∈ Icc a b := ⟨ht1.1.le, ht1.2⟩
  have hsub : Icc a t1 ⊆ Icc a b := Icc_subset_Icc le_rfl ht1.2
  -- the last point `c ≤ t1` with `u c ≤ 0`, or `a` if there is none
  obtain ⟨c, hc1, hφc, hct1, hc3⟩ : ∃ c ∈ Icc a t1, φ c ≤ 0 ∧ (c = t1 → u c ≤ 0) ∧
      ∀ t ∈ Ioc c t1, 0 < u t := by
    by_cases hS : ∃ t ∈ Icc a t1, u t ≤ 0
    · obtain ⟨t0, ht0, hut0⟩ := hS
      obtain ⟨c, hc1, hc2, hc3⟩ := exists_last_nonpos ht0.2 (hu.mono
        (Icc_subset_Icc ht0.1 ht1.2)) hut0
      have hcI : c ∈ Icc a t1 := ⟨ht0.1.trans hc1.1, hc1.2⟩
      exact ⟨c, hcI, (hz c (hsub hcI) hc2).le, fun _ => hc2, hc3⟩
    · push Not at hS
      exact ⟨a, ⟨le_rfl, ht1.1.le⟩, h0, fun h => absurd h ht1.1.ne,
        fun t ht => hS t ⟨ht.1.le, ht.2⟩⟩
  rcases eq_or_lt_of_le hc1.2 with hct | hct
  · subst hct; exact hz c ht1' (hct1 rfl)
  · have hac : AbsolutelyContinuousOnInterval φ c t1 :=
      hφ.mono (by rw [uIcc_of_le hab, uIcc_of_le hct.le]; exact Icc_subset_Icc hc1.1 ht1.2)
    have := ac_lt_of_deriv_neg hac hct (by
      filter_upwards [hd] with x hx hxI
      exact hx ⟨hc1.1.trans_lt hxI.1, hxI.2.trans_le ht1.2⟩ (hc3 x ⟨hxI.1, hxI.2.le⟩))
    linarith

/-- **Strict barrier from a strict start.** Let `u` be continuous. If `φ a < 0`, `φ < 0`
wherever `u ≤ 0`, and `φ' ≤ 0` a.e. where `u > 0`, then `φ < 0` on `[a, b]`. -/
lemma barrier_strict' {φ : ℝ → ℝ} (hab : a ≤ b) (hφ : AbsolutelyContinuousOnInterval φ a b)
    (hu : ContinuousOn u (Icc a b)) (h0 : φ a < 0) (hz : ∀ t ∈ Icc a b, u t ≤ 0 → φ t < 0)
    (hd : ∀ᵐ t, t ∈ Ioo a b → 0 < u t → deriv φ t ≤ 0) : ∀ t ∈ Icc a b, φ t < 0 := by
  intro t1 ht1
  have hsub : Icc a t1 ⊆ Icc a b := Icc_subset_Icc le_rfl ht1.2
  obtain ⟨c, hc1, hφc, hc3⟩ : ∃ c ∈ Icc a t1, φ c < 0 ∧ ∀ t ∈ Ioc c t1, 0 < u t := by
    by_cases hS : ∃ t ∈ Icc a t1, u t ≤ 0
    · obtain ⟨t0, ht0, hut0⟩ := hS
      obtain ⟨c, hc1, hc2, hc3⟩ := exists_last_nonpos ht0.2 (hu.mono
        (Icc_subset_Icc ht0.1 ht1.2)) hut0
      have hcI : c ∈ Icc a t1 := ⟨ht0.1.trans hc1.1, hc1.2⟩
      exact ⟨c, hcI, hz c (hsub hcI) hc2, hc3⟩
    · push Not at hS
      exact ⟨a, ⟨le_rfl, ht1.1⟩, h0, fun t ht => hS t ⟨ht.1.le, ht.2⟩⟩
  have hac : AbsolutelyContinuousOnInterval φ c t1 :=
    hφ.mono (by rw [uIcc_of_le hab, uIcc_of_le hc1.2]; exact Icc_subset_Icc hc1.1 ht1.2)
  have := ac_le_of_deriv_nonpos hac hc1.2 (by
    filter_upwards [hd] with x hx hxI
    exact hx ⟨hc1.1.trans_lt hxI.1, hxI.2.trans_le ht1.2⟩ (hc3 x ⟨hxI.1, hxI.2.le⟩))
  linarith

/-- **Backward strict barrier from a strict end.** Let `u` be continuous. If `φ b < 0`, `φ < 0`
wherever `u ≤ 0`, and `φ' ≥ 0` a.e. where `u > 0`, then `φ < 0` on `[a, b]`. -/
lemma barrier_strict_back {φ : ℝ → ℝ} (hab : a ≤ b) (hφ : AbsolutelyContinuousOnInterval φ a b)
    (hu : ContinuousOn u (Icc a b)) (h0 : φ b < 0) (hz : ∀ t ∈ Icc a b, u t ≤ 0 → φ t < 0)
    (hd : ∀ᵐ t, t ∈ Ioo a b → 0 < u t → 0 ≤ deriv φ t) : ∀ t ∈ Icc a b, φ t < 0 := by
  intro t1 ht1
  have hsub : Icc t1 b ⊆ Icc a b := Icc_subset_Icc ht1.1 le_rfl
  obtain ⟨c, hc1, hφc, hc3⟩ : ∃ c ∈ Icc t1 b, φ c < 0 ∧ ∀ t ∈ Ico t1 c, 0 < u t := by
    by_cases hS : ∃ t ∈ Icc t1 b, u t ≤ 0
    · obtain ⟨t0, ht0, hut0⟩ := hS
      obtain ⟨c, hc1, hc2, hc3⟩ := exists_first_nonpos ht0.1 (hu.mono
        (Icc_subset_Icc ht1.1 ht0.2)) hut0
      have hcI : c ∈ Icc t1 b := ⟨hc1.1, hc1.2.trans ht0.2⟩
      exact ⟨c, hcI, hz c (hsub hcI) hc2, hc3⟩
    · push Not at hS
      exact ⟨b, ⟨ht1.2, le_rfl⟩, h0, fun t ht => hS t ⟨ht.1, ht.2.le⟩⟩
  have hac : AbsolutelyContinuousOnInterval φ t1 c :=
    hφ.mono (by rw [uIcc_of_le hab, uIcc_of_le hc1.1]; exact Icc_subset_Icc ht1.1 hc1.2)
  have := ac_le_of_deriv_nonneg hac hc1.1 (by
    filter_upwards [hd] with x hx hxI
    exact hx ⟨ht1.1.trans_lt hxI.1, hxI.2.trans_le hc1.2⟩ (hc3 x ⟨hxI.1.le, hxI.2⟩))
  linarith

/-- The positive part of an absolutely continuous function is absolutely continuous. -/
lemma ac_posPart (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => max (f t) 0) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hlen => lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) (h E hE hlen)⟩
  simp only [Real.dist_eq]
  exact abs_max_sub_max_le_abs _ _ _

/-- Where a function is positive and differentiable, its positive part has the same
derivative. -/
lemma hasDerivAt_posPart_of_pos {d t : ℝ} (hf : HasDerivAt f d t) (ht : 0 < f t) :
    HasDerivAt (fun t => max (f t) 0) d t := by
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds ht)] with x hx
  exact max_eq_left hx.le

/-- Where a function is negative, its positive part has derivative zero. -/
lemma hasDerivAt_posPart_of_neg {t : ℝ} (hf : ContinuousAt f t) (ht : f t < 0) :
    HasDerivAt (fun t => max (f t) 0) 0 t := by
  refine (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually (gt_mem_nhds ht)] with x hx
  exact max_eq_right hx.le

/-- Where `f ≤ 0`, the derivative of the positive part vanishes (a local minimum). -/
lemma deriv_posPart_of_nonpos {t : ℝ} (ht : f t ≤ 0) : deriv (fun t => max (f t) 0) t = 0 := by
  have hmin : IsLocalMin (fun t => max (f t) 0) t := Filter.Eventually.of_forall fun x => by
    simp only [max_eq_right ht]; exact le_max_right _ _
  exact hmin.deriv_eq_zero

/-- **Comparison with a barrier.** If `f` and `g` are absolutely continuous, `g' ≤ f'` a.e.,
then `g b − g a ≤ f b − f a`. -/
lemma ac_sub_le_sub {g : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) (hab : a ≤ b)
    (h : ∀ᵐ t, t ∈ Ioo a b → deriv g t ≤ deriv f t) : g b - g a ≤ f b - f a := by
  have := ac_le_of_deriv_nonneg (hf.fun_sub hg) hab (by
    filter_upwards [h, hf.ae_differentiableAt, hg.ae_differentiableAt] with t ht hfd hgd htI
    have htI' : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self htI
    rw [deriv_fun_sub (hfd htI') (hgd htI')]
    linarith [ht htI])
  linarith

/-- An exponential weight preserves absolute continuity. -/
lemma ac_exp_mul (hf : AbsolutelyContinuousOnInterval f a b) (k : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => exp (k * t) * f t) a b := by
  have he : AbsolutelyContinuousOnInterval (fun t => exp (k * t)) a b :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  exact he.fun_mul hf

/-- A smooth function is absolutely continuous on every interval. -/
lemma ac_of_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) : AbsolutelyContinuousOnInterval g a b :=
  ContDiffOn.absolutelyContinuousOnInterval hg.contDiffOn

/-- The derivative of an exponentially weighted function. -/
lemma hasDerivAt_exp_mul {d t : ℝ} (hf : HasDerivAt f d t) (k : ℝ) :
    HasDerivAt (fun t => exp (k * t) * f t) (exp (k * t) * (k * f t + d)) t := by
  have he : HasDerivAt (fun t => exp (k * t)) (exp (k * t) * k) t := by
    simpa using ((hasDerivAt_id t).const_mul k).exp
  exact (he.mul hf).congr_deriv (by ring)

end AngledSofa.Obtuse.PatternI.P2086
