import SofaProof.Paper.Ch19L1944Lift

/-!
# Crossings of a ray and the variation of the angle
-/

noncomputable section

namespace AngledSofa.Wind

open Real Set Sofa Filter Topology Classical
open scoped RealInnerProductSpace

/-! ## Local sign facts -/

theorem ev_right_lt' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h : f' < 0) :
    ∀ᶠ y in 𝓝[>] x, f y < f x := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsGT_le_nhdsNE x)
  filter_upwards [ht.eventually (gt_mem_nhds h), self_mem_nhdsWithin] with y hy hxy
  rw [slope_def_field] at hy
  have hxy' : 0 < y - x := sub_pos.2 hxy
  by_contra hc; push Not at hc
  exact absurd hy (not_lt.2 (div_nonneg (by linarith) hxy'.le))

theorem ev_left_gt' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h : f' < 0) :
    ∀ᶠ y in 𝓝[<] x, f x < f y := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsLT_le_nhdsNE x)
  filter_upwards [ht.eventually (gt_mem_nhds h), self_mem_nhdsWithin] with y hy hxy
  rw [slope_def_field] at hy
  have hxy' : y - x < 0 := sub_neg.2 hxy
  by_contra hc; push Not at hc
  exact absurd hy (not_lt.2 (div_nonneg_of_nonpos (by linarith) hxy'.le))

theorem ev_right_gt' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h : 0 < f') :
    ∀ᶠ y in 𝓝[>] x, f x < f y := by
  filter_upwards [ev_right_lt' hf.neg (by linarith)] with y hy
  exact neg_lt_neg_iff.1 hy

theorem ev_left_lt' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h : 0 < f') :
    ∀ᶠ y in 𝓝[<] x, f y < f x := by
  filter_upwards [ev_left_gt' hf.neg (by linarith)] with y hy
  exact neg_lt_neg_iff.1 hy

/-! ## The angle measured from the negative vertical ray -/

/-- The quarter turn `(x, y) ↦ (y, −x)`. -/
def rot (w : ℝ²) : ℝ² := !₂[w 1, -w 0]

@[simp] theorem rot_zero (w : ℝ²) : rot w 0 = w 1 := rfl
@[simp] theorem rot_one (w : ℝ²) : rot w 1 = -w 0 := rfl

theorem norm_rot (w : ℝ²) : ‖rot w‖ = ‖w‖ := by
  rw [norm_eq_sqrt, norm_eq_sqrt]; simp [rot]; ring_nf

/-- The angle of `w` in `(−π/2, 3π/2]`, with the branch cut along the negative vertical ray. -/
def argR (w : ℝ²) : ℝ := Complex.arg (toC (rot w)) + π / 2

theorem eq_norm_smul_u_argR (w : ℝ²) : w = ‖w‖ • u (argR w) := by
  have h := eq_norm_smul_u_arg (rot w)
  rw [norm_rot] at h
  set x := Complex.arg (toC (rot w))
  have h0 : rot w 0 = ‖w‖ * cos x := by conv_lhs => rw [h]
                                        simp
  have h1 : rot w 1 = ‖w‖ * sin x := by conv_lhs => rw [h]
                                        simp
  rw [rot_zero] at h0
  rw [rot_one] at h1
  ext i; fin_cases i
  · simp [argR, u, cos_add_pi_div_two]; linarith
  · simp [argR, u, sin_add_pi_div_two]; linarith

/-- Off the closed negative vertical ray the angle `argR` is continuous. -/
theorem rot_mem_slit {w : ℝ²} (h : ¬ (w 0 = 0 ∧ w 1 ≤ 0)) : toC (rot w) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  simp only [rot, toC_re, toC_im, vec_coord_zero, vec_coord_one]
  by_contra hc; push Not at hc
  exact h ⟨by linarith [neg_eq_zero.1 hc.2], hc.1⟩

theorem continuousAt_argR {w : ℝ²} (h : ¬ (w 0 = 0 ∧ w 1 ≤ 0)) : ContinuousAt argR w := by
  have hr : Continuous rot := by
    have h0 : Continuous fun w : ℝ² => w 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1 : Continuous fun w : ℝ² => w 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i <;> simp [rot] <;> fun_prop)
  exact ((Complex.continuousAt_arg (rot_mem_slit h)).comp (f := fun w => toC (rot w))
    ((continuous_toC.comp hr).continuousAt)).add continuousAt_const

/-- In the open third quadrant, `argR ∈ (π, 3π/2)`. -/
theorem argR_third {w : ℝ²} (h0 : w 0 < 0) (h1 : w 1 < 0) : π < argR w ∧ argR w < 3 * π / 2 := by
  have hre : (toC (rot w)).re < 0 := by simp [rot]; exact h1
  have him : 0 < (toC (rot w)).im := by simp [rot]; exact h0
  have ha := Complex.abs_arg_le_pi_div_two_iff (z := toC (rot w))
  have hpos : 0 < Complex.arg (toC (rot w)) := by
    rcases (Complex.arg_nonneg_iff.2 him.le).lt_or_eq with h | h
    · exact h
    · exfalso
      have := Complex.arg_eq_zero_iff.1 h.symm
      linarith [this.1]
  have hlt : Complex.arg (toC (rot w)) < π := Complex.arg_lt_pi_iff.2 (Or.inr him.ne')
  have hgt : π / 2 < Complex.arg (toC (rot w)) := by
    by_contra hc; push Not at hc
    have : |Complex.arg (toC (rot w))| ≤ π / 2 := by rw [abs_of_pos hpos]; exact hc
    linarith [ha.1 this]
  unfold argR; constructor <;> linarith

/-- In the open fourth quadrant, `argR ∈ (−π/2, 0)`. -/
theorem argR_fourth {w : ℝ²} (h0 : 0 < w 0) (h1 : w 1 < 0) : -(π / 2) < argR w ∧ argR w < 0 := by
  have hre : (toC (rot w)).re < 0 := by simp [rot]; exact h1
  have him : (toC (rot w)).im < 0 := by simp [rot]; exact h0
  have ha := Complex.abs_arg_le_pi_div_two_iff (z := toC (rot w))
  have hneg : Complex.arg (toC (rot w)) < 0 := Complex.arg_neg_iff.2 him
  have hgt := Complex.neg_pi_lt_arg (toC (rot w))
  have hlt : Complex.arg (toC (rot w)) < -(π / 2) := by
    by_contra hc; push Not at hc
    have : |Complex.arg (toC (rot w))| ≤ π / 2 := by rw [abs_of_neg hneg]; linarith
    linarith [ha.1 this]
  unfold argR; constructor <;> linarith

/-! ## Crossings of the negative vertical ray -/

/-- The times in `[a, b]` at which `f` lies on the open negative vertical ray. -/
def rayCross (f : ℝ → ℝ²) (a b : ℝ) : Set ℝ := {t ∈ Icc a b | f t 0 = 0 ∧ f t 1 < 0}

theorem int_of_lift {f : ℝ → ℝ²} {a b : ℝ} {φ : ℝ → ℝ} (hφ : IsArgLift f a b φ)
    (h0 : ∀ t ∈ Icc a b, f t ≠ 0) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ n : ℤ, (φ t - argR (f t)) / (2 * π) = n := by
  obtain ⟨k, hk⟩ := exists_int_of_u_eq
    (u_eq_of_smul_eq (h0 t ht) (hφ.2 t ht) (eq_norm_smul_u_argR (f t)))
  exact ⟨k, by rw [hk]; field_simp; ring⟩

/-- Without crossings, the variation is the difference of the values of `argR`. -/
theorem angleVar_noCross {f : ℝ → ℝ²} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h0 : ∀ t ∈ Icc a b, f t ≠ 0) (hC : rayCross f a b = ∅) :
    angleVar f a b = argR (f b) - argR (f a) := by
  obtain ⟨φ, hφ⟩ := exists_argLift hab hf h0
  rw [angleVar_eq hab h0 hφ]
  have hnr : ∀ t ∈ Icc a b, ¬ (f t 0 = 0 ∧ f t 1 ≤ 0) := by
    rintro t ht ⟨h1, h2⟩
    rcases h2.lt_or_eq with h2 | h2
    · have : t ∈ rayCross f a b := ⟨ht, h1, h2⟩
      rw [hC] at this; exact this
    · apply h0 t ht; ext i; fin_cases i <;> simp [h1, h2]
  have hc : ContinuousOn (fun t => (φ t - argR (f t)) / (2 * π)) (Icc a b) := by
    refine ((hφ.1.sub fun t ht => ?_).div_const _)
    exact (continuousAt_argR (hnr t ht)).comp_continuousWithinAt (hf t ht)
  have := eq_of_int_valued hab hc (fun t ht => int_of_lift hφ h0 ht)
  have hpi : (2 * π) ≠ 0 := by positivity
  field_simp at this
  linarith

theorem angleVar_noCross' {f : ℝ → ℝ²} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h0 : ∀ t ∈ Icc a b, f t ≠ 0) (hC : ∀ t ∈ Icc a b, f t 0 = 0 → 0 < f t 1) :
    angleVar f a b = argR (f b) - argR (f a) := by
  refine angleVar_noCross hab hf h0 (eq_empty_of_forall_notMem fun t ht => ?_)
  linarith [hC t ht.1 ht.2.1, ht.2.2]

/-- **One crossing.** -/
theorem angleVar_oneCross {f : ℝ → ℝ²} {a b t₀ d : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h0 : ∀ t ∈ Icc a b, f t ≠ 0)
    (hC : rayCross f a b = {t₀}) (ht₀ : t₀ ∈ Ioo a b)
    (hd : HasDerivAt (fun s => f s 0) d t₀) (hd0 : d ≠ 0) :
    angleVar f a b = argR (f b) - argR (f a) + 2 * π * (SignType.sign d : ℝ) := by
  obtain ⟨φ, hφ⟩ := exists_argLift hab hf h0
  have ht₀I : t₀ ∈ Icc a b := Ioo_subset_Icc_self ht₀
  have hmem : t₀ ∈ rayCross f a b := by rw [hC]; rfl
  obtain ⟨-, hf0, hf1⟩ := hmem
  have hIcc : Icc a b ∈ 𝓝 t₀ := Icc_mem_nhds ht₀.1 ht₀.2
  have hφc : ContinuousAt φ t₀ := hφ.1.continuousAt hIcc
  have hfc : ContinuousAt (fun s => f s 1) t₀ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt).comp
      (hf.continuousAt hIcc)
  have hev1 : ∀ᶠ s in 𝓝 t₀, f s 1 < 0 := hfc.eventually (gt_mem_nhds hf1)
  have hevφ : ∀ᶠ s in 𝓝 t₀, |φ s - φ t₀| < π / 2 := by
    have := hφc.eventually (Metric.ball_mem_nhds (φ t₀) (half_pos pi_pos))
    filter_upwards [this] with s hs
    rwa [Real.dist_eq] at hs
  have hevI : ∀ᶠ s in 𝓝 t₀, s ∈ Ioo a b := Ioo_mem_nhds ht₀.1 ht₀.2
  -- points `t₁ < t₀ < t₂` near `t₀`
  have hleft : ∀ᶠ s in 𝓝[<] t₀, (0 < d → f s 0 < 0) ∧ (d < 0 → 0 < f s 0) := by
    rcases lt_or_gt_of_ne hd0 with h | h
    · filter_upwards [ev_left_gt' hd h] with s hs
      exact ⟨fun h' => absurd h (not_lt.2 h'.le), fun _ => by rw [hf0] at hs; exact hs⟩
    · filter_upwards [ev_left_lt' hd h] with s hs
      exact ⟨fun _ => by rw [hf0] at hs; exact hs, fun h' => absurd h (not_lt.2 h'.le)⟩
  have hright : ∀ᶠ s in 𝓝[>] t₀, (0 < d → 0 < f s 0) ∧ (d < 0 → f s 0 < 0) := by
    rcases lt_or_gt_of_ne hd0 with h | h
    · filter_upwards [ev_right_lt' hd h] with s hs
      exact ⟨fun h' => absurd h (not_lt.2 h'.le), fun _ => by rw [hf0] at hs; exact hs⟩
    · filter_upwards [ev_right_gt' hd h] with s hs
      exact ⟨fun _ => by rw [hf0] at hs; exact hs, fun h' => absurd h (not_lt.2 h'.le)⟩
  obtain ⟨t₁, ⟨h1a, h1b, h1c, h1d⟩, ht₁⟩ := ((hleft.and ((hev1.filter_mono nhdsWithin_le_nhds).and
    ((hevφ.filter_mono nhdsWithin_le_nhds).and (hevI.filter_mono nhdsWithin_le_nhds)))).and self_mem_nhdsWithin).exists
  obtain ⟨t₂, ⟨h2a, h2b, h2c, h2d⟩, ht₂⟩ := ((hright.and ((hev1.filter_mono nhdsWithin_le_nhds).and
    ((hevφ.filter_mono nhdsWithin_le_nhds).and (hevI.filter_mono nhdsWithin_le_nhds)))).and self_mem_nhdsWithin).exists
  have ht₁' : t₁ < t₀ := ht₁
  have ht₂' : t₀ < t₂ := ht₂
  -- no crossings on `[a, t₁]` and `[t₂, b]`
  have hno : ∀ t ∈ Icc a b, t ≠ t₀ → f t 0 = 0 → 0 < f t 1 := by
    intro t ht hne hz
    by_contra hc; push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · have : t ∈ rayCross f a b := ⟨ht, hz, hc⟩
      rw [hC] at this; exact hne this
    · apply h0 t ht; ext i; fin_cases i <;> simp [hz, hc]
  have hA := angleVar_noCross' h1d.1.le (hf.mono (Icc_subset_Icc le_rfl h1d.2.le))
    (fun t ht => h0 t ⟨ht.1, ht.2.trans h1d.2.le⟩)
    (fun t ht => hno t ⟨ht.1, ht.2.trans h1d.2.le⟩ (by linarith [ht.2]))
  have hB := angleVar_noCross' h2d.2.le (hf.mono (Icc_subset_Icc h2d.1.le le_rfl))
    (fun t ht => h0 t ⟨h2d.1.le.trans ht.1, ht.2⟩)
    (fun t ht => hno t ⟨h2d.1.le.trans ht.1, ht.2⟩ (by linarith [ht.1]))
  have hM : angleVar f t₁ t₂ = φ t₂ - φ t₁ :=
    angleVar_eq (by linarith) (fun t ht => h0 t ⟨h1d.1.le.trans ht.1, ht.2.trans h2d.2.le⟩)
      (hφ.mono h1d.1.le h2d.2.le)
  have hsplit : angleVar f a b = angleVar f a t₁ + angleVar f t₁ t₂ + angleVar f t₂ b := by
    rw [angleVar_add h1d.1.le h1d.2.le hf h0,
      angleVar_add (show t₁ ≤ t₂ by linarith) h2d.2.le (hf.mono (Icc_subset_Icc h1d.1.le le_rfl))
        (fun t ht => h0 t ⟨h1d.1.le.trans ht.1, ht.2⟩)]
    ring
  rw [hsplit, hA, hB, hM]
  -- the jump of the branch index at `t₀`
  obtain ⟨k₁, hk₁⟩ := int_of_lift hφ h0 ⟨h1d.1.le, h1d.2.le⟩
  obtain ⟨k₂, hk₂⟩ := int_of_lift hφ h0 ⟨h2d.1.le, h2d.2.le⟩
  have hpi : (0 : ℝ) < 2 * π := by positivity
  rw [div_eq_iff hpi.ne'] at hk₁ hk₂
  have hφ1 := abs_lt.1 h1c
  have hφ2 := abs_lt.1 h2c
  have hX : ((k₂ : ℝ) - k₁) * (2 * π) = (φ t₂ - argR (f t₂)) - (φ t₁ - argR (f t₁)) := by
    rw [hk₁, hk₂]; ring
  set m : ℤ := k₂ - k₁ with hm
  have hmr : ((k₂ : ℝ) - k₁) = (m : ℝ) := by rw [hm]; push_cast; ring
  rw [hmr] at hX
  have hpi' := pi_pos
  rcases lt_or_gt_of_ne hd0 with hdn | hdp
  · have q1 := argR_fourth (h1a.2 hdn) h1b
    have q2 := argR_third (h2a.2 hdn) h2b
    have hlt : (m : ℝ) * (2 * π) < 0 := by linarith
    have hgt : -(3 * π) < (m : ℝ) * (2 * π) := by linarith
    have hm1 : m = -1 := by
      rcases lt_trichotomy m (-1) with h | h | h
      · have : (m : ℝ) ≤ -2 := by exact_mod_cast (by omega : m ≤ -2)
        nlinarith
      · exact h
      · have : (0 : ℝ) ≤ m := by exact_mod_cast (by omega : 0 ≤ m)
        nlinarith
    rw [hm1] at hX
    rw [sign_neg hdn]
    simp only [SignType.coe_neg, SignType.coe_one]
    push_cast at hX
    linarith
  · have q1 := argR_third (h1a.1 hdp) h1b
    have q2 := argR_fourth (h2a.1 hdp) h2b
    have hlt : 0 < (m : ℝ) * (2 * π) := by linarith
    have hgt : (m : ℝ) * (2 * π) < 3 * π := by linarith
    have hm1 : m = 1 := by
      rcases lt_trichotomy m 1 with h | h | h
      · have : (m : ℝ) ≤ 0 := by exact_mod_cast (by omega : m ≤ 0)
        nlinarith
      · exact h
      · have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
        nlinarith
    rw [hm1] at hX
    rw [sign_pos hdp]
    simp only [SignType.coe_one]
    push_cast at hX
    linarith

theorem rayCross_sub {f : ℝ → ℝ²} {a b c e : ℝ} (hc : a ≤ c) (he : e ≤ b) :
    rayCross f c e = rayCross f a b ∩ Icc c e := by
  ext t
  simp only [rayCross, mem_inter_iff, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨hc.trans h1, h2.trans he⟩, h3⟩, h1, h2⟩
  · rintro ⟨⟨-, h3⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem angleVar_ray_aux {f : ℝ → ℝ²} {b : ℝ} {d : ℝ → ℝ} (n : ℕ) :
    ∀ {a : ℝ}, a ≤ b → ContinuousOn f (Icc a b) → (∀ t ∈ Icc a b, f t ≠ 0) →
      (rayCross f a b).Finite → (rayCross f a b).ncard = n → rayCross f a b ⊆ Ioo a b →
      (∀ t ∈ rayCross f a b, HasDerivAt (fun s => f s 0) (d t) t ∧ d t ≠ 0) →
      angleVar f a b = argR (f b) - argR (f a) +
        2 * π * ∑ᶠ t ∈ rayCross f a b, (SignType.sign (d t) : ℝ) := by
  induction n with
  | zero =>
    intro a hab hf h0 hfin hn _ _
    have hC : rayCross f a b = ∅ := (Set.ncard_eq_zero hfin).1 hn
    rw [angleVar_noCross hab hf h0 hC, hC, finsum_mem_empty]; ring
  | succ n ih =>
    intro a hab hf h0 hfin hn hin hd
    set S := rayCross f a b with hS
    have hne : S.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro h; rw [h, Set.ncard_empty] at hn; omega
    obtain ⟨t₀, ht₀S, ht₀min⟩ := Set.exists_min_image S id hfin hne
    set S' := S \ {t₀} with hS'
    have hSins : S = insert t₀ S' := by rw [hS', Set.insert_sdiff_singleton, Set.insert_eq_of_mem ht₀S]
    have hfin' : S'.Finite := hfin.sdiff
    have hsum : ∑ᶠ t ∈ S, (SignType.sign (d t) : ℝ) =
        (SignType.sign (d t₀) : ℝ) + ∑ᶠ t ∈ S', (SignType.sign (d t) : ℝ) := by
      rw [hSins]; exact finsum_mem_insert _ (by simp [hS']) hfin'
    by_cases hS'e : S' = ∅
    · have hS1 : S = {t₀} := by rw [hSins, hS'e, insert_empty_eq]
      rw [hsum, hS'e, finsum_mem_empty, add_zero]
      exact angleVar_oneCross hab hf h0 hS1 (hin ht₀S) (hd t₀ ht₀S).1 (hd t₀ ht₀S).2
    · obtain ⟨t₁, ht₁S', ht₁min⟩ := Set.exists_min_image S' id hfin' (Set.nonempty_iff_ne_empty.2 hS'e)
      have ht₁S : t₁ ∈ S := ht₁S'.1
      have ht₀₁ : t₀ < t₁ := lt_of_le_of_ne (ht₀min t₁ ht₁S) (fun h => ht₁S'.2 h.symm)
      set m := (t₀ + t₁) / 2 with hm
      have ht₀I := hin ht₀S
      have ht₁I := hin ht₁S
      have ham : a ≤ m := by linarith [ht₀I.1]
      have hmb : m ≤ b := by linarith [ht₁I.2]
      have hC1 : rayCross f a m = {t₀} := by
        rw [rayCross_sub le_rfl hmb]
        ext t
        simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
        constructor
        · rintro ⟨htS, -, htm⟩
          by_contra hne'
          have := ht₁min t ⟨htS, hne'⟩
          simp only [id] at this
          linarith
        · rintro rfl; exact ⟨ht₀S, ht₀I.1.le, by linarith⟩
      have hC2 : rayCross f m b = S' := by
        rw [rayCross_sub ham le_rfl]
        ext t
        simp only [mem_inter_iff, mem_Icc, hS', Set.mem_sdiff, mem_singleton_iff]
        constructor
        · rintro ⟨htS, hmt, -⟩
          exact ⟨htS, fun h => by rw [h] at hmt; linarith⟩
        · rintro ⟨htS, hne'⟩
          have := ht₁min t ⟨htS, hne'⟩
          simp only [id] at this
          exact ⟨htS, by linarith, (hin htS).2.le⟩
      have hn' : S'.ncard = n := by
        rw [hS', Set.ncard_sdiff_singleton_of_mem ht₀S, hn]; rfl
      have hA := angleVar_oneCross ham (hf.mono (Icc_subset_Icc le_rfl hmb))
        (fun t ht => h0 t ⟨ht.1, ht.2.trans hmb⟩) hC1 ⟨ht₀I.1, by linarith⟩
        (hd t₀ ht₀S).1 (hd t₀ ht₀S).2
      have hB := ih (a := m) hmb (hf.mono (Icc_subset_Icc ham le_rfl))
        (fun t ht => h0 t ⟨ham.trans ht.1, ht.2⟩) (hC2 ▸ hfin') (by rw [hC2]; exact hn')
        (by
          rw [hC2]; intro t ht
          have := ht₁min t ht
          simp only [id] at this
          exact ⟨by linarith, (hin ht.1).2⟩)
        (by rw [hC2]; exact fun t ht => hd t ht.1)
      rw [hC2] at hB
      rw [angleVar_add ham hmb hf h0, hA, hB, hsum]
      ring

/-- **Crossings of the negative vertical ray.** If `f` avoids `0` on `[a, b]` and meets the open
negative vertical ray only finitely often, at interior times where its first coordinate has a
nonzero derivative, then the variation of the angle of `f` is `argR(f(b)) − argR(f(a))` plus
`2π` times the signed number of crossings (counted positively from left to right). -/
theorem angleVar_ray {f : ℝ → ℝ²} {a b : ℝ} {d : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h0 : ∀ t ∈ Icc a b, f t ≠ 0)
    (hfin : (rayCross f a b).Finite) (hin : rayCross f a b ⊆ Ioo a b)
    (hd : ∀ t ∈ rayCross f a b, HasDerivAt (fun s => f s 0) (d t) t ∧ d t ≠ 0) :
    angleVar f a b = argR (f b) - argR (f a) +
      2 * π * ∑ᶠ t ∈ rayCross f a b, (SignType.sign (d t) : ℝ) :=
  angleVar_ray_aux _ hab hf h0 hfin rfl hin hd

/-! ## The one-dimensional count -/

/-- The zeros of `h` in `[a, b]`. -/
def zeroSet (h : ℝ → ℝ) (a b : ℝ) : Set ℝ := {t ∈ Icc a b | h t = 0}

/-- **Signed zeros.** For `h` continuous on `[a, b]` with finitely many zeros, all interior and
simple, `∑ sgn h' = [h(b) > 0] − [h(a) > 0]`. -/
theorem sum_sign_zeros {h : ℝ → ℝ} {a b : ℝ} {d : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn h (Icc a b)) (hfin : (zeroSet h a b).Finite)
    (hin : zeroSet h a b ⊆ Ioo a b)
    (hd : ∀ t ∈ zeroSet h a b, HasDerivAt h (d t) t ∧ d t ≠ 0) :
    ∑ᶠ t ∈ zeroSet h a b, (SignType.sign (d t) : ℝ) =
      (if 0 < h b then 1 else 0) - (if 0 < h a then 1 else 0) := by
  set f : ℝ → ℝ² := fun t => !₂[h t, -1]
  have hf : ContinuousOn f (Icc a b) := by
    have : f = (fun p : ℝ × ℝ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]) ∘
        (fun t => (h t, (-1 : ℝ))) := by
      funext t; ext i; fin_cases i <;> rfl
    rw [this]
    refine Continuous.comp_continuousOn ?_ (hc.prodMk continuousOn_const)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  have h0 : ∀ t ∈ Icc a b, f t ≠ 0 := fun t _ he => by
    have := congrArg (fun p : ℝ² => p 1) he; simp [f] at this
  have hRC : rayCross f a b = zeroSet h a b := by
    ext t; simp [rayCross, zeroSet, f]
  have hslit : ∀ t ∈ Icc a b, toC (f t) ∈ Complex.slitPlane := fun t _ => by
    rw [Complex.mem_slitPlane_iff]; right; simp [f]
  have hV1 := angleVar_of_slit hab hf hslit
  have hV2 := angleVar_ray (d := d) hab hf h0 (hRC ▸ hfin) (hRC ▸ hin)
    (by rw [hRC]; exact fun t ht => ⟨(hd t ht).1, (hd t ht).2⟩)
  rw [hRC] at hV2
  -- compare the two angles at the endpoints
  have key : ∀ t ∈ Icc a b, h t ≠ 0 →
      argR (f t) - Complex.arg (toC (f t)) = if 0 < h t then 0 else 2 * π := by
    intro t ht hne
    obtain ⟨k, hk⟩ := exists_int_of_u_eq
      (u_eq_of_smul_eq (h0 t ht) (eq_norm_smul_u_argR (f t)) (eq_norm_smul_u_arg (f t)))
    have ha1 := Complex.neg_pi_lt_arg (toC (f t))
    have ha2 : Complex.arg (toC (f t)) < 0 := Complex.arg_neg_iff.2 (by simp [f])
    have hpi := pi_pos
    rcases lt_or_gt_of_ne hne with hn | hp
    · have q := argR_third (w := f t) (by simpa [f] using hn) (by simp [f])
      rw [if_neg (not_lt.2 hn.le)]
      have hlt : (0 : ℝ) < 2 * π * k := by linarith
      have hgt : 2 * π * (k : ℝ) < 4 * π := by linarith
      have hk1 : k = 1 := by
        rcases lt_trichotomy k 1 with h' | h' | h'
        · have : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
          nlinarith
        · exact h'
        · have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
          nlinarith
      rw [hk1] at hk; push_cast at hk; linarith
    · have q := argR_fourth (w := f t) (by simpa [f] using hp) (by simp [f])
      rw [if_pos hp]
      have hlt : -(2 * π) < 2 * π * (k : ℝ) := by linarith
      have hgt : 2 * π * (k : ℝ) < 2 * π := by linarith
      have hk1 : k = 0 := by
        rcases lt_trichotomy k 0 with h' | h' | h'
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
          nlinarith
        · exact h'
        · have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
          nlinarith
      rw [hk1] at hk; push_cast at hk; linarith
  have hna : h a ≠ 0 := fun hz => by
    have := hin ⟨⟨le_rfl, hab⟩, hz⟩; exact lt_irrefl a this.1
  have hnb : h b ≠ 0 := fun hz => by
    have := hin ⟨⟨hab, le_rfl⟩, hz⟩; exact lt_irrefl b this.2
  have ka := key a ⟨le_rfl, hab⟩ hna
  have kb := key b ⟨hab, le_rfl⟩ hnb
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hE : 2 * π * ∑ᶠ t ∈ zeroSet h a b, (SignType.sign (d t) : ℝ) =
      2 * π * ((if 0 < h b then 1 else 0) - (if 0 < h a then 1 else 0)) := by
    split_ifs at ka kb ⊢ <;> linarith
  exact mul_left_cancel₀ hpi.ne' hE

end AngledSofa.Wind
