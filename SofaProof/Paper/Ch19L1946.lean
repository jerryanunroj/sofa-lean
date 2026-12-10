import SofaProof.Paper.Ch19L1942

/-!
# Lemma 19.4.6: the closing curve

Let `a < b` be cuts (in the paper `a = φ'`, `b = χ'`) with `q₂ ≥ 0` on `[a, b]` and the two-time
wall inequality (M). The core `Γ'_core = q|[a,b] · [q(b), X_β(b)] · [X_β(b), X_α(a)] · [X_α(a), q(a)]`
(`coreCyc θ K a b`) has winding number `1_U − 1_{∆'}` almost everywhere above the floor, for an
open `U` inside the region `C'` between the cut lines, and zero below the floor
(`lemma_19_4_6`).

The paper's proof builds a Jordan curve. Here the winding number is computed directly by
counting crossings of the horizontal ray to the left of a generic point (`wind_eq_sum_hray`).
* The two wall segments contribute according to the side of the cut line on which `z` lies
  (`Arc.seg_hsum`).
* The floor segment contributes nothing (`Arc.seg_hsum_flat`).
* By (M), along each horizontal line the later corner lies to the left of the earlier one. The
  crossings of the core to the left of `z` therefore form a terminal segment of all its
  crossings, and their signed count is `[q₂(b) > y] − [q₂(c) > y]` for some `c`
  (`sum_sign_terminal`).

The combination `sin b · A_z(a) + sin(θ − a) · B_z(b)` depends only on the height
(`lam46_eq`) and is negative on the core (`core_lam_neg`). This gives the splitting of `D`
(`cutD_split`) and the shape of `∆'` (`deltaLo_shape`).

Main declarations: `cutCp`, `cutD`, `deltaLo`, `deltaUp`, `wind_core_generic`, `lemma_19_4_6`.
-/

noncomputable section

namespace AngledSofa.Wind

open Real Set Sofa Filter Topology Classical MeasureTheory
open scoped RealInnerProductSpace

/-! ## Counting crossings of a horizontal ray -/

/-- **Horizontal crossings.** If every arc of a closed cycle crosses the horizontal line through
`z` regularly, the winding number about `z` is minus the signed number of crossings of the
horizontal ray to the left of `z`, each counted with the sign of the vertical velocity. -/
theorem wind_eq_sum_hray {n : ℕ} {C : Fin n → Arc} (hC : IsClosedCyc C) (hg : AllGood C)
    {z : ℝ²} (hz : z ∉ supp C)
    (hreg : ∀ i, Obtuse.IsRegularHeight (C i).Y (C i).a (C i).b (z 1)) :
    wind C z = -∑ i, ∑ᶠ t ∈ {t ∈ Obtuse.crossings (C i).Y (C i).a (C i).b (z 1) | (C i).X t < z 0},
      (SignType.sign (deriv (C i).Y t) : ℝ) := by
  have hR : ∀ i, rayCross (fun t => frame (π / 2) (z - (C i).γ t)) (C i).a (C i).b =
      {t ∈ Obtuse.crossings (C i).Y (C i).a (C i).b (z 1) | (C i).X t < z 0} := by
    intro i; ext t
    simp only [rayCross, Obtuse.crossings, Arc.X, Arc.Y, frame_apply0, frame_apply1, cos_pi_div_two,
      sin_pi_div_two, mem_ofPred_eq, PiLp.sub_apply]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by linarith, by linarith⟩
  have key : ∀ i, (C i).var z =
      argR (frame (π / 2) (-((C i).last - z))) - argR (frame (π / 2) (-((C i).first - z))) +
        2 * π * ∑ᶠ t ∈ {t ∈ Obtuse.crossings (C i).Y (C i).a (C i).b (z 1) | (C i).X t < z 0},
          (SignType.sign (-deriv (C i).Y t) : ℝ) := by
    intro i
    have hzi := notMem_img_of_notMem_supp hz i
    rw [Arc.var_eq_frame (hg i) hzi (ψ := fun _ => π / 2) continuousOn_const, sub_self, add_zero,
      ← hR i, neg_sub, neg_sub]
    refine angleVar_ray (hg i).le (continuousOn_frame continuousOn_const
      (continuousOn_const.sub (hg i).cont)) ?_ ?_ ?_ ?_
    · intro t ht h
      rw [frame_eq_zero, sub_eq_zero] at h
      exact hzi ⟨t, ht, h.symm⟩
    · rw [hR i]; exact (hreg i).1.subset (sep_subset _ _)
    · rw [hR i]; intro t ht; exact ((hreg i).2 t ht.1).1
    · rw [hR i]; intro t ht
      obtain ⟨-, hd, hne⟩ := (hreg i).2 t ht.1
      refine ⟨?_, neg_ne_zero.2 hne⟩
      have : (fun s => frame (π / 2) (z - (C i).γ s) 0) = fun s => z 1 - (C i).Y s := by
        funext s
        simp [frame_apply0, Arc.Y, cos_pi_div_two, sin_pi_div_two]
      rw [this]
      exact hd.const_sub _
  rw [wind_eq_of_var hC hz (fun w => argR (frame (π / 2) (-w))) _ key, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← finsum_mem_neg_distrib]
  · refine finsum_mem_congr rfl fun t _ => ?_
    rw [Left.sign_neg]; simp
  · exact (hreg i).1.subset (sep_subset _ _)

/-! ## Segments crossing a horizontal line -/

namespace Arc

@[simp] theorem seg_a (x y : ℝ²) : (seg x y).a = 0 := rfl
@[simp] theorem seg_b (x y : ℝ²) : (seg x y).b = 1 := rfl

theorem seg_Y (x y : ℝ²) (t : ℝ) : (seg x y).Y t = x 1 + t * (y 1 - x 1) := by
  simp [Arc.Y, seg]

theorem seg_X (x y : ℝ²) (t : ℝ) : (seg x y).X t = x 0 + t * (y 0 - x 0) := by
  simp [Arc.X, seg]

theorem hasDerivAt_seg_Y (x y : ℝ²) (t : ℝ) : HasDerivAt (seg x y).Y (y 1 - x 1) t := by
  have h := ((hasDerivAt_id t).mul_const (y 1 - x 1)).const_add (x 1)
  simp only [id, one_mul] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => seg_Y x y s)

theorem deriv_seg_Y (x y : ℝ²) (t : ℝ) : deriv (seg x y).Y t = y 1 - x 1 :=
  (hasDerivAt_seg_Y x y t).deriv

/-- A segment crosses every height other than those of its endpoints regularly. -/
theorem seg_regular {x y : ℝ²} {h : ℝ} (hx : h ≠ x 1) (hy : h ≠ y 1) :
    Obtuse.IsRegularHeight (seg x y).Y 0 1 h := by
  by_cases hxy : x 1 = y 1
  · have he : Obtuse.crossings (seg x y).Y 0 1 h = ∅ := by
      ext t
      simp only [Obtuse.crossings, mem_ofPred_eq, seg_Y, hxy, sub_self, mul_zero, add_zero,
        mem_empty_iff_false, iff_false, not_and]
      exact fun _ h' => hy h'.symm
    rw [Obtuse.IsRegularHeight, he]
    exact ⟨finite_empty, fun t ht => ht.elim⟩
  · have hd : y 1 - x 1 ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
    refine ⟨(finite_singleton ((h - x 1) / (y 1 - x 1))).subset fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨-, ht⟩ := ht
      rw [seg_Y] at ht
      rw [mem_singleton_iff, eq_div_iff hd]; linarith
    · obtain ⟨ht1, ht⟩ := ht
      rw [seg_Y] at ht
      refine ⟨⟨lt_of_le_of_ne ht1.1 ?_, lt_of_le_of_ne ht1.2 ?_⟩, ?_, ?_⟩
      · rintro rfl; apply hx; linarith
      · rintro rfl; apply hy; linarith
      · rw [deriv_seg_Y]; exact hasDerivAt_seg_Y x y t
      · rw [deriv_seg_Y]; exact hd

/-- The signed count of left crossings of a segment lying on the line
`{n₀ p₀ + n₁ p₁ + k = 0}` with `n₀ > 0`: the segment crosses the horizontal line through `z`
strictly between its endpoint heights, and the crossing point is to the left of `z` exactly when
`z` lies on the positive side of the line. -/
theorem seg_hsum {x y z : ℝ²} {n0 n1 k : ℝ} (hn0 : 0 < n0) (hx : n0 * x 0 + n1 * x 1 + k = 0)
    (hy : n0 * y 0 + n1 * y 1 + k = 0) (h0 : z 1 ≠ x 1) (h1 : z 1 ≠ y 1) :
    ∑ᶠ t ∈ {t ∈ Obtuse.crossings (seg x y).Y 0 1 (z 1) | (seg x y).X t < z 0},
      (SignType.sign (deriv (seg x y).Y t) : ℝ) =
    if min (x 1) (y 1) < z 1 ∧ z 1 < max (x 1) (y 1) ∧ 0 < n0 * z 0 + n1 * z 1 + k then
      (SignType.sign (y 1 - x 1) : ℝ) else 0 := by
  simp only [deriv_seg_Y]
  have hL : ∀ t, n0 * (x 0 + t * (y 0 - x 0)) + n1 * (x 1 + t * (y 1 - x 1)) + k = 0 := by
    intro t
    have : n0 * (x 0 + t * (y 0 - x 0)) + n1 * (x 1 + t * (y 1 - x 1)) + k =
      (1 - t) * (n0 * x 0 + n1 * x 1 + k) + t * (n0 * y 0 + n1 * y 1 + k) := by ring
    rw [this, hx, hy]; ring
  split_ifs with hc
  · obtain ⟨hc1, hc2, hc3⟩ := hc
    have hxy : x 1 ≠ y 1 := by
      intro he; rw [he, min_self] at hc1; rw [he, max_self] at hc2; linarith
    have hd : y 1 - x 1 ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
    set s0 := (z 1 - x 1) / (y 1 - x 1)
    have e : s0 * (y 1 - x 1) = z 1 - x 1 := div_mul_cancel₀ _ hd
    have hS : {t ∈ Obtuse.crossings (seg x y).Y 0 1 (z 1) | (seg x y).X t < z 0} = {s0} := by
      ext t
      simp only [Obtuse.crossings, mem_ofPred_eq, seg_Y, seg_X, mem_singleton_iff]
      constructor
      · rintro ⟨⟨-, ht⟩, -⟩
        rw [eq_div_iff hd]; linarith
      · rintro rfl
        have hs : 0 ≤ s0 ∧ s0 ≤ 1 := by
          rcases lt_or_gt_of_ne hxy with hl | hl
          · rw [min_eq_left hl.le] at hc1; rw [max_eq_right hl.le] at hc2
            constructor <;> nlinarith
          · rw [min_eq_right hl.le] at hc1; rw [max_eq_left hl.le] at hc2
            constructor <;> nlinarith
        refine ⟨⟨hs, by linarith⟩, ?_⟩
        have h2 := hL s0
        have h3 : 0 < n0 * (z 0 - (x 0 + s0 * (y 0 - x 0))) := by
          have : n0 * (z 0 - (x 0 + s0 * (y 0 - x 0))) =
            (n0 * z 0 + n1 * z 1 + k) - (n0 * (x 0 + s0 * (y 0 - x 0)) +
              n1 * (x 1 + s0 * (y 1 - x 1)) + k) := by rw [e]; ring
          rw [this, h2]; linarith
        have := (pos_iff_pos_of_mul_pos h3).1 hn0
        linarith
    rw [hS, finsum_mem_singleton]
  · have hS : {t ∈ Obtuse.crossings (seg x y).Y 0 1 (z 1) | (seg x y).X t < z 0} = ∅ := by
      ext t
      simp only [Obtuse.crossings, mem_ofPred_eq, seg_Y, seg_X, mem_empty_iff_false, iff_false]
      rintro ⟨⟨ht, hY⟩, hX⟩
      apply hc
      have hne0 : t ≠ 0 := by rintro rfl; apply h0; linarith
      have hne1 : t ≠ 1 := by rintro rfl; apply h1; linarith
      have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne0)
      have ht1 : t < 1 := lt_of_le_of_ne ht.2 hne1
      refine ⟨?_, ?_, ?_⟩
      · rcases le_total (x 1) (y 1) with hl | hl
        · rw [min_eq_left hl]
          rcases hl.lt_or_eq with hl | hl
          · nlinarith
          · exact absurd (by rw [← hY, hl]; ring) h1
        · rw [min_eq_right hl]
          rcases hl.lt_or_eq with hl | hl
          · nlinarith
          · exact absurd (by rw [← hY, hl]; ring) h0
      · rcases le_total (x 1) (y 1) with hl | hl
        · rw [max_eq_right hl]
          rcases hl.lt_or_eq with hl | hl
          · nlinarith
          · exact absurd (by rw [← hY, hl]; ring) h1
        · rw [max_eq_left hl]
          rcases hl.lt_or_eq with hl | hl
          · nlinarith
          · exact absurd (by rw [← hY, hl]; ring) h0
      · have h2 := hL t
        have : n0 * z 0 + n1 * z 1 + k = n0 * (z 0 - (x 0 + t * (y 0 - x 0))) := by
          rw [← hY]; linarith
        rw [this]
        exact mul_pos hn0 (by linarith)
    rw [hS, finsum_mem_empty]

/-- A horizontal segment at another height is not crossed. -/
theorem seg_hsum_flat {x y z : ℝ²} (hxy : x 1 = y 1) (h0 : z 1 ≠ x 1) :
    ∑ᶠ t ∈ {t ∈ Obtuse.crossings (seg x y).Y 0 1 (z 1) | (seg x y).X t < z 0},
      (SignType.sign (deriv (seg x y).Y t) : ℝ) = 0 := by
  have hS : {t ∈ Obtuse.crossings (seg x y).Y 0 1 (z 1) | (seg x y).X t < z 0} = ∅ := by
    ext t
    simp only [Obtuse.crossings, mem_ofPred_eq, seg_Y, hxy, sub_self, mul_zero, add_zero,
      mem_empty_iff_false, iff_false]
    rintro ⟨⟨-, hY⟩, -⟩
    exact h0 (by rw [← hY, hxy])
  rw [hS, finsum_mem_empty]

end Arc

/-! ## Zeros on a terminal segment -/

/-- **Signed zeros on a terminal segment.** If `S` is a set of zeros of `h` closed upward among
all zeros, the signed count of `S` is `[h(b) > 0] − [h(c) > 0]` for some `c ∈ [a, b]` with
`h(c) ≠ 0`. -/
theorem sum_sign_terminal {h : ℝ → ℝ} {a b : ℝ} {d : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn h (Icc a b)) (hfin : (zeroSet h a b).Finite)
    (hin : zeroSet h a b ⊆ Ioo a b)
    (hd : ∀ t ∈ zeroSet h a b, HasDerivAt h (d t) t ∧ d t ≠ 0) {S : Set ℝ}
    (hS : S ⊆ zeroSet h a b) (hup : ∀ s ∈ S, ∀ t ∈ zeroSet h a b, s ≤ t → t ∈ S) :
    ∃ c ∈ Icc a b, h c ≠ 0 ∧ ∑ᶠ t ∈ S, (SignType.sign (d t) : ℝ) =
      (if 0 < h b then 1 else 0) - (if 0 < h c then 1 else 0) := by
  have hnz : ∀ c ∈ Icc a b, c ∉ Ioo a b → h c ≠ 0 := fun c hc' hn he =>
    hn (hin ⟨hc', he⟩)
  have hb : h b ≠ 0 := hnz b ⟨hab, le_rfl⟩ fun h' => lt_irrefl _ h'.2
  rcases S.eq_empty_or_nonempty with he | hne
  · exact ⟨b, ⟨hab, le_rfl⟩, hb, by rw [he, finsum_mem_empty]; ring⟩
  have hSf : S.Finite := hfin.subset hS
  obtain ⟨m, hmS, hmin⟩ := hSf.exists_minimal hne
  have hmin' : ∀ s ∈ S, m ≤ s := fun s hs => by
    rcases le_total m s with h' | h'
    · exact h'
    · exact hmin hs h'
  have hmZ := hS hmS
  set L := {t ∈ zeroSet h a b | t < m}
  -- the general step: zeros in `[c, b]` are exactly `S`
  have step : ∀ c ∈ Icc a b, h c ≠ 0 → zeroSet h c b = S →
      ∃ c ∈ Icc a b, h c ≠ 0 ∧ ∑ᶠ t ∈ S, (SignType.sign (d t) : ℝ) =
        (if 0 < h b then 1 else 0) - (if 0 < h c then 1 else 0) := by
    intro c hcI hc0 hZ
    refine ⟨c, hcI, hc0, ?_⟩
    rw [← hZ]
    have hsub : zeroSet h c b ⊆ zeroSet h a b := fun t ht => ⟨⟨hcI.1.trans ht.1.1, ht.1.2⟩, ht.2⟩
    refine sum_sign_zeros hcI.2 (hc.mono (Icc_subset_Icc_left hcI.1)) (hfin.subset hsub)
      (fun t ht => ⟨lt_of_le_of_ne ht.1.1 fun e => hc0 (e ▸ ht.2), (hin (hsub ht)).2⟩)
      fun t ht => hd t (hsub ht)
  rcases L.eq_empty_or_nonempty with hL | hL
  · refine step a ⟨le_rfl, hab⟩ (hnz a ⟨le_rfl, hab⟩ fun h' => lt_irrefl _ h'.1) ?_
    ext t
    constructor
    · intro ht
      refine hup m hmS t ht ?_
      by_contra hlt; push Not at hlt
      have : t ∈ L := ⟨ht, hlt⟩
      rw [hL] at this; exact this
    · exact fun ht => hS ht
  · obtain ⟨p, hpL, hmax⟩ := (hfin.subset (sep_subset _ _)).exists_maximal hL
    have hmax' : ∀ s ∈ L, s ≤ p := fun s hs => by
      rcases le_total s p with h' | h'
      · exact h'
      · exact hmax hs h'
    have hpm : p < m := hpL.2
    set c := (p + m) / 2
    have hcI : c ∈ Icc a b := ⟨show a ≤ (p + m) / 2 by linarith [hpL.1.1.1],
      show (p + m) / 2 ≤ b by linarith [hmZ.1.2]⟩
    have hc0 : h c ≠ 0 := by
      intro he
      have : c ∈ L := ⟨⟨hcI, he⟩, by simp only [c]; linarith⟩
      have := hmax' c this; simp only [c] at this; linarith
    refine step c hcI hc0 ?_
    ext t
    constructor
    · intro ht
      have htZ : t ∈ zeroSet h a b := ⟨⟨hcI.1.trans ht.1.1, ht.1.2⟩, ht.2⟩
      refine hup m hmS t htZ ?_
      by_contra hlt; push Not at hlt
      have := hmax' t ⟨htZ, hlt⟩
      have := ht.1.1; simp only [c] at this; linarith
    · intro ht
      have htZ := hS ht
      have := hmin' t ht
      exact ⟨⟨by simp only [c]; linarith, htZ.1.2⟩, htZ.2⟩

/-- A property of almost every height holds at the height of almost every point. -/
theorem ae_coord_one {P : ℝ → Prop} (h : ∀ᵐ y, P y) : ∀ᵐ z : ℝ², P (z 1) := by
  set N := toMeasurable volume {y | ¬ P y}
  have hN : volume N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  have hmN : MeasurableSet N := measurableSet_toMeasurable _ _
  rw [ae_iff]
  refine measure_mono_null (t := Acute.toProdN ⁻¹' (univ ×ˢ N)) (fun z hz => ?_) ?_
  · exact ⟨mem_univ _, subset_toMeasurable _ _ hz⟩
  · rw [Acute.toProdN_measurePreserving.measure_preimage (MeasurableSet.univ.prod hmN).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, hN, mul_zero]

end AngledSofa.Wind

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa Filter Topology Classical MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.Wind
open scoped RealInnerProductSpace

variable {θ : ℝ} {K : Set ℝ²}

/-! ## The regions of Lemma 19.4.6 -/

/-- `C' = {A_z(a) ≤ 0, B_z(b) ≤ 0}`: the closed region between the two cut lines. -/
def cutCp (θ : ℝ) (K : Set ℝ²) (a b : ℝ) : Set ℝ² :=
  {z | wallAz θ K z a ≤ 0 ∧ wallBz θ K z b ≤ 0}

/-- `D = {A_z(a) > 0, B_z(b) > 0}`: the region beyond both cut lines. -/
def cutD (θ : ℝ) (K : Set ℝ²) (a b : ℝ) : Set ℝ² :=
  {z | 0 < wallAz θ K z a ∧ 0 < wallBz θ K z b}

/-- `∆' = D ∩ {0 < z₂ < min_{[a,b]} q₂}`. -/
def deltaLo (θ : ℝ) (K : Set ℝ²) (a b : ℝ) : Set ℝ² :=
  {z | z ∈ cutD θ K a b ∧ 0 < z 1 ∧ ∀ t ∈ Icc a b, z 1 < cornerH θ K t}

/-- `∆↑ = D ∩ {z₂ > max_{[a,b]} q₂}`. -/
def deltaUp (θ : ℝ) (K : Set ℝ²) (a b : ℝ) : Set ℝ² :=
  {z | z ∈ cutD θ K a b ∧ ∀ t ∈ Icc a b, cornerH θ K t < z 1}

theorem wallAz_coords (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (t : ℝ) :
    wallAz θ K z t = sin (θ - t) * (z 0 - innerC θ K t 0) + cos (θ - t) * (z 1 - innerC θ K t 1) := by
  simp only [wallAz, inner_eq, PiLp.sub_apply, u_al_zero, u_al_one]; ring

theorem wallBz_coords (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (t : ℝ) :
    wallBz θ K z t = -sin t * (z 0 - innerC θ K t 0) + cos t * (z 1 - innerC θ K t 1) := by
  simp only [wallBz, inner_eq, PiLp.sub_apply, u_be_zero, u_be_one]; ring

/-- The combination `Λ = sin b · A(a) + sin(θ − a) · B(b)` of the two cut-line functions depends
only on the height, with slope `sin(θ − a + b)`. -/
theorem lam46_eq (θ : ℝ) (K : Set ℝ²) (a b : ℝ) (z w : ℝ²) :
    (sin b * wallAz θ K z a + sin (θ - a) * wallBz θ K z b) -
      (sin b * wallAz θ K w a + sin (θ - a) * wallBz θ K w b) =
      sin (θ - a + b) * (z 1 - w 1) := by
  rw [wallAz_coords, wallAz_coords, wallBz_coords, wallBz_coords, sin_add]; ring

theorem core_wallAz_le {a b : ℝ} (hM : TwoTimeM θ K a b) {t : ℝ} (ht : t ∈ Icc a b) :
    wallAz θ K (innerC θ K t) a ≤ 0 := by
  rcases ht.1.lt_or_eq with h | h
  · exact (hM a t le_rfl h ht.2).1.le
  · rw [← h, wallAz_innerC]

theorem core_wallBz_le {a b : ℝ} (hM : TwoTimeM θ K a b) {t : ℝ} (ht : t ∈ Icc a b) :
    wallBz θ K (innerC θ K t) b ≤ 0 := by
  rcases ht.2.lt_or_eq with h | h
  · exact (hM t b ht.1 h le_rfl).2.le
  · rw [h, wallBz_innerC]

section Core

variable {a b : ℝ} (hθπ : θ < π) (ha : 0 < a) (hab : a < b) (hb : b < θ) (hM : TwoTimeM θ K a b)
include hθπ ha hab hb hM

/-- The core lies strictly on the negative side of `Λ`. -/
theorem core_lam_neg {t : ℝ} (ht : t ∈ Icc a b) :
    sin b * wallAz θ K (innerC θ K t) a + sin (θ - a) * wallBz θ K (innerC θ K t) b < 0 := by
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi (ha.trans hab) (by linarith)
  have hsa : 0 < sin (θ - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hA := core_wallAz_le hM ht
  have hB := core_wallBz_le hM ht
  rcases ht.1.lt_or_eq with h | h
  · have := (hM a t le_rfl h ht.2).1
    nlinarith
  · have := (hM a b le_rfl hab le_rfl).2
    subst h
    rw [wallAz_innerC]
    nlinarith

/-- **The splitting of `D`.** Above the floor, `D` lies below or above the whole core. -/
theorem cutD_split {z : ℝ²} (hz : z ∈ cutD θ K a b) (hz1 : 0 < z 1) :
    z ∈ deltaLo θ K a b ∨ z ∈ deltaUp θ K a b := by
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi (ha.trans hab) (by linarith)
  have hsa : 0 < sin (θ - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hL : 0 < sin b * wallAz θ K z a + sin (θ - a) * wallBz θ K z b := by
    have := hz.1; have := hz.2; positivity
  by_contra hc
  simp only [deltaLo, deltaUp, mem_ofPred_eq, not_or, not_and, not_forall, not_lt] at hc
  obtain ⟨t1, ht1, h1⟩ := hc.1 hz hz1
  obtain ⟨t2, ht2, h2⟩ := hc.2 hz
  have e1 := lam46_eq θ K a b z (innerC θ K t1)
  have e2 := lam46_eq θ K a b z (innerC θ K t2)
  have n1 := core_lam_neg hθπ ha hab hb hM ht1
  have n2 := core_lam_neg hθπ ha hab hb hM ht2
  change cornerH θ K t1 ≤ z 1 at h1
  change z 1 ≤ cornerH θ K t2 at h2
  unfold cornerH at h1 h2
  rcases le_total 0 (sin (θ - a + b)) with hk | hk
  · nlinarith
  · nlinarith

/-- `∆'` is empty unless `X_α(a)₁ < X_β(b)₁`, and then it is the part of `D` above the floor,
the open triangle between the two cut lines and the floor. -/
theorem deltaLo_shape :
    deltaLo θ K a b = ∅ ∨ (footAl θ K a 0 < footBe θ K b 0 ∧
      deltaLo θ K a b = {z | 0 < z 1 ∧ z ∈ cutD θ K a b}) := by
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi (ha.trans hab) (by linarith)
  have hsa : 0 < sin (θ - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  rcases (deltaLo θ K a b).eq_empty_or_nonempty with he | ⟨z, hz⟩
  · exact Or.inl he
  right
  obtain ⟨hzD, hz1, hzq⟩ := hz
  have hL : 0 < sin b * wallAz θ K z a + sin (θ - a) * wallBz θ K z b := by
    have := hzD.1; have := hzD.2; positivity
  have na := core_lam_neg hθπ ha hab hb hM haI
  have ea := lam46_eq θ K a b z (innerC θ K a)
  have hza : z 1 < innerC θ K a 1 := hzq a haI
  have hk : sin (θ - a + b) < 0 := by nlinarith
  -- the slope is negative, so `Λ` is positive at the foot `X_α(a)`
  have fa : footAl θ K a 1 = 0 := footAl_one hsa.ne'
  have fb : footBe θ K b 1 = 0 := footBe_one hsb.ne'
  have ef := lam46_eq θ K a b (footAl θ K a) z
  rw [wallAz_footAl, fa] at ef
  have hBf : 0 < wallBz θ K (footAl θ K a) b := by nlinarith
  have hBb := wallBz_footBe θ K b
  rw [wallBz_coords, fa] at hBf
  rw [wallBz_coords, fb] at hBb
  have hpos : 0 < sin b * (footBe θ K b 0 - footAl θ K a 0) := by linarith
  refine ⟨by linarith [(pos_iff_pos_of_mul_pos hpos).1 hsb], ?_⟩
  ext w
  constructor
  · rintro ⟨hw, hw1, -⟩; exact ⟨hw1, hw⟩
  · rintro ⟨hw1, hw⟩
    rcases cutD_split hθπ ha hab hb hM hw hw1 with h | h
    · exact h
    · exfalso
      have hwa : innerC θ K a 1 < w 1 := h.2 a haI
      have ew := lam46_eq θ K a b w (innerC θ K a)
      have : 0 < sin b * wallAz θ K w a + sin (θ - a) * wallBz θ K w b := by
        have := hw.1; have := hw.2; positivity
      nlinarith

end Core

theorem ite_up {H y : ℝ} (P : Prop) (hH : 0 ≤ H) (hy : 0 < y) :
    (if min 0 H < y ∧ y < max 0 H ∧ P then (SignType.sign (H - 0) : ℝ) else 0) =
      if y < H ∧ P then 1 else 0 := by
  rw [min_eq_left hH, max_eq_right hH]
  by_cases h : y < H ∧ P
  · rw [if_pos ⟨hy, h.1, h.2⟩, if_pos h, sub_zero, sign_pos (by linarith [h.1])]; rfl
  · rw [if_neg (fun h' => h ⟨h'.2.1, h'.2.2⟩), if_neg h]

theorem ite_down {H y : ℝ} (P : Prop) (hH : 0 ≤ H) (hy : 0 < y) :
    (if min H 0 < y ∧ y < max H 0 ∧ P then (SignType.sign (0 - H) : ℝ) else 0) =
      if y < H ∧ P then -1 else 0 := by
  rw [min_eq_right hH, max_eq_left hH]
  by_cases h : y < H ∧ P
  · rw [if_pos ⟨hy, h.1, h.2⟩, if_pos h, zero_sub, sign_neg (by linarith [h.1])]; rfl
  · rw [if_neg (fun h' => h ⟨h'.2.1, h'.2.2⟩), if_neg h]

/-- **The winding number of the core at a generic point** (the computation in the proof of
Lemma 19.4.6), by counting crossings of the horizontal ray to the left of `z`. -/
theorem wind_core_generic (hθπ : θ < π) (hK : IsCapI θ K) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < θ) (hM : TwoTimeM θ K a b) (hq2 : ∀ t ∈ Icc a b, 0 ≤ cornerH θ K t) {z : ℝ²}
    (hz1 : 0 < z 1) (hA : wallAz θ K z a ≠ 0) (hB : wallBz θ K z b ≠ 0)
    (hq : ∀ t ∈ Icc a b, innerC θ K t ≠ z)
    (hreg : Obtuse.IsRegularHeight (fun t => innerC θ K t 1) a b (z 1)) :
    z ∉ supp (coreCyc θ K a b) ∧
    (0 < wallBz θ K z b → wind (coreCyc θ K a b) z =
      -(if z 1 < cornerH θ K a ∧ 0 < wallAz θ K z a then 1 else 0)) ∧
    (wallBz θ K z b < 0 → 0 < wallAz θ K z a → wind (coreCyc θ K a b) z = 0) ∧
    (wallBz θ K z b < 0 → wallAz θ K z a < 0 →
      ∃ c ∈ Icc a b, wind (coreCyc θ K a b) z = if z 1 < cornerH θ K c then 1 else 0) := by
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi (ha.trans hab) (by linarith)
  have hsa : 0 < sin (θ - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have fa : footAl θ K a 1 = 0 := footAl_one hsa.ne'
  have fb : footBe θ K b 1 = 0 := footBe_one hsb.ne'
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hqa : z 1 ≠ innerC θ K a 1 := fun h =>
    lt_irrefl a ((hreg.2 a ⟨haI, h.symm⟩).1.1)
  have hqb : z 1 ≠ innerC θ K b 1 := fun h =>
    lt_irrefl b ((hreg.2 b ⟨hbI, h.symm⟩).1.2)
  have hqa0 : 0 ≤ innerC θ K a 1 := hq2 a haI
  have hqb0 : 0 ≤ innerC θ K b 1 := hq2 b hbI
  -- the trace avoids `z`
  have n1 : z ∉ (⟨innerC θ K, a, b⟩ : Arc).img := by rintro ⟨t, ht, h⟩; exact hq t ht h
  have n4 : z ∉ (Arc.seg (innerC θ K b) (footBe θ K b)).img :=
    notMem_seg_wallB (wallBz_innerC θ K b) (wallBz_footBe θ K b) hB
  obtain ⟨n6, -⟩ := var_floor_seg fb fa hz1
  obtain ⟨n0, -⟩ := var_seg_wall (x := footAl θ K a) (y := innerC θ K a)
    (wallAz_footAl θ K a) (wallAz_innerC θ K a) hA
  have hzS : z ∉ supp (coreCyc θ K a b) := by
    intro h; obtain ⟨i, hi⟩ := mem_iUnion.1 h
    fin_cases i
    · exact n1 hi
    · exact n4 hi
    · exact n6 hi
    · exact n0 hi
  refine ⟨hzS, ?_⟩
  have hregs : ∀ i, Obtuse.IsRegularHeight (coreCyc θ K a b i).Y (coreCyc θ K a b i).a
      (coreCyc θ K a b i).b (z 1) := by
    intro i; fin_cases i
    · exact hreg
    · exact Arc.seg_regular hqb (by rw [fb]; exact hz1.ne')
    · exact Arc.seg_regular (by rw [fb]; exact hz1.ne') (by rw [fa]; exact hz1.ne')
    · exact Arc.seg_regular (by rw [fa]; exact hz1.ne') hqa
  have hw := wind_eq_sum_hray (coreCyc_closed θ K a b) (coreCyc_good hK hab.le) hzS hregs
  rw [Fin.sum_univ_four] at hw
  have e0 : coreCyc θ K a b 0 = ⟨innerC θ K, a, b⟩ := rfl
  have e1 : coreCyc θ K a b 1 = Arc.seg (innerC θ K b) (footBe θ K b) := rfl
  have e2 : coreCyc θ K a b 2 = Arc.seg (footBe θ K b) (footAl θ K a) := rfl
  have e3 : coreCyc θ K a b 3 = Arc.seg (footAl θ K a) (innerC θ K a) := rfl
  simp only [e0, e1, e2, e3, Arc.seg_a, Arc.seg_b] at hw
  -- the three segments
  have S1 := Arc.seg_hsum (x := innerC θ K b) (y := footBe θ K b) (z := z) (n0 := sin b)
    (n1 := -cos b) (k := -(sin b * innerC θ K b 0) + cos b * innerC θ K b 1) hsb (by ring)
    (by have := wallBz_footBe θ K b; rw [wallBz_coords] at this; linarith) hqb
    (by rw [fb]; exact hz1.ne')
  rw [show sin b * z 0 + -cos b * z 1 + (-(sin b * innerC θ K b 0) + cos b * innerC θ K b 1) =
    -wallBz θ K z b by rw [wallBz_coords]; ring] at S1
  simp only [fb, neg_pos] at S1
  rw [ite_down _ hqb0 hz1] at S1
  have S2 := Arc.seg_hsum_flat (x := footBe θ K b) (y := footAl θ K a) (z := z) (by rw [fa, fb])
    (by rw [fb]; exact hz1.ne')
  have S3 := Arc.seg_hsum (x := footAl θ K a) (y := innerC θ K a) (z := z) (n0 := sin (θ - a))
    (n1 := cos (θ - a)) (k := -(sin (θ - a) * innerC θ K a 0 + cos (θ - a) * innerC θ K a 1)) hsa
    (by have := wallAz_footAl θ K a; rw [wallAz_coords] at this; linarith) (by ring)
    (by rw [fa]; exact hz1.ne') hqa
  rw [show sin (θ - a) * z 0 + cos (θ - a) * z 1 + -(sin (θ - a) * innerC θ K a 0 +
    cos (θ - a) * innerC θ K a 1) = wallAz θ K z a by rw [wallAz_coords]; ring] at S3
  simp only [fa] at S3
  rw [ite_up _ hqa0 hz1] at S3
  rw [S1, S2, S3, add_zero] at hw
  -- the core
  set Yc : ℝ → ℝ := fun t => innerC θ K t 1 with hYc
  change wind _ z = -((∑ᶠ t ∈ {t | t ∈ crossings Yc a b (z 1) ∧ innerC θ K t 0 < z 0},
    (SignType.sign (deriv Yc t) : ℝ) + _) + _) at hw
  set hh : ℝ → ℝ := fun t => Yc t - z 1 with hhh
  have hZ : zeroSet hh a b = crossings Yc a b (z 1) := by
    ext t; simp only [zeroSet, crossings, mem_ofPred_eq, hhh, sub_eq_zero]
  have hcont : ContinuousOn hh (Icc a b) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_innerC_of hK)).sub continuous_const).continuousOn
  have hfin : (zeroSet hh a b).Finite := hZ ▸ hreg.1
  have hin : zeroSet hh a b ⊆ Ioo a b := fun t ht => (hreg.2 t (hZ ▸ ht)).1
  have hd : ∀ t ∈ zeroSet hh a b, HasDerivAt hh (deriv Yc t) t ∧ deriv Yc t ≠ 0 := by
    intro t ht
    obtain ⟨-, h1, h2⟩ := hreg.2 t (hZ ▸ ht)
    exact ⟨h1.sub_const _, h2⟩
  rw [← hZ] at hw
  have hhb : (0 < hh b) ↔ z 1 < innerC θ K b 1 := sub_pos
  have hha : (0 < hh a) ↔ z 1 < innerC θ K a 1 := sub_pos
  -- the crossing points relative to `z`
  have hcross : ∀ t ∈ zeroSet hh a b, innerC θ K t 1 = z 1 := fun t ht => by
    have := ht.2; simp only [hhh, Yc, sub_eq_zero] at this; exact this
  refine ⟨fun hBp => ?_, fun hBn hAp => ?_, fun hBn hAn => ?_⟩
  · -- `B_z(b) > 0`: no crossing point lies to the left of `z`
    have hE : {t | t ∈ zeroSet hh a b ∧ innerC θ K t 0 < z 0} = ∅ := by
      ext t
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro ht
      have hB' := core_wallBz_le hM ht.1
      have e := wallBz_coords θ K z b
      have e' := wallBz_coords θ K (innerC θ K t) b
      rw [hcross t ht] at e'
      have : 0 < sin b * (innerC θ K t 0 - z 0) := by nlinarith
      linarith [(pos_iff_pos_of_mul_pos this).1 hsb]
    rw [hE, finsum_mem_empty, if_neg (fun h => by linarith [h.2]), zero_add, zero_add] at hw
    exact hw
  · -- `B_z(b) < 0 < A_z(a)`: every crossing point lies to the left of `z`
    have hE : {t | t ∈ zeroSet hh a b ∧ innerC θ K t 0 < z 0} = zeroSet hh a b := by
      ext t
      simp only [mem_ofPred_eq, and_iff_left_iff_imp]
      intro ht
      have hA' := core_wallAz_le hM ht.1
      have e := wallAz_coords θ K z a
      have e' := wallAz_coords θ K (innerC θ K t) a
      rw [hcross t ht] at e'
      have : 0 < sin (θ - a) * (z 0 - innerC θ K t 0) := by nlinarith
      linarith [(pos_iff_pos_of_mul_pos this).1 hsa]
    rw [hE, sum_sign_zeros hab.le hcont hfin hin hd] at hw
    rw [hw]
    by_cases h1 : z 1 < innerC θ K b 1 <;> by_cases h2 : z 1 < innerC θ K a 1 <;>
      simp [h1, h2, hhb, hha, hBn, hAp]
  · -- `A_z(a) < 0` and `B_z(b) < 0`: the crossings to the left form a terminal segment
    obtain ⟨c, hcI, hc0, hsum⟩ := sum_sign_terminal hab.le hcont hfin hin hd
      (S := {t | t ∈ zeroSet hh a b ∧ innerC θ K t 0 < z 0}) (fun t ht => ht.1)
      (fun s hs t ht hst => by
        refine ⟨ht, ?_⟩
        rcases hst.lt_or_eq with hst | hst
        · have h := (hM s t hs.1.1.1 hst ht.1.2).1
          have e' := wallAz_coords θ K (innerC θ K t) s
          rw [hcross t ht, ← hcross s hs.1, sub_self, mul_zero, add_zero] at e'
          have hss : 0 < sin (θ - s) := sin_sub_pos_of hθπ ha hb hs.1.1
          have : innerC θ K t 0 < innerC θ K s 0 := by
            by_contra hc; push Not at hc; nlinarith
          linarith [hs.2]
        · rw [← hst]; exact hs.2)
    refine ⟨c, hcI, ?_⟩
    rw [hw, hsum]
    have hhc : (0 < hh c) ↔ z 1 < innerC θ K c 1 := sub_pos
    change _ = if z 1 < innerC θ K c 1 then (1 : ℝ) else 0
    by_cases h1 : z 1 < innerC θ K b 1 <;> by_cases h2 : z 1 < innerC θ K c 1 <;>
      simp [h1, h2, hhb, hhc, hBn, not_lt.2 hAn.le]

theorem seg_img_height {x y : ℝ²} (hx : 0 ≤ x 1) (hy : 0 ≤ y 1) :
    ∀ p ∈ (Arc.seg x y).img, 0 ≤ p 1 := by
  rintro p ⟨t, ht, rfl⟩
  have h0 : (0 : ℝ) ≤ t := ht.1
  have h1 : t ≤ 1 := ht.2
  simp only [Arc.seg, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  nlinarith

theorem inner_sub_u_neg_pi_div_two (p z : ℝ²) : ⟪p - z, u (-(π / 2))⟫ = z 1 - p 1 := by
  simp [inner_eq, u, cos_neg, sin_neg]

/-- **Lemma 19.4.6 (The closing curve).** Let `π/2 < θ < π`, `K` a regular cap and
`0 < a < b < θ` cuts with `q₂ ≥ 0` on `[a, b]` and the two-time wall inequality (M) on `[a, b]`.
Write `C' = {A_z(a) ≤ 0, B_z(b) ≤ 0}` (`cutCp`), `D = {A_z(a) > 0, B_z(b) > 0}` (`cutD`),
`∆' = D ∩ {0 < z₂ < min q₂}` (`deltaLo`) and `∆↑ = D ∩ {z₂ > max q₂}` (`deltaUp`), the minimum
and maximum taken over `[a, b]`. Then:
* the part of `D` above the floor is covered by `∆'` and `∆↑`;
* there is an open `U ⊆ C'` with `wind(Γ'_core, z) = 1_U(z) − 1_{∆'}(z)` for almost every `z`
  above the floor, where `Γ'_core = coreCyc θ K a b`;
* below the floor the winding number vanishes;
* `∆'` is empty unless `X_α(a)₁ < X_β(b)₁`, and in that case it is the part of `D` above the
  floor, the open triangle between the two cut lines and the floor.

The paper states the lemma for cuts `φ' < χ'` in the setting of Section 19.4, where `K` is a
regular cap and `0 < φ' < χ' < θ`; these are the hypotheses used here. -/
theorem lemma_19_4_6 (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < θ) (hq2 : ∀ t ∈ Icc a b, 0 ≤ cornerH θ K t)
    (hM : TwoTimeM θ K a b) :
    (∀ z ∈ cutD θ K a b, 0 < z 1 → z ∈ deltaLo θ K a b ∨ z ∈ deltaUp θ K a b) ∧
    (∃ U : Set ℝ², IsOpen U ∧ U ⊆ cutCp θ K a b ∧
      ∀ᵐ z ∂(volume : Measure ℝ²), 0 < z 1 →
        wind (coreCyc θ K a b) z = U.indicator 1 z - (deltaLo θ K a b).indicator 1 z) ∧
    (∀ z : ℝ², z 1 < 0 → wind (coreCyc θ K a b) z = 0) ∧
    (deltaLo θ K a b = ∅ ∨ (footAl θ K a 0 < footBe θ K b 0 ∧
      deltaLo θ K a b = {z | 0 < z 1 ∧ z ∈ cutD θ K a b})) := by
  have hC := coreCyc_closed θ K a b
  have hg := coreCyc_good hK.isCap hab.le
  refine ⟨fun z hz hz1 => cutD_split hθπ ha hab hb hM hz hz1, ?_, ?_,
    deltaLo_shape hθπ ha hab hb hM⟩
  · set U : Set ℝ² := {z | z ∉ supp (coreCyc θ K a b) ∧ wallAz θ K z a < 0 ∧
      wallBz θ K z b < 0 ∧ wind (coreCyc θ K a b) z = 1} with hU
    have hAc : Continuous fun w => wallAz θ K w a := by
      unfold wallAz; exact (continuous_id.sub continuous_const).inner continuous_const
    have hBc : Continuous fun w => wallBz θ K w b := by
      unfold wallBz; exact (continuous_id.sub continuous_const).inner continuous_const
    refine ⟨U, isOpen_iff_mem_nhds.2 fun z hz => ?_, fun z hz => ⟨hz.2.1.le, hz.2.2.1.le⟩, ?_⟩
    · have h2 : ∀ᶠ w in 𝓝 z, wallAz θ K w a < 0 := hAc.continuousAt.eventually (gt_mem_nhds hz.2.1)
      have h3 : ∀ᶠ w in 𝓝 z, wallBz θ K w b < 0 :=
        hBc.continuousAt.eventually (gt_mem_nhds hz.2.2.1)
      filter_upwards [wind_eventually_eq hC hg hz.1, h2, h3] with w hw1 hw2 hw3
      exact ⟨hw1.1, hw2, hw3, hw1.2.trans hz.2.2.2⟩
    · have h0 : (⟨innerC θ K, a, b⟩ : Arc).C1 := coreCyc_C1 hθ1 hθπ hK ha hab.le hb 0
      obtain ⟨Cl, hCl⟩ := h0.lipschitz_coord 1
      have hCl' : LipschitzOnWith Cl (fun s => innerC θ K s 1) (Icc a b) := hCl
      have hr := (Obtuse.Banach.indicatrix hCl' hab.le (g := fun _ => (0 : ℝ)) integrableOn_zero
        (Z := ∅) measure_empty).1
      filter_upwards [compl_mem_ae_iff.2 (volume_excA hθ1 hθπ hK a b),
        compl_mem_ae_iff.2 (volume_wallBz_zero θ K b),
        ae_coord_one (hr.mono fun y hy => hy.1)] with z hz hzB hreg hz1
      have hBz : wallBz θ K z b ≠ 0 := hzB
      obtain ⟨hA, -, hq, -⟩ := generic_of_notMem_excA ha hb hz
      obtain ⟨hzS, W1, W2, W3⟩ :=
        wind_core_generic hθπ hK.isCap ha hab hb hM hq2 hz1 hA hBz hq hreg
      have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
      rcases lt_or_gt_of_ne hBz with hBn | hBp
      · have hnL : z ∉ deltaLo θ K a b := fun h => by linarith [h.1.2]
        rw [indicator_of_notMem hnL, sub_zero]
        rcases lt_or_gt_of_ne hA with hAn | hAp
        · obtain ⟨c, -, hc⟩ := W3 hBn hAn
          by_cases h1 : z 1 < cornerH θ K c
          · rw [if_pos h1] at hc
            rw [indicator_of_mem (show z ∈ U from ⟨hzS, hAn, hBn, hc⟩), hc]; rfl
          · rw [if_neg h1] at hc
            rw [indicator_of_notMem (fun h : z ∈ U => by rw [h.2.2.2] at hc; norm_num at hc), hc]
        · rw [indicator_of_notMem (fun h : z ∈ U => by linarith [h.2.1]), W2 hBn hAp]
      · have hnU : z ∉ U := fun h => by linarith [h.2.2.1]
        rw [indicator_of_notMem hnU, zero_sub, W1 hBp]
        rcases lt_or_gt_of_ne hA with hAn | hAp
        · have hnL : z ∉ deltaLo θ K a b := fun h => by linarith [h.1.1]
          rw [indicator_of_notMem hnL, if_neg (fun h => by linarith [h.2]), neg_zero]
        · rcases cutD_split hθπ ha hab hb hM ⟨hAp, hBp⟩ hz1 with hL | hUp
          · rw [indicator_of_mem hL, if_pos ⟨hL.2.2 a haI, hAp⟩]; rfl
          · have hnL : z ∉ deltaLo θ K a b := fun h => by
              linarith [h.2.2 a haI, hUp.2 a haI]
            rw [indicator_of_notMem hnL, if_neg (fun h => by linarith [h.1, hUp.2 a haI]),
              neg_zero]
  · intro z hz1
    refine wind_eq_zero_of_half hC hg (-(π / 2)) fun p hp => ?_
    rw [inner_sub_u_neg_pi_div_two]
    have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi (ha.trans hab) (by linarith)
    have hsa : 0 < sin (θ - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have fa : footAl θ K a 1 = 0 := footAl_one hsa.ne'
    have fb : footBe θ K b 1 = 0 := footBe_one hsb.ne'
    have hqa0 : 0 ≤ innerC θ K a 1 := hq2 a ⟨le_rfl, hab.le⟩
    have hqb0 : 0 ≤ innerC θ K b 1 := hq2 b ⟨hab.le, le_rfl⟩
    suffices 0 ≤ p 1 by linarith
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    fin_cases i
    · obtain ⟨t, ht, rfl⟩ := hi; exact hq2 t ht
    · exact seg_img_height hqb0 fb.ge p hi
    · exact seg_img_height fb.ge fa.ge p hi
    · exact seg_img_height fa.ge hqa0 p hi

end AngledSofa.Obtuse.PatternI
