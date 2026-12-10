import SofaProof.Paper.Ch19L1944Cyc

/-!
# Tools for the Jordan curve theorem: angle variation of nearby curves, no retraction of a disc
# onto its boundary circle, and arcs do not separate the plane

These are the general facts behind the Jordan curve argument in the proof of
Proposition 13.3.5 (Assembly).  The angle variation `Wind.angleVar` (a continuous lift of the
argument, from the path lifting property of `exp`) is used throughout.

* `angleVar_close`: if `‖g − f‖ < ‖f‖` on `[a, b]`, the variations of `g` and `f` differ by the
  change of `arg (g / f)` between the endpoints.
* `no_retraction`: there is no continuous map of a closed disc into the plane minus its center
  that is the identity on the boundary circle (the two-dimensional no-retraction theorem, proved
  with the homotopy invariance of the winding number).
* `not_isBounded_of_retract`: a nonempty bounded open set whose frontier lies in a retract `A`
  of the plane, and which misses `A`, does not exist.
* `isConnected_compl_of_retract`, `isConnected_compl_arc`: the complement of a compact retract
  of the plane (for instance an arc, by the Tietze extension theorem) is connected.
-/

noncomputable section

namespace AngledSofa.Jordan

open Real Set Filter Topology Bornology Metric
open Sofa hiding toC norm_toC
open AngledSofa.Wind

/-! ## Nearby curves -/

theorem re_pos_of_norm_sub_one_lt {w : ℂ} (h : ‖w - 1‖ < 1) : 0 < w.re := by
  have h1 := Complex.abs_re_le_norm (w - 1)
  have h2 := neg_abs_le (w - 1).re
  simp only [Complex.sub_re, Complex.one_re] at h1 h2
  linarith

/-- **Nearby curves.** If `‖g t − f t‖ < ‖f t‖` on `[a, b]`, then the angle variations of `g`
and `f` differ by the change of the principal argument of `g / f`. -/
theorem angleVar_close {f g : ℝ → ℝ²} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (h : ∀ t ∈ Icc a b, ‖g t - f t‖ < ‖f t‖) :
    angleVar g a b = angleVar f a b +
      (Complex.arg (toC (g b) / toC (f b)) - Complex.arg (toC (g a) / toC (f a))) := by
  have hf0 : ∀ t ∈ Icc a b, f t ≠ 0 := fun t ht e => by
    have := h t ht; rw [e, norm_zero] at this; exact (norm_nonneg _).not_gt this
  have hg0 : ∀ t ∈ Icc a b, g t ≠ 0 := fun t ht e => by
    have := h t ht; rw [e, zero_sub, norm_neg] at this; exact lt_irrefl _ this
  have hfC : ∀ t ∈ Icc a b, toC (f t) ≠ 0 := fun t ht e => hf0 t ht (toC_eq_zero.1 e)
  set R : ℝ → ℂ := fun t => toC (g t) / toC (f t)
  have hRs : ∀ t ∈ Icc a b, R t ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff]; left
    apply re_pos_of_norm_sub_one_lt
    have e : R t - 1 = toC (g t - f t) / toC (f t) := by
      simp only [R]; rw [toC_sub]; field_simp [hfC t ht]
    rw [e, norm_div, norm_toC, norm_toC, div_lt_one (norm_pos_iff.2 (hf0 t ht))]
    exact h t ht
  have hRc : ContinuousOn R (Icc a b) :=
    (continuous_toC.comp_continuousOn hg).div (continuous_toC.comp_continuousOn hf) hfC
  obtain ⟨φ, hφ, hv⟩ := angleVar_eq_of_exists hab hf hf0
  have hl := hφ.mul (g := R) (h := g) hRc hRs fun t ht => by
    simp only [R]; rw [mul_div_cancel₀ _ (hfC t ht)]
  rw [angleVar_eq hab hg0 hl, hv]
  ring

/-! ## No retraction -/

theorem norm_smul_u (c t : ℝ) : ‖c • u t‖ = |c| := by
  rw [norm_smul, norm_u, mul_one, Real.norm_eq_abs]

/-- **No retraction of a disc onto its boundary.**  There is no continuous map of the closed
disc `B(p, R)` into the plane minus `p` that is the identity on the circle `∂B(p, R)`. -/
theorem no_retraction {p : ℝ²} {R : ℝ} (hR : 0 < R) {h : ℝ² → ℝ²}
    (hc : ContinuousOn h (closedBall p R)) (hne : ∀ z ∈ closedBall p R, h z ≠ p)
    (hid : ∀ z ∈ sphere p R, h z = z) : False := by
  set e : ℝ × ℝ → ℝ² := fun q => p + (q.1 * R) • u q.2 with he
  have hec : Continuous e := by
    have : Continuous u := by unfold u; fun_prop
    simp only [he]; fun_prop
  set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 (2 * π)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have heK : ∀ q ∈ K, e q ∈ closedBall p R := by
    intro q hq
    rw [mem_closedBall, dist_eq_norm, he]
    simp only [add_sub_cancel_left, norm_smul_u]
    rw [abs_of_nonneg (mul_nonneg hq.1.1 hR.le)]
    nlinarith [hq.1.2]
  set F : ℝ × ℝ → ℝ² := fun q => h (e q) - p with hF
  have hFc : ContinuousOn F K :=
    (hc.comp hec.continuousOn heK).sub continuousOn_const
  have hF0 : ∀ q ∈ K, F q ≠ 0 := fun q hq e0 => hne _ (heK q hq) (sub_eq_zero.1 e0)
  -- a positive lower bound for `‖F‖`
  obtain ⟨m, hm, hmF⟩ : ∃ m > 0, ∀ q ∈ K, m ≤ ‖F q‖ := by
    have hne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by positivity⟩⟩
    obtain ⟨q₀, hq₀, hmin⟩ := hK.exists_isMinOn hne (continuous_norm.comp_continuousOn hFc)
    exact ⟨‖F q₀‖, norm_pos_iff.2 (hF0 q₀ hq₀), fun q hq => hmin hq⟩
  -- uniform continuity
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hFc) m hm
  set V : ℝ → ℝ := fun s => angleVar (fun t => F (s, t)) 0 (2 * π)
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hloop : ∀ s, F (s, 2 * π) = F (s, 0) := fun s => by
    simp only [hF, he, u, cos_two_pi, sin_two_pi, cos_zero, sin_zero]
  have hcont_s : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (fun t => F (s, t)) (Icc 0 (2 * π)) :=
    fun s hs => hFc.comp (Continuous.continuousOn (by fun_prop)) fun t ht => ⟨hs, ht⟩
  have hstep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, |s - s'| < δ → V s' = V s := by
    intro s hs s' hs' hss
    have hcl : ∀ t ∈ Icc 0 (2 * π), ‖F (s', t) - F (s, t)‖ < ‖F (s, t)‖ := by
      intro t ht
      have hd : dist (s', t) (s, t) < δ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_sub_comm]
        simpa using hss
      have := hδF (s', t) ⟨hs', ht⟩ (s, t) ⟨hs, ht⟩ hd
      rw [dist_eq_norm] at this
      exact this.trans_le (hmF _ ⟨hs, ht⟩)
    have := angleVar_close h2π (hcont_s s hs) (hcont_s s' hs') hcl
    simp only [V]
    rw [this, hloop s, hloop s', sub_self, add_zero]
  -- chain from `0` to `1`
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hchain : ∀ k : ℕ, k ≤ N → V (k / N) = V 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k ≤ N := Nat.le_of_succ_le hk
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk'
      have hk1N : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
      rw [← ih hk']
      refine hstep _ ⟨by positivity, by rw [div_le_one hNpos]; exact hkN⟩ _
        ⟨by positivity, by rw [div_le_one hNpos]; exact hk1N⟩ ?_
      have : |(k : ℝ) / N - ((k + 1 : ℕ) : ℝ) / N| = 1 / N := by
        push_cast
        rw [show (k : ℝ) / N - (k + 1) / N = -(1 / N) by field_simp; ring, abs_neg,
          abs_of_pos (by positivity)]
      rw [this, div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hδ] at hN
      linarith
  have h1 := hchain N le_rfl
  rw [div_self hNpos.ne'] at h1
  -- the two ends
  have hV0 : V 0 = 0 := by
    have hc0 : ∀ t, F (0, t) = h p - p := fun t => by simp [hF, he]
    have hl : IsArgLift (fun t => F (0, t)) 0 (2 * π) (fun _ => Complex.arg (toC (h p - p))) :=
      ⟨continuousOn_const, fun t _ => by simp only [hc0]; exact eq_norm_smul_u_arg _⟩
    simp only [V]
    rw [angleVar_eq h2π (fun t ht => hF0 _ ⟨⟨le_rfl, zero_le_one⟩, ht⟩) hl, sub_self]
  have hV1 : V 1 = 2 * π := by
    have hc1 : ∀ t, F (1, t) = R • u t := fun t => by
      have hs : e (1, t) ∈ sphere p R := by
        rw [mem_sphere, dist_eq_norm, he]
        simp only [one_mul, add_sub_cancel_left, norm_smul_u, abs_of_pos hR]
      simp only [hF]
      rw [hid _ hs, he]
      simp
    have hl : IsArgLift (fun t => F (1, t)) 0 (2 * π) (fun t => t) :=
      ⟨continuousOn_id, fun t _ => by simp only [hc1]; rw [norm_smul_u, abs_of_pos hR]⟩
    simp only [V]
    rw [angleVar_eq h2π (fun t ht => hF0 _ ⟨⟨zero_le_one, le_rfl⟩, ht⟩) hl, sub_zero]
  rw [hV1, hV0] at h1
  linarith [pi_pos]

/-! ## Retracts do not bound -/

/-- **A retract of the plane bounds nothing.**  If `r` is a retraction of the plane onto `A`,
there is no nonempty bounded open set `V` disjoint from `A` whose frontier lies in `A`. -/
theorem not_isBounded_of_retract {A V : Set ℝ²} {r : ℝ² → ℝ²} (hr : Continuous r)
    (hrA : ∀ z, r z ∈ A) (hrid : ∀ a ∈ A, r a = a) (_hVo : IsOpen V) (hVne : V.Nonempty)
    (hVA : Disjoint V A) (hfr : frontier V ⊆ A) (hb : IsBounded V) : False := by
  obtain ⟨p, hp⟩ := hVne
  obtain ⟨R₀, hR₀⟩ := (isBounded_iff_subset_closedBall p).1 hb.closure
  set R := R₀ + 1
  have hsub : closure V ⊆ ball p R := fun z hz => by
    have := hR₀ hz; rw [mem_closedBall] at this; rw [mem_ball]; linarith
  have hR : 0 < R := by
    have := hR₀ (subset_closure hp); rw [mem_closedBall] at this
    linarith [dist_nonneg (x := p) (y := p)]
  classical
  set h : ℝ² → ℝ² := (closure V).piecewise r id
  have hhc : Continuous h := by
    refine Continuous.piecewise (fun a ha => ?_) hr continuous_id
    have : a ∈ frontier V := frontier_closure_subset ha
    exact hrid a (hfr this)
  refine no_retraction (p := p) hR hhc.continuousOn (fun z _ hz => ?_) (fun z hz => ?_)
  · by_cases hzV : z ∈ closure V
    · simp only [h, Set.piecewise_eq_of_mem _ _ _ hzV] at hz
      exact Set.disjoint_left.1 hVA hp (hz ▸ hrA z)
    · simp only [h, Set.piecewise_eq_of_notMem _ _ _ hzV, id] at hz
      exact hzV (hz ▸ subset_closure hp)
  · have hzV : z ∉ closure V := fun hz' => by
      have := hsub hz'; rw [mem_ball] at this; rw [mem_sphere] at hz; linarith
    simp only [h, Set.piecewise_eq_of_notMem _ _ _ hzV, id]

/-! ## Components of open sets -/

/-- A point of an open set in the closure of a component lies in the component. -/
theorem mem_comp_of_mem_closure {F : Set ℝ²} (hF : IsOpen F) {x z : ℝ²} (hz : z ∈ F)
    (hzc : z ∈ closure (connectedComponentIn F x)) : z ∈ connectedComponentIn F x := by
  have hW := hF.connectedComponentIn (x := z)
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hzc _ hW (mem_connectedComponentIn hz)
  rw [connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
  exact mem_connectedComponentIn hz

/-- The frontier of a component of the complement of a closed set `A` lies in `A`. -/
theorem frontier_comp_subset {A : Set ℝ²} (hA : IsClosed A) (x : ℝ²) :
    frontier (connectedComponentIn Aᶜ x) ⊆ A := by
  intro z hz
  by_contra hzA
  have hzc := mem_comp_of_mem_closure hA.isOpen_compl hzA hz.1
  have := hz.2
  rw [(hA.isOpen_compl.connectedComponentIn).interior_eq] at this
  exact this hzc

/-! ## Outside a square -/

/-- The complement of the square `[-R, R]²`, as a union of four open half-planes. -/
def outSquare (R : ℝ) : Set ℝ² :=
  {p | R < p 0} ∪ {p | p 0 < -R} ∪ {p | R < p 1} ∪ {p | p 1 < -R}

theorem convex_half_gt (i : Fin 2) (c : ℝ) : Convex ℝ {p : ℝ² | c < p i} := by
  have : {p : ℝ² | c < p i} = (fun p : ℝ² => p i) ⁻¹' Ioi c := rfl
  rw [this]
  exact (convex_Ioi c).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap

theorem convex_half_lt (i : Fin 2) (c : ℝ) : Convex ℝ {p : ℝ² | p i < c} := by
  have : {p : ℝ² | p i < c} = (fun p : ℝ² => p i) ⁻¹' Iio c := rfl
  rw [this]
  exact (convex_Iio c).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap

theorem isPreconnected_outSquare (R : ℝ) : IsPreconnected (outSquare R) := by
  have a1 : R < |R| + 1 := by linarith [le_abs_self R]
  have a2 : -(|R| + 1) < -R := by linarith [neg_abs_le R]
  set H1 := {p : ℝ² | R < p 0}
  set H2 := {p : ℝ² | p 0 < -R}
  set H3 := {p : ℝ² | R < p 1}
  set H4 := {p : ℝ² | p 1 < -R}
  set c1 : ℝ² := !₂[|R| + 1, |R| + 1]
  set c2 : ℝ² := !₂[-(|R| + 1), |R| + 1]
  set c3 : ℝ² := !₂[-(|R| + 1), -(|R| + 1)]
  have m13 : c1 ∈ H1 ∧ c1 ∈ H3 := ⟨by simp [H1, c1]; linarith, by simp [H3, c1]; linarith⟩
  have m23 : c2 ∈ H2 ∧ c2 ∈ H3 := ⟨by simp [H2, c2]; linarith, by simp [H3, c2]; linarith⟩
  have m24 : c3 ∈ H2 ∧ c3 ∈ H4 := ⟨by simp [H2, c3]; linarith, by simp [H4, c3]; linarith⟩
  have p1 := (convex_half_gt 0 R).isPreconnected
  have p2 := (convex_half_lt 0 (-R)).isPreconnected
  have p3 := (convex_half_gt 1 R).isPreconnected
  have p4 := (convex_half_lt 1 (-R)).isPreconnected
  have h23 : IsPreconnected (H2 ∪ H3) := IsPreconnected.union c2 m23.1 m23.2 p2 p3
  have h123 : IsPreconnected (H1 ∪ (H2 ∪ H3)) :=
    IsPreconnected.union c1 m13.1 (Or.inr m13.2) p1 h23
  have h1234 : IsPreconnected (H1 ∪ (H2 ∪ H3) ∪ H4) :=
    IsPreconnected.union c3 (Or.inr (Or.inl m24.1)) m24.2 h123 p4
  have e : outSquare R = H1 ∪ (H2 ∪ H3) ∪ H4 := by simp only [outSquare, union_assoc]; rfl
  rw [e]; exact h1234

theorem outSquare_nonempty (R : ℝ) : (outSquare R).Nonempty :=
  ⟨!₂[R + 1, 0], Or.inl (Or.inl (Or.inl (by simp)))⟩

theorem abs_coord_le_norm (p : ℝ²) (i : Fin 2) : |p i| ≤ ‖p‖ := by
  have := PiLp.norm_apply_le p i
  rwa [Real.norm_eq_abs] at this

/-- Points outside the square are far from the origin. -/
theorem notMem_closedBall_of_outSquare {R : ℝ} {p : ℝ²} (hp : p ∈ outSquare R) :
    p ∉ closedBall (0 : ℝ²) R := by
  rw [mem_closedBall, dist_zero_right, not_le]
  have h0 := abs_coord_le_norm p 0
  have h1 := abs_coord_le_norm p 1
  rcases hp with ((h | h) | h) | h
  · have h' : R < p 0 := h; linarith [le_abs_self (p 0)]
  · have h' : p 0 < -R := h; linarith [neg_abs_le (p 0)]
  · have h' : R < p 1 := h; linarith [le_abs_self (p 1)]
  · have h' : p 1 < -R := h; linarith [neg_abs_le (p 1)]

/-- A set meeting every `outSquare R` is unbounded; a bounded set misses one. -/
theorem exists_outSquare_disjoint {s : Set ℝ²} (hs : IsBounded s) :
    ∃ R, Disjoint s (outSquare R) := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall 0).1 hs
  exact ⟨R, Set.disjoint_left.2 fun p hp ho => notMem_closedBall_of_outSquare ho (hR hp)⟩

theorem isBounded_of_disjoint_outSquare {s : Set ℝ²} {R : ℝ} (h : Disjoint s (outSquare R)) :
    IsBounded s := by
  refine (isBounded_iff_subset_closedBall (0 : ℝ²)).2 ⟨2 * |R|, fun p hp => ?_⟩
  have hp0 : p ∉ outSquare R := Set.disjoint_left.1 h hp
  simp only [outSquare, mem_union, mem_ofPred_eq, not_or, not_lt] at hp0
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hp0
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have e0 : |p 0| ≤ |R| := abs_le.2 ⟨by linarith [le_abs_self R, neg_abs_le R],
    by linarith [le_abs_self R]⟩
  have e1 : |p 1| ≤ |R| := abs_le.2 ⟨by linarith [le_abs_self R, neg_abs_le R],
    by linarith [le_abs_self R]⟩
  rw [Real.sqrt_le_left (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg R, sq_abs (p 0), sq_abs (p 1)]

theorem not_isBounded_of_outSquare_subset {s : Set ℝ²} {R : ℝ} (h : outSquare R ⊆ s) :
    ¬ IsBounded s := by
  intro hb
  obtain ⟨R', hR'⟩ := exists_outSquare_disjoint hb
  have hp : (!₂[max R R' + 1, 0] : ℝ²) ∈ outSquare R ∩ outSquare R' :=
    ⟨Or.inl (Or.inl (Or.inl (by simp; linarith [le_max_left R R']))),
      Or.inl (Or.inl (Or.inl (by simp; linarith [le_max_right R R'])))⟩
  exact Set.disjoint_left.1 hR' (h hp.1) hp.2

/-! ## Complements of retracts and of arcs -/

/-- **The complement of a compact retract of the plane is connected.** -/
theorem isConnected_compl_of_retract {A : Set ℝ²} (hA : IsCompact A) {r : ℝ² → ℝ²}
    (hr : Continuous r) (hrA : ∀ z, r z ∈ A) (hrid : ∀ a ∈ A, r a = a) : IsConnected Aᶜ := by
  obtain ⟨R, hR⟩ := exists_outSquare_disjoint hA.isBounded
  have hsub : outSquare R ⊆ Aᶜ := fun p hp hpA => Set.disjoint_left.1 hR hpA hp
  obtain ⟨x₀, hx₀⟩ := outSquare_nonempty R
  have hO := hA.isClosed.isOpen_compl
  have hE : outSquare R ⊆ connectedComponentIn Aᶜ x₀ :=
    (isPreconnected_outSquare R).subset_connectedComponentIn hx₀ hsub
  have key : Aᶜ ⊆ connectedComponentIn Aᶜ x₀ := by
    intro x hx
    by_cases hb : IsBounded (connectedComponentIn Aᶜ x)
    · exact (not_isBounded_of_retract hr hrA hrid hO.connectedComponentIn
        ⟨x, mem_connectedComponentIn hx⟩
        (Set.disjoint_left.2 fun z hz hzA => connectedComponentIn_subset _ _ hz hzA)
        (frontier_comp_subset hA.isClosed x) hb).elim
    · obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.1 fun h => hb (isBounded_of_disjoint_outSquare h)
      have e1 := connectedComponentIn_eq hz1
      have e2 := connectedComponentIn_eq (hE hz2)
      rw [e2, ← e1]
      exact mem_connectedComponentIn hx
  have heq : connectedComponentIn Aᶜ x₀ = Aᶜ :=
    subset_antisymm (connectedComponentIn_subset _ _) key
  exact ⟨⟨x₀, hsub hx₀⟩, heq ▸ isPreconnected_connectedComponentIn⟩

/-- **An arc is a retract of the plane** (Tietze extension theorem). -/
theorem exists_retraction_arc {α : ℝ → ℝ²} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn α (Icc a b)) (hi : InjOn α (Icc a b)) :
    ∃ r : ℝ² → ℝ², Continuous r ∧ (∀ z, r z ∈ α '' Icc a b) ∧ ∀ w ∈ α '' Icc a b, r w = w := by
  have : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  set e : Icc a b → ℝ² := fun t => α t
  have hec : Continuous e := hc.domRestrict
  have hei : Function.Injective e := fun s t h => Subtype.ext (hi s.2 t.2 h)
  have hce : Topology.IsClosedEmbedding e := hec.isClosedEmbedding hei
  set fv : C(Icc a b, ℝ) := ⟨fun t => (t : ℝ), continuous_subtype_val⟩
  obtain ⟨g, hg, hge⟩ := ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding fv
    (t := Icc a b) (fun t => t.2) ⟨a, le_rfl, hab⟩ hce
  refine ⟨fun z => α (g z), ?_, fun z => ⟨g z, hg z, rfl⟩, ?_⟩
  · exact hc.comp_continuous g.continuous hg
  · rintro w ⟨t, ht, rfl⟩
    have := congrFun hge ⟨t, ht⟩
    simp only [Function.comp_apply, e, fv, ContinuousMap.coe_mk] at this
    show α (g (α t)) = α t
    rw [this]

/-- **The complement of an arc is connected.** -/
theorem isConnected_compl_arc {α : ℝ → ℝ²} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn α (Icc a b)) (hi : InjOn α (Icc a b)) : IsConnected (α '' Icc a b)ᶜ := by
  obtain ⟨r, hr, hrA, hrid⟩ := exists_retraction_arc hab hc hi
  exact isConnected_compl_of_retract (isCompact_Icc.image_of_continuousOn hc) hr hrA hrid

end AngledSofa.Jordan
