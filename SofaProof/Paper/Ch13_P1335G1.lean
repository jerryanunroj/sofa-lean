import SofaProof.Paper.Ch13_P1335G0

/-!
# Proposition 13.3.5 as printed: `Σ ∪ b` is a Jordan curve

Under the printed hypotheses (`HypP`), the closed curve `Σ ∪ b` (the base `b` from `E_D(0)` to
`E_B(θ)`, the B-tail backward, the core, the D-tail backward) is parametrized by a continuous
`1`-periodic map `sbLoop` that is injective on `[0, 1)` (`HypP.jcurve`), with trace
`Σ ∪ b` (`HypP.range_sbLoop`).  Injectivity is (N1): `Σ` is a simple arc whose points other
than its ends lie strictly above the floor.
-/

noncomputable section

namespace AngledSofa.Ch13.P1335

open Real Set Filter Topology MeasureTheory FiveSofa ObtuseMono Bornology

set_option linter.unusedSectionVars false

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The left end `E_D(0)` of the base. -/
def sbP (θ : ℝ) (f : ℝ → ℝ) : E2 := pt (ED1 θ f 0) (ED2 θ f 0)

/-- The right end `E_B(θ)` of the base. -/
def sbQ (θ : ℝ) (f : ℝ → ℝ) : E2 := pt (EB1 θ f θ) (EB2 θ f θ)

/-- The parametrization of `Σ ∪ b` on `[0, 4]`: the base on `[0, 1]`, the B-tail backward on
`[1, 2]`, the core on `[2, 3]` and the D-tail backward on `[3, 4]`. -/
def sbPar (θ φ ψ : ℝ) (f : ℝ → ℝ) (s : ℝ) : E2 :=
  if s ≤ 1 then sbP θ f + s • (sbQ θ f - sbP θ f)
  else if s ≤ 2 then pt (EB1 θ f (θ - (s - 1) * ψ)) (EB2 θ f (θ - (s - 1) * ψ))
  else if s ≤ 3 then pt (Q1 θ f (φ + (s - 2) * (θ - 2 * φ))) (Q2 θ f (φ + (s - 2) * (θ - 2 * φ)))
  else pt (ED1 θ f ((4 - s) * ψ)) (ED2 θ f ((4 - s) * ψ))

/-- The closed curve `Σ ∪ b`, as a `1`-periodic map. -/
def sbLoop (θ φ ψ : ℝ) (f : ℝ → ℝ) (s : ℝ) : E2 := sbPar θ φ ψ f (4 * Int.fract s)

theorem base_eq_image (θ : ℝ) (f : ℝ → ℝ) :
    base θ f = (fun s : ℝ => sbP θ f + s • (sbQ θ f - sbP θ f)) '' Icc 0 1 :=
  segment_eq_image' ℝ _ _

namespace HypP

variable {θ : ℝ} {f f' : ℝ → ℝ} {φ ψ : ℝ} {Sb : Set ℝ} (H : HypP θ f f' φ ψ Sb)
include H

theorem sbP_eq : sbP θ f = pt (Q1 θ f (θ / 2) - ell θ f f') 0 := by
  rw [sbP, H.ED_zero.1, H.ED_zero.2]

theorem sbQ_eq : sbQ θ f = pt (Q1 θ f (θ / 2) + ell θ f f') 0 := by
  rw [sbQ, H.EB_self.1, H.EB_self.2]

theorem base_pt (s : ℝ) : sbP θ f + s • (sbQ θ f - sbP θ f) =
    pt (Q1 θ f (θ / 2) - ell θ f f' + s * (2 * ell θ f f')) 0 := by
  rw [H.sbP_eq, H.sbQ_eq]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      pt_zero]; ring
  · simp [pt]

theorem junc_B : EB1 θ f (θ - ψ) = Q1 θ f φ ∧ EB2 θ f (θ - ψ) = Q2 θ f φ := by
  have h := H.n1.1.2.2.2.2.1
  simp only [Prod.mk.injEq] at h
  exact h

theorem junc_D : ED1 θ f ψ = Q1 θ f (θ - φ) ∧ ED2 θ f ψ = Q2 θ f (θ - φ) := by
  have h := H.n1.1.2.2.2.1
  simp only [Prod.mk.injEq] at h
  exact h

theorem hcore : 0 < θ - 2 * φ := by linarith [H.hφm]

/-! ### The four pieces on closed intervals -/

theorem sbPar_A {s : ℝ} (hs : s ≤ 1) :
    sbPar θ φ ψ f s = sbP θ f + s • (sbQ θ f - sbP θ f) := by
  rw [sbPar, if_pos hs]

theorem sbPar_B {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 2) :
    sbPar θ φ ψ f s = pt (EB1 θ f (θ - (s - 1) * ψ)) (EB2 θ f (θ - (s - 1) * ψ)) := by
  rcases hs.1.eq_or_lt with e | hlt
  · subst e
    rw [sbPar, if_pos le_rfl, one_smul, add_sub_cancel]
    simp [sbQ]
  · rw [sbPar, if_neg (not_le.2 hlt), if_pos hs.2]

theorem sbPar_C {s : ℝ} (hs : s ∈ Icc (2 : ℝ) 3) :
    sbPar θ φ ψ f s =
      pt (Q1 θ f (φ + (s - 2) * (θ - 2 * φ))) (Q2 θ f (φ + (s - 2) * (θ - 2 * φ))) := by
  rcases hs.1.eq_or_lt with e | hlt
  · subst e
    rw [sbPar, if_neg (by norm_num), if_pos le_rfl]
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, one_mul, sub_self, zero_mul, add_zero]
    rw [H.junc_B.1, H.junc_B.2]
  · rw [sbPar, if_neg (by linarith), if_neg (not_le.2 hlt), if_pos hs.2]

theorem sbPar_D {s : ℝ} (hs : s ∈ Icc (3 : ℝ) 4) :
    sbPar θ φ ψ f s = pt (ED1 θ f ((4 - s) * ψ)) (ED2 θ f ((4 - s) * ψ)) := by
  rcases hs.1.eq_or_lt with e | hlt
  · subst e
    rw [sbPar, if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl]
    simp only [show (4 : ℝ) - 3 = 1 by norm_num, one_mul,
      show φ + (3 - 2) * (θ - 2 * φ) = θ - φ by ring]
    rw [H.junc_D.1, H.junc_D.2]
  · rw [sbPar, if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 hlt)]

theorem sbPar_zero : sbPar θ φ ψ f 0 = sbP θ f := by
  rw [H.sbPar_A zero_le_one, zero_smul, add_zero]

theorem sbPar_four : sbPar θ φ ψ f 4 = sbP θ f := by
  rw [H.sbPar_D ⟨by norm_num, le_rfl⟩, sub_self, zero_mul]; rfl

/-! ### Continuity -/

theorem continuous_sbPar : Continuous (sbPar θ φ ψ f) := by
  have hf := H.hf
  have cEB1 := continuous_EB1 (θ := θ) hf
  have cEB2 := continuous_EB2 (θ := θ) hf
  have cED1 := continuous_ED1 (θ := θ) hf
  have cED2 := continuous_ED2 (θ := θ) hf
  have cQ1 := continuous_Q1 (θ := θ) hf
  have cQ2 := continuous_Q2 (θ := θ) hf
  have cpt : ∀ {a b : ℝ → ℝ}, Continuous a → Continuous b → Continuous fun s => pt (a s) (b s) :=
    fun ha hb => continuous_pt2.comp (ha.prodMk hb)
  refine Continuous.if_le (by fun_prop) (Continuous.if_le (cpt (by fun_prop) (by fun_prop))
    (Continuous.if_le (cpt (by fun_prop) (by fun_prop)) (cpt (by fun_prop) (by fun_prop))
      continuous_id continuous_const ?_) continuous_id continuous_const ?_)
    continuous_id continuous_const ?_
  · intro s (hs : s = 3)
    subst hs
    have := H.sbPar_D ⟨le_rfl, by norm_num⟩
    rw [sbPar, if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl] at this
    exact this
  · intro s (hs : s = 2)
    subst hs
    have := H.sbPar_C ⟨le_rfl, by norm_num⟩
    rw [sbPar, if_neg (by norm_num), if_pos le_rfl] at this
    rw [this, if_pos (by norm_num)]
  · intro s (hs : s = 1)
    subst hs
    have := H.sbPar_B ⟨le_rfl, by norm_num⟩
    rw [sbPar, if_pos le_rfl] at this
    rw [this, if_pos (by norm_num)]

theorem continuous_sbLoop : Continuous (sbLoop θ φ ψ f) := by
  have h : ContinuousOn (fun s => sbPar θ φ ψ f (4 * s)) (Icc 0 1) :=
    (H.continuous_sbPar.comp (continuous_const.mul continuous_id)).continuousOn
  have e : (fun s => sbPar θ φ ψ f (4 * s)) 0 = (fun s => sbPar θ φ ψ f (4 * s)) 1 := by
    simp only [mul_zero, mul_one, H.sbPar_zero, H.sbPar_four]
  exact h.comp_fract'' e

theorem periodic_sbLoop : Function.Periodic (sbLoop θ φ ψ f) 1 := fun s => by
  simp [sbLoop]

/-! ### Heights -/

theorem EB_rect {x : ℝ} (hx : x ∈ Ico (θ - ψ) θ) :
    0 < EB2 θ f x := by
  rw [H.EB2_eq]
  exact (H.rectED ⟨by linarith [hx.2], by linarith [hx.1]⟩).2.1

theorem ED_rect {x : ℝ} (hx : x ∈ Ioc 0 ψ) : 0 < ED2 θ f x := (H.rectED hx).2.1

theorem Q_rect {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) : 0 < Q2 θ f x := (H.rectQ hx).2.1

/-! ### Injectivity -/

/-- The case analysis of a parameter of `[0, 4)`. -/
theorem sbPar_cases {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 4) :
    (s ∈ Icc (0 : ℝ) 1 ∧ sbPar θ φ ψ f s = pt (Q1 θ f (θ / 2) - ell θ f f' + s * (2 * ell θ f f')) 0) ∨
    (s ∈ Ioc (1 : ℝ) 2 ∧ θ - (s - 1) * ψ ∈ Ico (θ - ψ) θ ∧
      sbPar θ φ ψ f s = pt (EB1 θ f (θ - (s - 1) * ψ)) (EB2 θ f (θ - (s - 1) * ψ))) ∨
    (s ∈ Ioc (2 : ℝ) 3 ∧ φ + (s - 2) * (θ - 2 * φ) ∈ Ioc φ (θ - φ) ∧
      sbPar θ φ ψ f s =
        pt (Q1 θ f (φ + (s - 2) * (θ - 2 * φ))) (Q2 θ f (φ + (s - 2) * (θ - 2 * φ)))) ∨
    (s ∈ Ioo (3 : ℝ) 4 ∧ (4 - s) * ψ ∈ Ioo 0 ψ ∧
      sbPar θ φ ψ f s = pt (ED1 θ f ((4 - s) * ψ)) (ED2 θ f ((4 - s) * ψ))) := by
  have hψ := H.hψ
  have hc := H.hcore
  rcases le_or_gt s 1 with h1 | h1
  · exact Or.inl ⟨⟨hs.1, h1⟩, by rw [H.sbPar_A h1, H.base_pt]⟩
  rcases le_or_gt s 2 with h2 | h2
  · refine Or.inr (Or.inl ⟨⟨h1, h2⟩, ⟨by nlinarith, by nlinarith⟩, H.sbPar_B ⟨h1.le, h2⟩⟩)
  rcases le_or_gt s 3 with h3 | h3
  · refine Or.inr (Or.inr (Or.inl ⟨⟨h2, h3⟩, ⟨by nlinarith, by nlinarith⟩,
      H.sbPar_C ⟨h2.le, h3⟩⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨⟨h3, hs.2⟩, ⟨by nlinarith [hs.2], by nlinarith⟩,
      H.sbPar_D ⟨h3.le, hs.2.le⟩⟩))

theorem injOn_sbPar : InjOn (sbPar θ φ ψ f) (Ico 0 4) := by
  intro s hs s' hs' h
  have hψ := H.hψ
  have hc := H.hcore
  have hl := H.hℓ
  have pinj : ∀ {a b c d : ℝ}, pt a b = pt c d → a = c ∧ b = d := fun e => pt_inj e
  have n1 := H.n1.1
  -- y = 0 on the base, y > 0 elsewhere
  rcases H.sbPar_cases hs with ⟨m, e⟩ | ⟨m, x, e⟩ | ⟨m, x, e⟩ | ⟨m, x, e⟩ <;>
  rcases H.sbPar_cases hs' with ⟨m', e'⟩ | ⟨m', x', e'⟩ | ⟨m', x', e'⟩ | ⟨m', x', e'⟩ <;>
  rw [e, e'] at h <;> obtain ⟨h1, h2⟩ := pinj h
  · have : s * (2 * ell θ f f') = s' * (2 * ell θ f f') := by linarith
    exact mul_right_cancel₀ (by positivity) this
  · linarith [H.EB_rect x']
  · linarith [H.Q_rect (Ioc_subset_Icc_self x')]
  · linarith [H.ED_rect (Ioo_subset_Ioc_self x')]
  · linarith [H.EB_rect x]
  · have := n1.2.2.1 (Ico_subset_Icc_self x) (Ico_subset_Icc_self x') (Prod.ext h1 h2)
    have : (s - 1) * ψ = (s' - 1) * ψ := by linarith
    have := mul_right_cancel₀ hψ.ne' this
    linarith
  · have := (n1.2.2.2.2.2.2.1 _ (Ico_subset_Icc_self x) _ (Ioc_subset_Icc_self x')
      (Prod.ext h1 h2)).2
    linarith [x'.1]
  · exact absurd (Prod.ext h1.symm h2.symm) (n1.2.2.2.2.2.2.2 _ (Ioo_subset_Icc_self x') _
      (Ico_subset_Icc_self x))
  · linarith [H.Q_rect (Ioc_subset_Icc_self x)]
  · have := (n1.2.2.2.2.2.2.1 _ (Ico_subset_Icc_self x') _ (Ioc_subset_Icc_self x)
      (Prod.ext h1.symm h2.symm)).2
    linarith [x.1]
  · have := n1.2.1 (Ioc_subset_Icc_self x) (Ioc_subset_Icc_self x') (Prod.ext h1 h2)
    have : (s - 2) * (θ - 2 * φ) = (s' - 2) * (θ - 2 * φ) := by linarith
    have := mul_right_cancel₀ hc.ne' this
    linarith
  · have := (n1.2.2.2.2.2.1 _ (Ioo_subset_Icc_self x') _ (Ioc_subset_Icc_self x)
      (Prod.ext h1.symm h2.symm)).1
    linarith [x'.2]
  · linarith [H.ED_rect (Ioo_subset_Ioc_self x)]
  · exact absurd (Prod.ext h1 h2) (n1.2.2.2.2.2.2.2 _ (Ioo_subset_Icc_self x) _
      (Ico_subset_Icc_self x'))
  · have := (n1.2.2.2.2.2.1 _ (Ioo_subset_Icc_self x) _ (Ioc_subset_Icc_self x')
      (Prod.ext h1 h2)).1
    linarith [x.2]
  · have := n1.1 (Ioo_subset_Icc_self x) (Ioo_subset_Icc_self x') (Prod.ext h1 h2)
    have := mul_right_cancel₀ hψ.ne' this
    linarith

/-- **`Σ ∪ b` is a Jordan curve.** -/
theorem jcurve : Jordan.JCurve (sbLoop θ φ ψ f) := by
  refine ⟨H.continuous_sbLoop, H.periodic_sbLoop, fun s hs s' hs' h => ?_⟩
  have e : ∀ {s : ℝ}, s ∈ Ico (0 : ℝ) 1 → Int.fract s = s := fun hs => Int.fract_eq_self.2 hs
  simp only [sbLoop, e hs, e hs'] at h
  have := H.injOn_sbPar ⟨by linarith [hs.1], by linarith [hs.2]⟩
    ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ h
  linarith

/-! ### The trace -/

theorem image_sbPar : sbPar θ φ ψ f '' Icc 0 4 = sigma θ φ ψ f ∪ base θ f := by
  have hψ := H.hψ
  have hc := H.hcore
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    rcases lt_or_eq_of_le hs.2 with hs4 | rfl
    · rcases H.sbPar_cases ⟨hs.1, hs4⟩ with ⟨m, _⟩ | ⟨m, x, e⟩ | ⟨m, x, e⟩ | ⟨m, x, e⟩
      · refine Or.inr ?_
        rw [base_eq_image]
        exact ⟨s, m, (H.sbPar_A m.2).symm⟩
      · rw [e]; exact Or.inl (H.EB_mem (Ico_subset_Icc_self x))
      · rw [e]; exact Or.inl (H.Q_mem (Ioc_subset_Icc_self x))
      · rw [e]; exact Or.inl (H.ED_mem (Ioo_subset_Icc_self x))
    · rw [H.sbPar_four, base_eq_image]
      exact Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  · rintro p (((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | hp)
    · refine ⟨4 - x / ψ, ⟨?_, ?_⟩, ?_⟩
      · have : x / ψ ≤ 1 := (div_le_one hψ).2 hx.2
        linarith
      · linarith [div_nonneg hx.1 hψ.le]
      · rw [H.sbPar_D ⟨?_, ?_⟩]
        · simp only [sub_sub_cancel, div_mul_cancel₀ x hψ.ne']
        · have : x / ψ ≤ 1 := (div_le_one hψ).2 hx.2
          linarith
        · linarith [div_nonneg hx.1 hψ.le]
    · have hd : (x - φ) / (θ - 2 * φ) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hx.1]) hc.le, (div_le_one hc).2 (by linarith [hx.2])⟩
      refine ⟨2 + (x - φ) / (θ - 2 * φ), ⟨by linarith [hd.1], by linarith [hd.2]⟩, ?_⟩
      rw [H.sbPar_C ⟨by linarith [hd.1], by linarith [hd.2]⟩]
      simp only [add_sub_cancel_left, div_mul_cancel₀ _ hc.ne', add_sub_cancel]
    · have hd : (θ - x) / ψ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hx.2]) hψ.le, (div_le_one hψ).2 (by linarith [hx.1])⟩
      refine ⟨1 + (θ - x) / ψ, ⟨by linarith [hd.1], by linarith [hd.2]⟩, ?_⟩
      rw [H.sbPar_B ⟨by linarith [hd.1], by linarith [hd.2]⟩]
      simp only [add_sub_cancel_left, div_mul_cancel₀ _ hψ.ne', sub_sub_cancel]
    · rw [base_eq_image] at hp
      obtain ⟨s, hs, rfl⟩ := hp
      exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, H.sbPar_A hs.2⟩

theorem range_sbLoop : range (sbLoop θ φ ψ f) = sigma θ φ ψ f ∪ base θ f := by
  rw [← H.image_sbPar]
  apply Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    exact ⟨4 * Int.fract s, ⟨by linarith [Int.fract_nonneg s], by linarith [Int.fract_lt_one s]⟩,
      rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    rcases lt_or_eq_of_le hs.2 with h4 | rfl
    · refine ⟨s / 4, ?_⟩
      simp only [sbLoop]
      rw [Int.fract_eq_self.2 ⟨by linarith [hs.1], by linarith⟩]
      congr 1; ring
    · refine ⟨0, ?_⟩
      simp only [sbLoop, Int.fract_zero, mul_zero, H.sbPar_zero, H.sbPar_four]

end HypP

end AngledSofa.Ch13.P1335
