import SofaProof.Paper.Ch13_P1335G1
import SofaProof.Paper.Ch19L1942Green

/-!
# Proposition 13.3.5 as printed: `Σ ∪ b` as a cycle of `C¹` arcs, and its Jordan split

Under the printed hypotheses (`HypP`), the closed curve `Σ ∪ b` is the trace of a closed cycle
`sbCyc` of six `C¹` arcs: the base `b` from `E_D(0)` to `E_B(θ)`, the B-tail backward (its
phase-I circular arc and its phase-II arc), the core, and the D-tail backward (phase II, then
the phase-I circular arc).  The tails are split at `φ` because `ρ_β` jumps there; on each phase
the tail is written as an explicit `C¹` map (`ED_phaseI`, and an integral of the continuous
phase-II density `(1 - F)/2`).

The Jordan curve theorem for curves with a straight piece (`Jordan.SegHyp.jordan`) then applies,
with the base as the straight piece (`HypP.segHyp`, `HypP.jordan_sb`).
-/

noncomputable section

namespace AngledSofa.Ch13.P1335

open Real Set Filter Topology MeasureTheory FiveSofa ObtuseMono Bornology
open Sofa hiding toC norm_toC toC_re toC_im pt
open AngledSofa.Wind

set_option linter.unusedSectionVars false

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Arcs given by coordinates -/

/-- The arc `s ↦ (X s, Y s)`, `s ∈ [a, b]`. -/
def ptArc (X Y : ℝ → ℝ) (a b : ℝ) : Arc := ⟨fun s => pt (X s) (Y s), a, b⟩

theorem pt_eq_smul (x y : ℝ) : pt x y = x • pt 1 0 + y • pt 0 1 := by
  ext i; fin_cases i <;> simp [pt]

theorem hasDerivAt_pt {X Y : ℝ → ℝ} {X' Y' : ℝ} {s : ℝ} (hX : HasDerivAt X X' s)
    (hY : HasDerivAt Y Y' s) : HasDerivAt (fun s => pt (X s) (Y s)) (pt X' Y') s := by
  have h := (hX.smul_const (pt 1 0 : E2)).add (hY.smul_const (pt 0 1 : E2))
  rw [← pt_eq_smul] at h
  rw [show (fun s => pt (X s) (Y s)) = ((fun y => X y • pt 1 0) + fun y => Y y • (pt 0 1 : E2))
    from funext fun s => pt_eq_smul _ _]
  exact h

theorem ptArc_C1 {X Y X' Y' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hX : ∀ s, HasDerivAt X (X' s) s) (hY : ∀ s, HasDerivAt Y (Y' s) s)
    (hX' : Continuous X') (hY' : Continuous Y') : (ptArc X Y a b).C1 :=
  Arc.C1.of_hasDerivAt (g := fun s => pt (X' s) (Y' s)) hab
    (fun t _ => hasDerivAt_pt (hX t) (hY t))
    (continuous_pt2.comp (hX'.prodMk hY')).continuousOn

theorem ptArc_img (X Y : ℝ → ℝ) (a b : ℝ) :
    (ptArc X Y a b).img = (fun s => pt (X s) (Y s)) '' Icc a b := rfl

/-! ### The tails on each phase -/

/-- The phase-I D-tail: the circular arc `E_D(0) + (sin s, 1 - cos s)/2`. -/
def dX1 (θ : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ := ED1 θ f 0 + sin s / 2
def dY1 (s : ℝ) : ℝ := (1 - cos s) / 2

/-- The phase-II D-tail: `E_D(φ) + ∫_φ^s (1 - F)/2 · u`. -/
def dX2 (θ φ : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ED1 θ f φ + ∫ r in φ..s, (1 - Fa θ f r) / 2 * cos r
def dY2 (θ φ : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ED2 θ f φ + ∫ r in φ..s, (1 - Fa θ f r) / 2 * sin r

/-- **The cycle `Σ ∪ b`**: the base, the B-tail backward (phase I, phase II), the core, the
D-tail backward (phase II, phase I). -/
def sbCyc (θ φ ψ : ℝ) (f : ℝ → ℝ) : Fin 6 → Arc :=
  ![Arc.seg (sbP θ f) (sbQ θ f),
    ptArc (fun s => Mid θ f - dX1 θ f s) dY1 0 φ,
    ptArc (fun s => Mid θ f - dX2 θ φ f s) (dY2 θ φ f) φ ψ,
    ptArc (Q1 θ f) (Q2 θ f) φ (θ - φ),
    ptArc (fun s => dX2 θ φ f (-s)) (fun s => dY2 θ φ f (-s)) (-ψ) (-φ),
    ptArc (fun s => dX1 θ f (-s)) (fun s => dY1 (-s)) (-φ) 0]

theorem hasDerivAt_dX1 (θ : ℝ) (f : ℝ → ℝ) (s : ℝ) : HasDerivAt (dX1 θ f) (cos s / 2) s := by
  have := ((hasDerivAt_sin s).div_const 2).const_add (ED1 θ f 0)
  exact this

theorem hasDerivAt_dY1 (s : ℝ) : HasDerivAt dY1 (sin s / 2) s := by
  have := (((hasDerivAt_cos s).const_sub 1).div_const 2)
  simp only [neg_neg] at this
  exact this

theorem continuous_Fa' {θ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) : Continuous (Fa θ f) := by
  unfold Fa; fun_prop

theorem hasDerivAt_dX2 {θ φ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (dX2 θ φ f) ((1 - Fa θ f s) / 2 * cos s) s := by
  have hc : Continuous fun r => (1 - Fa θ f r) / 2 * cos r := by
    have := continuous_Fa' (θ := θ) hf; fun_prop
  exact ((hc.integral_hasStrictDerivAt φ s).hasDerivAt).const_add _

theorem hasDerivAt_dY2 {θ φ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (dY2 θ φ f) ((1 - Fa θ f s) / 2 * sin s) s := by
  have hc : Continuous fun r => (1 - Fa θ f r) / 2 * sin r := by
    have := continuous_Fa' (θ := θ) hf; fun_prop
  exact ((hc.integral_hasStrictDerivAt φ s).hasDerivAt).const_add _

namespace HypP

variable {θ : ℝ} {f f' : ℝ → ℝ} {φ ψ : ℝ} {Sb : Set ℝ} (H : HypP θ f f' φ ψ Sb)
include H

theorem dX1_eq {s : ℝ} (hs : s ∈ Icc 0 φ) : dX1 θ f s = ED1 θ f s := (H.ED_phaseI hs).1.symm
theorem dY1_eq {s : ℝ} (hs : s ∈ Icc 0 φ) : dY1 s = ED2 θ f s := (H.ED_phaseI hs).2.symm

theorem dXY2_eq {s : ℝ} (hs : s ∈ Icc φ ψ) :
    dX2 θ φ f s = ED1 θ f s ∧ dY2 θ φ f s = ED2 θ f s := by
  obtain ⟨h1, h2⟩ := H.D.ED_diff H.hφ.le hs.1 (hs.2.trans H.hψθ.le)
  have e : ∀ w : ℝ → ℝ, ∫ r in φ..s, (1 - rhoB θ φ ψ f r) * w r =
      ∫ r in φ..s, (1 - Fa θ f r) / 2 * w r := fun w =>
    intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le hs.1] at hr
      rw [H.D.rhoB_II hr.1 (hr.2.trans hs.2)]; ring
  rw [e] at h1 h2
  exact ⟨by rw [dX2]; linarith, by rw [dY2]; linarith⟩

theorem dX2_eq {s : ℝ} (hs : s ∈ Icc φ ψ) : dX2 θ φ f s = ED1 θ f s := (H.dXY2_eq hs).1
theorem dY2_eq {s : ℝ} (hs : s ∈ Icc φ ψ) : dY2 θ φ f s = ED2 θ f s := (H.dXY2_eq hs).2

theorem memφ1 : φ ∈ Icc 0 φ := ⟨H.hφ.le, le_rfl⟩
theorem memφ2 : φ ∈ Icc φ ψ := ⟨le_rfl, H.hφψ.le⟩
theorem memψ2 : ψ ∈ Icc φ ψ := ⟨H.hφψ.le, le_rfl⟩
theorem mem01 : (0 : ℝ) ∈ Icc 0 φ := ⟨le_rfl, H.hφ.le⟩

/-! ### The cycle is closed and `C¹` -/

theorem sbCyc_C1 : ∀ i, (sbCyc θ φ ψ f i).C1 := by
  have hf := H.hf
  have hF := continuous_Fa' (θ := θ) hf
  intro i
  fin_cases i
  · exact Arc.seg_C1 _ _
  · exact ptArc_C1 H.hφ.le (X' := fun s => -(cos s / 2)) (Y' := fun s => sin s / 2)
      (fun s => (hasDerivAt_dX1 θ f s).const_sub _) hasDerivAt_dY1 (by fun_prop) (by fun_prop)
  · exact ptArc_C1 H.hφψ.le (X' := fun s => -((1 - Fa θ f s) / 2 * cos s))
      (fun s => (hasDerivAt_dX2 hf s).const_sub _) (hasDerivAt_dY2 hf) (by fun_prop)
      (by fun_prop)
  · exact ptArc_C1 (by linarith [H.hφm]) (hasDerivAt_Q1 H.hs.ne' hf) (hasDerivAt_Q2 H.hs.ne' hf)
      (by have := continuous_Ga (θ := θ) hf; fun_prop)
      (by have := continuous_Ga (θ := θ) hf; fun_prop)
  · refine ptArc_C1 (by linarith [H.hφψ]) (X' := fun s => (1 - Fa θ f (-s)) / 2 * cos (-s) * -1)
      (Y' := fun s => (1 - Fa θ f (-s)) / 2 * sin (-s) * -1)
      (fun s => (hasDerivAt_dX2 hf (-s)).comp s (hasDerivAt_neg s))
      (fun s => (hasDerivAt_dY2 hf (-s)).comp s (hasDerivAt_neg s)) ?_ ?_
    · have := hF.comp continuous_neg; fun_prop
    · have := hF.comp continuous_neg; fun_prop
  · exact ptArc_C1 (by linarith [H.hφ]) (X' := fun s => cos (-s) / 2 * -1)
      (Y' := fun s => sin (-s) / 2 * -1)
      (fun s => (hasDerivAt_dX1 θ f (-s)).comp s (hasDerivAt_neg s))
      (fun s => (hasDerivAt_dY1 (-s)).comp s (hasDerivAt_neg s)) (by fun_prop) (by fun_prop)

theorem sbCyc_good : AllGood (sbCyc θ φ ψ f) := fun i => (H.sbCyc_C1 i).good

theorem Mid_sub_ED0 : Mid θ f - ED1 θ f 0 = EB1 θ f θ := by
  rw [H.EB1_eq, sub_self]

theorem sbCyc_closed : IsClosedCyc (sbCyc θ φ ψ f) := by
  intro i
  fin_cases i
  · change (sbCyc θ φ ψ f 0).last = (sbCyc θ φ ψ f 1).first
    show sbP θ f + (1 : ℝ) • (sbQ θ f - sbP θ f) = pt (Mid θ f - dX1 θ f 0) (dY1 0)
    rw [one_smul, add_sub_cancel, H.dX1_eq H.mem01, H.dY1_eq H.mem01, H.ED2_zero, H.Mid_sub_ED0, sbQ, H.EB_self.2]
  · change (sbCyc θ φ ψ f 1).last = (sbCyc θ φ ψ f 2).first
    show pt (Mid θ f - dX1 θ f φ) (dY1 φ) = pt (Mid θ f - dX2 θ φ f φ) (dY2 θ φ f φ)
    rw [H.dX1_eq H.memφ1, H.dY1_eq H.memφ1, H.dX2_eq H.memφ2, H.dY2_eq H.memφ2]
  · change (sbCyc θ φ ψ f 2).last = (sbCyc θ φ ψ f 3).first
    show pt (Mid θ f - dX2 θ φ f ψ) (dY2 θ φ f ψ) = pt (Q1 θ f φ) (Q2 θ f φ)
    rw [H.dX2_eq H.memψ2, H.dY2_eq H.memψ2, ← H.junc_B.1, ← H.junc_B.2, H.EB1_eq, H.EB2_eq,
      sub_sub_cancel]
  · change (sbCyc θ φ ψ f 3).last = (sbCyc θ φ ψ f 4).first
    show pt (Q1 θ f (θ - φ)) (Q2 θ f (θ - φ)) = pt (dX2 θ φ f (-(-ψ))) (dY2 θ φ f (-(-ψ)))
    rw [neg_neg, H.dX2_eq H.memψ2, H.dY2_eq H.memψ2, H.junc_D.1, H.junc_D.2]
  · change (sbCyc θ φ ψ f 4).last = (sbCyc θ φ ψ f 5).first
    show pt (dX2 θ φ f (-(-φ))) (dY2 θ φ f (-(-φ))) = pt (dX1 θ f (-(-φ))) (dY1 (-(-φ)))
    rw [neg_neg, H.dX1_eq H.memφ1, H.dY1_eq H.memφ1, H.dX2_eq H.memφ2, H.dY2_eq H.memφ2]
  · change (sbCyc θ φ ψ f 5).last = (sbCyc θ φ ψ f 0).first
    show pt (dX1 θ f (-0)) (dY1 (-0)) = sbP θ f + (0 : ℝ) • (sbQ θ f - sbP θ f)
    rw [neg_zero, zero_smul, add_zero, H.dX1_eq H.mem01, H.dY1_eq H.mem01]; rfl

/-! ### The trace -/

theorem img_tailD : (sbCyc θ φ ψ f 4).img ∪ (sbCyc θ φ ψ f 5).img =
    (fun x => pt (ED1 θ f x) (ED2 θ f x)) '' Icc 0 ψ := by
  have e4 : (sbCyc θ φ ψ f 4).img = (fun x => pt (ED1 θ f x) (ED2 θ f x)) '' Icc φ ψ := by
    show (fun s => pt (dX2 θ φ f (-s)) (dY2 θ φ f (-s))) '' Icc (-ψ) (-φ) = _
    ext p; constructor
    · rintro ⟨s, hs, rfl⟩
      have hm : -s ∈ Icc φ ψ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      exact ⟨-s, hm, by dsimp only; rw [H.dX2_eq hm, H.dY2_eq hm]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by dsimp only; rw [neg_neg, H.dX2_eq hx, H.dY2_eq hx]⟩
  have e5 : (sbCyc θ φ ψ f 5).img = (fun x => pt (ED1 θ f x) (ED2 θ f x)) '' Icc 0 φ := by
    show (fun s => pt (dX1 θ f (-s)) (dY1 (-s))) '' Icc (-φ) 0 = _
    ext p; constructor
    · rintro ⟨s, hs, rfl⟩
      have hm : -s ∈ Icc 0 φ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      exact ⟨-s, hm, by dsimp only; rw [H.dX1_eq hm, H.dY1_eq hm]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by dsimp only; rw [neg_neg, H.dX1_eq hx, H.dY1_eq hx]⟩
  rw [e4, e5, ← image_union, union_comm, Icc_union_Icc_eq_Icc H.hφ.le H.hφψ.le]

theorem img_tailB : (sbCyc θ φ ψ f 1).img ∪ (sbCyc θ φ ψ f 2).img =
    (fun x => pt (EB1 θ f x) (EB2 θ f x)) '' Icc (θ - ψ) θ := by
  have key : ∀ {x : ℝ}, x ∈ Icc 0 ψ →
      pt (EB1 θ f (θ - x)) (EB2 θ f (θ - x)) = pt (Mid θ f - ED1 θ f x) (ED2 θ f x) := by
    intro x _; rw [H.EB1_eq, H.EB2_eq, sub_sub_cancel]
  have e1 : (sbCyc θ φ ψ f 1).img = (fun x => pt (Mid θ f - ED1 θ f x) (ED2 θ f x)) '' Icc 0 φ := by
    show (fun s => pt (Mid θ f - dX1 θ f s) (dY1 s)) '' Icc 0 φ = _
    exact image_congr fun s hs => by rw [H.dX1_eq hs, H.dY1_eq hs]
  have e2 : (sbCyc θ φ ψ f 2).img = (fun x => pt (Mid θ f - ED1 θ f x) (ED2 θ f x)) '' Icc φ ψ := by
    show (fun s => pt (Mid θ f - dX2 θ φ f s) (dY2 θ φ f s)) '' Icc φ ψ = _
    exact image_congr fun s hs => by rw [H.dX2_eq hs, H.dY2_eq hs]
  rw [e1, e2, ← image_union, Icc_union_Icc_eq_Icc H.hφ.le H.hφψ.le]
  ext p; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨θ - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, key hx⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨θ - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
    have := key (x := θ - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [sub_sub_cancel] at this
    exact this.symm

theorem supp_sbCyc : supp (sbCyc θ φ ψ f) = sigma θ φ ψ f ∪ base θ f := by
  have hs : supp (sbCyc θ φ ψ f) = (sbCyc θ φ ψ f 0).img ∪
      ((sbCyc θ φ ψ f 1).img ∪ (sbCyc θ φ ψ f 2).img) ∪ (sbCyc θ φ ψ f 3).img ∪
      ((sbCyc θ φ ψ f 4).img ∪ (sbCyc θ φ ψ f 5).img) := by
    ext p
    simp only [supp, mem_iUnion, mem_union, Fin.exists_fin_succ, Fin.exists_fin_zero]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    constructor
    · rintro (h | h | h | h | h | h | h) <;> first | exact absurd h id | tauto
    · rintro (((h | h | h) | h) | h | h) <;> tauto
  rw [hs, H.img_tailB, H.img_tailD]
  have e0 : (sbCyc θ φ ψ f 0).img = base θ f := by
    rw [base_eq_image]; rfl
  have e3 : (sbCyc θ φ ψ f 3).img = (fun x => pt (Q1 θ f x) (Q2 θ f x)) '' Icc φ (θ - φ) := rfl
  rw [e0, e3, sigma]
  ext p; simp only [mem_union]; tauto

/-! ### The Jordan split of `Σ ∪ b` -/

/-- The midpoint of the base. -/
theorem sbMid_eq : sbP θ f + (1 / 2 : ℝ) • (sbQ θ f - sbP θ f) = pt (Q1 θ f (θ / 2)) 0 := by
  rw [H.base_pt]; congr 1; ring

/-- Points of `Σ` on the floor are the ends of the base. -/
theorem sigma_floor {p : E2} (hp : p ∈ sigma θ φ ψ f) (h1 : p 1 ≤ 0) :
    p = sbP θ f ∨ p = sbQ θ f := by
  by_contra hne
  push Not at hne
  have := (H.n1.2 p hp hne.1 hne.2).2.1
  linarith

theorem sbP_ne_sbQ : sbP θ f ≠ sbQ θ f := fun e => by
  rw [H.sbP_eq, H.sbQ_eq] at e
  have := (pt_inj e).1
  linarith [H.hℓ]

theorem segHyp : Jordan.SegHyp (sbLoop θ φ ψ f) (sbCyc θ φ ψ f) 0 (sbP θ f) (sbQ θ f) := by
  refine ⟨H.jcurve, H.sbCyc_closed, H.sbCyc_good, by rw [H.supp_sbCyc, H.range_sbLoop], rfl,
    H.sbP_ne_sbQ, fun i hi hm => ?_⟩
  rw [H.sbMid_eq] at hm
  have hσ : pt (Q1 θ f (θ / 2)) 0 ∈ sigma θ φ ψ f := by
    have hsub : (sbCyc θ φ ψ f i).img ⊆ sigma θ φ ψ f := by
      have hA : (sbCyc θ φ ψ f 1).img ∪ (sbCyc θ φ ψ f 2).img ⊆ sigma θ φ ψ f := by
        rw [H.img_tailB]; exact fun p hp => Or.inr hp
      have hD : (sbCyc θ φ ψ f 4).img ∪ (sbCyc θ φ ψ f 5).img ⊆ sigma θ φ ψ f := by
        rw [H.img_tailD]; exact fun p hp => Or.inl (Or.inl hp)
      fin_cases i
      · exact absurd rfl hi
      · exact subset_union_left.trans hA
      · exact subset_union_right.trans hA
      · exact fun p hp => Or.inl (Or.inr hp)
      · exact subset_union_left.trans hD
      · exact subset_union_right.trans hD
    exact hsub hm
  rcases H.sigma_floor hσ (by simp) with e | e
  · rw [H.sbP_eq] at e; have := (pt_inj e).1; linarith [H.hℓ]
  · rw [H.sbQ_eq] at e; have := (pt_inj e).1; linarith [H.hℓ]


end HypP

end AngledSofa.Ch13.P1335
