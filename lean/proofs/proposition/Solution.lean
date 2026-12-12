import Target

open Finset

private abbrev Latin.Point := Fin 3 × Fin 3

private def Latin.first (p : Latin.Point) : Fin 3 := p.1 + p.2

private def Latin.second (p : Latin.Point) : Fin 3 := p.1 + 2 * p.2

private def Latin.label (a : Fin 2 ⊕ Fin 1) (p : Latin.Point) : Fin 3 :=
  match a with
  | .inl side => if side = 0 then p.1 else p.2
  | .inr _ => Latin.first p

private def Latin.position (a : Fin 2 ⊕ Fin 1) (p : Latin.Point) : Fin 3 :=
  match a with
  | .inl side => if side = 0 then p.2 else p.1
  | .inr _ => p.1

private noncomputable def Latin.hadamard (j k : Fin 3) : ℂ :=
  if j * k = 0 then ⟨Real.sqrt 3 / 3, 0⟩
  else if j * k = 1 then ⟨-Real.sqrt 3 / 6, 1 / 2⟩
  else ⟨-Real.sqrt 3 / 6, -1 / 2⟩

private theorem Latin.hadamard_norm (j k : Fin 3) :
    Complex.normSq (Latin.hadamard j k) = 1 / 3 := by
  have hs := Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)
  unfold Latin.hadamard
  split_ifs <;> simp only [Complex.normSq_apply] <;> nlinarith

private theorem Latin.hadamard_orthonormal (j k : Fin 3) :
    (∑ c : Fin 3, star (Latin.hadamard j c) * Latin.hadamard k c) =
      if j = k then 1 else 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)
  fin_cases j <;> fin_cases k <;>
    apply Complex.ext <;>
    norm_num [Fin.sum_univ_three, Latin.hadamard, Fin.mul_def, Complex.star_def,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im] <;>
    nlinarith

private noncomputable def Latin.vector (label position : Latin.Point → Fin 3)
    (s p : Latin.Point) : ℂ :=
  if label p = s.1 then Latin.hadamard s.2 (position p) else 0

private theorem Latin.extra_orthonormal (s t : Latin.Point) :
    (∑ p : Latin.Point, star (Latin.vector Latin.second Prod.fst s p) *
      Latin.vector Latin.second Prod.fst t p) = if s = t then 1 else 0 := by
  let e : Latin.Point ≃ Latin.Point :=
    Equiv.ofBijective (fun p => (Latin.second p, p.1)) (by decide)
  rw [Fintype.sum_equiv e (fun p => star (Latin.vector Latin.second Prod.fst s p) *
    Latin.vector Latin.second Prod.fst t p) (fun p =>
    star (if p.1 = s.1 then Latin.hadamard s.2 p.2 else 0) *
      (if p.1 = t.1 then Latin.hadamard t.2 p.2 else 0)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  by_cases h : s.1 = t.1
  · rw [sum_eq_single s.1]
    · simp only [h, ite_true]
      rw [Latin.hadamard_orthonormal]
      simp [Prod.ext_iff, h]
    · intro k _ hk
      simp [hk]
    · simp
  · have hst : s ≠ t := fun he => h (congrArg Prod.fst he)
    rw [ite_eq_right hst]
    apply sum_eq_zero
    intro k _
    by_cases hk : k = s.1
    · have hkt : k ≠ t.1 := by simpa only [hk] using h
      simp [hkt]
    · simp [hk]

private theorem Latin.extra_unbiased (a : Fin 2 ⊕ Fin 1) (s t : Latin.Point) :
    Complex.normSq (∑ p : Latin.Point,
      star (Latin.vector (Latin.label a) (Latin.position a) s p) *
        Latin.vector Latin.second Prod.fst t p) = 1 / (3 : ℝ) ^ 2 := by
  have bijective (a : Fin 2 ⊕ Fin 1) :
      Function.Bijective (fun p : Latin.Point => (Latin.label a p, Latin.second p)) := by
    decide +revert
  let e := Equiv.ofBijective _ (bijective a)
  let q := e.symm (s.1, t.1)
  have hq : (Latin.label a q, Latin.second q) = (s.1, t.1) := e.apply_symm_apply _
  rw [sum_eq_single q]
  · have hq₁ : Latin.label a q = s.1 := congrArg Prod.fst hq
    have hq₂ : Latin.second q = t.1 := congrArg Prod.snd hq
    simp only [Latin.vector, hq₁, hq₂, ite_true, Complex.star_def, Complex.normSq_mul,
      Complex.normSq_conj, Latin.hadamard_norm]
    norm_num
  · intro p _ hp
    by_cases h₁ : Latin.label a p = s.1
    · have h₂ : Latin.second p ≠ t.1 := by
        intro h₂
        apply hp
        apply (bijective a).1
        exact (Prod.ext h₁ h₂).trans hq.symm
      simp [Latin.vector, h₂]
    · simp [Latin.vector, h₁]
  · simp

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have impossible := h 3 1 (by decide) (fun _ => Latin.first) Latin.hadamard
    (by decide) (by decide) (by decide) Latin.hadamard_norm Latin.hadamard_orthonormal
  refine impossible ⟨Latin.vector Latin.second Prod.fst, Latin.extra_orthonormal, ?_⟩
  intro a s t
  rw [show (1 : ℝ) / ((3 : ℕ) : ℝ) ^ 2 = 1 / (3 : ℝ) ^ 2 by norm_num]
  convert Latin.extra_unbiased a s t using 2
  apply Finset.sum_congr rfl
  intro p _
  cases a with
  | inl side =>
    simp only [Latin.vector, Latin.label, Latin.position]
    split_ifs <;> rfl
  | inr square =>
    change star (if Latin.first p = s.1 then Latin.hadamard s.2 p.1 else 0) * _ =
      star (Latin.vector (Latin.label (.inr square)) (Latin.position (.inr square)) s p) * _
    rfl
