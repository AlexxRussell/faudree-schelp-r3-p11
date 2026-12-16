module

public import R3P11.TrapPaths

@[expose] public section

namespace P11.Trap.Frame
variable {V : Type} [DecidableEq V] {F : Frame V} {a b d e : V}

theorem Q.ab (h : F.Q a b d e) : F.Q b a d e := by simp [Q] at h ⊢; grind
theorem Q.bd (h : F.Q a b d e) : F.Q a d b e := by simp [Q] at h ⊢; grind
theorem Q.de (h : F.Q a b d e) : F.Q a b e d := by simp [Q] at h ⊢; grind

theorem D.rev (h : F.D a b) : F.D b a := by unfold D at *; grind
theorem D.replace (h : F.D a b) (t : F.T d) : F.D a d ∨ F.D b d := by
  unfold D at *
  unfold T at t
  grind

variable (F)

theorem aligned (h : F.Q a b d e) (g : F.D a b) (t : F.T e)
    (ad : 2 ≤ F.L a d) (bd : 2 ≤ F.L b d) : False := by
  have da := F.flip d a
  have db := F.flip d b
  rcases g.replace t with ae | be
  · exact F.join h.de.bd.ab.de ae.rev (.inl ⟨by omega,by omega⟩)
  · exact F.join h.ab.de.bd.ab.de be.rev (.inl ⟨by omega,by omega⟩)

theorem connected (h : F.Q a b d e) (g : F.D a b) (de : 1 ≤ F.L d e) : False := by
  have ed := F.flip e d
  have bd : ¬2 ≤ F.L b d := fun bd => F.join h g (.inr ⟨bd,de⟩)
  have be : ¬2 ≤ F.L b e := fun be => F.join h.de g (.inr ⟨be,by omega⟩)
  have ad : ¬2 ≤ F.L a d := fun ad => F.join h.ab g.rev (.inr ⟨ad,de⟩)
  have de' : 2 ≤ F.L d e := (F.meet h.2.1 h.2.2.1 h.2.2.2.1).resolve_left bd |>.resolve_left be
  have ab : 2 ≤ F.L a b :=
    (F.meet h.1 h.2.1 h.2.2.1).resolve_right (by omega)
  have bd' : F.L b d = 0 := by
    by_contra hn
    exact F.join h g (.inl ⟨by omega,de'⟩)
  have td := F.touch h.2.2.1 h.2.1 ((F.flip d b).trans bd')
  rcases g.replace td with ad' | bd''
  · exact F.split h.ab ad' (.inl ⟨by rw [F.flip]; omega,de'⟩)
  · exact F.split h bd'' (.inl ⟨by omega,de'⟩)

theorem double (h : F.Q a b d e) (g : F.D a b) : False := by
  by_cases hh : 1 ≤ F.L d e
  · exact F.connected h g hh
  have de : F.L d e = 0 := by omega
  have td := F.touch h.2.2.1 h.2.2.2.1 de
  have te := F.touch h.2.2.2.1 h.2.2.1 ((F.flip e d).trans de)
  have ga := (F.meet h.1 h.2.2.1 h.2.2.2.1)
  have gb := (F.meet h.2.1 h.2.2.1 h.2.2.2.1)
  rcases (show 2 ≤ F.L a d ∨ 2 ≤ F.L a e by omega) with ad | ae
  · rcases (show 2 ≤ F.L b d ∨ 2 ≤ F.L b e by omega) with bd | be
    · exact F.aligned h g te ad bd
    · exact F.split h.bd.ab g (.inl ⟨by rw [F.flip]; omega,be⟩)
  · rcases (show 2 ≤ F.L b d ∨ 2 ≤ F.L b e by omega) with bd | be
    · exact F.split h.de.bd.ab g (.inl ⟨by rw [F.flip]; omega,bd⟩)
    · exact F.aligned h.de g td ae be

theorem residual (h : F.Q a b d e) (g : F.T a) :
    6 ≤ (F.R b).card ∧ 12 ≤ (F.R a).card + (F.R b).card := by
  have nd : ¬ F.D a b := F.double h
  obtain ⟨a5,ga,_⟩ := F.deg h.1
  obtain ⟨b5,gb,tb⟩ := F.deg h.2.1
  have b6 : 6 ≤ (F.R b).card := by
    by_contra hn
    have := gb (by omega)
    unfold T at g
    unfold D at nd
    grind
  refine ⟨b6, ?_⟩
  by_contra hn
  have := ga (by omega)
  have ht := tb (by omega)
  unfold T at ht
  unfold D at nd
  grind

theorem single (h : F.Q a b d e) (g : F.T a) (bd : 3 ≤ F.L b d) : False := by
  obtain ⟨b6,ab⟩ := F.residual h g
  obtain ⟨d6,_⟩ := F.residual h.bd g
  obtain ⟨e6,ae⟩ := F.residual h.de.bd g
  have l₁ := F.lb a e
  have l₂ := F.lb e b
  have l₃ := F.lb e d
  by_cases h₁ : 2 ≤ F.L a e
  · obtain ⟨v,hv,u,hu,w,hw,vu,vw,uw⟩ :=
      three (X := F.M e b) (Y := F.M a e) (Z := F.M b d) (show 1 ≤ F.L e b by omega) h₁ bd
    exact F.endPath h.de.bd g hu hv hw vu.symm uw vw
  by_cases h₂ : 2 ≤ F.L e b
  · obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw⟩ :=
      three (X := F.M a e) (Y := F.M e b) (Z := F.M b d) (show 1 ≤ F.L a e by omega) h₂ bd
    exact F.endPath h.de.bd g hu hv hw uv uw vw
  have t := F.tri a e b
  have de := F.flip d e
  obtain ⟨w,hw,u,hu,v,hv,wu,wv,uv⟩ :=
    three (X := F.M d e) (Y := F.M a b) (Z := F.M b d) (show 1 ≤ F.L d e by omega)
      (show 2 ≤ F.L a b by omega) bd
  exact F.endPath h g hu hv hw uv wu.symm wv.symm

theorem obstruct (h : F.Q a b d e) (g : F.T a) : False := by
  have b6 := (F.residual h g).1
  have d6 := (F.residual h.bd g).1
  have e6 := (F.residual h.de.bd g).1
  have := F.tri b d e
  have h₁ : ¬ 3 ≤ F.L b d := F.single h g
  have h₂ : ¬ 3 ≤ F.L b e := F.single h.de g
  have h₃ : ¬ 3 ≤ F.L d e := F.single h.bd.de g
  omega

end P11.Trap.Frame

namespace P11.Trap

variable {V : Type} [DecidableEq V] (c : V → V → Fin 3)
  (sym : ∀ x y, c x y = c y x) (free : Free c) (i : Fin 3) (A B : Finset V)

theorem threeAfter {A : Finset V} {a : V} (size : A.card = 4) (ha : a ∈ A) :
    ∃ b d e, b ∈ A ∧ d ∈ A ∧ e ∈ A ∧ [a,b,d,e].Nodup := by
  obtain ⟨b,d,e,bd,be,de,eq⟩ := Finset.card_eq_three.mp
    (show (A.erase a).card = 3 by rw [Finset.card_erase_of_mem ha,size])
  have hb : b ∈ A.erase a := by rw [eq]; simp
  have hd : d ∈ A.erase a := by rw [eq]; simp
  have he : e ∈ A.erase a := by rw [eq]; simp
  simp only [Finset.mem_erase] at hb hd he
  exact ⟨b,d,e,hb.2,hd.2,he.2,by simp; grind⟩

include sym free in
theorem separated (dj : Disjoint A B) (size : A.card = 4) (sb : B.card = 13)
    (high : ∀ a ∈ A, 7 ≤ (N c i B a).card) {x : V} (out : x ∉ A) (outB : x ∉ B)
    (low : 2 ≤ (N c i B x).card) {a : V} (ha : a ∈ A) :
    Disjoint (N c i B a) (N c i B x) := by
  rw [Finset.disjoint_left]
  intro p hp px
  obtain ⟨q,hq,qp⟩ := takeNew [p] low
  obtain ⟨pB,xp⟩ := Finset.mem_filter.mp px
  obtain ⟨qB,xq⟩ := Finset.mem_filter.mp hq
  have pq : p ≠ q := by simpa [ne_comm] using qp
  let F : Frame V := ⟨c,i,sym,free,A,B,x,p,q,out,outB,dj,sb,pB,qB,pq,xp,xq,high⟩
  obtain ⟨b,d,e,hb,hd,he,hn⟩ := threeAfter size ha
  exact F.obstruct (a := a) (b := b) (d := d) (e := e) ⟨ha,hb,hd,he,hn⟩
    (.inl (Finset.mem_filter.mp hp).2)

include sym free in
theorem atMostFour (dj : Disjoint A B) (sb : B.card = 13)
    (high : ∀ a ∈ A, 7 ≤ (N c i B a).card) : A.card ≤ 4 := by
  by_contra h
  obtain ⟨U,sub,size⟩ := Finset.exists_subset_card_eq (show 4 ≤ A.card by omega)
  obtain ⟨x,hx,out⟩ := Finset.exists_mem_notMem_of_card_lt_card (show U.card < A.card by omega)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  have da := high a (sub ha)
  have dx := high x hx
  have sep := separated c sym free i U B (Disjoint.mono_left sub dj) size sb
    (fun z hz => high z (sub hz)) out (Finset.disjoint_left.mp dj hx) (by omega) ha
  have hsum := pairBound (A := N c i B a) (B := N c i B x) (C := B)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.disjoint_iff_inter_eq_empty.mp sep,Finset.card_empty] at hsum
  omega

end P11.Trap
