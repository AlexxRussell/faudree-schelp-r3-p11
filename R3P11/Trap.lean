module

public import R3P11.TrapArm

@[expose] public section

/-! In a two-color K₈,₁₃ avoiding P₁₁, each color has four majority rows.
If any minority degree is at least two, those neighbors are a separate
block. No two-color clique can cross the block boundary. -/

namespace P11

namespace Trap

variable {V : Type} [DecidableEq V] {c : V → V → Fin 3}
  {i j : Fin 3} {A D B S : Finset V}

omit [DecidableEq V] in
theorem sparseSub {U : Finset V} (sub : U ⊆ B) (h : sparse c i A B) :
    sparse c i A U := by
  intro a ha
  refine (Finset.card_le_card ?_).trans (h a ha)
  intro b hb
  exact Finset.mem_filter.mpr ⟨sub (Finset.mem_filter.mp hb).1,(Finset.mem_filter.mp hb).2⟩

theorem readyMany (H : Block c i A B) (hB : B.card = 13) (h : sparse c i A B)
    {T : Finset V} (sub : T ⊆ B) (size : T.card = 3) : Block.Ready c i A B T := by
  refine ⟨sparseSub sub h,?_⟩
  have := commonCount h
  have := cardDiff (common c i A B) T
  have := H.size
  omega

structure Pair (c : V → V → Fin 3) (i j : Fin 3) (A D B S : Finset V) : Prop where
  ne : i ≠ j
  hi : Block c i A B
  hj : Block c j D B
  dj : Disjoint A D
  sb : B.card = 13
  ca : ∀ a ∈ A, ∀ y ∈ B, c a y = i ∨ c a y = j
  cd : ∀ a ∈ D, ∀ y ∈ B, c a y = i ∨ c a y = j
  sub : S ⊆ B
  cl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y = i ∨ c x y = j
  size : 7 ≤ S.card

namespace Pair

variable (P : Pair c i j A D B S) (sym : ∀ x y, c x y = c y x) (free : Free c)

omit [DecidableEq V] in
include P in
theorem rev : Pair c j i D A B S :=
  ⟨P.ne.symm,P.hj,P.hi,P.dj.symm,P.sb,fun x hx y hy => (P.cd x hx y hy).symm,
    fun x hx y hy => (P.ca x hx y hy).symm,P.sub,fun x hx y hy n => (P.cl x hx y hy n).symm,P.size⟩

include P sym free in
theorem exclude {x : V} (hx : x ∈ D) (h : 2 ≤ (N c i B x).card) {a : V} (ha : a ∈ A) :
    N c i B x ⊆ N c j B a := by
  have sep := separated c sym free i A B P.hi.dj P.hi.size P.sb P.hi.high
    (Finset.disjoint_right.mp P.dj hx) (Finset.disjoint_left.mp P.hj.dj hx) h ha
  intro y hy
  have yB := (Finset.mem_filter.mp hy).1
  refine Finset.mem_filter.mpr ⟨yB,(P.ca a ha y yB).resolve_left ?_⟩
  exact fun cy => Finset.disjoint_left.mp sep (Finset.mem_filter.mpr ⟨yB,cy⟩) hy

include P sym free in
theorem split (h : ¬sparse c j D B) : False := by
  unfold sparse at h
  push Not at h
  obtain ⟨x,hx,x2⟩ := h
  have hlow : 2 ≤ (N c i B x).card := by
    refine x2.trans_le (Finset.card_le_card ?_)
    intro y hy
    obtain ⟨hy,cy⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hy,(P.cd x hx y hy).resolve_right cy⟩
  let U := N c j B x
  have uB : U ⊆ B := Finset.filter_subset _ _
  have big : 7 ≤ U.card := P.hj.high _ hx
  have ux : ∀ u ∈ U, c x u = j := fun _ hu => (Finset.mem_filter.mp hu).2
  have all : ∀ a ∈ A, ∀ u ∈ U, c a u = i := by
    intro a ha u hu
    have h2 := hlow.trans (Finset.card_le_card (P.exclude sym free hx hlow ha))
    refine (P.ca a ha u (uB hu)).resolve_right ?_
    intro au
    have xu := (Finset.mem_filter.mp (P.rev.exclude sym free ha h2 hx
      (Finset.mem_filter.mpr ⟨uB hu,au⟩))).2
    exact P.ne (xu.symm.trans (ux _ hu))
  have few : sparse c j D U := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by rw [P.hi.size]; decide)
    intro d hd
    by_contra! hn
    have sub : (U.filter fun u => c d u ≠ j) ⊆ N c i B d := by
      intro u hu
      obtain ⟨hu,cu⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨uB hu,(P.cd d hd u (uB hu)).resolve_right cu⟩
    have h2 : 2 ≤ (N c i B d).card := hn.trans_le (Finset.card_le_card sub)
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hn)
    have au := (Finset.mem_filter.mp (P.exclude sym free hd h2 ha (sub hu))).2
    exact P.ne ((all a ha u (Finset.mem_filter.mp hu).1).symm.trans au)
  let C := common c j D U
  have cU : C ⊆ U := commonSub
  have c4 : 4 ≤ C.card := by
    have := commonHub few P.hj.size hx ux
    unfold C
    omega
  have ci : U ⊆ common c i A B := fun u hu =>
    Finset.mem_filter.mpr ⟨uB hu,fun a ha => all a ha u hu⟩
  have cj : C ⊆ common c j D B := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨uB (cU hu),(Finset.mem_filter.mp hu).2⟩
  have sU : S ⊆ U := by
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (S ∩ U).card by
      have := pairBound P.sub uB
      have := P.size
      have := P.sb
      omega)
    obtain ⟨zS,zU⟩ := Finset.mem_inter.mp hz
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by rw [P.hi.size]; decide)
    intro y hy
    by_contra yo
    have yB := P.sub hy
    have yz : y ≠ z := by rintro rfl; contradiction
    have xy : c x y = i := (P.cd x hx y yB).resolve_right
      (fun h => yo (Finset.mem_filter.mpr ⟨yB,h⟩))
    have ay := (Finset.mem_filter.mp
      (P.exclude sym free hx hlow ha (Finset.mem_filter.mpr ⟨yB,xy⟩))).2
    have big' : 3 ≤ (C.erase z).card := by
      by_cases zc : z ∈ C
      · rw [Finset.card_erase_of_mem zc]
        omega
      rw [Finset.erase_eq_of_notMem zc]
      omega
    have sub' : C.erase z ⊆ C := Finset.erase_subset _ _
    have oy : y ∉ C.erase z := fun hy' => yo (cU (sub' hy'))
    have nox := Finset.disjoint_left.mp P.hj.dj hx
    have noa := Finset.disjoint_left.mp P.hi.dj ha
    rcases P.cl y hy z zS yz with cy | cy
    · exact P.hi.arm sym free ha (Finset.disjoint_right.mp P.dj hx) yB (uB zU)
        (fun h => nox (h ▸ yB)) (fun h => nox (h ▸ uB zU)) yz xy cy (all a ha z zU)
        big' (sub'.trans (cU.trans ci)) (fun h => nox (uB (cU (sub' h)))) oy (Finset.notMem_erase _ _)
    · exact P.hj.arm sym free hx (Finset.disjoint_left.mp P.dj ha) yB (uB zU)
        (fun h => noa (h ▸ yB)) (fun h => noa (h ▸ uB zU)) yz ay cy (ux z zU)
        big' (sub'.trans cj) (fun h => noa (uB (cU (sub' h)))) oy (Finset.notMem_erase _ _)
  obtain ⟨K,kc,k3⟩ := Finset.exists_subset_card_eq (show 3 ≤ C.card by omega)
  obtain ⟨T,ht,t3⟩ := Finset.exists_subset_card_eq (show 3 ≤ (S \ K).card by
    have := cardDiff S K
    have := P.size
    omega)
  have ts : T ⊆ S := ht.trans Finset.sdiff_subset
  have outside : ∀ u ∈ K, u ∉ T := fun _ hu ht' => (Finset.mem_sdiff.mp (ht ht')).2 hu
  refine triangle sym free P.hi P.hj (ts.trans P.sub) t3
    (fun u hu v hv => P.cl u (ts hu) v (ts hv)) ⟨?_,?_⟩ ⟨sparseSub (ts.trans sU) few,?_⟩
  · intro a ha
    have eq : (T.filter fun b => c a b ≠ i) = ∅ := by
      ext y
      simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
      exact fun h => h.2 (all a ha y (sU (ts h.1)))
    simp [eq]
  · exact k3.ge.trans (Finset.card_le_card (fun u hu =>
      Finset.mem_sdiff.mpr ⟨ci (cU (kc hu)),outside u hu⟩))
  · exact k3.ge.trans (Finset.card_le_card (fun u hu =>
      Finset.mem_sdiff.mpr ⟨cj (kc hu),outside u hu⟩))

include P sym free in
theorem finish : False := by
  by_cases h : sparse c j D B
  · by_cases g : sparse c i A B
    · obtain ⟨T,ts,t3⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by have := P.size; omega)
      have tb := ts.trans P.sub
      exact triangle sym free P.hi P.hj tb t3 (fun a ha b hb => P.cl a (ts ha) b (ts hb))
        (readyMany P.hi P.sb g tb t3) (readyMany P.hj P.sb h tb t3)
    exact P.rev.split sym free g
  exact P.split sym free h

end Pair

end Trap

open Trap in
theorem trap {V : Type} [DecidableEq V] (c : V → V → Fin 3)
    (sym : ∀ x y, c x y = c y x) (free : Free c) (k : Fin 3)
    (A B S : Finset V) (dj : Disjoint A B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, c x y ≠ k) (sub : S ⊆ B)
    (cl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ≠ k)
    (a8 : A.card = 8) (b13 : B.card = 13) (s7 : 7 ≤ S.card) : False := by
  obtain ⟨i,j,ne,colors⟩ :
      ∃ i j : Fin 3, i ≠ j ∧ ∀ t : Fin 3, t ≠ k → t = i ∨ t = j := by
    clear cross cl
    revert k
    decide +kernel
  let P := fun a => 7 ≤ (N c i B a).card
  let R := A.filter P
  let D := A.filter fun a => ¬P a
  have ra : R ⊆ A := Finset.filter_subset _ _
  have da : D ⊆ A := Finset.filter_subset _ _
  have rb := Disjoint.mono_left ra dj
  have db := Disjoint.mono_left da dj
  have rh : ∀ a ∈ R, 7 ≤ (N c i B a).card := fun _ h => (Finset.mem_filter.mp h).2
  have dh : ∀ a ∈ D, 7 ≤ (N c j B a).card := by
    intro a ha
    have h : ¬7 ≤ (N c i B a).card := (Finset.mem_filter.mp ha).2
    have eq : (B.filter fun b => ¬c a b = i) = N c j B a := by
      ext y
      simp only [N, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1,(colors _ (cross a (da ha) y h.1)).resolve_left h.2⟩,
        fun h => ⟨h.1,fun hi => ne (hi.symm.trans h.2)⟩⟩
    have sum := Finset.card_filter_add_card_filter_not (s := B) (fun b => c a b = i)
    rw [eq] at sum
    unfold N at *
    omega
  have rc := atMostFour c sym free i R B rb b13 rh
  have dc := atMostFour c sym free j D B db b13 dh
  have total : R.card + D.card = A.card := Finset.card_filter_add_card_filter_not P
  have pp : Pair c i j R D B S :=
    ⟨ne,⟨rb,by omega,rh⟩,⟨db,by omega,dh⟩,
      Finset.disjoint_left.mpr fun _ hr hd =>
        (Finset.mem_filter.mp hd).2 ((Finset.mem_filter.mp hr).2),
      b13,fun x hx y hy => colors _ (cross _ (ra hx) _ hy),
      fun x hx y hy => colors _ (cross _ (da hx) _ hy),sub,
      fun x hx y hy h => colors _ (cl _ hx _ hy h),s7⟩
  exact pp.finish sym free

end P11
