module

public import R3P11.TrapSeparation

@[expose] public section

/-! Extend a two-edge path through a prescribed four-row block. Three
common columns serve as internal links. The last row has a fresh neighbor
since at most six columns have been used. -/

namespace P11.Trap

variable {V : Type} [DecidableEq V]

def common (c : V → V → Fin 3) (i : Fin 3) (A B : Finset V) : Finset V :=
  B.filter fun y => ∀ x ∈ A, c x y = i

def sparse (c : V → V → Fin 3) (i : Fin 3) (A B : Finset V) : Prop :=
  ∀ a ∈ A, (B.filter fun b => c a b ≠ i).card ≤ 1

omit [DecidableEq V] in
theorem commonSub {c : V → V → Fin 3} {i : Fin 3} {A B : Finset V} :
    common c i A B ⊆ B := Finset.filter_subset _ _

theorem cardDiff (B C : Finset V) : B.card ≤ (B \ C).card + C.card := by
  have := Finset.card_sdiff_add_card_inter B C
  have := Finset.card_le_card (Finset.inter_subset_right (s₁ := B) (s₂ := C))
  omega

theorem commonCount {c : V → V → Fin 3} {i : Fin 3} {A B : Finset V} (h : sparse c i A B) :
    B.card ≤ (common c i A B).card + A.card := by
  induction A using Finset.induction_on with
  | empty => simp [common]
  | @insert a A ha ih =>
    have prev := ih (fun z hz => h z (Finset.mem_insert_of_mem hz))
    have one := h a (Finset.mem_insert_self _ _)
    have sub : common c i A B ⊆ common c i (insert a A) B ∪ (B.filter fun y => c a y ≠ i) := by
      intro y hy
      simp [common] at hy ⊢
      grind
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_insert_of_notMem ha]
    omega

theorem commonHub {c : V → V → Fin 3} {i : Fin 3} {A B : Finset V}
    (h : sparse c i A B) (size : A.card = 4)
    {a : V} (ha : a ∈ A) (all : ∀ b ∈ B, c a b = i) :
    B.card ≤ (common c i A B).card + 3 := by
  have h' := commonCount (A := A.erase a) (B := B) (c := c) (i := i)
    (fun z hz => h z (Finset.mem_erase.mp hz).2)
  have sub : common c i (A.erase a) B ⊆ common c i A B := by
    intro y hy
    obtain ⟨hy,hn⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hy,?_⟩
    intro z hz
    by_cases he : z = a
    · exact he.symm ▸ all y hy
    exact hn z (Finset.mem_erase.mpr ⟨he,hz⟩)
  rw [Finset.card_erase_of_mem ha,size] at h'
  have := Finset.card_le_card sub
  omega

theorem threeCols {U : Finset V} (h : 3 ≤ U.card) :
    ∃ x y z, x ∈ U ∧ y ∈ U ∧ z ∈ U ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := three (X := U) (Y := U) (by omega) (by omega) h
  exact ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩

structure Block (c : V → V → Fin 3) (i : Fin 3) (A B : Finset V) : Prop where
  dj : Disjoint A B
  size : A.card = 4
  high : ∀ x ∈ A, 7 ≤ (N c i B x).card

namespace Block

variable {c : V → V → Fin 3} {i : Fin 3} {A B : Finset V} (H : Block c i A B)
  (sym : ∀ x y, c x y = c y x) (free : Free c)

include H sym free in
theorem arm {a x y z : V} (ha : a ∈ A) (xA : x ∉ A) (yB : y ∈ B) (zB : z ∈ B)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (exy : c x y = i) (eyz : c y z = i) (eaz : c a z = i)
    {U : Finset V} (big : 3 ≤ U.card) (good : U ⊆ common c i A B)
    (ox : x ∉ U) (oy : y ∉ U) (oz : z ∉ U) : False := by
  obtain ⟨b,d,e,hb,hd,he,hn⟩ := threeAfter H.size ha
  obtain ⟨u,v,w,hu,hv,hw,uv,uw,vw⟩ := threeCols big
  obtain ⟨uB,eu⟩ := Finset.mem_filter.mp (good hu)
  obtain ⟨vB,ev⟩ := Finset.mem_filter.mp (good hv)
  obtain ⟨wB,ew⟩ := Finset.mem_filter.mp (good hw)
  obtain ⟨r,hr,nr⟩ := takeNew [x,y,z,u,v,w] (H.high e he)
  obtain ⟨rB,er⟩ := Finset.mem_filter.mp hr
  have nc : [x,y,z,u,v,w,r].Nodup := by
    simp at nr ⊢
    grind
  have ds : [a,b,d,e].Disjoint [x,y,z,u,v,w,r] := by
    intro t ht ht'
    have htA : t ∈ A := by simp at ht; grind
    have htB : t ∈ B := by simp at ht'; grind
    exact Finset.disjoint_left.mp H.dj htA htB
  have pp : [x,y,z,a,u,b,v,d,w,e,r].Perm ([a,b,d,e] ++ [x,y,z,u,v,w,r]) := by
    apply List.perm_iff_count.mpr
    intro t
    simp only [List.cons_append,List.nil_append,List.count_cons,List.count_nil]
    ac_rfl
  have back : ∀ {p q}, c p q = i → c q p = i := fun {p q} h => (sym q p).trans h
  have hl := free i _ (pp.nodup_iff.mpr (hn.append nc ds))
    (by
      simp only [List.isChain_cons_cons]
      exact ⟨exy,eyz,back eaz,eu a ha,back (eu b hb),ev b hb,back (ev d hd),
        ew d hd,back (ew e he),er,.singleton _⟩)
  exact absurd hl (by simp)

def Ready (c : V → V → Fin 3) (i : Fin 3) (A B T : Finset V) : Prop :=
  sparse c i A T ∧ 3 ≤ (common c i A B \ T).card

include H sym free in
theorem twoEdges {T : Finset V} (sub : T ⊆ B) (ready : Ready c i A B T)
    {x y z : V} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (exy : c x y = i) (eyz : c y z = i) : False := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by rw [H.size]; decide)
  have outs : ∀ w ∈ T, w ∉ common c i A B \ T := fun _ hw h => (Finset.mem_sdiff.mp h).2 hw
  by_cases az : c a z = i
  · exact H.arm sym free ha (Finset.disjoint_right.mp H.dj (sub hx)) (sub hy) (sub hz)
      xy xz yz exy eyz az ready.2 Finset.sdiff_subset (outs _ hx) (outs _ hy) (outs _ hz)
  have ax : c a x = i := by
    by_contra hax
    exact xz (Finset.card_le_one.mp (ready.1 a ha) x (Finset.mem_filter.mpr ⟨hx,hax⟩)
      z (Finset.mem_filter.mpr ⟨hz,az⟩))
  exact H.arm sym free ha (Finset.disjoint_right.mp H.dj (sub hz)) (sub hy) (sub hx)
    yz.symm xz.symm xy.symm ((sym z y).trans eyz) ((sym y x).trans exy) ax
    ready.2 Finset.sdiff_subset (outs _ hz) (outs _ hy) (outs _ hx)

end Block

theorem triangle {c : V → V → Fin 3} (sym : ∀ x y, c x y = c y x) (free : Free c)
    {i j : Fin 3} {A D B T : Finset V} (H : Block c i A B) (G : Block c j D B)
    (sub : T ⊆ B) (sz : T.card = 3)
    (cl : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y = i ∨ c x y = j)
    (hi : Block.Ready c i A B T) (hj : Block.Ready c j D B T) : False := by
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := threeCols sz.ge
  have ci := @Block.twoEdges V _ c i A B H sym free T sub hi
  have cj := @Block.twoEdges V _ c j D B G sym free T sub hj
  rcases cl x hx y hy xy with a | a
  · rcases cl y hy z hz yz with b | b
    · exact ci hx hy hz xy xz yz a b
    rcases cl z hz x hx xz.symm with d | d
    · exact ci hz hx hy xz.symm yz.symm xy d a
    · exact cj hy hz hx yz xy.symm xz.symm b d
  · rcases cl y hy z hz yz with b | b
    · rcases cl z hz x hx xz.symm with d | d
      · exact ci hy hz hx yz xy.symm xz.symm b d
      · exact cj hz hx hy xz.symm yz.symm xy d a
    exact cj hx hy hz xy xz yz a b

end P11.Trap
