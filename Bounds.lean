module
public import Pairs
public import Ordinary
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
@[expose] public section
namespace Seven
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def Small (x : ℝ) : Prop :=
  (f0 x = 0 ∧ 54 ≤ count 128 x ∧ Profile x tab0) ∨
  (f1 x = 0 ∧ 59 ≤ count 128 x ∧ Profile x tab1) ∨
  (f2 x = 0 ∧ 65 ≤ count 128 x ∧ Profile x tab2) ∨
  (f3 x = 0 ∧ 82 ≤ count 128 x ∧ Profile x tab3) ∨
  (f4 x = 0 ∧ 82 ≤ count 128 x ∧ Profile x tab4) ∨
  (f5 x = 0 ∧ 84 ≤ count 128 x ∧ Profile x tab5) ∨
  (f6 x = 0 ∧ 96 ≤ count 128 x ∧ Profile x tab6) ∨
  (f7 x = 0 ∧ 96 ≤ count 128 x ∧ Profile x tab7)

/-- Rational open intervals plus one unbounded interval cover every x > 1. -/
theorem cover {x : ℝ} (hx : 1 < x) : 98 ≤ count 128 x ∨ Small x := by
  have lo : 10000 < x * 10000 := by linarith only [hx]
  by_cases hu : x * 10000 < 11673
  · exact Or.inl (ordinary0 x (interval (by push_cast; linarith only [lo]) (by push_cast; exact hu)))
  have lo : 11673 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 11675
  · have hl : 11672 < x * 10000 := by linarith only [lo]
    rcases lt_trichotomy (f7 x) 0 with h|h|h
    · exact Or.inl (aux7Lt_result x hl hu h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h,aux7Eq_result x hl hu h⟩))))))))
    · exact Or.inl (aux7Gt_result x hl hu h)
  have lo : 11675 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 11938
  · exact Or.inl (ordinary1 x (interval (by push_cast; linarith only [lo]) (by push_cast; exact hu)))
  have lo : 11938 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 11967
  · exact Or.inl (ordinary2 x (interval (by push_cast; linarith only [lo]) (by push_cast; exact hu)))
  have lo : 11967 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 12207
  · exact Or.inl (ordinary3 x (interval (by push_cast; linarith only [lo]) (by push_cast; exact hu)))
  have lo : 12207 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 12209
  · have hl : 12206 < x * 10000 := by linarith only [lo]
    rcases lt_trichotomy (f3 x) 0 with h|h|h
    · exact Or.inl (aux3Lt_result x hl hu h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h,aux3Eq_result x hl hu h⟩)))))
    · exact Or.inl (aux3Gt_result x hl hu h)
  have lo : 12209 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 12365
  · exact Or.inl (ordinary4 x (interval (by push_cast; linarith only [lo]) (by push_cast; exact hu)))
  have lo : 12365 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 12431
  · exact Or.inl (ordinary5 x (interval (by push_cast; linarith only [lo]) (by push_cast; exact hu)))
  have lo : 12431 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 12720
  · exact Or.inl (ordinary6 x (interval (by push_cast; linarith only [lo]) (by push_cast; exact hu)))
  have lo : 12720 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 12722
  · have hl : 12719 < x * 10000 := by linarith only [lo]
    rcases lt_trichotomy (f5 x) 0 with h|h|h
    · exact Or.inl (aux5Lt_result x hl hu h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h,aux5Eq_result x hl hu h⟩)))))))
    · exact Or.inl (aux5Gt_result x hl hu h)
  have lo : 12722 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 13247
  · exact Or.inl (ordinary7 x (interval (by push_cast; linarith only [lo]) (by push_cast; exact hu)))
  have lo : 13247 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 13249
  · have hl : 13246 < x * 10000 := by linarith only [lo]
    rcases lt_trichotomy (f1 x) 0 with h|h|h
    · exact Or.inl (aux1Lt_result x hl hu h)
    · exact Or.inr (Or.inr (Or.inl (⟨h,aux1Eq_result x hl hu h⟩)))
    · exact Or.inl (aux1Gt_result x hl hu h)
  have lo : 13249 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 13802
  · exact Or.inl (ordinary8 x (interval (by push_cast; linarith only [lo]) (by push_cast; exact hu)))
  have lo : 13802 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 13804
  · have hl : 13801 < x * 10000 := by linarith only [lo]
    rcases lt_trichotomy (f4 x) 0 with h|h|h
    · exact Or.inl (aux4Lt_result x hl hu h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h,aux4Eq_result x hl hu h⟩))))))
    · exact Or.inl (aux4Gt_result x hl hu h)
  have lo : 13804 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 14432
  · exact Or.inl (ordinary9 x (interval (by push_cast; linarith only [lo]) (by push_cast; exact hu)))
  have lo : 14432 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 14655
  · exact Or.inl (ordinary10 x (interval (by push_cast; linarith only [lo]) (by push_cast; exact hu)))
  have lo : 14655 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 14657
  · have hl : 14654 < x * 10000 := by linarith only [lo]
    rcases lt_trichotomy (f2 x) 0 with h|h|h
    · exact Or.inl (aux2Lt_result x hl hu h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨h,aux2Eq_result x hl hu h⟩))))
    · exact Or.inl (aux2Gt_result x hl hu h)
  have lo : 14657 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 15262
  · exact Or.inl (ordinary11 x (interval (by push_cast; linarith only [lo]) (by push_cast; exact hu)))
  have lo : 15262 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 16180
  · exact Or.inl (ordinary12 x (interval (by push_cast; linarith only [lo]) (by push_cast; exact hu)))
  have lo : 16180 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 16182
  · have hl : 16179 < x * 10000 := by linarith only [lo]
    rcases lt_trichotomy (f0 x) 0 with h|h|h
    · exact Or.inl (aux0Lt_result x hl hu h)
    · exact Or.inr (Or.inl (⟨h,aux0Eq_result x hl hu h⟩))
    · exact Or.inl (aux0Gt_result x hl hu h)
  have lo : 16182 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 17548
  · exact Or.inl (ordinary13 x (interval (by push_cast; linarith only [lo]) (by push_cast; exact hu)))
  have lo : 17548 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 18392
  · exact Or.inl (ordinary14 x (interval (by push_cast; linarith only [lo]) (by push_cast; exact hu)))
  have lo : 18392 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 18394
  · have hl : 18391 < x * 10000 := by linarith only [lo]
    rcases lt_trichotomy (f6 x) 0 with h|h|h
    · exact Or.inl (aux6Lt_result x hl hu h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨h,aux6Eq_result x hl hu h⟩))))))))
    · exact Or.inl (aux6Gt_result x hl hu h)
  have lo : 18394 ≤ x * 10000 := le_of_not_gt hu
  by_cases hu : x * 10000 < 20000
  · exact Or.inl (ordinary15 x (interval (by push_cast; linarith only [lo]) (by push_cast; exact hu)))
  have lo : 20000 ≤ x * 10000 := le_of_not_gt hu
  exact Or.inl (ordinary16 x (high (by linarith only [lo])))

theorem at_least (x : ℝ) (hx : 1 < x) : 54 ≤ count 128 x := by
  rcases cover hx with h|h
  · omega
  rcases h with ⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h,_⟩ <;> omega

theorem possibilities (a b : ℝ) (ha : 1 < a) (hb : 1 < b) (h : common 128 a b ≤ 23) :
    (common 128 a b = 11 ∨ common 128 a b = 13 ∨ common 128 a b = 15 ∨
     common 128 a b = 16 ∨ common 128 a b = 19 ∨ common 128 a b = 23) ∧
    (common 128 a b = 23 → (f1 a = 0 ∧ f3 b = 0) ∨ (f1 b = 0 ∧ f3 a = 0)) := by
  have hbnd := rank_bound 128 a b
  have h₁ := at_least a ha
  have h₂ := at_least b hb
  have ha' : Small a := (cover ha).resolve_left (by omega)
  have hb' : Small b := (cover hb).resolve_left (by omega)
  have hbnd' : count 128 a + count 128 b ≤ 151 := by omega
  rcases ha' with ⟨fa,la,pa⟩|⟨fa,la,pa⟩|⟨fa,la,pa⟩|⟨fa,la,pa⟩|⟨fa,la,pa⟩|⟨fa,la,pa⟩|⟨fa,la,pa⟩|⟨fa,la,pa⟩
  · rcases hb' with ⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩
    · rw [pair_128_0_0 pa pb] at h
      exact False.elim ((by decide : ¬24 ≤ 23) (le_trans (by decide) h))
    · rw [pair_128_0_1 pa pb]
      exact ⟨by decide,fun h' => by cases h'⟩
    · rw [pair_128_0_2 pa pb]
      exact ⟨by decide,fun h' => by cases h'⟩
    · rw [pair_128_0_3 pa pb]
      exact ⟨by decide,fun h' => by cases h'⟩
    · rw [pair_128_0_4 pa pb]
      exact ⟨by decide,fun h' => by cases h'⟩
    · rw [pair_128_0_5 pa pb]
      exact ⟨by decide,fun h' => by cases h'⟩
    · rw [pair_128_0_6 pa pb] at h
      exact False.elim ((by decide : ¬24 ≤ 23) (le_trans (by decide) h))
    · rw [pair_128_0_7 pa pb] at h
      exact False.elim ((by decide : ¬24 ≤ 23) (le_trans (by decide) h))
  · rcases hb' with ⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩
    · rw [(swap 128 a b).trans (pair_128_0_1 pb pa)]
      exact ⟨by decide,fun h' => by cases h'⟩
    · rw [pair_128_1_1 pa pb] at h
      exact False.elim ((by decide : ¬24 ≤ 23) (le_trans (by decide) h))
    · rw [pair_128_1_2 pa pb]
      exact ⟨by decide,fun h' => by cases h'⟩
    · rw [pair_128_1_3 pa pb]
      exact ⟨by decide,fun _ => Or.inl ⟨fa,fb⟩⟩
    · rw [pair_128_1_4 pa pb]
      exact ⟨by decide,fun h' => by cases h'⟩
    · rw [pair_128_1_5 pa pb]
      exact ⟨by decide,fun h' => by cases h'⟩
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
  · rcases hb' with ⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩
    · rw [(swap 128 a b).trans (pair_128_0_2 pb pa)]
      exact ⟨by decide,fun h' => by cases h'⟩
    · rw [(swap 128 a b).trans (pair_128_1_2 pb pa)]
      exact ⟨by decide,fun h' => by cases h'⟩
    · rw [pair_128_2_2 pa pb] at h
      exact False.elim ((by decide : ¬24 ≤ 23) (le_trans (by decide) h))
    · rw [pair_128_2_3 pa pb] at h
      exact False.elim ((by decide : ¬24 ≤ 23) (le_trans (by decide) h))
    · rw [pair_128_2_4 pa pb] at h
      exact False.elim ((by decide : ¬24 ≤ 23) (le_trans (by decide) h))
    · rw [pair_128_2_5 pa pb] at h
      exact False.elim ((by decide : ¬24 ≤ 23) (le_trans (by decide) h))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
  · rcases hb' with ⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩
    · rw [(swap 128 a b).trans (pair_128_0_3 pb pa)]
      exact ⟨by decide,fun h' => by cases h'⟩
    · rw [(swap 128 a b).trans (pair_128_1_3 pb pa)]
      exact ⟨by decide,fun _ => Or.inr ⟨fb,fa⟩⟩
    · rw [(swap 128 a b).trans (pair_128_2_3 pb pa)] at h
      exact False.elim ((by decide : ¬24 ≤ 23) (le_trans (by decide) h))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
  · rcases hb' with ⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩
    · rw [(swap 128 a b).trans (pair_128_0_4 pb pa)]
      exact ⟨by decide,fun h' => by cases h'⟩
    · rw [(swap 128 a b).trans (pair_128_1_4 pb pa)]
      exact ⟨by decide,fun h' => by cases h'⟩
    · rw [(swap 128 a b).trans (pair_128_2_4 pb pa)] at h
      exact False.elim ((by decide : ¬24 ≤ 23) (le_trans (by decide) h))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
  · rcases hb' with ⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩
    · rw [(swap 128 a b).trans (pair_128_0_5 pb pa)]
      exact ⟨by decide,fun h' => by cases h'⟩
    · rw [(swap 128 a b).trans (pair_128_1_5 pb pa)]
      exact ⟨by decide,fun h' => by cases h'⟩
    · rw [(swap 128 a b).trans (pair_128_2_5 pb pa)] at h
      exact False.elim ((by decide : ¬24 ≤ 23) (le_trans (by decide) h))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
  · rcases hb' with ⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩
    · rw [(swap 128 a b).trans (pair_128_0_6 pb pa)] at h
      exact False.elim ((by decide : ¬24 ≤ 23) (le_trans (by decide) h))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
  · rcases hb' with ⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩|⟨fb,lb,pb⟩
    · rw [(swap 128 a b).trans (pair_128_0_7 pb pa)] at h
      exact False.elim ((by decide : ¬24 ≤ 23) (le_trans (by decide) h))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
    · exact False.elim ((by decide : ¬152 ≤ 151) (le_trans (by decide) ((Nat.add_le_add la lb).trans hbnd')))
end Seven
