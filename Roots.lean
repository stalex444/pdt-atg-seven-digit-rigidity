module
public import Pairs
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
@[expose] public section
namespace Seven
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem rise0 {x y : ℝ} (hx : 1 < x) (hy : x < y) : f0 x < f0 y := by
  have hp : 0 < x-1 := by linarith
  have hq : x-1 < y-1 := by linarith
  unfold f0
  linarith only [hq, pow_lt_pow_left₀ hq hp.le (by decide : 2 ≠ 0)]

theorem root0 : ∃ x : ℝ, 1 < x ∧ f0 x = 0 := by
  have hc : Continuous f0 := by unfold f0; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (16179:ℝ)/10000 ≤ 16182/10000)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f0 (16179/10000)) (f0 (16182/10000)) by
      norm_num [f0,Set.mem_Icc])
  exact ⟨x,lt_of_lt_of_le (by norm_num) hx.1,he⟩

theorem profile0 {x : ℝ} (hx : 1 < x) (h : f0 x = 0) : Profile x tab0 := by
  have hu : x * 10000 < 16182 := by
    by_contra! hn
    have hy : (16182:ℝ)/10000 ≤ x := by linarith
    have hp : 0 < f0 (16182/10000) := by norm_num [f0]
    rcases hy.eq_or_lt with rfl|ht
    · exact hp.ne h.symm
    · exact (hp.trans (rise0 (by norm_num) ht)).ne h.symm
  have hl : 16179 < x * 10000 := by
    by_contra! hn
    have hy : x ≤ (16179:ℝ)/10000 := by linarith
    have hp : f0 (16179/10000) < 0 := by norm_num [f0]
    rcases hy.eq_or_lt with rfl|ht
    · exact hp.ne h
    · exact ((rise0 hx ht).trans hp).ne h
  exact (aux0Eq_result x hl hu h).2

theorem rise1 {x y : ℝ} (hx : 1 < x) (hy : x < y) : f1 x < f1 y := by
  have hp : 0 < x-1 := by linarith
  have hq : x-1 < y-1 := by linarith
  unfold f1
  linarith only [hq, pow_lt_pow_left₀ hq hp.le (by decide : 2 ≠ 0),
    pow_lt_pow_left₀ hq hp.le (by decide : 3 ≠ 0)]

theorem root1 : ∃ x : ℝ, 1 < x ∧ f1 x = 0 := by
  have hc : Continuous f1 := by unfold f1; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (13246:ℝ)/10000 ≤ 13249/10000)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f1 (13246/10000)) (f1 (13249/10000)) by
      norm_num [f1,Set.mem_Icc])
  exact ⟨x,lt_of_lt_of_le (by norm_num) hx.1,he⟩

theorem profile1 {x : ℝ} (hx : 1 < x) (h : f1 x = 0) : Profile x tab1 := by
  have hu : x * 10000 < 13249 := by
    by_contra! hn
    have hy : (13249:ℝ)/10000 ≤ x := by linarith
    have hp : 0 < f1 (13249/10000) := by norm_num [f1]
    rcases hy.eq_or_lt with rfl|ht
    · exact hp.ne h.symm
    · exact (hp.trans (rise1 (by norm_num) ht)).ne h.symm
  have hl : 13246 < x * 10000 := by
    by_contra! hn
    have hy : x ≤ (13246:ℝ)/10000 := by linarith
    have hp : f1 (13246/10000) < 0 := by norm_num [f1]
    rcases hy.eq_or_lt with rfl|ht
    · exact hp.ne h
    · exact ((rise1 hx ht).trans hp).ne h
  exact (aux1Eq_result x hl hu h).2

theorem rise2 {x y : ℝ} (hx : 1 < x) (hy : x < y) : f2 x < f2 y := by
  have hp : 0 < x-1 := by linarith
  have hq : x-1 < y-1 := by linarith
  unfold f2
  linarith only [hq, pow_lt_pow_left₀ hq hp.le (by decide : 2 ≠ 0),
    pow_lt_pow_left₀ hq hp.le (by decide : 3 ≠ 0)]

theorem root2 : ∃ x : ℝ, 1 < x ∧ f2 x = 0 := by
  have hc : Continuous f2 := by unfold f2; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (14654:ℝ)/10000 ≤ 14657/10000)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f2 (14654/10000)) (f2 (14657/10000)) by
      norm_num [f2,Set.mem_Icc])
  exact ⟨x,lt_of_lt_of_le (by norm_num) hx.1,he⟩

theorem profile2 {x : ℝ} (hx : 1 < x) (h : f2 x = 0) : Profile x tab2 := by
  have hu : x * 10000 < 14657 := by
    by_contra! hn
    have hy : (14657:ℝ)/10000 ≤ x := by linarith
    have hp : 0 < f2 (14657/10000) := by norm_num [f2]
    rcases hy.eq_or_lt with rfl|ht
    · exact hp.ne h.symm
    · exact (hp.trans (rise2 (by norm_num) ht)).ne h.symm
  have hl : 14654 < x * 10000 := by
    by_contra! hn
    have hy : x ≤ (14654:ℝ)/10000 := by linarith
    have hp : f2 (14654/10000) < 0 := by norm_num [f2]
    rcases hy.eq_or_lt with rfl|ht
    · exact hp.ne h
    · exact ((rise2 hx ht).trans hp).ne h
  exact (aux2Eq_result x hl hu h).2

theorem rise3 {x y : ℝ} (hx : 1 < x) (hy : x < y) : f3 x < f3 y := by
  have hp : 0 < x-1 := by linarith
  have hq : x-1 < y-1 := by linarith
  unfold f3
  linarith only [hq, pow_lt_pow_left₀ hq hp.le (by decide : 2 ≠ 0),
    pow_lt_pow_left₀ hq hp.le (by decide : 3 ≠ 0),
    pow_lt_pow_left₀ hq hp.le (by decide : 4 ≠ 0)]

theorem root3 : ∃ x : ℝ, 1 < x ∧ f3 x = 0 := by
  have hc : Continuous f3 := by unfold f3; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (12206:ℝ)/10000 ≤ 12209/10000)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f3 (12206/10000)) (f3 (12209/10000)) by
      norm_num [f3,Set.mem_Icc])
  exact ⟨x,lt_of_lt_of_le (by norm_num) hx.1,he⟩

theorem profile3 {x : ℝ} (hx : 1 < x) (h : f3 x = 0) : Profile x tab3 := by
  have hu : x * 10000 < 12209 := by
    by_contra! hn
    have hy : (12209:ℝ)/10000 ≤ x := by linarith
    have hp : 0 < f3 (12209/10000) := by norm_num [f3]
    rcases hy.eq_or_lt with rfl|ht
    · exact hp.ne h.symm
    · exact (hp.trans (rise3 (by norm_num) ht)).ne h.symm
  have hl : 12206 < x * 10000 := by
    by_contra! hn
    have hy : x ≤ (12206:ℝ)/10000 := by linarith
    have hp : f3 (12206/10000) < 0 := by norm_num [f3]
    rcases hy.eq_or_lt with rfl|ht
    · exact hp.ne h
    · exact ((rise3 hx ht).trans hp).ne h
  exact (aux3Eq_result x hl hu h).2

theorem rise4 {x y : ℝ} (hx : 1 < x) (hy : x < y) : f4 x < f4 y := by
  have hp : 0 < x-1 := by linarith
  have hq : x-1 < y-1 := by linarith
  unfold f4
  linarith only [hq, pow_lt_pow_left₀ hq hp.le (by decide : 2 ≠ 0),
    pow_lt_pow_left₀ hq hp.le (by decide : 3 ≠ 0),
    pow_lt_pow_left₀ hq hp.le (by decide : 4 ≠ 0)]

theorem root4 : ∃ x : ℝ, 1 < x ∧ f4 x = 0 := by
  have hc : Continuous f4 := by unfold f4; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (13801:ℝ)/10000 ≤ 13804/10000)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f4 (13801/10000)) (f4 (13804/10000)) by
      norm_num [f4,Set.mem_Icc])
  exact ⟨x,lt_of_lt_of_le (by norm_num) hx.1,he⟩

theorem profile4 {x : ℝ} (hx : 1 < x) (h : f4 x = 0) : Profile x tab4 := by
  have hu : x * 10000 < 13804 := by
    by_contra! hn
    have hy : (13804:ℝ)/10000 ≤ x := by linarith
    have hp : 0 < f4 (13804/10000) := by norm_num [f4]
    rcases hy.eq_or_lt with rfl|ht
    · exact hp.ne h.symm
    · exact (hp.trans (rise4 (by norm_num) ht)).ne h.symm
  have hl : 13801 < x * 10000 := by
    by_contra! hn
    have hy : x ≤ (13801:ℝ)/10000 := by linarith
    have hp : f4 (13801/10000) < 0 := by norm_num [f4]
    rcases hy.eq_or_lt with rfl|ht
    · exact hp.ne h
    · exact ((rise4 hx ht).trans hp).ne h
  exact (aux4Eq_result x hl hu h).2

theorem rise5 {x y : ℝ} (hx : 1 < x) (hy : x < y) : f5 x < f5 y := by
  have hp : 0 < x-1 := by linarith
  have hq : x-1 < y-1 := by linarith
  unfold f5
  linarith only [hq, pow_lt_pow_left₀ hq hp.le (by decide : 2 ≠ 0),
    pow_lt_pow_left₀ hq hp.le (by decide : 3 ≠ 0),
    pow_lt_pow_left₀ hq hp.le (by decide : 4 ≠ 0)]

theorem root5 : ∃ x : ℝ, 1 < x ∧ f5 x = 0 := by
  have hc : Continuous f5 := by unfold f5; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (12719:ℝ)/10000 ≤ 12722/10000)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f5 (12719/10000)) (f5 (12722/10000)) by
      norm_num [f5,Set.mem_Icc])
  exact ⟨x,lt_of_lt_of_le (by norm_num) hx.1,he⟩

theorem profile5 {x : ℝ} (hx : 1 < x) (h : f5 x = 0) : Profile x tab5 := by
  have hu : x * 10000 < 12722 := by
    by_contra! hn
    have hy : (12722:ℝ)/10000 ≤ x := by linarith
    have hp : 0 < f5 (12722/10000) := by norm_num [f5]
    rcases hy.eq_or_lt with rfl|ht
    · exact hp.ne h.symm
    · exact (hp.trans (rise5 (by norm_num) ht)).ne h.symm
  have hl : 12719 < x * 10000 := by
    by_contra! hn
    have hy : x ≤ (12719:ℝ)/10000 := by linarith
    have hp : f5 (12719/10000) < 0 := by norm_num [f5]
    rcases hy.eq_or_lt with rfl|ht
    · exact hp.ne h
    · exact ((rise5 hx ht).trans hp).ne h
  exact (aux5Eq_result x hl hu h).2

theorem rise6 {x y : ℝ} (hx : 1 < x) (hy : x < y) : f6 x < f6 y := by
  have hp : 0 < x-1 := by linarith
  have hq : x-1 < y-1 := by linarith
  unfold f6
  linarith only [hq, pow_lt_pow_left₀ hq hp.le (by decide : 2 ≠ 0),
    pow_lt_pow_left₀ hq hp.le (by decide : 3 ≠ 0)]

theorem root6 : ∃ x : ℝ, 1 < x ∧ f6 x = 0 := by
  have hc : Continuous f6 := by unfold f6; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (18391:ℝ)/10000 ≤ 18394/10000)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f6 (18391/10000)) (f6 (18394/10000)) by
      norm_num [f6,Set.mem_Icc])
  exact ⟨x,lt_of_lt_of_le (by norm_num) hx.1,he⟩

theorem profile6 {x : ℝ} (hx : 1 < x) (h : f6 x = 0) : Profile x tab6 := by
  have hu : x * 10000 < 18394 := by
    by_contra! hn
    have hy : (18394:ℝ)/10000 ≤ x := by linarith
    have hp : 0 < f6 (18394/10000) := by norm_num [f6]
    rcases hy.eq_or_lt with rfl|ht
    · exact hp.ne h.symm
    · exact (hp.trans (rise6 (by norm_num) ht)).ne h.symm
  have hl : 18391 < x * 10000 := by
    by_contra! hn
    have hy : x ≤ (18391:ℝ)/10000 := by linarith
    have hp : f6 (18391/10000) < 0 := by norm_num [f6]
    rcases hy.eq_or_lt with rfl|ht
    · exact hp.ne h
    · exact ((rise6 hx ht).trans hp).ne h
  exact (aux6Eq_result x hl hu h).2

theorem rise7 {x y : ℝ} (hx : 1 < x) (hy : x < y) : f7 x < f7 y := by
  have hp : 0 < x-1 := by linarith
  have hq : x-1 < y-1 := by linarith
  unfold f7
  linarith only [hq, pow_lt_pow_left₀ hq hp.le (by decide : 2 ≠ 0),
    pow_lt_pow_left₀ hq hp.le (by decide : 3 ≠ 0),
    pow_lt_pow_left₀ hq hp.le (by decide : 4 ≠ 0),
    pow_lt_pow_left₀ hq hp.le (by decide : 5 ≠ 0)]

theorem root7 : ∃ x : ℝ, 1 < x ∧ f7 x = 0 := by
  have hc : Continuous f7 := by unfold f7; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (11672:ℝ)/10000 ≤ 11675/10000)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f7 (11672/10000)) (f7 (11675/10000)) by
      norm_num [f7,Set.mem_Icc])
  exact ⟨x,lt_of_lt_of_le (by norm_num) hx.1,he⟩

theorem profile7 {x : ℝ} (hx : 1 < x) (h : f7 x = 0) : Profile x tab7 := by
  have hu : x * 10000 < 11675 := by
    by_contra! hn
    have hy : (11675:ℝ)/10000 ≤ x := by linarith
    have hp : 0 < f7 (11675/10000) := by norm_num [f7]
    rcases hy.eq_or_lt with rfl|ht
    · exact hp.ne h.symm
    · exact (hp.trans (rise7 (by norm_num) ht)).ne h.symm
  have hl : 11672 < x * 10000 := by
    by_contra! hn
    have hy : x ≤ (11672:ℝ)/10000 := by linarith
    have hp : f7 (11672/10000) < 0 := by norm_num [f7]
    rcases hy.eq_or_lt with rfl|ht
    · exact hp.ne h
    · exact ((rise7 hx ht).trans hp).ne h
  exact (aux7Eq_result x hl hu h).2

end Seven
