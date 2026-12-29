import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro symmetry
  let distance : Fin 3 → Fin 3 → ℝ := fun x y =>
    if x = y then 0 else if y.val = (x.val + 1) % 3 then 2 else 1
  have hquasi : finiteT0QuasiMetric (Fin 3) distance := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      fin_cases x <;> fin_cases y <;> norm_num [distance]
    · intro x
      simp [distance]
    · intro x y z
      fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [distance]
    · intro x y
      fin_cases x <;> fin_cases y <;> norm_num [distance]
  have hzero (x : Fin 3) : finitePenchant distance x = 0 := by
    fin_cases x <;> norm_num [finitePenchant, Fin.sum_univ_succ, distance]
  have hforward := symmetry distance hquasi hzero 0 1
  norm_num [distance] at hforward
