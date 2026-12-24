import Tail
set_option Elab.async false
namespace E43
open Close
set_option maxRecDepth 8192
set_option pp.proofs false
set_option maxHeartbeats 6000000
def terms : List Nat := [1920000,1944000,1953125,1966080,1968300,1990656,2000000,2025000,
 2048000,2073600,2097152,2099520,2109375,2125764,2160000,2187000,2211840,2239488,2250000,
 2278125,2304000,2332800,2343750,2359296,2361960,2400000,2430000,2457600,2460375,2488320,
 2500000,2519424,2531250]
theorem big {x l h : Nat} (a : (x >>> l) % (1 <<< (h+1-l)) = (1 <<< (h+1-l))-1) :
    fills x l h := by simpa only [Nat.shiftLeft_eq,Nat.one_mul] using a

theorem base : Reached 1913758 21321295 51814505 := by
  have ok : (decide terms.Nodup && terms.all (fun v =>
      mark 30 v && decide (1913758 ≤ v ∧ v ≤ 2551677)))=true := by decide +kernel
  have f : fills (bits terms) 21321295 51814505 := by apply big; decide +kernel
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have s : Band 1913758 21321295 51814505 := by
    intro m lo hi
    obtain ⟨xs,nd,g,e⟩ := sub ok.1 (filled f lo hi)
    refine ⟨xs,nd,?_,e⟩
    intro v hv
    obtain ⟨sm,l,u⟩ := ok.2 v (g v hv)
    exact ⟨marked sm,l,by omega⟩
  exact ⟨s,fun m lo hi => legal (s m lo hi)⟩

theorem large (m : Nat) (lo : 21321295 ≤ m) : Weak m 4 3 := by
  have h1 : Reached 3827516 46743215 112840654 := by
    apply tripleStep base (by decide) 4100625 4428675 4782969 (by decide) (by decide)
    all_goals exact ⟨⟨marked (k:=30) (by decide +kernel),by decide,by decide⟩,by decide⟩
  have h2 : Reached 7655032 101458045 235446933 := by
    apply pairStep h1 (by decide) 7971615 9765625 (by decide)
    all_goals exact ⟨⟨marked (k:=30) (by decide +kernel),by decide,by decide⟩,by decide⟩
  have h3 : Reached 15310064 220494215 489878241 := by
    apply pairStep h2 (by decide) 17578125 18984375 (by decide)
    all_goals exact ⟨⟨marked (k:=30) (by decide +kernel),by decide,by decide⟩,by decide⟩
  have h4 : Reached 30620128 472629055 1050833982 := by
    apply tripleStep h3 (by decide) 31640625 34171875 36905625 (by decide) (by decide)
    all_goals exact ⟨⟨marked (k:=30) (by decide +kernel),by decide,by decide⟩,by decide⟩
  have h5 : Reached 61240256 1006767485 2239842624 := by
    apply tripleStep h4 (by decide) 61509375 66430125 71744535 (by decide) (by decide)
    all_goals exact ⟨⟨marked (k:=30) (by decide +kernel),by decide,by decide⟩,by decide⟩
  exact run m m lo 61240256 1006767485 2239842624 (by decide) (by decide) h5 (by omega)
#print axioms large
end E43
