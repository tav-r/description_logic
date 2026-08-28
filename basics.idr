import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Decidable.Decidable
import Data.Void

data Concept : Type where
  Atom : String -> Concept
  Top  : Concept
  Neg  : Concept -> Concept
  Or   : Concept -> Concept -> Concept
  And  : Concept -> Concept -> Concept
  Ex   : String -> Concept -> Concept
  All  : String -> Concept -> Concept

-- proof-relevant interpretation of concepts
record Interp where
  constructor MkI
  dom     : Type
  elems   : List dom
  tot     : (d : dom) -> Elem d elems
  atom    : String -> dom -> Type
  atomDec : (a : String) -> (d : dom) -> Dec $ atom a d
  role    : String -> dom -> dom -> Type
  roleDec : (r : String) -> (d : dom) -> (d' : dom) -> Dec $ role r d d'

Sat : (i : Interp) -> i.dom -> Concept -> Type
Sat i d (Atom a)  = i.atom a d
Sat i d Top       = Unit
Sat i d (Neg x)   = Not $ Sat i d x
Sat i d (Or x y)  = Either (Sat i d x) (Sat i d y)
Sat i d (And x y) = (Sat i d x, Sat i d y)
Sat i d (Ex r c)  = Any (\e => (i.role r d e, Sat i e c)) i.elems
Sat i d (All r c) = All (\e => (i.role r d e -> Sat i e c)) i.elems

-- satisfyiability is decidable (recursively inherited upward from atomDec and roleDec)
satDec : (i : Interp) -> (e : i.dom) -> (c : Concept) -> Dec $ Sat i e c
satDec i e (Atom a)  = i.atomDec a e
satDec i e Top       = Yes ()
satDec i e (Neg x)   = case satDec i e x of
                          -- contra is Not (Sat i e x) which is the construction of Sat i e Neg x
                          No contra => Yes contra 
                          -- prf is Sat i e x, we want to construct (Sat i e (Neg x)) -> Void,
                          -- but (Sat i e (Neg x)) is Not (Sat i e x), i.e., (Sat i e x) -> Void. So if we
                          -- if we are given a Sat i e x -> Void we can use our Sat i e x to get a Void
                          Yes prf   => No (\f => f prf)
satDec i e (And x y) = case satDec i e x of
                            -- contra is Sat i e x -> Void, so we can just construct our Sat i e (And x y) -> Void
                            -- which is by definition of Sat a (Sat i e x, Sat i e x) -> Void by taking the first
                            -- parameter and applying contra
                            No contra => No $ contra . fst
                            Yes prf   => case satDec i e y of
                                            No prf'  => No $ prf' . snd
                                            Yes prf' => Yes (prf, prf')
satDec i e (Or x y) = case satDec i e x of
                           No contra => case satDec i e y of
                                           No prf'  => No $ either contra prf'
                                           Yes prf' => Yes $ Right prf'
                           Yes prf   => Yes $ Left prf
satDec i d (Ex r c) = any decide i.elems
  where
    decide : (e : i.dom) -> Dec (i.role r d e, Sat i e c)
    decide e = case i.roleDec r d e of
                    (Yes prf)   => case satDec i e c of
                                      (Yes prf') => Yes (prf, prf')
                                      (No contra') => No $ contra' . snd
                    (No contra) => No $ contra . fst
satDec i d (All r c) = all decide i.elems
  where
    decide : (e : i.dom) -> Dec (i.role r d e -> Sat i e c)
    decide e = case i.roleDec r d e of
                    (Yes prf)   => case satDec i e c of
                                        (Yes prf')   => Yes (\_ => prf')
                                        (No contra') => No (\f => contra' (f prf))
                    (No contra) => Yes (\x => void $ contra x)
