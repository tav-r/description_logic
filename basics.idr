import Data.List.Elem
import Data.List.Quantifiers
import Decidable.Equality

-- utility results
prodNotToSum : Dec a -> Not (a, b) -> Either (Not a) (Not b)
prodNotToSum (No na)  _ = Left na
prodNotToSum (Yes pa) f = Right (\pb => f (pa, pb))

lem : Dec a -> Either a (Not a)
lem (Yes p) = Left p
lem (No  n) = Right n

dne : Dec a -> Not (Not a) -> a
dne (Yes p) _ = p
dne (No  n) f = absurd (f n)

-- syntax
data Concept : Type where
  Atom : String -> Concept
  Top  : Concept
  Bot  : Concept
  Neg  : Concept -> Concept
  Or   : Concept -> Concept -> Concept
  And  : Concept -> Concept -> Concept
  Ex   : String -> Concept -> Concept
  All  : String -> Concept -> Concept

-- proof-relevant interpretation and semantics
record Interp where
  constructor MkI
  dom     : Type
  elems   : List dom
  tot     : (d : dom) -> Elem d elems
  atom    : String -> dom -> Type
  atomDec : (a : String) -> (d : dom) -> Dec $ atom a d
  role    : String -> dom -> dom -> Type
  roleDec : (r : String) -> (d : dom) -> (d' : dom) -> Dec $ role r d d'
  indiv   : String -> dom

Sat : (i : Interp) -> i.dom -> Concept -> Type
Sat i d (Atom a)  = i.atom a d
Sat i d Top       = Unit
Sat i d Bot       = Void
Sat i d (Neg x)   = Not $ Sat i d x
Sat i d (Or x y)  = Either (Sat i d x) (Sat i d y)
Sat i d (And x y) = (Sat i d x, Sat i d y)
Sat i d (Ex r c)  = Any (\e => (i.role r d e, Sat i e c)) i.elems
Sat i d (All r c) = All (\e => (i.role r d e -> Sat i e c)) i.elems

-- satisfyiability is decidable (recursively inherited upward from atomDec and roleDec)
satDec : (i : Interp) -> (e : i.dom) -> (c : Concept) -> Dec $ Sat i e c
satDec i e (Atom a)  = i.atomDec a e
satDec i e Top       = Yes ()
satDec i e Bot       = No id
satDec i e (Neg x)   = case satDec i e x of
                          -- contra is Not (Sat i e x) which is the construction of Sat i e (Neg x)
                          No contra => Yes contra 
                          -- prf is Sat i e x, we want to construct (Sat i e (Neg x)) -> Void,
                          -- but (Sat i e (Neg x)) is Not (Sat i e x), i.e., (Sat i e x) -> Void. So if we
                          -- are given a Sat i e x -> Void we can use our Sat i e x to get a Void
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

-- some first results
sumOfComplements : (i : Interp) -> (e : i.dom) -> (c : Concept) -> Sat i e (Or c (Neg c))
sumOfComplements i e c = lem (satDec i e c)

productOfComplements : (i : Interp) -> (e : i.dom) -> (c : Concept) -> (Not $ Sat i e (And c (Neg c)))
productOfComplements i e c = uncurry $ flip apply 

doubleNegElim : (i : Interp) -> (e : i.dom) -> (c : Concept) -> Sat i e (Neg (Neg c)) -> Sat i e c
doubleNegElim i e c = dne (satDec i e c)

doubleNegIntr : (i : Interp) -> (e : i.dom) -> (c : Concept) -> Sat i e c -> Sat i e (Neg (Neg c))
doubleNegIntr i e c f = ($ f)

deMorganAndLeft : (i : Interp) -> (e : i.dom) -> (c, d : Concept) -> Sat i e (Neg (And c d)) -> Sat i e (Or (Neg c) (Neg d))
deMorganAndLeft i e c d = prodNotToSum (satDec i e c)

deMorganAndRight : (i : Interp) -> (e : i.dom) -> (c, d : Concept) -> Sat i e (Or (Neg c) (Neg d)) -> Sat i e (Neg (And c d))
deMorganAndRight i e c d sum prod = either ($ fst prod) ($ snd prod) sum

deMorganOrLeft : (i : Interp) -> (e : i.dom) -> (c, d : Concept) -> Sat i e (Neg (Or c d)) -> Sat i e (And (Neg c) (Neg d))
deMorganOrLeft i e c d f = (f . Left, f . Right)

deMorganOrRight : (i : Interp) -> (e : i.dom) -> (c, d : Concept) -> Sat i e (And (Neg c) (Neg d)) -> Sat i e (Neg (Or c d))
deMorganOrRight i e c d prod sum = either (fst prod) (snd prod) sum

notExistsLeft : (i : Interp) -> (e : i.dom) -> (r : String) -> (c : Concept) -> Sat i e (Neg (Ex r c)) -> Sat i e (All r (Neg c))
notExistsLeft i e r c f = mapProperty curry $ negAnyAll f

notExistsRight : (i : Interp) -> (e : i.dom) -> (r : String) -> (c : Concept) -> Sat i e (All r (Neg c)) -> Sat i e (Neg (Ex r c))
notExistsRight i e r c f = allNegAny $ mapProperty uncurry f

notAll : (i : Interp) -> (e : i.dom) -> (r : String) -> (c : Concept) -> (ds : List i.dom) ->
             Not (All (\d => i.role r e d -> Sat i d c) ds) -> Any (\d => (i.role r e d, Sat i d (Neg c))) ds
notAll i e r c [] f = absurd (f [])
notAll i e r c (d :: ds) f = case i.roleDec r e d of
  No notred => There (notAll i e r c ds (\rest => f $ absurd . notred :: rest))
  Yes red   => case satDec i d c of
    No  notcd => Here (red, notcd)
    Yes cd    => There (notAll i e r c ds (\rest => f ((const cd) :: rest)))

notAllLeft : (i : Interp) -> (e : i.dom) -> (r : String) -> (c : Concept) -> Sat i e (Neg (All r c)) -> Sat i e (Ex r (Neg c))
notAllLeft i d r c = notAll i d r c i.elems

allNot : (i : Interp) -> (e : i.dom) -> (r : String) -> (c : Concept) -> (ds : List i.dom) ->
       All (\d => i .role r e d -> Sat i d c) ds -> Not (Any (\d => (i .role r e d, Sat i d (Neg c))) ds)
allNot i e r c (d::ds) x (Here y) = (snd y) $ (indexAll Here x) (fst y)
allNot i e r c (d::ds) (x::xs) (There y) = allNot i e r c ds xs y

notAllRight : (i : Interp) -> (e : i.dom) -> (r : String) -> (c : Concept) -> Sat i e (Ex r (Neg c)) -> Sat i e (Neg (All r c))
notAllRight i e r c = flip (allNot i e r c i.elems)

-- general concept inclusion
Sub : (i : Interp) -> Concept -> Concept -> Type
Sub i c d = (e : i.dom) -> Sat i e c -> Sat i e d

Equiv : (i : Interp) -> Concept -> Concept -> Type
Equiv i c d = (Sub i c d, Sub i d c)

-- axioms
data TAxiom : Type where
  Incl : Concept -> Concept -> TAxiom
  Eqv  : Concept -> Concept -> TAxiom

TBox : Type
TBox = List TAxiom

data AAxiom : Type where
  CA : Concept -> String -> AAxiom
  RA : String -> String -> String -> AAxiom

ABox : Type
ABox = List AAxiom

-- interpreting axioms
SatT : (i : Interp) -> TAxiom -> Type
SatT i (Incl c d) = Sub i c d
SatT i (Eqv c d)  = Equiv i c d

SatA : (i : Interp) -> AAxiom -> Type
SatA i (CA c a)   = Sat i (i.indiv a) c
SatA i (RA r a b) = i.role r (i.indiv a) (i.indiv b)

Models : Interp -> (TBox, ABox) -> Type
Models i (t, a) = (All (SatT i) t, All (SatA i) a)

namespace University
  data D = Mary | Betty | Hugo | CS600 | Ph456 | C5

  allD : List D
  allD = [Mary, Betty, Hugo, CS600, Ph456, C5]

  totD : (d : D) -> Elem d University.allD
  totD Mary  = Here
  totD Betty = There Here
  totD Hugo  = There $ There Here
  totD CS600 = There $ There $ There Here
  totD Ph456 = There $ There $ There $ There Here
  totD C5    = There $ There $ There $ There $ There Here

  atomB : String -> D -> Bool
  atomB "Person"  Mary  = True
  atomB "Person"  Betty = True
  atomB "Person"  Hugo  = True
  atomB "Student" Mary  = True
  atomB "Student" Betty = True
  atomB "Student" Hugo  = True
  atomB "Teacher" Mary  = True
  atomB "Teacher" Betty = True
  atomB "Teacher" Hugo  = True
  atomB "Course"  CS600 = True
  atomB "Course"  Ph456 = True
  atomB "Course"  C5    = True
  atomB "PGC"     Ph456 = True
  atomB "UGC"     CS600 = True
  atomB _         _     = False

  atomT : String -> D -> Type
  atomT a d = atomB a d = True

  atomDecT : (a : String) -> (d : D) -> Dec (atomT a d)
  atomDecT a d = decEq (atomB a d) True

  roleB : String -> D -> D -> Bool
  roleB "teaches" Mary  CS600 = True
  roleB "teaches" Hugo  Ph456 = True
  roleB "teaches" Betty C5    = True
  roleB "attends" Hugo  Ph456 = True
  roleB "attends" Mary  Ph456 = True
  roleB "attends" Betty Ph456 = True
  roleB _         _     _     = False

  roleT : String -> D -> D -> Type
  roleT r d e = roleB r d e = True

  roleDecT : (r : String) -> (d, e : D) -> Dec (roleT r d e)
  roleDecT r d e = decEq (roleB r d e) True

  indivD : String -> D
  indivD "Mary"  = Mary
  indivD "Betty" = Betty
  indivD "Hugo"  = Hugo
  indivD "CS600" = CS600
  indivD "Ph456" = Ph456
  indivD _       = C5

  university : Interp
  university = MkI D allD totD atomT atomDecT roleT roleDecT indivD

  tbox : TBox
  tbox = [ Eqv (Atom "Teacher") (And (Atom "Person") (Ex "teaches" (Atom "Course")))
         , Eqv (Atom "Student") (And (Atom "Person") (Ex "attends" (Atom "Course")))
         ]

  abox : ABox
  abox = [ CA (Atom "Person") "Mary"
         , CA (Atom "Course") "CS600"
         , CA (And (Atom "Course") (Atom "PGC")) "Ph456"
         , CA (Atom "Person") "Hugo"
         , CA (And (Atom "Person") (Atom "Teacher")) "Betty"
         , RA "teaches" "Mary" "CS600"
         , RA "teaches" "Hugo" "Ph456"
         , RA "attends" "Betty" "Ph456"
         , RA "attends" "Mary" "Ph456"
         ]

  teacherFwd : Sub University.university (Atom "Teacher") (And (Atom "Person") (Ex "teaches" (Atom "Course")))
  teacherFwd Mary  _ = (Refl, There (There (There (Here (Refl, Refl)))))
  teacherFwd Betty _ = (Refl, There (There (There (There (There (Here (Refl, Refl)))))))
  teacherFwd Hugo  _ = (Refl, There (There (There (There (Here (Refl, Refl))))))
  teacherFwd CS600 p = absurd p
  teacherFwd Ph456 p = absurd p
  teacherFwd C5    p = absurd p

  teacherBwd : Sub University.university (And (Atom "Person") (Ex "teaches" (Atom "Course"))) (Atom "Teacher")
  teacherBwd Mary  _ = Refl
  teacherBwd Betty _ = Refl
  teacherBwd Hugo  _ = Refl
  teacherBwd CS600 p = absurd (fst p)
  teacherBwd Ph456 p = absurd (fst p)
  teacherBwd C5    p = absurd (fst p)

  studentFwd : Sub University.university (Atom "Student") (And (Atom "Person") (Ex "attends" (Atom "Course")))
  studentFwd Mary  _ = (Refl, There (There (There (There (Here (Refl, Refl))))))
  studentFwd Betty _ = (Refl, There (There (There (There (Here (Refl, Refl))))))
  studentFwd Hugo  _ = (Refl, There (There (There (There (Here (Refl, Refl))))))
  studentFwd CS600 p = absurd p
  studentFwd Ph456 p = absurd p
  studentFwd C5    p = absurd p

  studentBwd : Sub University.university (And (Atom "Person") (Ex "attends" (Atom "Course"))) (Atom "Student")
  studentBwd Mary  _ = Refl
  studentBwd Betty _ = Refl
  studentBwd Hugo  _ = Refl
  studentBwd CS600 p = absurd (fst p)
  studentBwd Ph456 p = absurd (fst p)
  studentBwd C5    p = absurd (fst p)

  public export
  modelsKB : Models University.university (University.tbox, University.abox)
  modelsKB = ( [ (teacherFwd, teacherBwd), (studentFwd, studentBwd) ]
             , [ Refl, Refl, (Refl, Refl), Refl, (Refl, Refl)
               , Refl, Refl, Refl, Refl ]
             )

