(* The relevance of a match read back from Elpi is the relevance of the
   sort of its return type when that sort is known; a fresh relevance
   (sort) variable is made only when it is not known. *)
From elpi Require Import elpi.
Set Allow StrictProp.
Inductive foo : SProp := K : nat -> foo.
Set Printing Relevance Marks.

Elpi Command test.

(* A match returning in Type: relevant, and the constant is accepted. *)
Elpi Query lp:{{
  T = (fun `i` {{ nat }} i\ match i (fun `_` {{ nat }} _\ {{ Type }})
        [{{ nat }}, fun `j` {{ nat }} _\ {{ unit }}]),
  coq.typecheck T _ ok,
  coq.say {coq.term->string T},
  coq.env.add-const "m_type" T _ @transparent! _.
}}.

(* A match returning in nat. *)
Elpi Query lp:{{
  T = (fun `i` {{ nat }} i\ match i (fun `_` {{ nat }} _\ {{ nat }})
        [{{ 1 }}, fun `j` {{ nat }} j\ j]),
  coq.typecheck T _ ok,
  coq.env.add-const "m_nat" T _ @transparent! _.
}}.

(* A match returning in Prop. *)
Elpi Query lp:{{
  T = (fun `i` {{ nat }} i\ match i (fun `_` {{ nat }} _\ {{ Prop }})
        [{{ True }}, fun `j` {{ nat }} _\ {{ False }}]),
  coq.typecheck T _ ok,
  coq.env.add-const "m_prop" T _ @transparent! _.
}}.

(* A match returning in SProp: irrelevant, and the kernel accepts it. *)
Elpi Query lp:{{
  T = (fun `i` {{ nat }} i\ match i (fun `_` {{ nat }} _\ {{ foo }})
        [{{ K 0 }}, fun `j` {{ nat }} j\ {{ K lp:j }}]),
  coq.typecheck T _ ok,
  coq.say {coq.term->string T},
  coq.env.add-const "m_sprop" T _ @transparent! _.
}}.

(* A dependent return type. *)
Elpi Query lp:{{
  T = (fun `i` {{ nat }} i\ match i (fun `k` {{ nat }} k\ {{ lp:k = lp:k }})
        [{{ eq_refl 0 }}, fun `j` {{ nat }} j\ {{ eq_refl (S lp:j) }}]),
  coq.typecheck T _ ok,
  coq.env.add-const "m_dep" T _ @transparent! _.
}}.

(* A return type left to the elaborator (a hole): still accepted. *)
Elpi Query lp:{{
  T = (fun `i` {{ nat }} i\ match i (fun `_` {{ nat }} _\ _)
        [{{ 1 }}, fun `j` {{ nat }} j\ j]),
  coq.typecheck T _ ok,
  coq.env.add-const "m_hole" T _ @transparent! _.
}}.

Print m_type.
Print m_sprop.

(* Many readbacks of a match leave no pending sort variable: before the
   change, each readback left one, and defining the proof collapses them
   (in time quadratic in their number on Rocq 9.2). *)
Elpi Tactic readback.
Elpi Accumulate lp:{{
pred loop i:int, i:term.
loop 0 _ :- !.
loop N T :- coq.typecheck T _ ok, N1 is N - 1, loop N1 T.
solve (goal _ _ _ _ [int N]) _ :-
  loop N (fun `i` {{ nat }} i\ match i (fun `_` {{ nat }} _\ {{ Type }})
            [{{ nat }}, fun `j` {{ nat }} _\ {{ unit }}]).
}}.
Lemma many_readbacks : True.
Proof. elpi readback 2000. Show Universes. exact I. Defined.
