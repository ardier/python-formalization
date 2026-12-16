import PyLean.Bltin.Obj
import PyLean.TypeObj.ExcCore

/-!
`min` and `max`, Python/bltinmodule.c:2046-2185 of CPython 3.15.2, over the object model of
`TypeObj`. Iteration, the key function and every comparison go through `rt`, so each may
raise, return anything, or change the world, and the model follows C's order of calls.
-/

namespace PyLean.Bltin

open PyLean.TypeObj

/-- `_PyArg_ParseStackAndKeywords(args + nargs, 0, kwnames, _parser, &keyfunc, &defaultval)`
with the format `"|$OO:min"` (or `max`) and keywords `{"key", "default"}`: the path of
`vgetargskeywordsfast_impl`, Python/getargs.c:2280-2500, for no positional argument. `"O"`
converts every object. A call never repeats a keyword, and `kwnames` holds only `str`. -/
def parseMinMaxKw (name : String) (kw : Kw) : M (Option Val × Option Val) := do
  -- `nargs + nkwargs > len`, :2333-2346; `nargs == 0` adds "keyword ".
  if kw.length > 2 then
    typeErr s!"{name}() takes at most 2 keyword arguments ({kw.length} given)"
  -- The loop over `kwtuple`, :2369-2440: `find_keyword` for `key`, then `default`.
  let keyfunc := kw.lookup "key"
  let defaultval := kw.lookup "default"
  let found := (if keyfunc.isSome then 1 else 0) + (if defaultval.isSome then 1 else 0)
  -- `nkwargs > 0` after the loop, :2442-2488: `error_unexpected_keyword_arg` (:1574-1636)
  -- names the first keyword that is neither, with a suggestion from `_Py_CalculateSuggestions`.
  if found < kw.length then
    match kw.find? (fun p => p.1 != "key" && p.1 != "default") with
    | some (k, _) => typeErr (unexpectedKwMsg name ["key", "default"] k)
    | none => typeErr s!"invalid keyword argument for {name}()"
  pure (keyfunc, defaultval)

/-- `val`, :2105-2115: `PyObject_CallOneArg(keyfunc, item)`, or the item itself without a key. -/
def keyCall (rt : Rt) (keyfunc : Option Val) (item : Val) : M Val :=
  match keyfunc with
  | some f => rt.call f [item] []
  | none => pure item

/-- One pass of the loop body, :2105-2135, after `item` is fetched. `best` is
`(maxitem, maxval)`, `none` while both are `NULL`. -/
def minMaxStep (rt : Rt) (keyfunc : Option Val) (op : CmpOp) (item : Val)
    (best : Option (Val × Val)) : M (Option (Val × Val)) := do
  let val ← keyCall rt keyfunc item                 -- :2105-2115
  match best with
  | none => pure (some (item, val))                -- :2117-2121
  | some (maxitem, maxval) =>
    -- :2122-2135: `PyObject_RichCompareBool(val, maxval, op)`; a tie keeps the earlier item.
    if ← richCompareBool rt val maxval op then pure (some (item, val))
    else pure (some (maxitem, maxval))

/-- The loop over the positional arguments, :2088-2094 (`it == NULL`). -/
def minMaxArgs (rt : Rt) (keyfunc : Option Val) (op : CmpOp) :
    List Val → Option (Val × Val) → M (Option (Val × Val))
  | [], best => pure best
  | item :: rest, best => do
    let best ← minMaxStep rt keyfunc op item best
    minMaxArgs rt keyfunc op rest best

/-- The loop over the iterator, :2095-2103: `PyIter_Next`; an exception from it fails, the end
breaks. The fuel bounds the number of items; running out is not a Python outcome. -/
def minMaxIter (rt : Rt) (keyfunc : Option Val) (op : CmpOp) (it : Val) :
    Nat → Option (Val × Val) → M (Option (Val × Val))
  | 0, _ => raise .fuel
  | fuel + 1, best => do
    match ← rt.iterNext it with
    | none => pure best
    | some item =>
      let best ← minMaxStep rt keyfunc op item best
      minMaxIter rt keyfunc op it fuel best

/-- `if (keyfunc == Py_None) keyfunc = NULL;`, :2081-2083. -/
def dropNoneKey : Option Val → Option Val
  | some .none => none
  | k => k

/-- `min_max(args, nargs, kwnames, op)`, Python/bltinmodule.c:2046-2161. `op` is `Py_LT` for
`min` and `Py_GT` for `max`. -/
def minMax (rt : Rt) (args : List Val) (kw : Kw) (op : CmpOp) : M Val := do
  let name := if op == .lt then "min" else "max"                       -- :2053
  match args with
  | [] => typeErr s!"{name} expected at least 1 argument, got 0"        -- :2056-2059
  | first :: _ =>
  let (keyfunc, defaultval) ←                                          -- :2061-2064
    if kw.isEmpty then pure (none, none) else parseMinMaxKw name kw
  let positional := args.length > 1                                     -- :2066
  if positional && defaultval.isSome then                               -- :2067-2072
    typeErr s!"Cannot specify a default for {name}() with multiple positional arguments"
  let it ← if positional then pure none                                 -- :2074-2079
    else do let i ← rt.getIter first; pure (some i)
  let keyfunc := dropNoneKey keyfunc                                    -- :2081-2083
  let best ← match it with                                              -- :2087-2136
    | none => minMaxArgs rt keyfunc op args none
    | some it => minMaxIter rt keyfunc op it iterFuel none
  match best with                                                       -- :2138-2150
  | some (maxitem, _) => pure maxitem
  | none =>
    match defaultval with
    | some d => pure d
    | none => valueErr s!"{name}() iterable argument is empty"

/-- `builtin_min`, Python/bltinmodule.c:2165-2168. -/
def builtinMin (rt : Rt) (args : List Val) (kw : Kw) : M Val := minMax rt args kw .lt

/-- `builtin_max`, Python/bltinmodule.c:2182-2185. -/
def builtinMax (rt : Rt) (args : List Val) (kw : Kw) : M Val := minMax rt args kw .gt

end PyLean.Bltin
