# Objects/dictobject.c: round 4 (TM-0666)

Branch `tharkun/contrib-dictobject` from upstream main `aeb5f5a2` (head `c056c33c`).
Settles the 1 todo row of `Objects/dictobject.c`: `store_instance_attr_lock_held` (:7394-7489).

## Row settled

| row | lines | entries | result |
|---|---|---|---|
| `store_instance_attr_lock_held` | 7394-7489 | `dict-store-instance-attr` (proven), `dict-store-instance-attr-reentry` (refuted) | modelled |

The previous review marked this row HOLLOW because a str-subclass name's `__hash__`/`__eq__`
could re-enter the instance during the unpublished local dict store (:7435-7443), which the
proven `StoreInstanceSpec` left to the open scope entry `dict-store-instance-attr-reentry`.
Investigating that path found a real 3.15.2 defect:

- `_PyObject_MaterializeManagedDict_LockHeld` (:7313-7332) called from `__eq__` publishes a second
  dict `d2` over the same inline values; `d1` (the local dict at :7435) and `d2` share
  `ma_keys`/`ma_values` but have separate `ma_used`. Mutations through `d2` change the shared
  keys/values without updating `d1->ma_used`; :7442 then publishes `d1`. With `__eq__` true,
  `len(c.__dict__) == 1` and `list(c.__dict__) == ['x']` while `'a' in c.__dict__` is true,
  `c.__dict__['a'] == 1` and `getattr(c, 'a') == 1`. With `__eq__` false, the resize at :2229-2232
  clears the shared embedded values and the callback's kept `d2` SIGSEGVs on `repr`.
- Registry entry `dict-store-instance-attr-reentry` is now refuted with
  `PyLean.DictSet.StoreInstanceUsedConsistent` / `storeInstanceUsedConsistent_refuted`: the model's
  `Proto` callback changes the probed dict's body (the aliased keys/values) without its `ma_used`,
  and the concrete witness (`storeReentryProto`, one key `x` + name `x` whose `__eq__` adds `a`,
  `b`) leaves `ma_used = 1` with 3 live entries.
- `bugs/dictset-store-instance-attr-reentry.yaml` has the reproducer; `check_bugs.py` prints
  `REPRODUCED` on python 3.15.2. Main was not checked (vendor/cpython-main is absent on swsec01).

## Evidence

- `lake build`: Build completed successfully (4724 jobs).
- `lake env lean Audit.lean`: 6081 properties: 5272 proven, 712 refuted, 97 open, 0 failing.
- `python3 scripts/check_coverage.py`: exit 0.
- `python3 scripts/check_bugs.py --python <python3.15.2> dictset-store-instance-attr-reentry`:
  REPRODUCED.
- Difftest: `difftest/dictset_diff.py` needs `_testcapi`/`_testinternalcapi`, which the uv
  CPython 3.15.2 on swsec01 does not ship, so it could not be run here; no model function was
  changed in this branch (only the entry/refutation and bug record).

## Round 5 mirror-review fix (claude-r5)

`store_instance_attr_lock_held` was NOT FAITHFUL on the deletion `AttributeError` text:
`noAttrError` used `P.reprStr` (`repr(key)`, which includes quotes and escaping) instead of `'%U'`
(the raw name text between literal quotes). Added `KeyOps.rawStr : K → String` (defaulting to
`reprStr`; `DObj.rawStr` extracts the raw text for exact-str objects) and `noAttrError` now emits
`"'<tp_name %.100s>' object has no attribute '<raw name>'"`, e.g. `delattr(C(), "it's")` gives
`'C' object has no attribute 'it's'` (checked on CPython 3.15.2). Citations fixed: the
`Inst.withValues` asserts are at `dictobject.c:7474, :7482` (not :7477/:7483), and the deletion
`STORE_USED` at :7483 stays.

Evidence: lake build 4724 jobs; Audit 6081 properties: 5272 proven, 712 refuted, 97 open, 0
failing; check_coverage rc 0. (dictset_diff.py needs `_testcapi`, absent from the uv 3.15.2 build,
so no difftest run; no model function changed apart from the error text.)
