# Track 3C Clean-Room Forensic TCB & Streaming Verification Audit

- **Target revision**: `origin/main` (`1451b76a86d51c2339bb3baf5d9fb88ed1fc16c8`) + Track 3C remediation on `explore/track-3c`
- **Worktree / branch**: `explore/track-3c`
- **Integrity mode** (`ORIGINAL_REQUEST.md`): `development` (with full clean-room soundness/TCB analysis)
- **Toolchain availability**: Lean `v4.33.1` (`leanprover/lean4:v4.33.1` in `lean-toolchain`, Lake `5.0.0-src+819816b`) **is installed** outside default `PATH` at `$HOME/.elan/bin` (`PATH="$HOME/.elan/bin:$PATH"`). All default Lake targets (`lake build`: `ThrackleFormula`, `formula`, `cases`, `speccheck`, `streamcheck` — 36 jobs), `#print axioms`, `speccheck instances` (`488` instances for `N = 5..16`), and real `streamcheck` executions on `N=5` `Cadical195` LRAT traces were executed and verified alongside the pure-Python simulator (`track-3c-streamcheck-sim.py`) against `.venv/bin/python` (PySAT `1.9.dev7`, `Cadical195`, `Cadical300`).

---

## Executive Summary & Forensic Verdict

- **Integrity Forensics Verdict (Development Mode)**: **CLEAN** — No hardcoded test results, no facade implementations, and no pre-populated verification outputs (`find -H` returned 0 matching artifacts; `git status` clean at `1451b76`).
- **TCB Soundness Verdict (`Stream.lean` + `StreamCheck.lean`)**: **SOUND (no false-positive path found)**, subject only to Lean 4.33.1 kernel/compiler/stdlib soundness (`[propext, Classical.choice, Quot.sound]`). `Thrackle.formulaOf_noZero` (`Theorem.lean:62`) is now formally proved via `Cnf.ofStatements_noZero` (`Cnf.lean:524`), eliminating the `hz : (formulaOf G).noZero = true` hypothesis from `Theorem.lean` (`no_pattern_of_unsat`, `no_pattern_of_lrat`) and `Stream.lean` (`no_pattern_of_steps`).
  - `Reader`, `Numbering`, `advance`, `fixId`, `fixIds`, `delIndices`, `loop` tracking state, `verify_stream.py`, `solve_lrat.py`, `stream_summary.py`, CaDiCaL, and `.cnf` files on disk are **all outside the soundness TCB**: `Verdict.verified h` (`StreamCheck.lean:98`) carries a proof `h : (formulaOf G).toStd.Unsat`, which can only be produced by `Stream.State.step` returning `Outcome.unsat h` (`Stream.lean:56`).
- **Operational / Reliability / Accounting Findings (Non-soundness, kept unpatched here to preserve `T7` compatibility)**:
  1. **[High — Hang/Deadlock Risk]** `verify_stream.py:126-138` + `solve_lrat.py:21-26`: If `solve_lrat.py` crashes or exits *before* executing `open(proof_path, "r+b")` (e.g., missing `pysat`, missing `.cnf`, or OOM loading a 1.4M-clause $n=16$ CNF), `sh -c 'exec tee -p "$@" < "$0"' fifo` blocks indefinitely in `open(fifo, O_RDONLY)`, deadlocking `check.communicate()`.
  2. **[Medium — Mid-stream Parse OOM]** `StreamCheck.lean:81-85`: On a genuine LRAT syntax error before EOF (`r.eof == false`), `Reader.next` repeatedly calls `(← r.refill).next`, buffering the entire remaining proof stream in RAM until EOF before throwing an uncaught `IO.userError`.
  3. **[Medium — Silent `.lrat.zst` Truncation / Unchecked `zstd` & `sha256sum`]** `verify_stream.py:142-143, 156-159`: `zst.wait()` return code is ignored (truncated `.lrat.zst.part` can be promoted to `NAME.lrat.zst` on `VERIFIED(steps)`); `sha.communicate()[0].split()[0]` raises `IndexError` if `sha256sum` fails; if `streamcheck` aborts with `IO.userError`, `verify_stream.py` logs `NO ANSWER (solver exit -9)` and deletes `.lrat.zst.part`.
  4. **[Low — `Counts.live` Double-Decrement Bug]** `StreamCheck.lean:203`: `gone` evaluates `table.getD id 0 > m` across `ids` *before* `table.erase`, so duplicate IDs in `.del #[id, id]` decrement `cnt.live` twice for one live clause.
  5. **[Low — `.api` & `.file` Numbering Edge Cases on Malformed/Non-CaDiCaL Traces]** `StreamCheck.lean:167-198`: In `StreamCheck.loop`, `id = 0` would advance `last` from `0` to `1` without calling `advance` (skipping original clause `1`) and insert `0 ↦ nextIdx` into `table`; however, in practice `LRAT.Parser` (`StreamCheck.lean:78`) rejects `id = 0` before `loop` is reached (`uncaught exception: the proof cannot be read near byte 0: id was 0`, exit `1`), making the `id = 0` branch unreachable from parsed LRAT input. Non-monotonic `id ≤ last` in `.api` overwrites a mapped original clause; gapped original IDs misalign `advance`; `.file` with derived `id ≤ m` leaks `table` entries while `fixId` ignores them. None of these can cause a false positive.
  6. **[Resolved — TCB/Spec Hygiene Remediated on `explore/track-3c`]**
     - `Cnf.ofStatements_noZero` (`Cnf.lean:524`) and `Thrackle.formulaOf_noZero` (`Theorem.lean:62`) are proved, removing `hz : (formulaOf G).noZero = true` from `no_pattern_of_unsat` (`Theorem.lean:71`), `no_pattern_of_lrat` (`Theorem.lean:80`), and `Stream.no_pattern_of_steps` (`Stream.lean:114`).
     - `SpecCheck.lean:788` is updated from `for N in [5:15] do` (296 instances) to `for N in [5:17] do`, and `./.lake/build/bin/speccheck instances` verifies all **488 instances** (`N = 5..16`): `INSTANCES 488 with a problem 0`.

---

## Audit Scope (`<audit_paths>`)

1. `results/2026-11-27-thrackle-14-vertices/thrackle-verification/lean/formula/ThrackleFormula/Stream.lean` (121 lines)
2. `results/2026-11-27-thrackle-14-vertices/thrackle-verification/lean/formula/StreamCheck.lean` (249 lines)
3. `results/2026-11-27-thrackle-14-vertices/thrackle-verification/verify_stream.py` (209 lines), `solve_lrat.py` (37 lines), `stream_summary.py` (60 lines), `lean/formula/lakefile.toml` (22 lines)
4. `results/2026-11-27-thrackle-14-vertices/thrackle-verification/lean/formula/ThrackleFormula/Theorem.lean` (88 lines; originally 79 lines), `ThrackleFormula/Cnf.lean` (529 lines; originally 408 lines), and `SpecCheck.lean:788` (838 lines; plus `Graphs.lean`, `Spec.lean`, `Main.lean` as imported/referenced dependencies).

---

## Phase 1 & 2 Integrity Forensics Checks

- **Hardcoded outputs / Facades**: Inspected all scoped `.lean` and `.py` files line by line. All proof checking delegates to `Std.Tactic.BVDecide.LRAT.Internal` (`performRupAdd`, `performRatAdd`, `delete`) with genuine soundness proofs (`Stream.lean:51-84`), and `verify_stream.py`/`solve_lrat.py` execute real CaDiCaL processes. **PASS**.
- **Pre-populated artifacts**: Ran `find -H './results/2026-11-27-thrackle-14-vertices/thrackle-verification' \( -name .git -o -name .venv -o -name venv -o -name node_modules -o -name __pycache__ -o -name .pytest_cache \) -prune -o \( -type f -o -type l \) \( -name '*.log' -o -name '*result*' -o -name '*output*' \) -print` — exited `0` with empty output. **PASS**.
- **Build & Execution (`PATH="$HOME/.elan/bin:$PATH"`)**:
  - `lean --version`: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`; `lake --version`: `Lake version 5.0.0-src+819816b (Lean version 4.33.1)`.
  - `lake build` (default targets `ThrackleFormula`, `formula`, `cases`, `speccheck`, `streamcheck`): `Build completed successfully (36 jobs).`
  - `#print axioms` (verified by `lake build`):
    - `Thrackle.formula_sat`: `[propext, Classical.choice, Quot.sound]`
    - `Thrackle.formulaOf_noZero`: `[propext, Classical.choice, Quot.sound]`
    - `Thrackle.no_pattern_of_lrat`: `[propext, Classical.choice, Quot.sound]`
    - `Thrackle.no_pattern_of_steps`: `[propext, Classical.choice, Quot.sound]`
  - `./.lake/build/bin/speccheck instances`: `INSTANCES 488 with a problem 0` (exit `0`).
  - Real `./.lake/build/bin/streamcheck` on `N=5` `Cadical195` traces (`api` mode): `wedge_3_3_rot0` (`320 clauses added, 481 deleted, at most 320 added clauses in use at one time, 5074 bytes read` -> `s VERIFIED ...`, exit `0`) and `wedge_3_3_rot1` (`197 clauses added, 246 deleted, at most 197 added clauses in use at one time, 2897 bytes read` -> `s VERIFIED ...`, exit `0`), matching `track-3c-streamcheck-sim.py` identically.
  - Pure-Python simulator `track-3c-streamcheck-sim.py` executed cleanly against `.venv/bin/python` (12/12 `N=5,6` `VERIFIED`, `Probe A1`..`Probe F`, `Verified 488 instances (N=5..16): 0 graphProblems/rangesOk issues`). **PASS**.

---

## 1. TCB & Soundness Audit of `ThrackleFormula/Stream.lean` (121 lines)

### Component Analysis
- **`State` (L26-30)**: Bundles `f : DefaultFormula n`, `rup : Formula.ReadyForRupAdd f`, `rat : Formula.ReadyForRatAdd f`, and `back : Unsatisfiable (PosFin n) f → goal`.
  - **Memory-erasure check**: `rup`, `rat`, and `back` are all `Prop`-valued fields (`ReadyForRupAdd`, `ReadyForRatAdd`, `Unsatisfiable ... → goal`). In Lean 4's IR, `Prop` values and functions into `Prop` are completely erased at compile time. Thus `State.step`'s recursive wrapping of `s.back` (L65-66, L76-77, L84) allocates **zero closures at runtime**, explaining how `streamcheck` stays near ~0.6 GB instead of accumulating a multi-gigabyte proof closure chain.
- **`State.init` (L33-37)**: Initializes `State (cnf.numLiterals + 1) cnf.Unsat` using `CNF.convertLRAT cnf`, `CNF.convertLRAT_readyForRupAdd cnf`, `CNF.convertLRAT_readyForRatAdd cnf`, and `CNF.unsat_of_convertLRAT_unsat cnf`. Matches `Std.Tactic.BVDecide.LRAT.check`.
- **`Outcome` (L40-46)**: `.unsat (h : goal)` can only be constructed with a proof term `h : goal`.
- **`State.step` (L51-84)**:
  - Converts `a : IntAction` via `intActionToDefaultClauseAction n a` (L52). Out-of-range variables or `0` literals yield `none => .rejected` (L53).
  - **`.addEmpty _ hints` (L54-57)**: Calls `Formula.performRupAdd s.f Clause.empty hints`; on `(_, true)`, returns `.unsat (s.back (addEmptyCaseSound s.f s.rup hints (by rw [h])))`. Soundness holds directly from `addEmptyCaseSound` and `s.rup`.
  - **`.addRup _ c hints` (L58-67)**: Note that the step's clause ID `_` is ignored (the library inserts `c` sequentially). Uses `Formula.rupAdd_result` to rewrite `f' = Formula.insert s.f c` for `ReadyForRupAdd`/`ReadyForRatAdd` preservation, and `liff_unsat _ _ (Formula.rupAdd_sound ...).mpr` to transport `Unsatisfiable` backwards to `s.f`. If a proof ever emitted `.addRup` with an empty clause instead of `.addEmpty`, `State.step` would return `.next` rather than `.unsat` (sound, only conservative).
  - **`.addRat _ c pivot hints ratHints` (L68-79)**: Explicitly checks `if hp : pivot ∈ Clause.toList c then` (L69) before `Formula.performRatAdd`, then transports `ReadyForRupAdd`, `ReadyForRatAdd`, and `Unsatisfiable` via `Formula.ratAdd_result` and `Formula.ratAdd_sound`.
  - **`.del ids` (L80-84)**: Calls `Formula.delete s.f ids`, preserves `ReadyForRupAdd`/`ReadyForRatAdd`, and transports `Unsatisfiable` via `limplies_unsat _ _ Formula.limplies_delete`. Never rejects (even on unknown/duplicate/0 IDs), and deletion only weakens `s.f`, so it cannot create false positives.
- **`accepts` & `accepts_sound` (L88-107)**: `accepts_sound` proves `accepts s proof = true → goal` by structural induction on `proof` generalizing `s`.
- **`no_pattern_of_steps` (L114-117)**:
  - Signature: `theorem no_pattern_of_steps (G : Inst) (proof : List LRAT.IntAction) (hc : Stream.accepts (Stream.State.init (formulaOf G).toStd) proof = true) (P : Pattern G) : ¬ Satisfies P`.
  - Chains `Stream.accepts_sound` into `no_pattern_of_unsat G ... P` (which internally uses `formulaOf_noZero G`, so `hz` is no longer required).
  - **Axioms check (L121, verified via `lake build`)**: `'Thrackle.no_pattern_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound]`. No `sorry`, no custom `axiom`, no `decide`/`native_decide` (`Lean.ofReduceBool`/`Lean.trustCompiler`).

### TCB Gap Between `Stream.lean` and `StreamCheck.lean`
`StreamCheck.lean` calls `Stream.State.init` (`L222`) and `Stream.State.step` (`L179,183,192,205`) inside `IO` rather than building a `List IntAction` and invoking `Stream.accepts`. Soundness still holds by construction: `Verdict.verified h` (`L98`) requires `h : (formulaOf G).toStd.Unsat`, bridging directly to `no_pattern_of_unsat` (`Theorem.lean:71`) without any extra hypothesis (the runtime guard `if !cnf.noZero then return 2` in `StreamCheck.lean:218` and `Main.lean:57` is now provably redundant by `formulaOf_noZero`, and is left untouched to preserve minimal diff and `T7` parity).

---

## 2. Adversarial Line-by-Line Audit of `StreamCheck.lean` (249 lines)

### Soundness Boundary
**No bug in `StreamCheck.lean` (`Reader`, `Numbering`, `advance`, `fixId`, `fixIds`, `delIndices`, `loop`) can cause a false-positive `"s VERIFIED"`** (exit code `0`):
- `check` (`L234-241`) prints `"s VERIFIED ..."` and returns `0` **only** when `loop` returns `.verified h`.
- `loop` returns `.verified h` **only** when `s.step` returns `.unsat h` (`L180,188,197,209`).
- Any bad renumbering (`0`, wrong IDs, missing hints, over-deletion) causes `Formula.performRupAdd` / `Formula.performRatAdd` to reject (`.notVerified`, exit `1`) or weakens `s.f` (which cannot make a satisfiable formula unsatisfiable).

### Adversarial Probes & Findings (Completeness, Robustness, Accounting)

1. **`Reader` (`L29-94`)**:
   - **Format detection (`L68-69`)**: `text := !(b == 97 || b == 100)` (`'a'`/`'d'`). Valid for binary LRAT (always starts with `'a'` or `'d'`) and text LRAT (starts with digit, `'c'`, or space/CR/LF). Empty 0-byte input hits `r.eof` at `L76` and returns `(none, r)` -> `notVerified`.
   - **`skipBlank` (`L50-61`)**: Skips LF (`10`), CR (`13`), space (`32`), and `'c'...\n` comments; does not treat `\t` (`9`) as whitespace. Comment line at EOF without trailing `\n` returns `none` -> `L74` checks `if r.eof then return (none, r)` (clean termination).
   - **Mid-stream syntax error OOM (`L81-85`)**: When `parseAction` returns `.error` and `r.eof == false`, `L85` runs `(← r.refill).next`, keeping all bytes from `r.pos` onward in `r.buf` (`L45-46`) and appending 1 MB chunks until EOF. A corrupted byte early in a multi-GB proof will buffer the entire rest of the stream in RAM before throwing an uncaught `IO.userError` (`L83`).
   - **Post-verdict pipe drain (`L230`)**: `if let .verified _ := verdict then r.drain` reads to EOF so upstream `tee`/solver does not die from `SIGPIPE` on trailing bytes/deletes after `addEmpty`.

2. **Clause Numbering in `.api` vs `.file` Mode (`L117-210`)**:
   - Real-trace check (`track-3c-streamcheck-sim.py`): Ran PySAT `Cadical195` and `Cadical300` via `solve_lrat`'s exact `configure({"lrat": 1})` + `trace` + `append_formula` sequence on all `N=5` (2 cases) and `N=6` (4 cases) thrackle instances (12 runs total, up to 19,435 LRAT steps). CaDiCaL indeed interleaves derived clause IDs between original clause IDs during `append_formula` (e.g. `n5/wedge_3_3_rot0` `m=2330`, first derived clause ID is `140`!). All 12 runs returned `VERIFIED` under `StreamCheck.lean`'s `.api` algorithm.
   - **Probe A — `id = 0` (`L78, 168-170, 176`)**: In `StreamCheck.loop`, Lean `Nat` subtraction saturates (`0 - 1 = 0`, no underflow panic), advancing `last` from `0` to `1` without calling `advance` (skipping original clause `1`) and inserting `0 ↦ nextIdx` into `table`. However, running `./.lake/build/bin/streamcheck` on text LRAT `"0 0\n"` confirms `LRAT.Parser` (`StreamCheck.lean:78`) rejects `id = 0` before `loop` is reached: `uncaught exception: the proof cannot be read near byte 0: id was 0` (exit `1`). Thus the `id = 0` case in `loop` is unreachable from parsed LRAT input.
   - **Probe B — `Counts.live` double-decrement (`L203`)**: `let gone := ids.foldl (fun k id => if table.getD id 0 > m then k + 1 else k) 0` checks `table` *before* `table.erase` (`L204`). Duplicate IDs in `.del #[id, id]` count `gone` twice for one live clause, undercounting `cnt.live` (reproduced in simulator: `live` drops to `0` while a second derived clause remains live).
   - **Probe C — Non-monotonic IDs in `.api` (`L172-186`)**: If an `.addRup`/`.addRat` step arrives with `id ≤ last` (`id ≤ m` already mapped by an earlier `advance`), `table.insert id nextIdx` silently overwrites the original clause mapping in `table` (reproduced in simulator: rejects valid subsequent empty-clause step).
   - **Probe D — Gapped original IDs in `.api` (`L124-132`)**: `advance` assumes every unassigned integer between `last + 1` and `reach` (while `nextOrig ≤ m`) is an original clause in `1..m` order. Any skipped ID shifts all remaining original clause mappings (confirmed safe against CaDiCaL 1.9.5/3.0.0 even when original clauses are tautological or contain duplicate literals: empirically CaDiCaL assigns sequential IDs to tautologies and emits `d` steps for them).
   - **Probe E — `.file` mode with derived `id ≤ m` (`L137, 186, 204`)**: `table.insert id nextIdx` records `id`, `fixId` ignores it (`if nb == .file && id ≤ m then id`), and `.del` refuses to erase it (`L204`) while `gone` (`L203`) still decrements `cnt.live`.
   - **Probe F — Empty proof / original empty clause `[]`**: Tested CaDiCaL 1.9.5 on `[[1], [], [-1]]` — CaDiCaL emits a 0-byte LRAT proof, which `StreamCheck` rejects (`"the proof ends before the empty clause is derived"`). (`formulaOf G` does not emit empty original clauses.)

---

## 3. Pipeline Audit: `verify_stream.py`, `solve_lrat.py`, `stream_summary.py`, `lakefile.toml`

- **`lakefile.toml` (22 lines)**: Declares `defaultTargets = ["ThrackleFormula", "formula", "cases", "speccheck", "streamcheck"]` and executable `streamcheck` with `root = "StreamCheck"` (L3, L20-22). Clean.
- **FIFO & Pipe Deadlock Risk (`verify_stream.py:126-138`, `solve_lrat.py:21-26`)**:
  - `verify_stream.py:128-131` creates `fifo = os.path.join(d, tag + ".pipe")`, spawns `solve_lrat.py`, and spawns `sh -c 'exec tee -p "$@" < "$0"' fifo`.
  - If `solve_lrat.py` fails *before* line 26 (`open(proof_path, "r+b", buffering=0)`), e.g., import failure, missing `.cnf`, or OOM in `CNF(from_file=cnf_path)`, no process ever opens `fifo` for writing. `sh` blocks forever in `open(fifo, O_RDONLY)`, holding `w2` open, so `check.communicate()` (`L138`) **deadlocks indefinitely**.
  - `solve_lrat.py:26` opens `fifo` with `"r+b"` (`O_RDWR`, non-blocking) and flushes C stdio via `ctypes.CDLL(None).fflush(None)` before `os._exit(10 if answer else 20)` (`L32, L37`), which avoids Python GC closing `prfile` twice while ensuring `FILE*` buffers reach `tee` before process exit. (Note: if `solve_lrat.py` is invoked standalone on a pre-existing regular file, `"r+b"` does not truncate old trailing bytes.)
- **Exit Code & Error Propagation (`verify_stream.py:138-160`)**:
  - `tee -p` ignores `EPIPE` on broken downstream pipes so `zstd`/`sha256sum` finish even if `streamcheck` exits early; `verify_stream.py:139` explicitly kills `solver` when `check.returncode != 0`.
  - **`zst.wait()` (`L143`) unchecked**: If `zstd` fails (e.g. disk full), `tmp` (`NAME.lrat.zst.part`) is still moved to `NAME.lrat.zst` (`L157-158`) without error.
  - **`sha.communicate()[0].split()[0]` (`L142`)**: Unprotected against empty output (`IndexError`) if `sha256sum` fails.
  - **`streamcheck` `IO.userError` handling (`L145-159`)**: On uncaught parse error in `streamcheck`, `solver.kill()` sets `code = -9`, logging `NO ANSWER (solver exit -9)` instead of `NOT VERIFIED`, and removes `tmp` (`L159`).
  - **`tee` `stderr=DEVNULL` and unchecked `tee.wait()` (`L122, 131, 140`)**: `tee` errors are silent, though `streamcheck` cannot falsely return `ACCEPTED` from a broken `tee`.
- **Formula-to-Certificate Binding (`verify_stream.py:106, 134, 164, 205`, `stream_summary.py:44-52`)**:
  - `streamcheck` ignores the disk `.cnf` file and constructs `formulaOf G` internally (`StreamCheck.lean:217`), preventing disk-formula tampering from producing false `VERIFIED(steps)`.
  - `verify_stream.py` records SHA-256 of the disk `.cnf` (`h1`, computed at `L164`) and streamed uncompressed LRAT (`h2`) in both `stream_N.txt` (16-hex-char prefix) and `stream_N.sha256` (full 64-hex-char digest).
  - `stream_summary.py:44-52` cross-checks `h1` across logs and against `data/nN/SHA256SUMS` (if present), and verifies `h2` determinism per solver string — note it reads the 16-hex-char prefixes from `stream_N.txt` rather than full digests in `stream_N.sha256`.

---

## 4. Verification & Remediation of `ThrackleFormula/Theorem.lean`, `Cnf.lean`, `Stream.lean`, and `SpecCheck.lean:788`

### `ThrackleFormula/Cnf.lean` (529 lines) & `Theorem.lean` (88 lines) — `formulaOf_noZero` Proved
- On `origin/main` (`1451b76`), `no_pattern_of_unsat` (`Theorem.lean:62`), `no_pattern_of_lrat` (`Theorem.lean:72`), and `Stream.no_pattern_of_steps` (`Stream.lean:114`) required `hz : (formulaOf G).noZero = true`, while `Main.lean:57` / `StreamCheck.lean:218` checked `!cnf.noZero` at runtime.
- `Cnf.lean:406-525` now defines `Cnf.NoZero (c : Cnf) : Prop := ∀ cl ∈ c.clauses, ∀ l ∈ cl, l ≠ 0` and proves preservation across `fresh` (`noZero_fresh`), `addMany` (`noZero_addMany`), `lit`/`lits` (`lit_noZero`/`lits_noZero`, using `(lit_spec (fun _ => false) ...).ne` and `(lits_spec (fun _ => false) ...).ne`), `assertTrue`/`assertAll` (`assertTrue_noZero`/`assertAll_noZero`), and `ofStatements` (`ofStatements_noZero`).
- `Theorem.lean:62` proves `theorem formulaOf_noZero (G : Inst) : (formulaOf G).noZero = true`, eliminating `hz` from `no_pattern_of_unsat` (`Theorem.lean:71`), `no_pattern_of_lrat` (`Theorem.lean:80`), and `Stream.no_pattern_of_steps` (`Stream.lean:114`).
- `lake build` confirmed standard-only axioms (`[propext, Classical.choice, Quot.sound]`) for `Thrackle.formula_sat`, `Thrackle.formulaOf_noZero`, `Thrackle.no_pattern_of_lrat`, and `Thrackle.no_pattern_of_steps`.

### `SpecCheck.lean:788` — Updated `[5:15]` to `[5:17]` (`N = 5..16`)
- On `origin/main` (`1451b76`), `SpecCheck.lean:788` had `for N in [5:15] do` (`Std.Range` `[5, 15)` = `N = 5..14`, 296 instances), omitting `N = 15` (88 instances) and `N = 16` (104 instances).
- Updated `SpecCheck.lean:788` to `for N in [5:17] do` (and docstring `SpecCheck.lean:13` to `488 cases ... N = 5..16`).
- Executed `lake build speccheck && ./.lake/build/bin/speccheck instances`: `INSTANCES 488 with a problem 0` (exit `0`), matching the Python mirror in `track-3c-streamcheck-sim.py`.

### Operational Recommendations Boundary (`verify_stream.py` / `StreamCheck.lean`)
- Operational findings 1–5 (`verify_stream.py` FIFO deadlock on early `solve_lrat.py` failure, unchecked `zst.wait()`/`sha256sum`, `StreamCheck.lean:85` mid-stream syntax-error OOM, `StreamCheck.lean:203` `Counts.live` double-decrement) are **non-soundness** issues and are documented here as recommendations without patching `verify_stream.py` or `StreamCheck.lean` on `explore/track-3c`, preserving exact runtime compatibility with the active `T7` verification pipeline.
