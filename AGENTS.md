# Qedh

Represent game objects, abilities, effects, stack entries, and player choices as inspectable Lean data with structural decidable equality. Give reusable constructors their semantics in the relevant CR modules. A custom proof should be able to pattern-match on what a card does and follow its choices through resolution. Keep functions in the interpreters and preserve the data needed after a source changes zones.

Declare ability operands with typed target binders. When later instructions follow a card through a zone change, bind the move’s result. Use live references for actions and last known information for characteristic reads. Express card-specific combinations with constructors that build shared instructions. Give reusable rule declarations their CR clause and interpret them in the appropriate rules module.

Keep facts needed for a play history as typed data. A presentation layer can render accepted moves and their outcomes using the names and information visible at the time. Keep wording and the display transcript outside the game state so that changing the prose preserves state equality and proofs. When a rule consults the past, store the fact it needs in the game state, such as how many cards a player drew this turn.

For choices during resolution, reuse a typed answer and store its options and continuation as data. A new use of an existing choice should need only its declaration. Give a new input form one interpretation that both offers the choice and accepts its answer.

During edits, use `lake run check` with the changed Lean modules and relevant test modules. It checks their imports and defaults to two workers. Use `lake test` for full validation.

For proof-heavy edits, start with `LEAN_NUM_THREADS=1 lake run check` and name the modules to check. If a multi-worker build is killed, retry with one worker. Record the failing module, exit status, peak memory, and any change to the cgroup `oom_kill` counter. Coordinate full validation across worktrees because the build lock only covers one checkout.

Once the imports are built, use `/usr/bin/time -v lake env lean -j 1 --profile path/to/Module.lean` to measure peak memory and see where Lean spends time. Keep proof imports narrow and use a small rulebook for scenarios independent of catalog lookup.
