import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.self-invalidation","effect.nested.rerun","effect.pre.init"],
	description: "A $effect.pre whose child writes a value it read is re-run once; the child created by the second run writes an equal value, which does not invalidate anything (ported from runtime-runes/untracked-write-pre)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['outer', 'inner', 'outer', 'inner']);
	}
});
