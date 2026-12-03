import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values","effect.teardown.write","derived.equality"],
	description: "An assigned derived whose intermediate dependency keeps its value after a teardown writes the underlying source keeps its assigned value from before the flush. Effects only run on the client (ported from runtime-runes/effect-teardown-assigned-derived-indirect-dependency-unchanged)",
	kind: 'runtime',
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['current: 20', 'before dependency write: 10', 'after dependency write: 10']);
	}
});
