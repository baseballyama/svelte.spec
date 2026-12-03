import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values","effect.teardown.write","derived.override.reset"],
	description: "An assigned derived of a derived is seen by a teardown with its value from before the flush, and is re-evaluated after the teardown writes the underlying source. Effects only run on the client (ported from runtime-runes/effect-teardown-assigned-derived-indirect-dependency-written)",
	kind: 'runtime',
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['current: 4', 'before dependency write: 10', 'after dependency write: 8']);
	}
});
