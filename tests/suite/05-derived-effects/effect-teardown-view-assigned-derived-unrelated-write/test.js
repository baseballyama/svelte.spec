import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values","effect.teardown.write"],
	description: "A write by a teardown to an unrelated source does not change the value from before the flush that the teardown sees for an assigned derived. Effects only run on the client (ported from runtime-runes/effect-teardown-assigned-derived-snapshot)",
	kind: 'runtime',
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['current: 2', 'before unrelated write: 10', 'after unrelated write: 10']);
	}
});
