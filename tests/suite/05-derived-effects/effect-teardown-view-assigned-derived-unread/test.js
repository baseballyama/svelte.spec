import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values","effect.teardown.write"],
	description: "As effect-teardown-view-assigned-derived-indirect-written, but the derived is not read by the event handler between the writes and the flush. Effects only run on the client (ported from runtime-runes/effect-teardown-assigned-derived-lazy-dependency)",
	kind: 'runtime',
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['before dependency write: 10', 'after dependency write: 8']);
	}
});
