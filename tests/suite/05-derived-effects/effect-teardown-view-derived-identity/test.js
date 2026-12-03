import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values","derived.memo"],
	description: "A derived read several times by teardowns of the same flush returns the same object each time. Effects only run on the client (ported from runtime-runes/effect-teardown-derived-cached)",
	kind: 'runtime',
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['effect: 0', 'teardown: true 0', 'effect: 1', 'other teardown: true']);
	}
});
