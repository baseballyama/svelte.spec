import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.glitch-free', 'reactivity.inv.glitch-free', 'reactivity.inv.memoization'],
	description: 'A derived that reads a source directly and through a chain of two deriveds is evaluated once per change and never sees the source and the chain out of step',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['d 1 3', 'effect 4', 'd 2 4', 'effect 6']);
	}
});
