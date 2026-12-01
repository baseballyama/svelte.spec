import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.no-dependencies'],
	description: 'An effect that reads no signal runs once; its teardown runs when it is destroyed',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['once']);
	}
});
