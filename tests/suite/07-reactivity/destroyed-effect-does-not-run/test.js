import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.destroyed-not-run', 'reactivity.inv.update-order'],
	description: 'An effect destroyed by a flush does not run in that flush even if it was scheduled',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['effect 0']);
	}
});
