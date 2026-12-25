import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.effect-destroyed'],
	description: 'An exception thrown by an effect after the run destroyed the effect is discarded: no error boundary receives it, it does not propagate out of the flush, and the flush continues (client only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs.splice(0), ['later 0', 'later 0']);
		const [inside, outside] = target.querySelectorAll('button');

		inside.click();
		flushSync();
		assert.deepEqual(logs.splice(0), ['later 1']);
		assert.equal(inside.textContent, '1');

		outside.click();
		flushSync();
		assert.deepEqual(logs.splice(0), ['later 1']);
		assert.equal(outside.textContent, '1');
	}
});
