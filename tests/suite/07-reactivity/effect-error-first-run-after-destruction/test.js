import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.creation', 'reactivity.error.effect-destroyed'],
	description: 'The exception of the first run of a pre effect is thrown to the code that creates the effect, also when the run has destroyed the effect root that contains it (client and hydrate: effects do not run again on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['caught inner']);
	}
});
