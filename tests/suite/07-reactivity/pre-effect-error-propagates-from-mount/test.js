import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.creation'],
	description: 'An exception thrown by the first run of a $effect.pre, which runs while the component is created, propagates to the caller of mount when there is no error boundary',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['caught pre failed']);
	}
});
