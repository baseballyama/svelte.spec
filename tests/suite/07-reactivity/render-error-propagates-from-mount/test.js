import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.creation'],
	description: 'An exception thrown while an effect is created and first run (here a template effect during mount), with no boundary, propagates to the caller of mount',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['caught render failed']);
	}
});
