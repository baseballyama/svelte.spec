import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-cleared'],
	description: "The teardown of a run is not called again when the next run calls a flushSync() that runs the effect again (expected failure: the reference calls it twice)",
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['teardown of run 0']);
	}
});
