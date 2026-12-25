import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.abort.destroy'],
	description: 'Destroying an effect root aborts the abort signal of its pre effect that read no signal and returned no teardown (expected failure: the reference never aborts it)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['aborted']);
	}
});
