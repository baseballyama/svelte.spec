import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-cleared', 'reactivity.inv.teardown-once'],
	description: "The teardown of a run is not called again when the next run destroys the effect (expected failure: the reference calls it twice)",
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['run 0', 'teardown of run 0', 'run 1']);
	}
});
