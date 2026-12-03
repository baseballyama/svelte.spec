import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.in-teardown"],
	description: "Creating an effect inside a teardown function that runs during a flush throws effect_in_teardown",
	kind: 'runtime',
	// the reference keeps a batch of this test that no public API completes; run it in a worker of its own
	isolate: true,
	modes: ['client', 'hydrate'],
	runtimeError: 'effect_in_teardown',
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		try {
			flushSync();
		} finally {
			assert.deepEqual(logs, ['teardown']);
		}
	}
});
