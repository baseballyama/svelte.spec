import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.in-teardown"],
	description: "Calling $effect.pre inside a teardown function that runs during a flush throws effect_in_teardown",
	kind: 'runtime',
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
