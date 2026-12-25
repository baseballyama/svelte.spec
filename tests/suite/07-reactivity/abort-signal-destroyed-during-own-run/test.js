import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.abort.destroy', 'reactivity.abort.same-run'],
	description: 'The abort signal of a run during which the effect is destroyed (by a flushSync() that runs its parent again) stays the same signal and is not aborted before the run ends; it is then aborted',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['parent 0', 'parent 1', 'false true', 'aborted']);
	}
});
