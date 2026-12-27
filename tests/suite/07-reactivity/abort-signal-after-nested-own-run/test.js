import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.abort.same-run'],
	description: "getAbortSignal() returns the signal of the run after a flushSync() of the run has run the same effect again (expected failure: the reference throws get_abort_signal_after_await)",
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [true, false]);
	}
});
