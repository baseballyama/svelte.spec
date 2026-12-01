import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.abort.same-run', 'reactivity.abort.rerun', 'reactivity.abort.reason'],
	description: 'getAbortSignal() returns the same signal throughout one run of a reaction; that signal aborts, with a StaleReactionError, right before the reaction runs again',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [
			'same true aborted false',
			'effect 0',
			'derived abort 0 StaleReactionError true',
			'same true aborted false',
			'effect abort 0',
			'effect 1'
		]);
	}
});
