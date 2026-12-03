import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.proxy.get-deep-tracked', 'state.proxy.get-deep'],
	description: 'An effect that reads a nested object of a state proxy for the first time depends on the nested proxy it creates: a push to it re-runs the effect',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		flushSync();
		assert.deepEqual(logs, ['len 3']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['len 3', 'len 4']);
	}
});
