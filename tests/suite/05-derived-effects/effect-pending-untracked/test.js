import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.pending'],
	description: '$effect.pending() called in the instance script (a current effect exists, but no reaction is active) returns 0. The reference throws a TypeError on the client (proposed expected failure)',
	kind: 'runtime',
	test({ assert, logs }) {
		assert.deepEqual(logs, [['script', 0]]);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, [['script', 0]]);
	}
});
