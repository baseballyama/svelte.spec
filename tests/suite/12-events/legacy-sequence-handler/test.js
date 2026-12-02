import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.early.invalid-handler', 'event.handler.reevaluated'],
	description: 'Legacy mode: an unparenthesized sequence expression is a handler expression; its value is its last element',
	kind: 'runtime',
	compileOptions: { runes: false },
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['second']);
	}
});
