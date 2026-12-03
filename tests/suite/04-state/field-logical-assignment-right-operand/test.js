import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.logical-assignment'],
	description:
		'The right operand of ||=, &&= and ??= on a private or public state field is evaluated only when the assignment does not short-circuit',
	kind: 'runtime',
	html: '<button>run</button>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [[0, 4, 8, 7, 6, 9]]);
	}
});
