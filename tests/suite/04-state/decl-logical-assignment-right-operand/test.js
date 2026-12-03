import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.decl.logical-assignment'],
	description:
		'The right operand of ||=, &&= and ??= on a state variable is evaluated only when the assignment does not short-circuit (a right operand with a side effect is evaluated 0 times when it short-circuits, once otherwise)',
	kind: 'runtime',
	html: '<button>run</button><p>1 0 x</p>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [[0, 2, 5, 6, 'x']]);
		assert.htmlEqual(target.querySelector('p').outerHTML, '<p>5 6 x</p>');
	}
});
