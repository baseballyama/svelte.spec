import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.logical-assignment', 'state.field.assignment-value'],
	description:
		'The value of =, ||=, &&= and ??= that assign a private state field is the value stored in the field (on the client the state proxy, not the assigned object); for a public state field it is the right operand',
	kind: 'runtime',
	html: '<p>true,true,true,true,true</p><button>log</button>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [[false, false, false, false]]);
	}
});
