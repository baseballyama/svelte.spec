import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.decl.destructuring-assignment'],
	description: 'The default value of a nested object pattern in a destructuring assignment to state variables is evaluated once, as in ECMAScript',
	kind: 'runtime',
	html: '<p>12</p>',

	test({ assert, logs }) {
		assert.deepEqual(logs, ['default']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['default']);
	}
});
