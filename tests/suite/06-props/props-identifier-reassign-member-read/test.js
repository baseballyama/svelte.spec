import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.rest.reassign'],
	description: 'After the identifier-form binding is reassigned, a member read of the variable reads the new object, not the props object',
	kind: 'runtime',

	test({ assert, logs }) {
		assert.deepEqual(logs, ['new']);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['new']);
	}
});
