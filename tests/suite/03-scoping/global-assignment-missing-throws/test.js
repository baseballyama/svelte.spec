import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.global'],
	description: 'In a module, assigning an unresolved reference that is not a property of the global object throws a ReferenceError (strict mode)',
	kind: 'runtime',

	test({ module, assert }) {
		assert.equal(module.assign(), 'ReferenceError');
	},

	testServer({ module, assert }) {
		assert.equal(module.assign(), 'ReferenceError');
	}
});
