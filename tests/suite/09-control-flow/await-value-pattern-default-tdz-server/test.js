import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.value-pattern'],
	description: 'Server rendering throws a ReferenceError when an evaluated default value of the value pattern refers to an identifier declared later in the same pattern (server only: on the client the value is implementation-defined)',
	kind: 'runtime',
	modes: ['server'],

	testServer({ module, assert }) {
		assert.equal(module.run(), 'ReferenceError');
	}
});
