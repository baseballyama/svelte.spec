import { defineTest } from '#harness';

export default defineTest({
	spec: ['render.nullish'],
	description: 'In development mode, a non-optional render tag whose callee is a class declaration that was assigned null fails with an exception; the binding is a non-reactive one, so which exception is implementation-defined (client only, caught by a boundary)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },

	test({ assert, logs }) {
		assert.deepEqual(logs, [true]);
	}
});
