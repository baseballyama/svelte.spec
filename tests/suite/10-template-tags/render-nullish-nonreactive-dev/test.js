import { defineTest } from '#harness';

export default defineTest({
	spec: ['render.nullish'],
	description: 'In development mode, a non-optional render tag whose callee is a non-reactive binding that is undefined fails with an exception (which exception is implementation-defined; client only, caught by a boundary)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },

	test({ assert, logs }) {
		assert.deepEqual(logs, [true]);
	}
});
