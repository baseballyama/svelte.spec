import { defineTest } from '#harness';

export default defineTest({
	spec: ['render.nullish'],
	description: 'In development mode, a non-optional render tag whose callee is an undefined snippet parameter throws invalid_snippet (client only: the server behavior is implementation-defined)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'invalid_snippet'
});
