import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.trace.early.generator'],
	description: '$inspect.trace() in a generator function is rejected in development mode too',
	kind: 'compile-error',
	compileOptions: { dev: true },
	error: { code: 'inspect_trace_generator' }
});
