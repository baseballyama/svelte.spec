import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.trace.early.generator'],
	description: '$inspect.trace() in a generator function of a module is rejected',
	kind: 'compile-error',
	error: { code: 'inspect_trace_generator' }
});
