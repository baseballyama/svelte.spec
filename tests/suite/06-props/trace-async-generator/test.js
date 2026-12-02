import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.trace.early.generator'],
	description: '$inspect.trace() in an async generator function is rejected',
	kind: 'compile-error',
	error: { code: 'inspect_trace_generator' }
});
