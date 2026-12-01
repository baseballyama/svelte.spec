import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.trace.early.placement'],
	description: '$inspect.trace() after another statement is rejected',
	kind: 'compile-error',
	error: { code: 'inspect_trace_invalid_placement' }
});
