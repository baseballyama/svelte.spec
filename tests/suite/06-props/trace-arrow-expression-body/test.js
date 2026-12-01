import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.trace.early.placement'],
	description: '$inspect.trace() as an arrow function expression body is rejected',
	kind: 'compile-error',
	error: { code: 'inspect_trace_invalid_placement' }
});
