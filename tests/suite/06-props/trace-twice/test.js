import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.trace.early.placement'],
	description: 'A second $inspect.trace() in the same body is rejected',
	kind: 'compile-error',
	error: { code: 'inspect_trace_invalid_placement' }
});
