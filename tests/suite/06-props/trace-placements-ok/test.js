import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.trace.early.placement'],
	description: '$inspect.trace() as the first statement of function declarations, expressions, arrows, async functions, methods and template handlers is accepted',
	kind: 'compile',
	warnings: []
});
