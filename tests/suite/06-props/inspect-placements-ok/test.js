import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.early.arguments'],
	description: '$inspect may appear at the top level, in effects and in functions',
	kind: 'compile',
	warnings: []
});
