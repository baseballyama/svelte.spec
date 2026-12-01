import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.early.arguments'],
	description: '$inspect accepts spread arguments',
	kind: 'compile',
	warnings: []
});
