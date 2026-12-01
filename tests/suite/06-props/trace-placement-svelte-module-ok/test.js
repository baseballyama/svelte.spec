import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.trace.early.placement'],
	description: '$inspect.trace() is accepted in functions of .svelte.js modules',
	kind: 'compile',
	warnings: []
});
