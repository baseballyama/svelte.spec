import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.function-arity'],
	description: 'A sequence of two expressions is a function binding',
	kind: 'compile',
	warnings: []
});
