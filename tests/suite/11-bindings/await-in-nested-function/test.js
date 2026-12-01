import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.await'],
	description: 'An await inside a function nested in the setter is accepted',
	kind: 'compile',
	warnings: [],
	compileOptions: { experimental: { async: true } }
});
