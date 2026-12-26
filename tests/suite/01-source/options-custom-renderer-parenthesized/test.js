import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.element.custom-renderer-value'],
	description: 'Parentheses around the literal of an attribute of svelte:options are ignored',
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: 'pkg/b' } },
	warnings: []
});
