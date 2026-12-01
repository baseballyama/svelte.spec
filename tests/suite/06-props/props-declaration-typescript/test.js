import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.decl.kinds'],
	description: 'A $props() declaration may carry a TypeScript type annotation',
	kind: 'compile',
	warnings: []
});
