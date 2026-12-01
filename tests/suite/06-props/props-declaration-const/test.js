import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.placement', 'props.decl.kinds'],
	description: 'A const declaration may be initialized with $props()',
	kind: 'compile',
	warnings: []
});
