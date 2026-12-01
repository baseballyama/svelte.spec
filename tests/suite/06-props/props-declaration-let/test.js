import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.placement', 'props.decl.kinds'],
	description: 'A let declaration at the top level of the instance script may be initialized with $props()',
	kind: 'compile',
	warnings: []
});
