import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "A svelte:component sibling may contribute elements, like a component (proposed expected failure: the reference ignores svelte:component siblings)",
	kind: 'compile',
	warnings: []
});
