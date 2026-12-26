import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.svelte-head', 'css.analysis.snippet'],
	description:
		'An element of svelte:head is an ancestor of the elements of a snippet rendered in it, but it is not compared with a selector itself',
	kind: 'compile-warning',
	warnings: ['css_unused_selector']
});
