import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.ignore.not-siblings'],
	description: 'A svelte-ignore comment in the content of a component applies to the first node after it, not to later siblings',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute']
});
