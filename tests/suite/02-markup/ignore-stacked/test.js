import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.ignore.suppress', 'markup.ignore.text-between', 'markup.ignore.not-siblings'],
	description: 'Two stacked svelte-ignore comments both apply to the following element, and to nothing after it',
	kind: 'compile-warning',
	warnings: ['attribute_avoid_is']
});
