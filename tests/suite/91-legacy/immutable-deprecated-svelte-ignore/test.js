import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.immutable.deprecated'],
	description: 'A svelte-ignore comment before the svelte:options element does not suppress options_deprecated_immutable: the element is not a node of the root fragment, so the comment applies to the node after it',
	kind: 'compile-warning',
	warnings: ['options_deprecated_immutable']
});
