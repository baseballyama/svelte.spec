import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-self.deprecated'],
	description: 'svelte:self in runes mode is warned about with svelte_self_deprecated',
	kind: 'compile-warning',
	warnings: ['svelte_self_deprecated']
});
