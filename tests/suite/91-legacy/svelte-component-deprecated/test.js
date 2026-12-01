import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.deprecated'],
	description: 'svelte:component in runes mode is warned about with svelte_component_deprecated',
	kind: 'compile-warning',
	warnings: ['svelte_component_deprecated']
});
