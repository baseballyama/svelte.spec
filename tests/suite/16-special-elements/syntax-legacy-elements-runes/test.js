import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.legacy-syntax'],
	description: 'svelte:component, svelte:self and svelte:fragment are accepted with the general syntax in runes mode, where svelte:component and svelte:self are deprecated',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: ['svelte_component_deprecated', 'svelte_self_deprecated']
});
