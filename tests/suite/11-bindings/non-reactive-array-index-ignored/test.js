import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.dev.non-reactive'],
	description: 'A computed member of a plain array is not reactive; svelte-ignore suppresses the warning only for the element it applies to (from the Svelte test binding-property-non-reactive-ignored-2)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true, runes: true },
	runtimeWarnings: ['binding_property_non_reactive']
});
