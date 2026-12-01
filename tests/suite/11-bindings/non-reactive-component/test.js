import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.dev.non-reactive'],
	description: 'On a component, the non-reactive check applies to bind:this and to prop bindings outside any block: one warning each (dev only)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true, runes: true },
	runtimeWarnings: ['binding_property_non_reactive', 'binding_property_non_reactive']
});
