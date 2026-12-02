import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.dev.non-reactive'],
	description: 'A member of a $state.raw object is not reactive and warns, on elements and on components; members read through accessors or a Proxy that read state are reactive and do not warn (from the Svelte test binding-property-static)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['binding_property_non_reactive', 'binding_property_non_reactive'],
	html: '<input /><p>2</p><input /><input /><p>4</p><p>5</p>'
});
