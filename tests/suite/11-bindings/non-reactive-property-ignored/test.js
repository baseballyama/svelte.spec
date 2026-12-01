import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.dev.non-reactive'],
	description: 'binding_property_non_reactive is suppressed by svelte-ignore and not emitted for function bindings',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true, dev: true },
	runtimeWarnings: []
});
