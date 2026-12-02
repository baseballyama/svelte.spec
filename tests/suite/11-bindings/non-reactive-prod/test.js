import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.dev.non-reactive'],
	description: 'binding_property_non_reactive is a development mode warning: in production mode a binding to a non-reactive property emits nothing',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: false, runes: true },
	runtimeWarnings: []
});
