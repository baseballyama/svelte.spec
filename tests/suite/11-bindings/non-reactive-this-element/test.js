import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.dev.non-reactive'],
	description: 'For bind:this on an element, the non-reactive check applies only inside an if, each, await or key block: one warning for the span inside the if block, none for the top-level div (dev only)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true, runes: true },
	runtimeWarnings: ['binding_property_non_reactive']
});
