import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.dev.non-reactive'],
	description: 'bind:this to a member of a plain object on an element that has no enclosing block is not checked and does not warn (from the Svelte test binding-property-static)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: []
});
