import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.dev.assignment-value-stale-statement'],
	description: 'The setter of a bind:this directive of a component inside an element does not warn (bind:this is not set on the server)',
	runtimeWarnings: [],
	html: '<div><p>child</p></div>',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true }
});
