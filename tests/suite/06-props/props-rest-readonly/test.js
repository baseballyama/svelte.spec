import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.rest.readonly'],
	description: 'Assigning a property of the rest props object throws props_rest_readonly in development mode (no server mode: server rendering does not create a read-only object)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeError: 'props_rest_readonly'
});
