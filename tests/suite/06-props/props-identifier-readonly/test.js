import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.rest.readonly'],
	description: 'Assigning a property of an identifier-form props object throws props_rest_readonly in development mode (no server mode: the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeError: 'props_rest_readonly',

	test({ target }) {
		target.querySelector('button').click();
	}
});
