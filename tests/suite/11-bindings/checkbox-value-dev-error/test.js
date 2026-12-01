import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.checkbox'],
	description: 'In development mode, bind:value on an input whose type is checkbox throws bind_invalid_checkbox_value (client only: the server does not run bindings)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'bind_invalid_checkbox_value'
});
