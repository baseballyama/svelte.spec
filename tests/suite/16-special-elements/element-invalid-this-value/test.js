import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.invalid-this-value'],
	description: 'In dev mode, a truthy non-string tag throws svelte_element_invalid_this_value (no hydrate mode: its server rendering already throws)',
	kind: 'runtime',
	modes: ['client', 'server'],
	compileOptions: { dev: true },
	runtimeError: 'svelte_element_invalid_this_value'
});
