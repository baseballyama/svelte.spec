import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.invalid-this-value'],
	description: 'An object as tag throws svelte_element_invalid_this_value in dev mode, even if it converts to a valid name (no hydrate mode: its server rendering already throws)',
	kind: 'runtime',
	modes: ['client', 'server'],
	compileOptions: { dev: true },
	runtimeError: 'svelte_element_invalid_this_value'
});
