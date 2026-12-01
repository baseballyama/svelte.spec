import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.server.invalid-tag'],
	description: 'Server rendering throws dynamic_element_invalid_tag for an invalid tag name (development mode)',
	kind: 'ssr',
	compileOptions: { dev: true },
	runtimeError: 'dynamic_element_invalid_tag'
});
