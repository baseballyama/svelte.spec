import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.server.invalid-tag'],
	description: 'Server rendering throws dynamic_element_invalid_tag for a tag name with a "." before the hyphen (a.b-c)',
	kind: 'ssr',
	runtimeError: 'dynamic_element_invalid_tag'
});
