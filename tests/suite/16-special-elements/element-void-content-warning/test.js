import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.void-content-warning'],
	description: 'In dev mode, a void tag with content (even white space) emits dynamic_void_element_content',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<input>',
	runtimeWarnings: ['dynamic_void_element_content']
});
