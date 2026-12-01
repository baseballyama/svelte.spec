import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.void-content-warning'],
	description: 'In dev mode, a void tag with content (even white space) emits dynamic_void_element_content, on the client and on the server',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<input>',
	runtimeWarnings: {
		client: ['dynamic_void_element_content'],
		server: ['dynamic_void_element_content'],
		hydrate: ['dynamic_void_element_content']
	}
});
