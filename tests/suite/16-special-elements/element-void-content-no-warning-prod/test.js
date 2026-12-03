import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.void-content-warning'],
	description: 'In production mode, a void tag with content emits no dynamic_void_element_content warning, on the client, on the server and in hydration',
	kind: 'runtime',
	compileOptions: { dev: false },
	html: '<br>',
	runtimeWarnings: { client: [], server: [], hydrate: [] }
});
