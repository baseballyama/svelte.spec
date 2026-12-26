import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.script', 'svelte-element.server'],
	description: 'In development mode, server rendering waits for an async derived that the this attribute of svelte:element reads',
	kind: 'ssr',
	compileOptions: { experimental: { async: true }, dev: true },
	html: '<b>content</b>'
});
