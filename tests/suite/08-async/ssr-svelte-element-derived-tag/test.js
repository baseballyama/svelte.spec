import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.script', 'svelte-element.server'],
	description: 'Server rendering waits for an async derived that the this attribute of svelte:element reads',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<b>content</b>'
});
