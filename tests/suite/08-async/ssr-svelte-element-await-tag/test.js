import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.suspending.positions', 'async.ssr.await-render', 'svelte-element.server'],
	description: 'Server rendering waits for an await expression in the this attribute of svelte:element',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<p>before</p><b>content</b>'
});
