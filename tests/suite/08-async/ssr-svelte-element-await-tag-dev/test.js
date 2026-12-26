import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.suspending.positions', 'async.ssr.await-render', 'svelte-element.server'],
	description: 'In development mode, server rendering waits for an await expression in the this attribute of svelte:element, as in production mode',
	kind: 'ssr',
	compileOptions: { experimental: { async: true }, dev: true },
	html: '<p>before</p><b>content</b>'
});
