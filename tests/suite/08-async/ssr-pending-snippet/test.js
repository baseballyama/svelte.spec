import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.pending'],
	description: 'Server rendering renders the pending snippet of a boundary instead of its content, and waits for await expressions outside such boundaries',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<h1>before</h1><p>loading</p><p>outside</p>'
});
