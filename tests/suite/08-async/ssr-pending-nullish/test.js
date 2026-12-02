import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.pending', 'async.ssr.await-render'],
	description: 'A boundary whose pending attribute is null has no pending snippet, so the server waits for its content',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<p>awaited</p>',
});
