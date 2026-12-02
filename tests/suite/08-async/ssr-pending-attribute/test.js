import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.pending'],
	description: 'A boundary whose pending snippet is passed as an attribute rather than declared inside it is rendered as that snippet on the server',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<p>loading</p>',
});
