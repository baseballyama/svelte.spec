import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.await-block'],
	description: 'On the server, {#await await expr} renders the pending branch of the await block, or nothing when it has none, even though the expression could be awaited',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<i>pending</i><div></div>'
});
