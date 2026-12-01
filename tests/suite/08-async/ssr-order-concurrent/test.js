import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.concurrent', 'async.ssr.order'],
	description: 'Asynchronous server rendering starts every async expression when it is reached, without waiting for earlier ones, and places each result at its position in the document regardless of settle order',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<p>a</p><p>b</p>',

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['start a', 'start b', 'end b', 'end a']);
	}
});
