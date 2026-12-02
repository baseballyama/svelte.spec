import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.server'],
	description: 'With experimental.async, a subscription created after a top-level await during server rendering is unsubscribed once rendering has finished',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<p>hello</p>',

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['s: subscribe', 's: unsubscribe']);
	}
});
