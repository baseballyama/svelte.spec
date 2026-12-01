import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.transform-promise'],
	description: 'In asynchronous server rendering, a Promise returned by transformError is awaited and its fulfillment value is passed to the failed snippet',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<div><p>failed T x</p></div>'
});
