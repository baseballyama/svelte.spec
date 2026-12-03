import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.failed', 'svelte-boundary.server.transform-promise'],
	description:
		'In asynchronous server rendering, when the exception comes from asynchronous content of the boundary (a rejected await), the value returned by transformError is awaited, so a thenable that is not a Promise is unwrapped and its fulfillment value is passed to the failed snippet (step 4 of the server algorithm)',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<div><p>failed resolved x</p></div>'
});
