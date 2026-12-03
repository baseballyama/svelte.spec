import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.failed', 'svelte-boundary.server.transform-promise'],
	description:
		'In asynchronous server rendering, a thenable that is not a Promise returned by transformError for an exception thrown synchronously by the content is passed to the failed snippet as is (step 4 of the server algorithm)',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<div><p>failed plain</p></div>'
});
