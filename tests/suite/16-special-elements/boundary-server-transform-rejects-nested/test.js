import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.transform-throws', 'svelte-boundary.server.transform-promise'],
	description: 'In asynchronous server rendering, the rejection of the Promise returned by transformError is handled by the next enclosing boundary with a failed snippet',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<div><p>outer T from transform</p></div>'
});
