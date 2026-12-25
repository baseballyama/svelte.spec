import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.transform-throws'],
	description: 'On the server, an exception thrown by transformError is handled by the next enclosing boundary with a failed snippet, which applies transformError to it; the failed snippet of the inner boundary is not rendered',
	kind: 'ssr',
	html: '<div><p>outer T from transform</p></div><p>content,from transform</p>'
});
