import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.failed-throws'],
	description: 'On the server, an exception thrown while a failed snippet is rendered is handled by the next enclosing boundary',
	kind: 'ssr',
	html: '<div><p>outer T in failed</p></div>'
});
