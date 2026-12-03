import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.snippet-wins', 'svelte-boundary.server.failed'],
	description: 'On the server, a failed snippet given as a child wins over a failed attribute',
	kind: 'ssr',
	html: '<div><p>snippet T x function</p></div>'
});
