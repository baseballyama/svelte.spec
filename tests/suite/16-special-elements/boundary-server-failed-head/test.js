import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.failed-head'],
	description: 'On the server, the head content (including title elements) produced by the discarded content of a failed boundary is not part of the head',
	kind: 'ssr',
	html: '<div><p>kept</p><p>failed T x</p></div><output>kept true, inner false</output>'
});
