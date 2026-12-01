import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.pending-sync', 'svelte-boundary.server.pending', 'svelte-boundary.hydrate.pending'],
	description: 'Outside async mode the client renders the content, while server rendering outputs the pending snippet; hydration replaces it',
	kind: 'runtime',
	html: '<p>content</p>',
	ssrHtml: '<p>loading</p>'
});
