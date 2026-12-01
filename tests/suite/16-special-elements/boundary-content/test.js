import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.content', 'svelte-boundary.snippet-props'],
	description: 'Without errors a boundary renders its content; failed and pending snippets are not part of it (no server mode: with a pending snippet the server renders that snippet)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>a</p><i>other</i>'
});
