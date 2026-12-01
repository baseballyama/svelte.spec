import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.content', 'svelte-boundary.content'],
	description: 'Server rendering of a boundary without pending outputs its content',
	kind: 'runtime',
	html: '<p>a</p>'
});
