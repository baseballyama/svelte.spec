import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.syntax-self-closing', 'svelte-boundary.content'],
	description: 'A self-closing boundary renders nothing',
	kind: 'runtime',
	html: '<p>a</p> <p>b</p>'
});
