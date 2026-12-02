import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.attributes', 'svelte-element.server'],
	description: 'An attachment on svelte:element runs on the created element on the client and has no effect on server output',
	kind: 'runtime',
	html: '<div>DIV</div>',
	ssrHtml: '<div></div>'
});
