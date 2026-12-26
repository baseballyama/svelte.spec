import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.attributes', 'svelte-element.server', 'attr.spread.skipped'],
	description: 'An attribute of a svelte:element whose value is a function is omitted, as on a regular element with a spread attribute, on the client and in server rendering',
	kind: 'runtime',
	html: '<div></div><div></div>'
});
