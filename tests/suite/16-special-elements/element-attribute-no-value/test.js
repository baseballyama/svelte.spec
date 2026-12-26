import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.attributes', 'svelte-element.server'],
	description: 'An attribute without a value of a svelte:element has the value true, as on a regular element with a spread attribute, on the client and in server rendering',
	kind: 'runtime',
	html: '<div data-x="true" title="true"></div><div data-x="true" title="true"></div>'
});
