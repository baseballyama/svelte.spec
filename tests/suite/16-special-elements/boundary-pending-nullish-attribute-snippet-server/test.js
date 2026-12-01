import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.snippet-wins'],
	description: 'A pending snippet child is used in server rendering when the pending attribute is null (expected failure: the reference calls the attribute value and throws a TypeError)',
	kind: 'ssr',
	html: '<p>snippet</p>'
});
