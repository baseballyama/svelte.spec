import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.snippet-wins'],
	description: 'A pending snippet child takes precedence over a pending attribute in server rendering',
	kind: 'ssr',
	html: '<p>snippet</p>'
});
