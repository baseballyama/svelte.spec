import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.spread.server', 'event.svelte-element'],
	description: 'Server rendering of a svelte:element omits spread properties whose lowercased key starts with on (String values included) and its event attributes',
	kind: 'ssr',
	compileOptions: { runes: true },
	html: '<div title="t">a</div><span title="u">b</span>'
});
