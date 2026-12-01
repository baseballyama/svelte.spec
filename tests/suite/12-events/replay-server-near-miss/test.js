import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.replay.server'],
	description: 'An img with only an attach tag, and a svelte:element rendered as an img, get no event-recording attributes',
	kind: 'ssr',
	compileOptions: { runes: true },
	html: '<img alt="attach"><img alt="element">'
});
