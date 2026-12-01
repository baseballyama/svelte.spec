import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.replay.server'],
	description: 'Server rendering adds no event-recording attributes to elements that are not load/error elements, or that have no load handlers',
	kind: 'ssr',
	compileOptions: { runes: true },
	html: '<video></video><img alt=""><div></div>'
});
