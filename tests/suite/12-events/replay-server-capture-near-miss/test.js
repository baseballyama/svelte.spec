import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.replay.server'],
	description: 'An img whose only load handlers are onloadcapture and onerrorcapture is not a load/error element that may receive load events: server rendering adds no event-recording attributes',
	kind: 'ssr',
	compileOptions: { runes: true },
	html: '<img alt="load"><img alt="error">'
});
