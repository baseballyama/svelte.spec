import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.transform-throws'],
	description: 'On the server, an exception thrown by transformError propagates out of render',
	kind: 'ssr',
	html: '<p>from transform x</p>'
});
