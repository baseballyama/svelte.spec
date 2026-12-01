import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.run'],
	description: 'On the server, run calls its function once, immediately',
	kind: 'ssr',
	html: '<p>5</p>'
});
