import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.pending-nullish'],
	description: 'On the server, a pending attribute whose value is undefined or null gives no pending property: the content is rendered',
	kind: 'ssr',
	html: '<p>content p</p><p>content q</p><p>content null</p>'
});
