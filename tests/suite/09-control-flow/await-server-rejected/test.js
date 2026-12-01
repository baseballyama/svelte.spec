import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.server.pending', 'await.server.rejection'],
	description: 'The server renders the pending branch for a promise even if it has already settled, never the then or catch branch, and a rejection does not become an unhandled rejection',
	kind: 'ssr',
	html: '<p>pending</p><p>pending</p><p></p>',

	async testServer() {
		await new Promise((r) => setTimeout(r, 10));
	}
});
