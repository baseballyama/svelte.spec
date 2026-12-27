import { defineTest } from '#harness';

export default defineTest({
	spec: ['debug.server', 'ssr.single-pass'],
	description: 'On the server, the debug tags of a fragment log in source order, after its const tags have been evaluated and before the nodes that follow them',
	kind: 'ssr',
	html: 'text',
	testServer({ logs, assert }) {
		assert.deepEqual(logs, ['const', { c: 'const' }, { q: 1 }, 'text']);
	}
});
