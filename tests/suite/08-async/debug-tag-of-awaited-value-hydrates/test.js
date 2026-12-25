import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.hydrate.resolved', 'async.ssr.await-render'],
	description: 'A debug tag whose argument is set after a top-level await outputs nothing on the server, and hydration keeps the server-rendered elements',
	kind: 'runtime',
	modes: ['server', 'hydrate'],
	compileOptions: { dev: true, experimental: { async: true } },
	ssrHtml: '<output>42</output>',

	async test({ target, assert, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<output>42</output>');
	}
});
