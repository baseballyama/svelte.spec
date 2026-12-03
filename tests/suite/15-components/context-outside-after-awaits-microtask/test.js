import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.outside', 'context.has'],
	description: 'hasContext called in a microtask queued by the part of the instance script after a top-level await runs outside any component and throws, on the server and on the client: the context of the instance is not left current once that part has run',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>one value threw</p>',

	async test({ target, assert, tick }) {
		for (let i = 0; i < 5; i++) await tick();
		assert.htmlEqual(target.innerHTML, '<p>one value threw</p>');
	}
});
