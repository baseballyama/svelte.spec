import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.id.string', 'props.id.hydration', 'props.id.server-unique'],
	description: 'With experimental.async, $props.id() after a top-level await yields a string, and hydration reuses the value of the server render (adapted from runtime-runes/async-props-id)',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick, logs }) {
		await tick();
		assert.equal(logs.length, 1);
		assert.equal(typeof logs[0], 'string');
		assert.htmlEqual(target.innerHTML, `<p>${logs[0]}</p>`);
	},

	testServer({ assert, html, logs }) {
		assert.equal(logs.length, 1);
		assert.ok(html.includes(`<p>${logs[0]}</p>`));
	}
});
