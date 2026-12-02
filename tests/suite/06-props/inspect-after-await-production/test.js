import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.production'],
	description: 'In production mode with experimental.async, $inspect statements after a top-level await have no effect and do not break the component (ported from runtime-runes/async-inspect-build)',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>works</p>',

	async test({ target, assert, tick, logs }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>works</p>');
		assert.deepEqual(logs, []);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
