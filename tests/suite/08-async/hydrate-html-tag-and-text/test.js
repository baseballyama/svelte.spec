import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.hydrate.resolved', 'async.ssr.await-render'],
	description: 'An awaited html tag followed by an awaited text expression in the same element are hydrated without mismatch',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<div><div><p>first test</p></div> other test</div>',

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<div><div><p>first test</p></div> other test</div>');
	}
});
