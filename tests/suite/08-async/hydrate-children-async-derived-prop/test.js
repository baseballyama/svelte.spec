import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.hydrate.resolved', 'async.derived.value'],
	description: 'Children of a component that pass an async derived to another component are hydrated without mismatch',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<a href="/"><div>card</div><img src="https://svelte.dev" /></a>',

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<a href="/"><div>card</div><img src="https://svelte.dev" /></a>');
	}
});
