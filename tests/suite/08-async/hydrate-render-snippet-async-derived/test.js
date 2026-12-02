import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.hydrate.resolved', 'async.derived.value'],
	description: 'A snippet rendered with the value of an async derived is hydrated without mismatch',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: 'Count: 1 Double: 2',

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, 'Count: 1 Double: 2');
	}
});
