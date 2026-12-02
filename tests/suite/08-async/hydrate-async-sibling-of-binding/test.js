import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.hydrate.resolved'],
	description: 'A component with an async derived followed by a sibling component that uses bind: is hydrated without mismatch',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<div data-resolved="true">test</div>',

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<div data-resolved="true">test</div>');
	}
});
