import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.derived.in-step'],
	description: 'An async derived may be created by a module function that a script step calls synchronously (before the function first awaits)',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>7 1</p>',

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>7 1</p>');
	}
});
