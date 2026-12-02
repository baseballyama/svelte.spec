import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.suspend', 'async.script.effects-after-await'],
	description: 'Bindings declared after several top-level awaits (a const and a synchronous $derived) are available to the template, including in an if block, on the client, on the server and after hydration',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>hello</p>',

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>hello</p>');
	}
});
