import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.value', 'async.initial.root-waits'],
	description: 'A template await expression renders the fulfilled value; without a pending snippet nothing of the root fragment is inserted until it resolves (client only: the server output is covered by ssr-await-render)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	html: '',

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<h1>title</h1><p>hello</p>');
	}
});
