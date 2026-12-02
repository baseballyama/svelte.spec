import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.hydrate.resolved', 'async.ssr.script'],
	description: 'A component whose script has a top-level await and whose template has nested if blocks and a child component is hydrated without mismatch',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<div><p>hello</p></div><div>true</div>',

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<div><p>hello</p></div><div>true</div>');
	}
});
