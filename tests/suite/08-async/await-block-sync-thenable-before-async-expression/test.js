import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.sync-settle', 'async.expr.value'],
	description: 'An async expression that follows, in the same branch, an await block whose thenable settles synchronously is evaluated and rendered (no server mode: the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick }) {
		await tick();
		target.querySelector('button').click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>open</button><p>cached</p><output>child</output>');
	}
});
