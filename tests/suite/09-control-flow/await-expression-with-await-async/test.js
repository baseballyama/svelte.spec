import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.pending', 'await.fulfilled', 'await.server.pending', 'await.hydrate.pending'],
	description: 'With experimental.async enabled, an await block whose expression contains an await expression treats the promise of the run of its expression as its thenable (async.expr.await-block): the pending fragment is rendered first, on the server too, then the then clause; a change shows the pending fragment again until the new run settles',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: '<button>inc</button><output><i>pending</i></output>',

	async test({ target, assert, tick, flushSync }) {
		const [inc] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		for (let i = 0; i < 5; i++) await tick();
		assert.htmlEqual(output.innerHTML, '<b>1</b>');

		inc.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<i>pending</i>');
		for (let i = 0; i < 5; i++) await tick();
		assert.htmlEqual(output.innerHTML, '<b>2</b>');
	}
});
