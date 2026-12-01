import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.exports'],
	description: 'Exports declared before and after a top-level await are both available on the component instance once the instance script has completed',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>log</button>',

	async test({ assert, target, tick, logs }) {
		await tick();
		target.querySelector('button').click();
		assert.deepEqual(logs, ['foo', 'bar']);
	}
});
