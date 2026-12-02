import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.exports'],
	description: 'Exports declared before and after a top-level await of a child are available through bind:this once the child has been created',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>log</button>',

	async test({ assert, target, tick, logs }) {
		await tick();
		const [log] = target.querySelectorAll('button');
		log.click();
		assert.deepEqual(logs, ['foo', 'bar']);
	}
});
