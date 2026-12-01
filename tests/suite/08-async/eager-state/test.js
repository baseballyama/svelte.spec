import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.eager.pending', 'async.batch.wait'],
	description: '$state.eager(expr) shows the latest value immediately, while the rest of a pending update waits for its async work',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>increment</button><button>shift</button><p>0 0 0</p>',

	async test({ assert, target, tick }) {
		await tick();
		const [increment, shift] = target.querySelectorAll('button');
		const p = () => target.querySelector('p').innerHTML;

		increment.click();
		await tick();
		assert.equal(p(), '0 1 0');

		shift.click();
		await tick();
		assert.equal(p(), '1 1 1');
	}
});
