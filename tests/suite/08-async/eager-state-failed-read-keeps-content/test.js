import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.eager.pending', 'async.batch.new-content', 'state.eager.failed-read'],
	description: 'When the argument of $state.eager throws with the latest values while the batch that removes its branch waits for async work, the branch keeps showing the value of the current view',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const [navigate, resolve] = target.querySelectorAll('button');
		const content = () => [...target.querySelectorAll('p')].map((p) => p.textContent);
		assert.deepEqual(content(), ['a']);

		navigate.click();
		await tick();
		await tick();
		assert.deepEqual(content(), ['a']);

		resolve.click();
		await tick();
		await tick();
		assert.deepEqual(content(), ['b']);
	}
});
