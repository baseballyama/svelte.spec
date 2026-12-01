import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.settled.resolves'],
	description: 'The promise returned by settled() resolves once the current update and the async work it caused have completed and the DOM has been updated (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		const [update, shift] = target.querySelectorAll('button');

		update.click();
		await tick();
		assert.deepEqual(logs, []);

		shift.click();
		await tick();
		assert.deepEqual(logs, ['goodbye']);
	}
});
