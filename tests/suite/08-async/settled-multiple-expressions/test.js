import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.settled.resolves', 'async.batch.atomic'],
	description: 'settled() resolves only after every async expression affected by the batch has settled and the DOM shows all of them (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		const [update, shift] = target.querySelectorAll('button');
		update.click();
		await tick();
		shift.click();
		await tick();
		assert.deepEqual(logs, []);
		shift.click();
		await tick();
		await tick();
		assert.deepEqual(logs, ['1 10']);
	}
});
