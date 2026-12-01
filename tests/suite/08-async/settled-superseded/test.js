import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.settled.merged', 'async.batch.supersede'],
	description: 'When a later batch supersedes an earlier one and commits, the promises returned by settled() for both batches resolve; the obsolete run settling later changes nothing (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		const [increment, pop] = target.querySelectorAll('button');

		increment.click();
		await tick();
		increment.click();
		await tick();
		assert.deepEqual(logs, []);

		pop.click();
		await tick();
		assert.deepEqual(logs, ['settled 2 2', 'settled 2 2']);

		pop.click();
		await tick();
		assert.deepEqual(logs, ['settled 2 2', 'settled 2 2']);
		assert.htmlEqual(target.querySelector('p').innerHTML, '2');
	}
});
