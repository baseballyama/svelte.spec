import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.view', 'async.batch.independent'],
	description: 'Two batches that write different state stay independent when runs of both settle in one task: neither is evaluated with the write of the other before one is committed, and the first shows its state when its work is done (expected failure: the reference evaluates sum with the writes of both batches and commits them together)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick, instance }) {
		const wait = async () => {
			for (let i = 0; i < 8; i++) await tick();
		};
		const settle = async (key) => {
			instance.settle(key);
			await wait();
		};
		await wait();
		await settle('sum0');
		await settle('total0');
		assert.htmlEqual(target.innerHTML, '<p>0 0 0</p>');

		// the runs of total with the current value of sum: 2 * 1 + 0 + 0 and 0 + 2 + 0
		instance.set_a(1);
		await wait();
		instance.set_a(3);
		await wait();
		instance.set_b(2);
		await wait();
		await settle('total2');
		assert.htmlEqual(target.innerHTML, '<p>0 0 0</p>');
		assert.ok(!instance.calls.includes('sum5'), 'sum is evaluated with the writes of two open batches');

		await settle('sum3');
		await settle('total9');
		assert.htmlEqual(target.innerHTML, '<p>3 0 9</p>');
	}
});
