import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.effect', 'async.abort.rerun', 'async.batch.independent'],
	description: "The evaluation of a synchronous derived for a later batch does not abort the signal of its evaluation in an earlier pending batch that writes another source, and the later batch is committed without waiting for the earlier one (expected failure: the reference aborts it and combines the batches)",
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, logs, flushSync, tick, instance }) {
		const settled = async () => {
			for (let i = 0; i < 8; i++) await tick();
		};
		const settle = async (key, value) => {
			instance.settle(key, value);
			await settled();
		};
		await settled();
		await settle('q(0)', 'zero');
		assert.equal(target.textContent, '0 0 zero');
		logs.length = 0;

		instance.set_a(1);
		flushSync();
		assert.deepEqual(logs.splice(0), ['abort d(0)', 'q(1)']);

		instance.set_b(10);
		flushSync();
		assert.deepEqual(logs.splice(0), ['q(10)']);

		await settle('q(10)', 'ten');
		assert.equal(target.textContent, '0 10 ten');
	}
});
