import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.effect'],
	description: "The signal of the current evaluation of a synchronous derived that an effect reads is not aborted when the batch that made this evaluation is committed while a later batch that writes the same source is pending (expected failure: the reference aborts it)",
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
		await settle('q(0)', 0);
		assert.equal(target.textContent, '0 0');
		logs.length = 0;

		instance.set_a(1);
		flushSync();
		instance.set_a(2);
		flushSync();
		assert.deepEqual(logs.splice(0), ['q(1)', 'q(2)']);

		await settle('q(1)', 1);
		assert.equal(target.textContent, '1 1');
		assert.deepEqual(logs.splice(0), ['abort 0', 'effect 1']);

		await settle('q(2)', 2);
		assert.equal(target.textContent, '2 2');
		assert.deepEqual(logs.splice(0), ['abort 1', 'effect 2']);
	}
});
