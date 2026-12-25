import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.pending.initial', 'async.batch.wait'],
	description: 'A boundary that still shows its pending snippet when a batch is committed waits for the evaluation with the committed value: it does not show the result for the value before the commit (expected failure: the reference shows b0 next to 1)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick, instance }) {
		const wait = async () => {
			for (let i = 0; i < 6; i++) await tick();
		};
		await wait();
		instance.settle('a0');
		await wait();
		instance.set(1);
		await wait();
		instance.settle('a1');
		await wait();
		assert.htmlEqual(target.innerHTML, '<p>1 a1</p><i>pending</i>');

		instance.set(2);
		await wait();
		instance.settle('b0');
		await wait();
		instance.settle('b2');
		await wait();
		assert.htmlEqual(target.innerHTML, '<p>1 a1</p><i>pending</i>');
	}
});
