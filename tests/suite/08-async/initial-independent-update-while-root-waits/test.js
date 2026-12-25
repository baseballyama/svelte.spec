import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.independent', 'async.initial.root-waits'],
	description: 'A batch that is committed while the content of the root still waits for its first async work does not discard the batch of the first render, which writes no state: the content is shown when the work settles, with the new state',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { async: true } },
	async test({ target, assert, tick, instance, logs }) {
		const wait = async () => {
			for (let i = 0; i < 6; i++) await tick();
		};
		await wait();
		assert.htmlEqual(target.innerHTML, '');

		instance.set_n(1);
		await wait();
		assert.htmlEqual(target.innerHTML, '');
		assert.deepEqual(logs, []);

		instance.settle();
		await wait();
		assert.htmlEqual(target.innerHTML, '<p>0 1 0</p>');
		assert.deepEqual(logs, ['effect 1']);

		instance.set_a(1);
		await wait();
		instance.settle();
		await wait();
		assert.htmlEqual(target.innerHTML, '<p>1 1 1</p>');
	}
});
