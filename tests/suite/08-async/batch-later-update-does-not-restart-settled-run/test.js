import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.commit', 'async.batch.overlap'],
	description: 'A batch whose last pending run settles is committed although a later batch that overlaps it is pending: its state is shown, and the run that has just settled is not started again (expected failure: the reference calls load(3) a second time and never shows b = 2)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick, instance }) {
		const wait = async () => {
			for (let i = 0; i < 6; i++) await tick();
		};
		const settle = async (value) => {
			instance.settle(value);
			await wait();
		};
		await wait();
		await settle(0);
		assert.htmlEqual(target.innerHTML, '<p>0 0 0</p>');

		instance.set_a(1);
		await wait();
		instance.set_b(2);
		await wait();
		await settle(1);
		assert.htmlEqual(target.innerHTML, '<p>1 0 1</p>');

		instance.set_b(12);
		await wait();
		const before = instance.calls.filter((value) => value === 3).length;
		await settle(3);
		assert.htmlEqual(target.innerHTML, '<p>1 2 3</p>');
		assert.equal(instance.calls.filter((value) => value === 3).length, before);

		await settle(13);
		assert.htmlEqual(target.innerHTML, '<p>1 12 13</p>');
	}
});
