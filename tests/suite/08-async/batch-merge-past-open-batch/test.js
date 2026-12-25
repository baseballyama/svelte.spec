import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.merge', 'async.abort.rerun'],
	description: 'A batch that replaces a run of the first batch that requested its abort signal is merged into the first batch, and is committed with it although a second batch, which it overlaps too, is still open',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { async: true } },
	async test({ target, assert, tick, instance }) {
		const wait = async () => {
			for (let i = 0; i < 6; i++) await tick();
		};
		const settle = async (key) => {
			instance.settle(key);
			await wait();
		};
		await wait();
		await settle('a0');
		await settle('b0');
		assert.htmlEqual(target.innerHTML, '<p>0 0 a0 b0</p>');

		instance.set({ a: 1 });
		await wait();
		instance.set({ b: 1 });
		await wait();
		instance.set({ a: 2, b: 2 });
		await wait();
		await settle('b2');
		assert.htmlEqual(target.innerHTML, '<p>0 0 a0 b0</p>');

		// load_a(1) and load('b1') never settle
		await settle('a2');
		assert.htmlEqual(target.innerHTML, '<p>2 2 a2 b2</p>');
	}
});
