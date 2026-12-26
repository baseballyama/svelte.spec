import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.commit', 'async.batch.overlap', 'async.batch.new-content'],
	description: 'A batch that creates new content is committed when its own work has settled, although a later batch that overlaps it is pending: its state is shown before that of the later batch (expected failure: the reference never shows n = 2)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick, instance }) {
		const wait = async () => {
			for (let i = 0; i < 8; i++) await tick();
		};
		const settle = async (key, value) => {
			instance.settle(key, value);
			await wait();
		};

		await wait();
		assert.htmlEqual(target.innerHTML, '<b>0</b>');

		instance.open(2);
		await wait();
		assert.htmlEqual(target.innerHTML, '<b>0</b>');
		instance.set_n(3);
		await wait();
		await settle('x(2)', 'x2');
		assert.htmlEqual(target.innerHTML, '<b>2</b><u>x2</u>');

		await settle('x(3)', 'x3');
		assert.htmlEqual(target.innerHTML, '<b>3</b><u>x3</u>');
	}
});
