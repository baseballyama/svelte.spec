import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.destroy'],
	description: 'The signal of an async expression in content that an update created and the next update removes before it was shown is aborted at the latest when the changes are committed; whether it is aborted earlier is not asserted',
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
		await settle('y(0)', 'y0');
		assert.htmlEqual(target.innerHTML, '<p>y0</p>');

		instance.set(1, 1);
		await wait();
		assert.deepEqual(instance.aborted, []);
		instance.set(0, 1);
		await wait();
		await settle('y(1)', 'y1');
		assert.htmlEqual(target.innerHTML, '<p>y1</p>');
		assert.deepEqual(instance.aborted, ['x(1)']);
	}
});
