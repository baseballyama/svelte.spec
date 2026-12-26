import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.untaken-branch', 'async.batch.view'],
	description: 'An async expression in a branch that an earlier open batch removes is not evaluated for a later batch that includes the earlier one in its view, although the branch is still in the DOM (expected failure: the reference calls load for x with n = 2)',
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
		await settle('x(0)', 'x0');
		await settle('y(0)', 'y0');
		await wait();
		assert.htmlEqual(target.innerHTML, '<u>x0</u><p>y0</p>');
		instance.calls.length = 0;
		instance.close(1);
		await wait();
		assert.deepEqual(instance.calls, ['y(1)']);
		instance.set_n(2);
		await wait();
		assert.deepEqual(instance.calls, ['y(1)', 'y(2)']);
		await settle('y(1)', 'y1');
		await settle('y(2)', 'y2');
		assert.htmlEqual(target.innerHTML, '<p>y2</p>');
	}
});
