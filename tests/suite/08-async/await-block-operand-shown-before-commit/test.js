import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.await-block-latest', 'async.expr.await-block'],
	description: 'An await block whose operand contains a suspending await shows the promise of the latest evaluation of the operand, also when the batch that made it is not committed yet and when a later open batch removes the block; the rest of each batch waits',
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
		assert.htmlEqual(target.innerHTML, '<i>x0</i><p>0 y0</p>');

		instance.set(1);
		await wait();
		assert.htmlEqual(target.innerHTML, '<i>pending</i><p>0 y0</p>');
		await settle('x(1)', 'x1');
		assert.htmlEqual(target.innerHTML, '<i>x1</i><p>0 y0</p>');

		instance.set(2);
		await wait();
		await settle('y(1)', 'y1');
		assert.htmlEqual(target.innerHTML, '<i>pending</i><p>1 y1</p>');

		instance.set(3, false);
		await wait();
		await settle('x(2)', 'x2');
		assert.htmlEqual(target.innerHTML, '<i>x2</i><p>1 y1</p>');
		await settle('y(2)', 'y2');
		assert.htmlEqual(target.innerHTML, '<i>x2</i><p>2 y2</p>');
		await settle('y(3)', 'y3');
		assert.htmlEqual(target.innerHTML, '<p>3 y3</p>');
	}
});
