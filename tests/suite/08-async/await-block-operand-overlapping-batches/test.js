import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.await-block-latest', 'async.expr.await-block'],
	description: 'When no batch is open any more, an await block whose operand contains a suspending await shows the result of its operand for the current state, not the result of an evaluation that a later update made with state that has been replaced since (expected failure: the reference keeps showing the result for a = 0)',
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
		assert.htmlEqual(target.innerHTML, '<output>x0</output><p>y0</p>');

		instance.set_a_c(1);
		await wait();
		await settle('x(9)', 'x9');
		instance.set_b(1);
		await wait();
		await settle('x(1)', 'x1');
		await settle('y(1)', 'y1');
		// an implementation may evaluate the operand again
		await settle('x(9)', 'x9');
		assert.htmlEqual(target.innerHTML, '<output>x9</output><p>y1</p>');
	}
});
