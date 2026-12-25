import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.view', 'async.batch.wait'],
	description: 'A batch evaluates a derived in its own view: while a batch that changed a is pending, a batch that changes only b sees the old a, so d = a ? a : b changes in it and it waits for the async expression that reads d (expected failure: the reference takes the dependencies of d from its evaluation in the first batch, which did not read b, and shows b at once next to the old result)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick, instance }) {
		const settle = async (value) => {
			instance.settle(value);
			for (let i = 0; i < 6; i++) await tick();
		};
		await tick();
		await settle(0);
		assert.htmlEqual(target.innerHTML, '<p>0 0 0</p>');

		instance.set_a(1);
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>0 0 0</p>');

		instance.set_b(2);
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>0 0 0</p>');
	}
});
