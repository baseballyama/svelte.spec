import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.order.block-before-pre'],
	description: 'In async mode, the $effect.pre of a component that a flush creates runs when it is created, before the blocks of the component; in a later flush the blocks run first (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		const button = target.querySelector('button');
		assert.deepEqual(logs, []);

		button.click();
		await tick();
		assert.deepEqual(logs.splice(0), ['pre 1', 'block 1']);

		button.click();
		await tick();
		assert.deepEqual(logs, ['block 2', 'pre 2']);
	}
});
