import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.speculative', 'async.fork.reverted'],
	description: 'An item of an each block that a fork created, and that an update outside the fork selects after another update has reconciled the block without it, shows the state outside the fork',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const [fork, reorder, add, discard] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');

		fork.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>0 real</p><p>1 real</p>');

		reorder.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>1 real</p><p>0 real</p>');

		add.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>1 real</p><p>0 real</p><p>2 real</p>');

		discard.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>1 real</p><p>0 real</p><p>2 real</p>');
	}
});
