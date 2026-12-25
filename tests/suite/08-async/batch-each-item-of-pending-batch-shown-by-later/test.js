import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.wait', 'async.batch.independent', 'async.batch.commit'],
	description: 'An item of an each block that a pending batch created, and that a later batch selects after another one has reconciled the block without it, does not show the changes of the pending batch before that batch is committed',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const [pending, reorder, add, resolve] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');

		pending.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>0 a</p><p>1 a</p>');

		reorder.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>1 a</p><p>0 a</p>');

		add.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>1 a</p><p>0 a</p><p>2 a</p>');

		resolve.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>1 b</p><p>0 b</p><p>2 b</p>');
	}
});
