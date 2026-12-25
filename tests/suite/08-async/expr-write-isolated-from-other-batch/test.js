import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.effects', 'async.batch.independent'],
	description: 'A write made by an async expression after an await belongs to the batch of the expression: another batch that commits first does not run the effects that depend on it (from the Svelte test async-batch-save-mutation-isolation)',
	kind: 'runtime',
	isolate: true,
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick, logs }) {
		const [show, p1, other, p2] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.deepEqual(logs, ['count:0', 'other:0']);
		show.click();
		await tick();
		p1.click();
		await tick();
		assert.deepEqual(logs, ['count:0', 'other:0']);
		other.click();
		await tick();
		assert.deepEqual(logs, ['count:0', 'other:0', 'other:1']);
		assert.htmlEqual(output.innerHTML, '');
		p2.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>ready</p>');
		assert.deepEqual(logs, ['count:0', 'other:0', 'other:1', 'count:1']);
	}
});
