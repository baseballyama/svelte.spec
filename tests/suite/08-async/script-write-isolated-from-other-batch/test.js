import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.effects', 'async.batch.independent', 'async.batch.wait'],
	description: 'A write made by a script step after an await belongs to the batch of the component: another batch that commits first neither shows it nor runs the effects that depend on it (from the Svelte test async-batch-continuation-dirty-isolation)',
	kind: 'runtime',
	isolate: true,
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true, experimental: { async: true } },

	async test({ target, assert, tick, logs }) {
		const [show, other, resolve] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.deepEqual(logs, ['count:0', 'other:0']);
		show.click();
		await tick();
		assert.equal(output.textContent, '0:0');
		assert.deepEqual(logs, ['count:0', 'other:0']);
		other.click();
		await tick();
		assert.equal(output.textContent, '0:1');
		assert.deepEqual(logs, ['count:0', 'other:0', 'other:1']);
		resolve.click();
		await tick();
		assert.equal(output.textContent, '1:1');
		assert.deepEqual(logs, ['count:0', 'other:0', 'other:1', 'child', 'count:1']);
	}
});
